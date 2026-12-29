/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.WeightedNorm
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.Analysis.OrthogonalPolynomials.Jacobi
import TauCeti.Analysis.OrthogonalPolynomials.LeastSquares
import TauCeti.Analysis.SpecialFunctions.Jacobi.Poincare
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Weighted polynomial projection and its error in Jacobi-weighted Sobolev norms

For `-1 < α` and `-1 < β` let `p` be the orthogonal projection of a function `u` on `(-1, 1)` onto
the polynomials of degree at most `N`, with respect to the weight `(1 - x) ^ α (1 + x) ^ β`. This
file bounds the derivatives of `u - p` when the `j`-th derivative is measured with the weight of
parameters `α + j` and `β + j`:

`N ^ (2 (m - l)) ‖∂^l (u - p)‖²_{α + l, β + l} ≤ m ^ (m - l) ‖∂^m u‖²_{α + m, β + m}`

for `l ≤ m ≤ N + 1`. Only `u ∈ C^m` on the open interval is needed. The weights become weaker at
the end points with each derivative, so singularities of `u` there are admitted. The proof transfers
the orthogonality of `u - p` to its derivatives and iterates the Poincaré inequality
`Polynomial.mul_integral_sq_jacobiMeasure_le`.

## Main definitions

* `TauCeti.IsWeightedProjection`: `p` is the weighted projection of `u` of degree at most `N`.

## Main statements

* `TauCeti.IsWeightedProjection.eq`, `TauCeti.existsUnique_isWeightedProjection`: an
  integrable function has exactly one weighted projection.
* `TauCeti.IsWeightedProjection.weightedNormSq_sub_le` gives the best-approximation property.
* `TauCeti.IsWeightedProjection.prod_mul_weightedNormSq_iteratedDeriv_le`: the error bound with
  explicit factors.
* `TauCeti.IsWeightedProjection.pow_mul_weightedNormSq_iteratedDeriv_le`,
  `TauCeti.exists_weightedProjection_error_le`: the error bound in powers of `N`.

## References

* J. Shen, T. Tang and L.-L. Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer, 2011, Section 3.5, Theorem 3.35.
* C. Canuto, M. Y. Hussaini, A. Quarteroni and T. A. Zang, *Spectral Methods: Fundamentals in
  Single Domains*, Springer, 2006, Section 5.4.
-/

public section

noncomputable section

open MeasureTheory Polynomial Set
open TauCeti.OrthogonalPolynomials
open scoped ENNReal

namespace TauCeti

/-! ### The weighted projection -/

variable {α β : ℝ} {N : ℕ} {u : ℝ → ℝ} {p : ℝ[X]}

/-- The degree of `p` is at most `N` and the Bochner moments of `u - p` against all polynomials
of degree at most `N` vanish. For square-integrable `u` and a finite Jacobi measure this means
orthogonality of the residual. A nonintegrable product also has Bochner integral zero. -/
def IsWeightedProjection (α β : ℝ) (N : ℕ) (u : ℝ → ℝ) (p : ℝ[X]) : Prop :=
  p.natDegree ≤ N ∧ ∀ q : ℝ[X], q.natDegree ≤ N →
    ∫ x, (u x - p.eval x) * q.eval x ∂jacobiMeasure α β = 0

/-- The defining conditions of the weighted projection. -/
theorem isWeightedProjection_iff :
    IsWeightedProjection α β N u p ↔ p.natDegree ≤ N ∧ ∀ q : ℝ[X], q.natDegree ≤ N →
      ∫ x, (u x - p.eval x) * q.eval x ∂jacobiMeasure α β = 0 :=
  Iff.rfl

/-- The weighted projection has degree at most `N`. -/
theorem IsWeightedProjection.natDegree_le (h : IsWeightedProjection α β N u p) :
    p.natDegree ≤ N :=
  h.1

/-- The residual has vanishing Bochner moments through degree `N`. For square-integrable `u`
and a finite Jacobi measure this expresses orthogonality. -/
theorem IsWeightedProjection.integral_eq_zero (h : IsWeightedProjection α β N u p) {q : ℝ[X]}
    (hq : q.natDegree ≤ N) : ∫ x, (u x - p.eval x) * q.eval x ∂jacobiMeasure α β = 0 :=
  h.2 q hq

/-- Almost-everywhere equal inputs have the same weighted projections. -/
theorem IsWeightedProjection.congr (hp : IsWeightedProjection α β N u p) {v : ℝ → ℝ}
    (h : u =ᵐ[jacobiMeasure α β] v) : IsWeightedProjection α β N v p := by
  refine ⟨hp.natDegree_le, fun q hq ↦ ?_⟩
  rw [← hp.integral_eq_zero hq]
  exact integral_congr_ae (h.mono fun x hx ↦ by simp only [hx])

/-- Only the values on the open interval matter for the projection. -/
theorem IsWeightedProjection.congr_of_eqOn (hp : IsWeightedProjection α β N u p) {v : ℝ → ℝ}
    (h : EqOn u v (Ioo (-1) 1)) : IsWeightedProjection α β N v p :=
  hp.congr ((ae_mem_Ioo_jacobiMeasure α β).mono fun _ hx ↦ h hx)

/-- Every polynomial of degree at most `N` is its own weighted projection. -/
@[simp] theorem isWeightedProjection_eval_iff :
    IsWeightedProjection α β N (fun x ↦ p.eval x) p ↔ p.natDegree ≤ N :=
  ⟨IsWeightedProjection.natDegree_le, fun hp ↦ ⟨hp, fun _ _ ↦ by simp⟩⟩

/-- Scaling the input scales its weighted projection by the same real scalar. -/
theorem IsWeightedProjection.smul (hp : IsWeightedProjection α β N u p) (c : ℝ) :
    IsWeightedProjection α β N (c • u) (c • p) := by
  refine ⟨(natDegree_smul_le _ _).trans hp.natDegree_le, fun r hr ↦ ?_⟩
  simp only [Pi.smul_apply, eval_smul, smul_eq_mul, ← mul_sub, mul_assoc]
  rw [integral_const_mul, hp.integral_eq_zero hr, mul_zero]

/-- The sum of weighted projections projects the sum of integrable inputs. -/
theorem IsWeightedProjection.add (hp : IsWeightedProjection α β N u p) {v : ℝ → ℝ} {q : ℝ[X]}
    (hq : IsWeightedProjection α β N v q) (hα : -1 < α) (hβ : -1 < β)
    (hu : Integrable u (jacobiMeasure α β)) (hv : Integrable v (jacobiMeasure α β)) :
    IsWeightedProjection α β N (u + v) (p + q) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le hp.natDegree_le hq.natDegree_le), fun r hr ↦ ?_⟩
  have hm := integrable_eval_jacobiMeasure hα hβ
  simp only [Pi.add_apply, eval_add, add_sub_add_comm, add_mul]
  rw [integral_add (f := fun x ↦ (u x - p.eval x) * r.eval x)
    (g := fun x ↦ (v x - q.eval x) * r.eval x)
    (integrable_mul_eval_jacobiMeasure (hu.sub (hm p)) r)
    (integrable_mul_eval_jacobiMeasure (hv.sub (hm q)) r),
    hp.integral_eq_zero hr, hq.integral_eq_zero hr, zero_add]

/-- The difference of weighted projections projects the difference of integrable inputs. -/
theorem IsWeightedProjection.sub (hp : IsWeightedProjection α β N u p) {v : ℝ → ℝ} {q : ℝ[X]}
    (hq : IsWeightedProjection α β N v q) (hα : -1 < α) (hβ : -1 < β)
    (hu : Integrable u (jacobiMeasure α β)) (hv : Integrable v (jacobiMeasure α β)) :
    IsWeightedProjection α β N (u - v) (p - q) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using
    hp.add (hq.smul (-1)) hα hβ hu (hv.smul (-1 : ℝ))

/-- An integrable function has at most one weighted projection for each degree bound `N`. -/
theorem IsWeightedProjection.eq (hα : -1 < α) (hβ : -1 < β) (hu : Integrable u (jacobiMeasure α β))
    (hp : IsWeightedProjection α β N u p) {q : ℝ[X]} (hq : IsWeightedProjection α β N u q) :
    p = q :=
  let hμ := isOrthogonalityMeasure_jacobiMeasure hα hβ
  eq_of_integral_sub_mul_eval_eq_zero (fun k _ ↦ hμ.integrable_pow k) (by simp [hμ.encard_support])
    (fun t _ ↦ integrable_mul_eval_jacobiMeasure hu t) hp.natDegree_le hq.natDegree_le hp.2 hq.2

/-- An integrable function has exactly one weighted projection for each degree bound `N`. -/
theorem existsUnique_isWeightedProjection (hα : -1 < α) (hβ : -1 < β)
    (hu : Integrable u (jacobiMeasure α β)) (N : ℕ) : ∃! p, IsWeightedProjection α β N u p := by
  obtain ⟨p, hp, -, horth⟩ := exists_partialSum_eq_eval N
    (fun k _ ↦ (isOrthogonalityMeasure_jacobiMeasure hα hβ).integrable_pow k)
    (isOrthogonal_jacobi hα hβ)
    (fun t _ ↦ integrable_mul_eval_jacobiMeasure hu t)
  exact existsUnique_of_exists_of_unique ⟨p, hp, horth⟩ fun _ _ h₁ h₂ ↦ h₁.eq hα hβ hu h₂

/-- The weighted projection minimizes squared error among polynomials of degree at most `N`. -/
theorem IsWeightedProjection.weightedNormSq_sub_le (hp : IsWeightedProjection α β N u p)
    (hα : -1 < α) (hβ : -1 < β) (hu : AEStronglyMeasurable u (jacobiMeasure α β))
    {q : ℝ[X]} (hq : q.natDegree ≤ N) :
    weightedNormSq α β (fun x ↦ u x - p.eval x) ≤
      weightedNormSq α β (fun x ↦ u x - q.eval x) := by
  have hμ := isOrthogonalityMeasure_jacobiMeasure hα hβ
  have hqL := hμ.memLp_eval (p := 2) ENNReal.ofNat_ne_top q
  rcases eq_or_lt_of_le (le_top : weightedNormSq α β (fun x ↦ u x - q.eval x) ≤ ⊤) with h | h
  · exact h.symm ▸ le_top
  have hu : MemLp u 2 (jacobiMeasure α β) := by
    have hsub := (weightedNormSq_lt_top_iff (hu.sub hqL.aestronglyMeasurable)).mp h
    simpa only [sub_add_cancel] using hsub.add hqL
  have hmem (r : ℝ[X]) : MemLp (fun x ↦ u x - r.eval x) 2 (jacobiMeasure α β) :=
    hu.sub (hμ.memLp_eval ENNReal.ofNat_ne_top r)
  have ho := isOrthogonal_jacobi hα hβ
  obtain ⟨s, hs, hS, horth⟩ := exists_partialSum_eq_eval N (fun k _ ↦ hμ.integrable_pow k)
    ho (fun t _ ↦ hu.integrable_mul (hμ.memLp_eval (p := 2) ENNReal.ofNat_ne_top t))
  have := isFiniteMeasure_jacobiMeasure hα hβ
  have hps : s = p := (hp.eq hα hβ (hu.integrable one_le_two) ⟨hs, horth⟩).symm
  have h := integral_sq_sub_partialSum_le hμ.integrable_pow ho hu.aestronglyMeasurable hq
  simp_rw [hS, hps] at h
  rw [weightedNormSq_eq_ofReal_integral (hmem p), weightedNormSq_eq_ofReal_integral (hmem q)]
  simp only [Real.norm_eq_abs, sq_abs]
  exact ENNReal.ofReal_le_ofReal h

/-- For square-integrable data the weighted projections are precisely the minimizers of
squared weighted error among polynomials of degree at most `N`. -/
theorem isWeightedProjection_iff_minimizes (hα : -1 < α) (hβ : -1 < β)
    (hu : MemLp u 2 (jacobiMeasure α β)) :
    IsWeightedProjection α β N u p ↔ p.natDegree ≤ N ∧ ∀ q : ℝ[X], q.natDegree ≤ N →
      weightedNormSq α β (fun x ↦ u x - p.eval x) ≤
        weightedNormSq α β (fun x ↦ u x - q.eval x) := by
  refine ⟨fun hp ↦ ⟨hp.1, fun _ hq ↦ hp.weightedNormSq_sub_le hα hβ
    hu.aestronglyMeasurable hq⟩, ?_⟩
  rintro ⟨hp, hmin⟩
  have hμ := isOrthogonalityMeasure_jacobiMeasure hα hβ
  have ho := isOrthogonal_jacobi hα hβ
  obtain ⟨s, hs, hS, horth⟩ := exists_partialSum_eq_eval N (fun k _ ↦ hμ.integrable_pow k)
    ho (fun t _ ↦ hu.integrable_mul (hμ.memLp_eval (p := 2) ENNReal.ofNat_ne_top t))
  have h := hmin s hs
  have hmem (r : ℝ[X]) : MemLp (fun x ↦ u x - r.eval x) 2 (jacobiMeasure α β) :=
    hu.sub (hμ.memLp_eval ENNReal.ofNat_ne_top r)
  rw [weightedNormSq_eq_ofReal_integral (hmem p), weightedNormSq_eq_ofReal_integral (hmem s),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  have he := ae_eq_partialSum_of_integral_sq_sub_eq hμ.integrable_pow ho hu hp
    (le_antisymm (by simp_rw [hS]; exact h)
      (integral_sq_sub_partialSum_le hμ.integrable_pow ho hu.aestronglyMeasurable hp))
  simp_rw [hS] at he
  refine ⟨hp, fun q hq ↦ ?_⟩
  rw [← horth q hq]
  exact integral_congr_ae (he.mono fun x hx ↦ by simp only [hx])

/-! ### The error estimate -/

/-- **Error of the weighted projection, with explicit factors.** Let `u` be `C^m` on `(-1, 1)`
and suppose `IsWeightedProjection α β N u p`. For `l ≤ m ≤ N + 1` the squared norm of the `l`-th
derivative of `u - p`, times the product of `(N + 1 - j) (N + α + β + 2 + j)` over `l ≤ j < m`, is
at most the squared norm of the `m`-th derivative of `u`. The `j`-th derivative is measured with
the parameters `α + j` and `β + j`. No integrability is assumed: if the right side is finite, then
so are the norms of the lower derivatives. -/
theorem IsWeightedProjection.prod_mul_weightedNormSq_iteratedDeriv_le (hα : -1 < α) (hβ : -1 < β)
    (hp : IsWeightedProjection α β N u p) {l m : ℕ} (hu : ContDiffOn ℝ m u (Ioo (-1) 1))
    (hlm : l ≤ m) (hmN : m ≤ N + 1) :
    ENNReal.ofReal (∏ j ∈ Finset.Ico l m, ((N + 1 - j : ℝ) * (N + α + β + 2 + j))) *
        weightedNormSq (α + l) (β + l) (iteratedDeriv l fun x ↦ u x - p.eval x) ≤
      weightedNormSq (α + m) (β + m) (iteratedDeriv m u) := by
  let w : ℝ → ℝ := fun x ↦ u x - p.eval x
  have hpm : ContDiff ℝ m fun x ↦ p.eval x := by simpa using p.contDiff_aeval (𝕜 := ℝ) m
  have hD (j : ℕ) (hj : j < m) (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (iteratedDeriv j w) (iteratedDeriv (j + 1) w x) x :=
    ((hu.sub hpm.contDiffOn).contDiffAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt_iteratedDeriv
      (by exact_mod_cast hj)
  have := m.cast_nonneg (α := ℝ)
  have hmeas : AEStronglyMeasurable (iteratedDeriv m u) (jacobiMeasure (α + m) (β + m)) :=
    aestronglyMeasurable_jacobiMeasure_of_continuousOn _ _ <|
      (hu.continuousOn_iteratedDerivWithin le_rfl isOpen_Ioo.uniqueDiffOn).congr
        (iteratedDerivWithin_of_isOpen isOpen_Ioo).symm
  rcases eq_or_ne (weightedNormSq (α + m) (β + m) (iteratedDeriv m u)) ⊤ with htop | htop
  · exact htop ▸ le_top
  have hum := (weightedNormSq_lt_top_iff hmeas).1 (lt_top_iff_ne_top.2 htop)
  have hP : MemLp (fun x ↦ (derivative^[m] p).eval x) 2 (jacobiMeasure (α + m) (β + m)) :=
    (isOrthogonalityMeasure_jacobiMeasure (by linarith) (by linarith)).memLp_eval
      ENNReal.ofNat_ne_top _
  have hsub : iteratedDeriv m w =ᵐ[jacobiMeasure (α + m) (β + m)]
      fun x ↦ iteratedDeriv m u x - (derivative^[m] p).eval x :=
    (ae_mem_Ioo_jacobiMeasure (α + m) (β + m)).mono fun x hx ↦ by
      simpa only [w, Polynomial.iteratedDeriv] using
        iteratedDeriv_fun_sub (hu.contDiffAt (isOpen_Ioo.mem_nhds hx)) hpm.contDiffAt
  have hwm := (hum.sub hP).ae_eq hsub.symm
  have h0 : ∀ q : ℝ[X], q.natDegree ≤ N →
      ∫ x, iteratedDeriv 0 w x * q.eval x ∂jacobiMeasure α β = 0 := by
    simpa only [iteratedDeriv_zero, w] using hp.2
  have horth : ∫ x, iteratedDeriv m w x * (derivative^[m] p).eval x
      ∂jacobiMeasure (α + m) (β + m) = 0 := by
    rcases hmN.lt_or_eq with h | h
    · refine integral_mul_eval_jacobiMeasure_eq_zero_of_forall_hasDerivAt hα hβ hD hwm h0 le_rfl ?_
      have := natDegree_iterate_derivative p m
      have := hp.natDegree_le
      omega
    · simp [iterate_derivative_eq_zero (hp.natDegree_le.trans_lt (h ▸ Nat.lt_succ_self N : N < m))]
  have hcontr := hwm.integral_norm_sq_le_integral_norm_add_sq_of_integral_inner_eq_zero
    (𝕜 := ℝ) hP (by simpa only [Real.inner_apply, mul_comm] using horth)
  simp only [Real.norm_eq_abs, sq_abs] at hcontr
  rw [weightedNormSq_eq_ofReal_integral hum,
    weightedNormSq_eq_ofReal_integral
      (memLp_two_jacobiMeasure_of_forall_hasDerivAt hα hβ hD hwm hlm),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun j hj ↦ ?_)]
  · simp only [Real.norm_eq_abs, sq_abs]
    exact ENNReal.ofReal_le_ofReal
      ((prod_mul_integral_sq_jacobiMeasure_le hα hβ hD hwm h0 hmN hlm le_rfl).trans
        (hcontr.trans_eq (integral_congr_ae (hsub.mono fun x hx ↦ by
          simp only [hx, sub_add_cancel]))))
  · have hj' : (j : ℝ) ≤ N := by
      exact_mod_cast Nat.lt_succ_iff.1 ((Finset.mem_Ico.1 hj).2.trans_le hmN)
    have := j.cast_nonneg (α := ℝ)
    exact mul_nonneg (by linarith) (by linarith)

/-- **Error of the weighted projection.** Let `u` be `C^m` on `(-1, 1)` and suppose
`IsWeightedProjection α β N u p`. For `l ≤ m ≤ N + 1` `N ^ (2 (m - l))` times the
squared norm of the `l`-th derivative of `u - p` is at most `m ^ (m - l)` times that of the `m`-th
derivative of `u`, where the `j`-th derivative is measured with the parameters `α + j` and
`β + j`. -/
theorem IsWeightedProjection.pow_mul_weightedNormSq_iteratedDeriv_le (hα : -1 < α) (hβ : -1 < β)
    (hp : IsWeightedProjection α β N u p) {l m : ℕ} (hu : ContDiffOn ℝ m u (Ioo (-1) 1))
    (hlm : l ≤ m) (hmN : m ≤ N + 1) :
    ENNReal.ofReal ((N : ℝ) ^ (2 * (m - l))) *
        weightedNormSq (α + l) (β + l) (iteratedDeriv l fun x ↦ u x - p.eval x) ≤
      ENNReal.ofReal ((m : ℝ) ^ (m - l)) *
        weightedNormSq (α + m) (β + m) (iteratedDeriv m u) := by
  -- Each factor of the product satisfies `N ^ 2 ≤ m * ((N + 1 - j) * (N + α + β + 2 + j))`.
  have hle : (N : ℝ) ^ (2 * (m - l)) ≤ (m : ℝ) ^ (m - l) *
      ∏ j ∈ Finset.Ico l m, ((N + 1 - j : ℝ) * (N + α + β + 2 + j)) := by
    rw [pow_mul, ← Nat.card_Ico l m, ← Finset.prod_const, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun j hj ↦ ?_
    have := j.cast_nonneg (α := ℝ)
    have hN0 := N.cast_nonneg (α := ℝ)
    have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast (Finset.mem_Ico.1 hj).2
    have hmN' : (m : ℝ) ≤ N + 1 := by exact_mod_cast hmN
    have h₁ : (N : ℝ) ≤ m * (N + 1 - j) := by nlinarith
    calc (N : ℝ) ^ 2 = N * N := sq _
      _ ≤ m * (N + 1 - j) * (N + α + β + 2 + j) :=
        mul_le_mul h₁ (by linarith) hN0 (hN0.trans h₁)
      _ = _ := mul_assoc _ _ _
  calc _ ≤ ENNReal.ofReal ((m : ℝ) ^ (m - l) *
          ∏ j ∈ Finset.Ico l m, ((N + 1 - j : ℝ) * (N + α + β + 2 + j))) *
          weightedNormSq (α + l) (β + l) (iteratedDeriv l fun x ↦ u x - p.eval x) := by gcongr
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
      gcongr
      exact hp.prod_mul_weightedNormSq_iteratedDeriv_le hα hβ hu hlm hmN

/-- **Error of the weighted projection, uniform form.** For fixed `α`, `β` and `m`, a constant
`C` serves for every degree `N ≥ m - 1`, every `u` of class `C^m` on `(-1, 1)`, every `p`
satisfying `IsWeightedProjection α β N u p` and every order `l ≤ m` in
`N ^ (2 (m - l)) ‖∂^l (u - p)‖² ≤ C ‖∂^m u‖²`. If the norm on the right is
infinite, the inequality is trivial. The explicit estimate
`IsWeightedProjection.pow_mul_weightedNormSq_iteratedDeriv_le` has a factor independent of
`α` and `β`. -/
theorem exists_weightedProjection_error_le (hα : -1 < α) (hβ : -1 < β) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, m ≤ N + 1 → ∀ u : ℝ → ℝ, ContDiffOn ℝ m u (Ioo (-1) 1) →
      ∀ p : ℝ[X], IsWeightedProjection α β N u p → ∀ l ≤ m,
        ENNReal.ofReal ((N : ℝ) ^ (2 * (m - l))) *
            weightedNormSq (α + l) (β + l) (iteratedDeriv l fun x ↦ u x - p.eval x) ≤
          ENNReal.ofReal C * weightedNormSq (α + m) (β + m) (iteratedDeriv m u) := by
  refine ⟨(m : ℝ) ^ m, by positivity, fun N hmN u hu p hp l hlm ↦
    (hp.pow_mul_weightedNormSq_iteratedDeriv_le hα hβ hu hlm hmN).trans ?_⟩
  gcongr ENNReal.ofReal ?_ * _
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  · exact pow_le_pow_right₀ (by exact_mod_cast hm) (Nat.sub_le m l)

end TauCeti
