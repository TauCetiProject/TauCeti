/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Measure
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.Analysis.OrthogonalPolynomials.Jacobi
import TauCeti.Analysis.OrthogonalPolynomials.LeastSquares
import TauCeti.Analysis.SpecialFunctions.Jacobi.Poincare
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm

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

* `TauCeti.weightedNormSq`: the squared weighted norm, with values in `ℝ≥0∞`.
* `TauCeti.IsWeightedProjection`: `p` is the weighted projection of `u` of degree at most `N`.

## Main statements

* `TauCeti.weightedNormSq_eq_ofReal_integral`, `TauCeti.weightedNormSq_lt_top_iff`: the squared
  weighted norm as an integral, and its finiteness as square integrability.
* `TauCeti.IsWeightedProjection.eq`, `TauCeti.existsUnique_isWeightedProjection`: a square
  integrable function has exactly one weighted projection.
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

/-! ### The weighted norm -/

section NormSq

variable {E : Type*} {α β : ℝ}

/-- The squared weighted norm `∫ ‖g‖² (1 - x) ^ α (1 + x) ^ β dx` over `(-1, 1)`, as an extended
nonnegative real. -/
def weightedNormSq [ENorm E] (α β : ℝ) (g : ℝ → E) : ℝ≥0∞ :=
  ∫⁻ x, ‖g x‖ₑ ^ 2 ∂jacobiMeasure α β

/-- The squared weighted norm, unfolded. -/
theorem weightedNormSq_def [ENorm E] (α β : ℝ) (g : ℝ → E) :
    weightedNormSq α β g = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂jacobiMeasure α β :=
  (rfl)

/-- The squared weighted norm depends only on the values of the function on `(-1, 1)`. -/
theorem weightedNormSq_congr [ENorm E] {g h : ℝ → E} (H : EqOn g h (Ioo (-1) 1)) :
    weightedNormSq α β g = weightedNormSq α β h :=
  lintegral_congr_ae ((ae_mem_Ioo_jacobiMeasure α β).mono fun x hx ↦ by simp only [H hx])

/-- For a square integrable function the squared weighted norm is the integral of `‖g‖²`. -/
theorem weightedNormSq_eq_ofReal_integral [SeminormedAddGroup E] {g : ℝ → E}
    (hg : MemLp g 2 (jacobiMeasure α β)) :
    weightedNormSq α β g = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 ∂jacobiMeasure α β) :=
  hg.ofReal_integral_norm_sq_eq_lintegral_enorm.symm

/-- The squared weighted norm of an almost everywhere strongly measurable function is finite
exactly when the function is square integrable for the Jacobi measure. -/
theorem weightedNormSq_lt_top_iff [TopologicalSpace E] [ENorm E] {g : ℝ → E}
    (hg : AEStronglyMeasurable g (jacobiMeasure α β)) :
    weightedNormSq α β g < ⊤ ↔ MemLp g 2 (jacobiMeasure α β) := by
  rw [weightedNormSq_def, ← eLpNorm_two_sq_eq_lintegral hg]
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, ENNReal.pow_lt_top_iff]
  simp

end NormSq

/-! ### The weighted projection -/

variable {α β : ℝ} {N : ℕ} {u : ℝ → ℝ} {p : ℝ[X]}

/-- `p` is the orthogonal projection of `u` onto the polynomials of degree at most `N` in
`L²((1 - x) ^ α (1 + x) ^ β dx)` on `(-1, 1)`: its degree is at most `N`, and `u - p` is orthogonal
to every polynomial of degree at most `N`. The integrals are Bochner integrals, so the definition
is meant for square integrable `u`. -/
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

/-- The residual of the weighted projection is orthogonal to the polynomials of degree at most
`N`. -/
theorem IsWeightedProjection.integral_eq_zero (h : IsWeightedProjection α β N u p) {q : ℝ[X]}
    (hq : q.natDegree ≤ N) : ∫ x, (u x - p.eval x) * q.eval x ∂jacobiMeasure α β = 0 :=
  h.2 q hq

/-- A square integrable function has at most one weighted projection of each degree. -/
theorem IsWeightedProjection.eq (hα : -1 < α) (hβ : -1 < β) (hu : MemLp u 2 (jacobiMeasure α β))
    (hp : IsWeightedProjection α β N u p) {q : ℝ[X]} (hq : IsWeightedProjection α β N u q) :
    p = q := by
  have hμ := isOrthogonalityMeasure_jacobiMeasure hα hβ
  have hi (r : ℝ[X]) :
      Integrable (fun x ↦ (u x - r.eval x) * (p - q).eval x) (jacobiMeasure α β) :=
    (hu.sub (hμ.memLp_eval ENNReal.ofNat_ne_top r)).integrable_mul
      (hμ.memLp_eval (p := 2) ENNReal.ofNat_ne_top (p - q))
  by_contra hne
  refine (hμ.pairing_self_pos (sub_ne_zero.2 hne)).ne' ?_
  have hd : (p - q).natDegree ≤ N :=
    (natDegree_sub_le _ _).trans (max_le hp.natDegree_le hq.natDegree_le)
  rw [pairing_def, ← sub_zero (0 : ℝ)]
  nth_rw 1 [← hq.integral_eq_zero hd]
  rw [← hp.integral_eq_zero hd, ← integral_sub (hi q) (hi p)]
  simp only [eval_sub]
  congr with x
  ring

/-- A square integrable function has exactly one weighted projection of each degree. -/
theorem existsUnique_isWeightedProjection (hα : -1 < α) (hβ : -1 < β)
    (hu : MemLp u 2 (jacobiMeasure α β)) (N : ℕ) : ∃! p, IsWeightedProjection α β N u p := by
  refine existsUnique_of_exists_of_unique ⟨∑ k ∈ Finset.range (N + 1),
    C ((∫ y, u y * (jacobi α β k).eval y ∂jacobiMeasure α β) /
      normSq (jacobiMeasure α β) (jacobi α β) k) * jacobi α β k, ?_, fun q hq ↦ ?_⟩
    fun p q hp hq ↦ hp.eq hα hβ hu hq
  · refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ (natDegree_C_mul_le _ _).trans ?_
    exact (natDegree_jacobi_le α β k).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  · simpa only [eval_finsetSum, eval_C_mul] using
      integral_sub_partialSum_mul_eval_eq_zero
        (isOrthogonalityMeasure_jacobiMeasure hα hβ).integrable_pow
        (isOrthogonal_jacobi hα hβ) hu hq

/-! ### The error estimate -/

/-- If `D (j + 1)` is the derivative of `D j` on `(-1, 1)` for `j < m` and `D m` is square
integrable for the Jacobi measure with parameters `α + m`, `β + m`, then so is every `D j`, with
parameters `α + j`, `β + j`. -/
private theorem memLp_of_memLp_iterated (hα : -1 < α) (hβ : -1 < β) {D : ℕ → ℝ → ℝ} {m : ℕ}
    (hD : ∀ j < m, ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x)
    (hm : MemLp (D m) 2 (jacobiMeasure (α + m) (β + m))) {j : ℕ} (hj : j ≤ m) :
    MemLp (D j) 2 (jacobiMeasure (α + j) (β + j)) := by
  induction hj using Nat.decreasingInduction with
  | self => exact hm
  | of_succ j hj ih =>
    have := j.cast_nonneg (α := ℝ)
    refine memLp_two_jacobiMeasure_of_hasDerivAt (by linarith) (by linarith) (hD j hj) ?_
    simpa only [Nat.cast_add_one, add_assoc] using ih

/-- If moreover `D 0` is orthogonal to the polynomials of degree at most `N`, then `D j` is
orthogonal to those of degree at most `N - j`. -/
private theorem integral_mul_eval_eq_zero_iterated (hα : -1 < α) (hβ : -1 < β) {D : ℕ → ℝ → ℝ}
    {m : ℕ} (hD : ∀ j < m, ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x)
    (hm : MemLp (D m) 2 (jacobiMeasure (α + m) (β + m)))
    (h0 : ∀ q : ℝ[X], q.natDegree ≤ N → ∫ x, D 0 x * q.eval x ∂jacobiMeasure α β = 0)
    {j : ℕ} (hj : j ≤ m) {q : ℝ[X]} (hq : q.natDegree + j ≤ N) :
    ∫ x, D j x * q.eval x ∂jacobiMeasure (α + j) (β + j) = 0 := by
  induction j generalizing q with
  | zero => simpa using h0 q hq
  | succ j ih =>
    have := j.cast_nonneg (α := ℝ)
    have hL := memLp_of_memLp_iterated hα hβ hD hm hj
    simp only [Nat.cast_add_one, ← add_assoc] at hL ⊢
    rw [integral_mul_eval_jacobiMeasure_add_one_add_one (by linarith) (by linarith) (hD j hj) hL]
    refine ih (by omega) ?_
    refine (add_le_add_left ((natDegree_sub_le _ _).trans
      (max_le (c := q.natDegree + 1) ?_ ?_)) j).trans (by omega)
    · exact (natDegree_mul_le_of_le (m := 1) (by compute_degree) le_rfl).trans (by omega)
    · rcases eq_or_ne q.natDegree 0 with h | h
      · simp [derivative_of_natDegree_zero h]
      · exact (natDegree_mul_le_of_le (m := 2) (by compute_degree)
          (natDegree_derivative_le q)).trans (by omega)

/-- The Poincaré inequality, iterated from the order `l` to the order `k`. -/
private theorem prod_mul_integral_sq_le (hα : -1 < α) (hβ : -1 < β) {D : ℕ → ℝ → ℝ}
    {m : ℕ} (hD : ∀ j < m, ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x)
    (hm : MemLp (D m) 2 (jacobiMeasure (α + m) (β + m)))
    (h0 : ∀ q : ℝ[X], q.natDegree ≤ N → ∫ x, D 0 x * q.eval x ∂jacobiMeasure α β = 0)
    (hmN : m ≤ N + 1) {l k : ℕ} (hlk : l ≤ k) (hk : k ≤ m) :
    (∏ j ∈ Finset.Ico l k, ((N + 1 - j : ℝ) * (N + α + β + 2 + j))) *
        ∫ x, D l x ^ 2 ∂jacobiMeasure (α + l) (β + l) ≤
      ∫ x, D k x ^ 2 ∂jacobiMeasure (α + k) (β + k) := by
  induction k, hlk using Nat.le_induction with
  | base => simp
  | succ k hlk ih =>
    have hkN : k ≤ N := by omega
    have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
    have := k.cast_nonneg (α := ℝ)
    have hL := memLp_of_memLp_iterated hα hβ hD hm hk
    simp only [Nat.cast_add_one, ← add_assoc] at hL ⊢
    have h := mul_integral_sq_jacobiMeasure_le (n := N + 1 - k) (by linarith) (by linarith)
      (hD k hk) hL fun i hi ↦ integral_mul_eval_eq_zero_iterated hα hβ hD hm h0 (by omega)
        (by have := natDegree_jacobi_le (α + k) (β + k) i; omega)
    rw [Nat.cast_sub (by omega), Nat.cast_add_one] at h
    rw [Finset.prod_Ico_succ_top hlk, mul_right_comm]
    refine (mul_le_mul_of_nonneg_right (ih (by omega))
      (mul_nonneg (by linarith) (by linarith))).trans ((le_of_eq ?_).trans h)
    ring

/-- On `(-1, 1)`, the iterated derivative of `u - p` is that of `u` minus that of `p`. -/
private theorem iteratedDeriv_sub_eval {m j : ℕ} (hu : ContDiffOn ℝ m u (Ioo (-1) 1)) (hj : j ≤ m)
    (p : ℝ[X]) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    iteratedDeriv j (fun x ↦ u x - p.eval x) x =
      iteratedDeriv j u x - (derivative^[j] p).eval x := by
  have hux : ContDiffAt ℝ j u x :=
    (hu.contDiffAt (isOpen_Ioo.mem_nhds hx)).of_le (by exact_mod_cast hj)
  have hpx : ContDiff ℝ j fun x ↦ p.eval x := by simpa using p.contDiff_aeval (𝕜 := ℝ) j
  rw [iteratedDeriv_fun_sub hux hpx.contDiffAt, Polynomial.iteratedDeriv]

/-- If `v = f - q` is orthogonal to the polynomial `q`, then the weighted norm of `v` is at most
that of `f`. -/
private theorem integral_sq_le_of_ae_eq_sub_eval {v f : ℝ → ℝ} {q : ℝ[X]}
    (hv : MemLp v 2 (jacobiMeasure α β)) (hq : MemLp (fun x ↦ q.eval x) 2 (jacobiMeasure α β))
    (hvq : ∫ x, v x * q.eval x ∂jacobiMeasure α β = 0)
    (h : v =ᵐ[jacobiMeasure α β] fun x ↦ f x - q.eval x) :
    ∫ x, v x ^ 2 ∂jacobiMeasure α β ≤ ∫ x, f x ^ 2 ∂jacobiMeasure α β := by
  have hsum := integral_sq_sum_of_pairwise_integral_mul_eq_zero
    (s := Finset.univ) (μ := jacobiMeasure α β) (X := ![v, fun x ↦ q.eval x])
    (by simp [Fin.forall_fin_two, hv, hq])
    (by simp [Set.Pairwise, Fin.forall_fin_two, hvq, mul_comm (eval _ _)])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
  rw [integral_congr_ae (g := fun x ↦ f x ^ 2)
    (h.mono fun x hx ↦ by simp only [hx, sub_add_cancel])] at hsum
  exact (le_add_of_nonneg_right (integral_nonneg fun x ↦ sq_nonneg _)).trans_eq hsum.symm

/-- **Error of the weighted projection, with explicit factors.** Let `p` be the projection of `u`
onto the polynomials of degree at most `N`. For `l ≤ m ≤ N + 1` the squared norm of the `l`-th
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
    (ae_mem_Ioo_jacobiMeasure (α + m) (β + m)).mono fun x hx ↦ iteratedDeriv_sub_eval hu le_rfl p hx
  have hwm : MemLp (iteratedDeriv m w) 2 (jacobiMeasure (α + m) (β + m)) :=
    (hum.sub hP).ae_eq hsub.symm
  have h0 (q : ℝ[X]) (hq : q.natDegree ≤ N) :
      ∫ x, iteratedDeriv 0 w x * q.eval x ∂jacobiMeasure α β = 0 := by
    simpa only [iteratedDeriv_zero] using hp.integral_eq_zero hq
  have horth : ∫ x, iteratedDeriv m w x * (derivative^[m] p).eval x
      ∂jacobiMeasure (α + m) (β + m) = 0 := by
    rcases hmN.lt_or_eq with h | h
    · refine integral_mul_eval_eq_zero_iterated hα hβ hD hwm h0 le_rfl ?_
      have := natDegree_iterate_derivative p m
      have := hp.natDegree_le
      omega
    · simp [iterate_derivative_eq_zero (hp.natDegree_le.trans_lt (h ▸ Nat.lt_succ_self N : N < m))]
  -- `∂^m (u - p)` is orthogonal to `∂^m p`, so its norm is at most that of `∂^m u`.
  have hcontr := integral_sq_le_of_ae_eq_sub_eval hwm hP horth hsub
  rw [weightedNormSq_eq_ofReal_integral hum,
    weightedNormSq_eq_ofReal_integral (memLp_of_memLp_iterated hα hβ hD hwm hlm),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun j hj ↦ ?_)]
  · simp only [Real.norm_eq_abs, sq_abs]
    exact ENNReal.ofReal_le_ofReal
      ((prod_mul_integral_sq_le hα hβ hD hwm h0 hmN hlm le_rfl).trans hcontr)
  · have hj' : (j : ℝ) ≤ N := by
      exact_mod_cast Nat.lt_succ_iff.1 ((Finset.mem_Ico.1 hj).2.trans_le hmN)
    have := j.cast_nonneg (α := ℝ)
    exact mul_nonneg (by linarith) (by linarith)

/-- **Error of the weighted projection.** For `l ≤ m ≤ N + 1` the squared norm of the `l`-th
derivative of `u - p` is at most `m ^ (m - l) N ^ (-2 (m - l))` times the squared norm of the `m`-th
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

/-- **Error of the weighted projection, uniform form.** There is a constant `C`, depending on `m`
only, that serves for every degree `N ≥ m - 1`, every `u` of class `C^m` on `(-1, 1)` and every
order `l ≤ m` in `N ^ (2 (m - l)) ‖∂^l (u - p)‖² ≤ C ‖∂^m u‖²`. If the norm on the right is
infinite, the inequality is trivial. -/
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
