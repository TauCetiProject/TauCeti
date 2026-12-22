/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import TauCeti.Analysis.ODE.Complex.RegularSingularSystem.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Algebra.LinearRecurrence.ExponentialPolynomial
import TauCeti.Analysis.ODE.Gronwall.Uniqueness

/-!
# The logarithmic Frobenius basis of a regular singular system

Let `A` be holomorphic on the disc `|z - z₀| < r`, with values in the endomorphisms of a complex
vector space `E`. If the leading coefficients of a finite family of logarithmic Frobenius solutions
of `(z - z₀) f' = A(z) f` form a basis of `E`, then every solution is a unique linear combination of
the family, on any domain that carries a holomorphic logarithm of `z - z₀`. For finite-dimensional
`E` there is always such a family: its leading coefficients are a basis of generalized eigenvectors
of the residue `A z₀`, and its exponents are the corresponding eigenvalues.

## Main results

* `TauCeti.exists_basis_isLogFrobeniusCoeff`: logarithmic Frobenius solutions whose leading
  coefficients are a basis of generalized eigenvectors of the residue.
* `TauCeti.IsLogFrobeniusCoeff.linearIndependent_logFrobenius`: linear independence at every point
  of the logarithmic coordinate, given independence of the leading coefficients.
* `TauCeti.IsLogFrobeniusCoeff.existsUnique_eqOn_sum_smul_logFrobenius`: expansion of an arbitrary
  solution, for any holomorphic logarithm.
* `TauCeti.IsLogFrobeniusCoeff.existsUnique_eqOn_sum_smul_logFrobenius_log`: the same for the
  principal logarithm, on domains in the slit disc.

## Implementation notes

Independence is proved by going around the singular point. Replacing the logarithm `v` by
`v + 2 π i n` fixes `z₀ + exp v` and multiplies the term with exponent `a` by `exp (2 π i a) ^ n`,
up to a polynomial in `n`. Uniqueness of exponential polynomials
(`TauCeti.eq_zero_of_sum_eval_mul_pow_eq_zero`) separates the values of `exp (2 π i a)` and isolates
the terms free of logarithms. Exponents with the same value of `exp (2 π i a)` differ by integers,
so after division by the power with the smallest exponent the relation extends continuously to `z₀`,
where it is a relation between leading coefficients.

## References

* E. A. Coddington and N. Levinson, *Theory of Ordinary Differential Equations*, 1955, Ch. 4,
  §§1–4.
-/

public noncomputable section

open Complex Filter Finset Metric Module Polynomial Set Topology
open scoped ENNReal Nat Real

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### The logarithmic coordinate -/

private theorem isPreconnected_exp_preimage_eball (r : ℝ≥0∞) :
    IsPreconnected (exp ⁻¹' eball (0 : ℂ) r) := by
  have hs : (exp ⁻¹' eball (0 : ℂ) r) = reLm ⁻¹' {x : ℝ | ENNReal.ofReal (Real.exp x) < r} := by
    ext v
    simp [← ofReal_norm, norm_exp]
  rw [hs]
  refine (Set.OrdConnected.convex ⟨fun x _ y hy t ht ↦ ?_⟩).linear_preimage _ |>.isPreconnected
  exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ht.2)).trans_lt hy

/-- Exponents with the same value of `exp (2 π i a)` differ by an integer, which is a natural number
if they are ordered by real part. -/
private theorem exists_nat_eq_add_of_exp_eq_exp {a b : ℂ}
    (h : exp (2 * π * I * a) = exp (2 * π * I * b)) (hre : b.re ≤ a.re) : ∃ N : ℕ, a = b + N := by
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.mp h
  have ham : a = b + m := by
    refine mul_left_cancel₀ two_pi_I_ne_zero ?_
    rw [hm]; ring
  have hm₀ : 0 ≤ m := by simpa [ham] using hre
  exact ⟨m.toNat, by rw [ham, ← Int.cast_natCast, Int.toNat_of_nonneg hm₀]⟩

namespace IsLogFrobeniusCoeff

variable {A : ℂ → E →L[ℂ] E} {z₀ : ℂ} {r : ℝ≥0∞} {ι : Type*} [Fintype ι] {a : ι → ℂ} {k : ι → ℕ}
  {h : ι → ℕ → ℂ → E}

/-! ### Linear independence -/

/-- After `n` turns around the singular point, a scalar component of a logarithmic Frobenius sum is
a polynomial in `n` times `exp (2 π i a) ^ n`. The polynomial, evaluated where the logarithm
vanishes, gives the term free of logarithms. -/
private theorem exists_polynomial {a : ℂ} {k : ℕ} {h : ℕ → ℂ → E}
    (H : IsLogFrobeniusCoeff A z₀ r a k h) (L : Dual ℂ E) (v : ℂ) {z : ℂ} (hz : z ∈ eball z₀ r) :
    ∃ P : ℂ[X], (∀ n : ℕ, L (logFrobenius a k h (v + n * (2 * π * I)) z) =
        P.eval (n : ℂ) * exp (2 * π * I * a) ^ n) ∧
      P.eval (-v / (2 * π * I)) = L (exp (a * v) • h 0 z) := by
  refine ⟨C (exp (a * v)) * ∑ j ∈ range k,
    C (L (h j z) / j !) * (C v + C (2 * π * I) * X) ^ j, fun n ↦ ?_, ?_⟩
  · rw [logFrobenius_def, ← Complex.exp_natCast_mul, mul_add, Complex.exp_add]
    simp only [map_smul, map_sum, smul_eq_mul, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_add,
      eval_X]
    rw [show a * (n * (2 * π * I)) = n * (2 * π * I * a) by ring, mul_right_comm]
    congr 2
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  · have hv : v + 2 * π * I * (-v / (2 * π * I)) = 0 := by
      rw [mul_div_cancel₀ _ two_pi_I_ne_zero, add_neg_cancel]
    simp only [eval_mul, eval_C, eval_finsetSum, eval_pow, eval_add, eval_X, hv, map_smul,
      smul_eq_mul]
    congr 1
    rcases k with _ | k
    · simp [H.eq_zero le_rfl hz]
    · simp [sum_range_succ']

/-- A relation between logarithmic Frobenius sums restricts to the exponents with a given value of
`exp (2 π i a)`, and to the terms free of logarithms. -/
private theorem sum_filter_smul_eq_zero (H : ∀ i, IsLogFrobeniusCoeff A z₀ r (a i) (k i) (h i))
    {c : ι → ℂ}
    (hc : ∀ v, exp v ∈ eball 0 r →
      ∑ i, c i • logFrobenius (a i) (k i) (h i) v (z₀ + exp v) = 0)
    {v : ℂ} (hv : exp v ∈ eball 0 r) (θ : ℂ) :
    ∑ i with exp (2 * π * I * a i) = θ, (c i * exp (a i * v)) • h i 0 (z₀ + exp v) = 0 := by
  classical
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun L ↦ ?_
  choose P hP hP₀ using fun i ↦ (H i).exists_polynomial L v (z := z₀ + exp v)
    (by simpa [eDist_eq_eNorm_sub] using hv)
  let Q (θ : ℂ) : ℂ[X] := ∑ i with exp (2 * π * I * a i) = θ, C (c i) * P i
  have hQ : Q θ = 0 := by
    by_cases hθ : θ ∈ Finset.univ.image fun i ↦ exp (2 * π * I * a i)
    · refine eq_zero_of_sum_eval_mul_pow_eq_zero (p := Q) (fun θ hθ ↦ ?_) (fun n ↦ ?_) θ hθ
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hθ
        exact exp_ne_zero _
      · have hexp : exp (v + n * (2 * π * I)) = exp v := exp_periodic.nat_mul n v
        have hn := congrArg L (hc (v + n * (2 * π * I)) (by rwa [hexp]))
        rw [hexp, map_sum, map_zero, ← sum_fiberwise_of_maps_to
          (g := fun i ↦ exp (2 * π * I * a i)) fun i hi ↦
            Finset.mem_image_of_mem (fun i ↦ exp (2 * π * I * a i)) hi] at hn
        rw [← hn]
        refine sum_congr rfl fun θ _ ↦ ?_
        simp only [Q, eval_finsetSum, sum_mul]
        refine sum_congr rfl fun i hi ↦ ?_
        rw [map_smul, hP, (Finset.mem_filter.mp hi).2, eval_mul, eval_C, smul_eq_mul, mul_assoc]
    · refine sum_eq_zero fun i hi ↦ (hθ ?_).elim
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
  have h₀ := congrArg (eval (-v / (2 * π * I))) hQ
  simp only [Q, eval_finsetSum, eval_mul, eval_C, hP₀, eval_zero] at h₀
  simpa only [map_sum, map_smul, smul_eq_mul, mul_assoc] using h₀

/-- **Independence of logarithmic Frobenius solutions.** If the leading coefficients `h i 0 z₀` are
linearly independent, then so are the solutions, as functions of the logarithmic coordinate. The
exponents are arbitrary: they may coincide or differ by integers. -/
theorem eq_zero_of_sum_smul_logFrobenius_eq_zero (hr : 0 < r)
    (H : ∀ i, IsLogFrobeniusCoeff A z₀ r (a i) (k i) (h i))
    (hind : LinearIndependent ℂ fun i ↦ h i 0 z₀) {c : ι → ℂ}
    (hc : ∀ v, exp v ∈ eball 0 r →
      ∑ i, c i • logFrobenius (a i) (k i) (h i) v (z₀ + exp v) = 0) : c = 0 := by
  classical
  by_contra hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  -- Among the terms present, take one whose exponent has least real part.
  obtain ⟨i₀, hi₀, hmin⟩ := (univ.filter (c · ≠ 0)).exists_min_image (fun i ↦ (a i).re)
    ⟨j, by simpa using hj⟩
  let T := univ.filter fun i ↦ c i ≠ 0 ∧ exp (2 * π * I * a i) = exp (2 * π * I * a i₀)
  have hex (i : ι) : ∃ N : ℕ, i ∈ T → a i = a i₀ + N := by
    by_cases hi : i ∈ T
    · obtain ⟨hci, hθ⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨N, hN⟩ := exists_nat_eq_add_of_exp_eq_exp hθ (hmin i (by simpa using hci))
      exact ⟨N, fun _ ↦ hN⟩
    · exact ⟨0, fun h ↦ (hi h).elim⟩
  choose N hN using hex
  have hi₀T : i₀ ∈ T := by simpa [T] using hi₀
  have hN₀ : N i₀ = 0 := by simpa using hN i₀ hi₀T
  -- Divided by the lowest power, the relation extends to the singular point.
  let g (z : ℂ) : E := ∑ i ∈ T, (c i * (z - z₀) ^ N i) • h i 0 z
  have hg : ContinuousAt g z₀ := by
    refine tendsto_finsetSum _ fun i _ ↦ ContinuousAt.smul (by fun_prop) ?_
    exact (((H i).differentiableOn 0).differentiableAt
      (isOpen_eball.mem_nhds (mem_eball_self hr))).continuousAt
  have hg₀ : ∀ᶠ z in 𝓝[≠] z₀, g z = 0 := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_eball.mem_nhds (mem_eball_self hr)),
      self_mem_nhdsWithin] with z hz hne
    have hexp : exp (log (z - z₀)) = z - z₀ := exp_log (sub_ne_zero.mpr hne)
    have hsum := sum_filter_smul_eq_zero H hc (v := log (z - z₀))
      (by simpa [hexp, eDist_eq_eNorm_sub] using hz) (exp (2 * π * I * a i₀))
    rw [hexp, add_sub_cancel] at hsum
    refine (smul_eq_zero_iff_right (exp_ne_zero (a i₀ * log (z - z₀)))).mp ?_
    rw [← hsum, Finset.smul_sum]
    refine Finset.sum_subset_zero_on_sdiff (fun i hi ↦ ?_) (fun i hi ↦ ?_) fun i hi ↦ ?_
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.2⟩
    · have : c i = 0 := by
        by_contra hci
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci,
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2⟩)
      rw [this, zero_mul, zero_smul]
    · rw [hN i hi, add_mul, Complex.exp_add, Complex.exp_natCast_mul, hexp, smul_smul]
      ring_nf
  have hgz : g z₀ = 0 := tendsto_nhds_unique_of_eventuallyEq
    (hg.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds hg₀
  have := linearIndependent_iff'.mp hind T _ hgz i₀ hi₀T
  rw [hN₀, pow_zero, mul_one] at this
  exact (Finset.mem_filter.mp hi₀).2 this

omit [Fintype ι] in
/-- Logarithmic Frobenius solutions with linearly independent leading coefficients take linearly
independent values at every point of the logarithmic coordinate. The family may be infinite. -/
theorem linearIndependent_logFrobenius (hA : ContinuousOn A (eball z₀ r))
    (H : ∀ i, IsLogFrobeniusCoeff A z₀ r (a i) (k i) (h i))
    (hind : LinearIndependent ℂ fun i ↦ h i 0 z₀) {v : ℂ} (hv : exp v ∈ eball 0 r) :
    LinearIndependent ℂ fun i ↦ logFrobenius (a i) (k i) (h i) v (z₀ + exp v) := by
  refine linearIndependent_iff_linearIndepOn_finset.mpr fun s ↦
    Fintype.linearIndependent_iff.mpr fun c hc ↦ congrFun ?_
  have hopen : IsOpen (exp ⁻¹' eball (0 : ℂ) r) := isOpen_eball.preimage Complex.continuous_exp
  refine eq_zero_of_sum_smul_logFrobenius_eq_zero (pos_of_mem_eball hv) (fun i : (s : Set ι) ↦ H i)
    (hind.comp _ Subtype.val_injective) fun w hw ↦ ?_
  refine hopen.eqOn_of_hasDerivAt_clm_apply (isPreconnected_exp_preimage_eball r)
    (A := fun w ↦ A (z₀ + exp w)) (w := 0)
    (v := fun w ↦ ∑ i : (s : Set ι), c i • logFrobenius (a i) (k i) (h i) w (z₀ + exp w))
    (hA.comp (by fun_prop) fun w hw ↦ ?_) (fun w hw ↦ ?_)
    (fun w _ ↦ by simp) hv hc hw
  · simpa [eDist_eq_eNorm_sub] using hw
  · simp only [map_sum, map_smul]
    exact HasDerivAt.fun_sum fun i _ ↦ ((H i).hasDerivAt_logFrobenius_add_exp hw).const_smul (c i)

/-! ### Completeness -/

/-- **Every solution is a unique combination of logarithmic Frobenius solutions.** Let the leading
coefficients of the family be a basis of `E`, and let `ℓ` be holomorphic on a nonempty connected
open set `U`, with `z₀ + exp (ℓ t)` in the disc. Every solution on `U` of
`f' = ℓ' A(z₀ + exp ℓ) f` is a linear combination of the family, with unique coefficients.

For `ℓ t = t` this is the system in the logarithmic coordinate; for a logarithm `ℓ` of `t - z₀` it
is the system `(t - z₀) f' = A(t) f`. -/
theorem existsUnique_eqOn_sum_smul_logFrobenius (hA : ContinuousOn A (eball z₀ r))
    (H : ∀ i, IsLogFrobeniusCoeff A z₀ r (a i) (k i) (h i)) (b : Basis ι ℂ E)
    (hb : ∀ i, h i 0 z₀ = b i) {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hne : U.Nonempty) {ℓ : ℂ → ℂ} (hℓ : DifferentiableOn ℂ ℓ U)
    (hℓr : ∀ t ∈ U, exp (ℓ t) ∈ eball 0 r) {f : ℂ → E}
    (hf : ∀ t ∈ U, HasDerivAt f (deriv ℓ t • A (z₀ + exp (ℓ t)) (f t)) t) :
    ∃! c : ι → ℂ, EqOn f
      (fun t ↦ ∑ i, c i • logFrobenius (a i) (k i) (h i) (ℓ t) (z₀ + exp (ℓ t))) U := by
  obtain ⟨t₀, ht₀⟩ := hne
  have hind := linearIndependent_logFrobenius hA H (by simpa only [hb] using b.linearIndependent)
    (hℓr t₀ ht₀)
  have hfin : FiniteDimensional ℂ E := b.finiteDimensional_of_finite
  let u := basisOfLinearIndependentOfCardEqFinrank' _ hind (finrank_eq_card_basis b).symm
  have hu (i : ι) : u i = logFrobenius (a i) (k i) (h i) (ℓ t₀) (z₀ + exp (ℓ t₀)) := by
    simp [u]
  refine ⟨u.equivFun (f t₀), ?_, fun c hc ↦ ?_⟩
  · refine hU.eqOn_of_hasDerivAt_clm_apply hUc (A := fun t ↦ deriv ℓ t • A (z₀ + exp (ℓ t)))
      (((hℓ.deriv hU).continuousOn).smul (hA.comp ?_ fun t ht ↦ ?_)) hf (fun t ht ↦ ?_) ht₀ ?_
    · exact continuousOn_const.add hℓ.continuousOn.cexp
    · simpa [eDist_eq_eNorm_sub] using hℓr t ht
    · have hd := (hℓ.differentiableAt (hU.mem_nhds ht)).hasDerivAt
      simp only [map_sum, map_smul]
      refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.const_smul _ ?_
      exact (H i).hasDerivAt_logFrobenius hd (by simpa using hd.cexp.const_add z₀)
        (by simpa [eDist_eq_eNorm_sub] using hℓr t ht)
    · simpa only [hu] using (u.sum_equivFun (f t₀)).symm
  · have hc₀ : f t₀ = u.equivFun.symm c := by simpa only [u.equivFun_symm_apply, hu] using hc ht₀
    rw [hc₀, LinearEquiv.apply_symm_apply]

/-- **Expansion of solutions on the slit disc.** Every solution of `(z - z₀) f' = A(z) f` on a
nonempty connected open subset of the slit disc is a unique linear combination of logarithmic
Frobenius solutions, with the principal logarithm of `z - z₀`. -/
theorem existsUnique_eqOn_sum_smul_logFrobenius_log (hA : ContinuousOn A (eball z₀ r))
    (H : ∀ i, IsLogFrobeniusCoeff A z₀ r (a i) (k i) (h i)) (b : Basis ι ℂ E)
    (hb : ∀ i, h i 0 z₀ = b i) {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hne : U.Nonempty) (hUr : U ⊆ eball z₀ r) (hUs : ∀ z ∈ U, z - z₀ ∈ slitPlane) {f : ℂ → E}
    (hf : ∀ z ∈ U, HasDerivAt f ((z - z₀)⁻¹ • A z (f z)) z) :
    ∃! c : ι → ℂ, EqOn f
      (fun z ↦ ∑ i, c i • logFrobenius (a i) (k i) (h i) (log (z - z₀)) z) U := by
  have hexp {z : ℂ} (hz : z ∈ U) : exp (log (z - z₀)) = z - z₀ :=
    exp_log (slitPlane_ne_zero (hUs z hz))
  have hd {z : ℂ} (hz : z ∈ U) : HasDerivAt (fun z ↦ log (z - z₀)) (z - z₀)⁻¹ z := by
    simpa using ((hasDerivAt_id' z).sub_const z₀).clog (hUs z hz)
  have hE := existsUnique_eqOn_sum_smul_logFrobenius hA H b hb hU hUc hne
    (fun z hz ↦ (hd hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ by simpa [hexp hz, eDist_eq_eNorm_sub] using hUr hz) (f := f)
    (fun z hz ↦ by simpa [(hd hz).deriv, hexp hz] using hf z hz)
  refine (existsUnique_congr fun c ↦ ?_).mp hE
  exact ⟨fun H z hz ↦ by simpa [hexp hz] using H hz, fun H z hz ↦ by simpa [hexp hz] using H hz⟩

end IsLogFrobeniusCoeff

/-! ### Existence of a full family -/

private theorem exists_basis_mem_maxGenEigenspace [FiniteDimensional ℂ E] (B : End ℂ E) :
    ∃ (b : Basis (Fin (finrank ℂ E)) ℂ E) (a : Fin (finrank ℂ E) → ℂ),
      ∀ i, b i ∈ B.maxGenEigenspace (a i) := by
  have htop : Submodule.span ℂ {x : E | ∃ a, x ∈ B.maxGenEigenspace a} = ⊤ := by
    refine top_unique ?_
    rw [← B.iSup_maxGenEigenspace_eq_top]
    exact iSup_le fun a x hx ↦ Submodule.subset_span ⟨a, hx⟩
  let u := Basis.ofSpan htop.ge
  have hu (i) : ∃ a, u i ∈ B.maxGenEigenspace a :=
    Basis.ofSpan_subset htop.ge (Set.mem_range_self i)
  let e := u.indexEquiv (finBasis ℂ E)
  choose a ha using hu
  exact ⟨u.reindex e, a ∘ e.symm, fun i ↦ by simpa using ha (e.symm i)⟩

/-- **A full family of logarithmic Frobenius solutions.** Let `A` be holomorphic on the disc
`|z - z₀| < r`, with values in the endomorphisms of a finite-dimensional space `E`. Then
`(z - z₀) f' = A(z) f` has `dim E` logarithmic Frobenius solutions whose leading coefficients are a
basis of generalized eigenvectors of the residue `A z₀`, with the eigenvalues as exponents.

By `TauCeti.IsLogFrobeniusCoeff.existsUnique_eqOn_sum_smul_logFrobenius` every solution is a unique
linear combination of these. -/
theorem exists_basis_isLogFrobeniusCoeff [FiniteDimensional ℂ E] {A : ℂ → E →L[ℂ] E} {z₀ : ℂ}
    {r : ℝ≥0∞} (hA : DifferentiableOn ℂ A (eball z₀ r)) :
    ∃ (b : Basis (Fin (finrank ℂ E)) ℂ E) (a : Fin (finrank ℂ E) → ℂ)
      (k : Fin (finrank ℂ E) → ℕ) (h : Fin (finrank ℂ E) → ℕ → ℂ → E),
      (∀ i, b i ∈ End.maxGenEigenspace (A z₀ : End ℂ E) (a i)) ∧
      (∀ i, IsLogFrobeniusCoeff A z₀ r (a i) (k i) (h i)) ∧ ∀ i, h i 0 z₀ = b i := by
  obtain ⟨b, a, hba⟩ := exists_basis_mem_maxGenEigenspace (A z₀ : End ℂ E)
  choose k h H hh using fun i ↦ exists_isLogFrobeniusCoeff hA (hba i)
  exact ⟨b, a, k, h, hba, H, hh⟩

end TauCeti
