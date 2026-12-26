/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import TauCeti.Analysis.Complex.RootsOfUnity.ParametricDescent
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Corrections supported near a branch

This file contains the local estimates behind the last step of the Micallef–White theorem, in
which a finite family of branches `z ↦ (z ^ m, f z)` is made polynomial by a `C¹` change of the
target coordinates.

* `TauCeti.IsC1LittleOPow f m`: the function `f` is `C¹` near `0`, `f = o(‖z‖ ^ m)` and
  `Df = o(‖z‖ ^ (m - 1))`. This is what the difference of a branch and its leading polynomial of
  degree `m` satisfies. These functions form a complex vector space, stable under rotations and
  under substitution of a power of the variable (`TauCeti.IsC1LittleOPow.comp_pow`).
* `TauCeti.HasLeadingMonomialOrEqZero f`: the function `f` vanishes near `0` or has a nonzero
  leading monomial `z ^ n • a`, in this sense. This is the hypothesis on differences of branches.
* `TauCeti.branchCorrection χ s m a r`: for a bump function `χ`, the function
  `(z, w) ↦ χ ((s / ‖z‖ ^ m) • (w - a z)) • r z`, which is equal to `r z` for
  `‖w - a z‖ ≤ ‖z‖ ^ m / s` and vanishes for `‖w - a z‖ ≥ 2 ‖z‖ ^ m / s`, if the radii of `χ` are
  `1` and `2`. If `r` is `o(‖z‖ ^ m)` to first order, so is the correction, uniformly in `w`
  (`TauCeti.isLittleOPowProd_branchCorrection`): the derivative of the cutoff is `O(‖z‖ ^ (-m))`
  in the direction of `w` and `O(‖z‖ ^ (-1))` in the direction of `z`, and `r` compensates both.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix E.
* M. J. Micallef and B. White, *The structure of branch points in minimal surfaces and in
  pseudoholomorphic curves*, Ann. of Math. **141** (1995), 35–85.
-/

public section

open Asymptotics Filter Topology

namespace TauCeti

variable {W : Type*} [NormedAddCommGroup W]

/-! ### Functions vanishing to a given order together with their derivative -/

section IsC1LittleOPow

section Real

variable [NormedSpace ℝ W]

/-- A function `f` of a complex variable is `o(‖z‖ ^ m)` **to first order** when it is `C¹` near
`0`, `f z = o(‖z‖ ^ m)` and `Df z = o(‖z‖ ^ (m - 1))`. -/
structure IsC1LittleOPow (f : ℂ → W) (m : ℕ) : Prop where
  /-- The function is `C¹` near the origin. -/
  contDiffAt : ContDiffAt ℝ 1 f 0
  /-- The function is `o(‖z‖ ^ m)`. -/
  isLittleO : f =o[𝓝 0] fun z ↦ ‖z‖ ^ m
  /-- The derivative is `o(‖z‖ ^ (m - 1))`. -/
  isLittleO_fderiv : fderiv ℝ f =o[𝓝 0] fun z ↦ ‖z‖ ^ (m - 1)

namespace IsC1LittleOPow

variable {f g : ℂ → W} {m n : ℕ}

/-- A function that is `o(‖z‖ ^ m)` to first order is `C¹` at all points near the origin. -/
theorem eventually_contDiffAt (hf : IsC1LittleOPow f m) :
    ∀ᶠ z in 𝓝 0, ContDiffAt ℝ 1 f z :=
  hf.contDiffAt.eventually (by simp)

/-- A function that is `o(‖z‖ ^ m)` to first order vanishes at the origin. -/
theorem apply_zero (hf : IsC1LittleOPow f m) (hm : m ≠ 0) : f 0 = 0 := by
  have h := (isLittleO_iff.1 hf.isLittleO one_pos).self_of_nhds
  simpa [hm] using h

/-- Vanishing to first order depends only on the germ of the function at the origin. -/
theorem congr' (hf : IsC1LittleOPow f m) (h : f =ᶠ[𝓝 0] g) : IsC1LittleOPow g m :=
  ⟨hf.contDiffAt.congr_of_eventuallyEq h.symm, hf.isLittleO.congr' h .rfl,
    hf.isLittleO_fderiv.congr' h.fderiv .rfl⟩

/-- The zero function vanishes to every order. -/
theorem zero (m : ℕ) : IsC1LittleOPow (0 : ℂ → W) m :=
  ⟨contDiffAt_const, isLittleO_zero _ _, by rw [fderiv_zero]; exact isLittleO_zero _ _⟩

/-- Sums of functions that are `o(‖z‖ ^ m)` to first order are again so. -/
theorem add (hf : IsC1LittleOPow f m) (hg : IsC1LittleOPow g m) : IsC1LittleOPow (f + g) m := by
  refine ⟨hf.contDiffAt.add hg.contDiffAt, hf.isLittleO.add hg.isLittleO, ?_⟩
  refine (hf.isLittleO_fderiv.add hg.isLittleO_fderiv).congr' ?_ .rfl
  filter_upwards [hf.eventually_contDiffAt, hg.eventually_contDiffAt] with z h h'
  exact (fderiv_add (h.differentiableAt one_ne_zero) (h'.differentiableAt one_ne_zero)).symm

/-- Differences of functions that are `o(‖z‖ ^ m)` to first order are again so. -/
theorem sub (hf : IsC1LittleOPow f m) (hg : IsC1LittleOPow g m) : IsC1LittleOPow (f - g) m := by
  refine ⟨hf.contDiffAt.sub hg.contDiffAt, hf.isLittleO.sub hg.isLittleO, ?_⟩
  refine (hf.isLittleO_fderiv.sub hg.isLittleO_fderiv).congr' ?_ .rfl
  filter_upwards [hf.eventually_contDiffAt, hg.eventually_contDiffAt] with z h h'
  exact (fderiv_sub (h.differentiableAt one_ne_zero) (h'.differentiableAt one_ne_zero)).symm

/-- Finite sums of functions that are `o(‖z‖ ^ m)` to first order are again so. -/
theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → W} (h : ∀ i ∈ s, IsC1LittleOPow (f i) m) :
    IsC1LittleOPow (∑ i ∈ s, f i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero m
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (s.mem_insert_self i)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Vanishing to first order is monotone in the order. -/
theorem mono (hf : IsC1LittleOPow f m) (h : n ≤ m) : IsC1LittleOPow f n := by
  exact ⟨hf.contDiffAt, hf.isLittleO.trans_isBigO (isBigO_norm_pow_norm_pow_nhds_zero_of_le h),
    hf.isLittleO_fderiv.trans_isBigO
      (isBigO_norm_pow_norm_pow_nhds_zero_of_le (Nat.sub_le_sub_right h 1))⟩

end IsC1LittleOPow

end Real

section Complex

variable [NormedSpace ℂ W]

namespace IsC1LittleOPow

variable {f : ℂ → W} {m n : ℕ}

/-- Complex multiples of functions that are `o(‖z‖ ^ m)` to first order are again so. -/
theorem const_smul (hf : IsC1LittleOPow f m) (c : ℂ) : IsC1LittleOPow (c • f) m := by
  refine ⟨hf.contDiffAt.const_smul c, hf.isLittleO.const_smul_left c, ?_⟩
  refine (hf.isLittleO_fderiv.const_smul_left c).congr' ?_ .rfl
  filter_upwards [hf.eventually_contDiffAt] with z h
  exact (fderiv_const_smul (h.differentiableAt one_ne_zero) c).symm

/-- A monomial of degree greater than `m` is `o(‖z‖ ^ m)` to first order. -/
theorem pow_smul (hm : m ≠ 0) (h : m < n) (a : W) : IsC1LittleOPow (fun z ↦ z ^ n • a) m := by
  have key {i j : ℕ} (hij : i < j) : (fun z : ℂ ↦ z ^ j) =o[𝓝 0] fun z ↦ ‖z‖ ^ i := by
    simpa only [← norm_pow] using (isLittleO_pow_pow (𝕜 := ℂ) hij).norm_right
  refine ⟨by fun_prop, ?_, ?_⟩
  · refine (IsBigO.of_bound ‖a‖ (.of_forall fun z ↦ ?_)).trans_isLittleO (key h)
    rw [norm_smul, mul_comm]
  · refine (IsBigO.of_bound (n * ‖a‖) (.of_forall fun z ↦ ?_)).trans_isLittleO
      (key (Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.2 hm) h))
    rw [(((hasDerivAt_pow n z).smul_const a).hasFDerivAt.restrictScalars ℝ).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ le_of_eq ?_
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      norm_smul, norm_mul, norm_pow, Complex.norm_natCast]
    ring

/-- The expansion of a function with a leading monomial, in terms of the asymptotics of the
function and of its derivative. -/
theorem of_isLittleO_sub_pow_smul {n : ℕ} {a : W} (hf : ContDiffAt ℝ 1 f 0)
    (h₀ : (fun z ↦ f z - z ^ n • a) =o[𝓝 0] fun z ↦ ‖z‖ ^ n)
    (h₁ : (fun z ↦ fderiv ℝ f z - fderiv ℝ (fun z ↦ z ^ n • a) z) =o[𝓝 0]
      fun z ↦ ‖z‖ ^ (n - 1)) :
    IsC1LittleOPow (fun z ↦ f z - z ^ n • a) n := by
  have hP : ContDiff ℝ 1 fun z : ℂ ↦ z ^ n • a := by fun_prop
  refine ⟨hf.sub hP.contDiffAt, h₀, h₁.congr' ?_ .rfl⟩
  filter_upwards [hf.eventually (by simp)] with z hz
  exact (fderiv_fun_sub (hz.differentiableAt one_ne_zero)
    (hP.differentiable one_ne_zero z)).symm

/-- Substituting a power `z ↦ (c z) ^ q` multiplies the order by `q`. -/
theorem comp_pow (hf : IsC1LittleOPow f m) {q : ℕ} (hq : q ≠ 0) (c : ℂ) :
    IsC1LittleOPow (fun z ↦ f ((c * z) ^ q)) (q * m) := by
  have hφ : Tendsto (fun z : ℂ ↦ (c * z) ^ q) (𝓝 0) (𝓝 0) := by
    have : Continuous fun z : ℂ ↦ (c * z) ^ q := by fun_prop
    simpa [hq] using this.tendsto 0
  refine ⟨?_, ?_, ?_⟩
  · refine ContDiffAt.comp (𝕜 := ℝ) (g := f) 0 ?_ (by fun_prop)
    simpa [hq] using hf.contDiffAt
  · refine (hf.isLittleO.comp_tendsto hφ).trans_isBigO
      (.of_bound (‖c‖ ^ (q * m)) (.of_forall fun z ↦ le_of_eq ?_))
    simp only [Function.comp_apply, norm_pow, norm_mul, norm_norm]
    rw [← pow_mul, mul_pow]
  · have hφ' (z : ℂ) : HasFDerivAt (𝕜 := ℝ) (fun z : ℂ ↦ (c * z) ^ q)
        ((ContinuousLinearMap.toSpanSingleton ℂ
          (q * (c * z) ^ (q - 1) * c)).restrictScalars ℝ) z := by
      have h := ((hasDerivAt_id' z).const_mul c).fun_pow q
      rw [mul_one] at h
      exact h.hasFDerivAt.restrictScalars ℝ
    have hO : (fun z : ℂ ↦ (ContinuousLinearMap.toSpanSingleton ℂ
        (q * (c * z) ^ (q - 1) * c)).restrictScalars ℝ) =O[𝓝 0] fun z ↦ ‖z‖ ^ (q - 1) := by
      refine .of_bound (q * ‖c‖ ^ (q - 1) * ‖c‖) (.of_forall fun z ↦ ?_)
      rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton]
      simp only [norm_mul, norm_pow, Complex.norm_natCast, norm_norm, mul_pow]
      exact le_of_eq (by ring)
    have hD := ((hf.isLittleO_fderiv.comp_tendsto hφ).norm_norm).mul_isBigO hO.norm_left
    refine IsBigO.trans_isLittleO (g := fun z : ℂ ↦ ‖fderiv ℝ f ((c * z) ^ q)‖ *
      ‖(ContinuousLinearMap.toSpanSingleton ℂ (q * (c * z) ^ (q - 1) * c)).restrictScalars ℝ‖)
      (.of_bound 1 ?_) (hD.trans_isBigO ?_)
    · filter_upwards [hφ.eventually hf.eventually_contDiffAt] with z hz
      rw [one_mul, Real.norm_of_nonneg (by positivity)]
      have h := HasFDerivAt.comp z (hz.differentiableAt one_ne_zero).hasFDerivAt (hφ' z)
      rw [show fderiv ℝ (fun z ↦ f ((c * z) ^ q)) z = _ from h.fderiv]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    · refine IsBigO.trans (.of_bound (‖c‖ ^ (q * (m - 1))) (.of_forall fun z ↦ le_of_eq ?_))
        (isBigO_norm_pow_norm_pow_nhds_zero_of_le (show q * m - 1 ≤ q * (m - 1) + (q - 1) from ?_))
      · simp only [Function.comp_apply, norm_pow, norm_mul, norm_norm]
        rw [← pow_mul, mul_pow, pow_add]
        ring
      · rcases m with - | m
        · simp
        · rw [Nat.add_sub_cancel, mul_add_one]
          omega

end IsC1LittleOPow

/-- The function `f` either vanishes near the origin or has a nonzero **leading monomial**
`z ^ n • a`, up to an error which is `o(‖z‖ ^ n)` to first order. By the Hartman–Wintner theorem
this holds for solutions of a Cauchy–Riemann inequality; see
`TauCeti.IsC1LittleOPow.of_isLittleO_sub_pow_smul`. -/
@[expose] def HasLeadingMonomialOrEqZero (f : ℂ → W) : Prop :=
  (∀ᶠ z in 𝓝 0, f z = 0) ∨
    ∃ (n : ℕ) (a : W), a ≠ 0 ∧ IsC1LittleOPow (fun z ↦ f z - z ^ n • a) n

/-- Having a leading monomial is invariant under multiplication of the variable by a nonzero
constant. -/
theorem HasLeadingMonomialOrEqZero.comp_const_mul {f : ℂ → W} (hf : HasLeadingMonomialOrEqZero f)
    {c : ℂ} (hc : c ≠ 0) : HasLeadingMonomialOrEqZero fun z ↦ f (c * z) := by
  obtain hf | ⟨n, a, ha, hf⟩ := hf
  · have ht : Tendsto (fun z : ℂ ↦ c * z) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul c).tendsto 0
    exact .inl (ht.eventually hf)
  · refine .inr ⟨n, c ^ n • a, smul_ne_zero (pow_ne_zero n hc) ha, ?_⟩
    simpa [mul_pow, smul_smul, mul_comm] using hf.comp_pow one_ne_zero c

end Complex

end IsC1LittleOPow

/-! ### The correction -/

section Correction

variable [NormedSpace ℝ W] [HasContDiffBump W]

/-- The correction `(z, w) ↦ χ ((s / ‖z‖ ^ m) • (w - a z)) • r z` along the branch `w = a z`: it
is `r z` near the branch, at distances comparable with `‖z‖ ^ m`, and is cut off by `χ` further
away. -/
noncomputable def branchCorrection (χ : ContDiffBump (0 : W)) (s : ℝ) (m : ℕ) (a r : ℂ → W)
    (p : ℂ × W) : W :=
  χ ((s / ‖p.1‖ ^ m) • (p.2 - a p.1)) • r p.1

variable {χ : ContDiffBump (0 : W)} {s : ℝ} {m : ℕ} {a r : ℂ → W}

/-- The value of the correction at `(z, w)`. -/
theorem branchCorrection_apply (z : ℂ) (w : W) :
    branchCorrection χ s m a r (z, w) = χ ((s / ‖z‖ ^ m) • (w - a z)) • r z :=
  (rfl)

/-- The correction is bounded by the remainder. -/
theorem norm_branchCorrection_le (z : ℂ) (w : W) :
    ‖branchCorrection χ s m a r (z, w)‖ ≤ ‖r z‖ := by
  rw [branchCorrection_apply, norm_smul, Real.norm_of_nonneg χ.nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one

/-- Near the branch, the correction is `r`. -/
theorem branchCorrection_eq_of_norm_le (hs : 0 ≤ s) {z : ℂ} (hz : z ≠ 0) {w : W}
    (h : s * ‖w - a z‖ ≤ χ.rIn * ‖z‖ ^ m) : branchCorrection χ s m a r (z, w) = r z := by
  have hz' : 0 < ‖z‖ ^ m := pow_pos (norm_pos_iff.2 hz) m
  rw [branchCorrection_apply, χ.one_of_mem_closedBall, one_smul]
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ hz']
  exact h

/-- Away from the branch, the correction vanishes. -/
theorem branchCorrection_eq_zero_of_le_norm (hs : 0 ≤ s) {z : ℂ} (hz : z ≠ 0) {w : W}
    (h : χ.rOut * ‖z‖ ^ m ≤ s * ‖w - a z‖) : branchCorrection χ s m a r (z, w) = 0 := by
  have hz' : 0 < ‖z‖ ^ m := pow_pos (norm_pos_iff.2 hz) m
  rw [branchCorrection_apply, χ.zero_of_le_dist, zero_smul]
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    le_div_iff₀ hz']
  exact h

end Correction

section Estimate

variable [NormedSpace ℝ W] {s : ℝ} {m k : ℕ} {a r : ℂ → W}

private theorem hasFDerivAt_div_norm_pow (s : ℝ) (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun z : ℂ ↦ s / ‖z‖ ^ m)
      ((-(s * m) / ‖z‖ ^ (m + 1)) • fderiv ℝ (‖·‖ : ℂ → ℝ) z) z := by
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have h : HasDerivAt (fun t : ℝ ↦ s / t ^ m) (-(s * m) / ‖z‖ ^ (m + 1)) ‖z‖ := by
    refine ((hasDerivAt_const ‖z‖ s).fun_div (hasDerivAt_pow m ‖z‖) (pow_ne_zero m hz')).congr_deriv
      ?_
    rcases m with - | m
    · simp
    · rw [Nat.add_sub_cancel]
      field_simp
      ring
  exact h.comp_hasFDerivAt z
    ((contDiffAt_norm ℝ hz (n := 1)).differentiableAt one_ne_zero).hasFDerivAt

/-- The estimate of the derivative of the cutoff: on the support of the cutoff, multiplication by
`‖z‖ ^ m` compensates the derivative of its argument. -/
private theorem norm_cutoff_argument_le (hs : 0 < s) {R : ℝ} {z : ℂ} (hz : z ≠ 0) {u v₂ : W}
    {A : ℂ →L[ℝ] W} {v₁ : ℂ} (hu : ‖(s / ‖z‖ ^ m) • u‖ ≤ R) :
    ‖z‖ ^ m * ‖(s / ‖z‖ ^ m) • (v₂ - A v₁) +
        ((-(s * m) / ‖z‖ ^ (m + 1)) * fderiv ℝ (‖·‖ : ℂ → ℝ) z v₁) • u‖ ≤
      s * (‖v₂‖ + ‖A‖ * ‖v₁‖) + m * R * (‖z‖ ^ (m - 1) * ‖v₁‖) := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hzm : 0 < ‖z‖ ^ m := pow_pos hzpos m
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hu
  have hN : ‖fderiv ℝ (‖·‖ : ℂ → ℝ) z v₁‖ ≤ ‖v₁‖ :=
    ((fderiv ℝ (‖·‖ : ℂ → ℝ) z).le_opNorm v₁).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_fderiv_norm_le z))
  have h1 : ‖v₂ - A v₁‖ ≤ ‖v₂‖ + ‖A‖ * ‖v₁‖ :=
    (norm_sub_le _ _).trans (add_le_add_right (A.le_opNorm v₁) _)
  have hm : (m : ℝ) * ‖z‖ ^ m = m * ‖z‖ ^ (m - 1) * ‖z‖ := by
    rcases m with - | m
    · simp
    · rw [Nat.add_sub_cancel, pow_succ, mul_assoc]
  calc _ ≤ ‖z‖ ^ m * (s / ‖z‖ ^ m * ‖v₂ - A v₁‖ +
        s * m / ‖z‖ ^ (m + 1) * ‖fderiv ℝ (‖·‖ : ℂ → ℝ) z v₁‖ * ‖u‖) := by
        gcongr
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, norm_mul, neg_div, norm_neg,
          Real.norm_of_nonneg (r := s / _) (by positivity),
          Real.norm_of_nonneg (r := s * m / _) (by positivity)]
    _ = s * ‖v₂ - A v₁‖ + m * ‖fderiv ℝ (‖·‖ : ℂ → ℝ) z v₁‖ *
        (‖z‖ ^ m / ‖z‖ * (s / ‖z‖ ^ m * ‖u‖)) := by
        field_simp
        ring
    _ ≤ s * (‖v₂‖ + ‖A‖ * ‖v₁‖) + m * ‖v₁‖ * (‖z‖ ^ m / ‖z‖ * R) := by gcongr
    _ = s * (‖v₂‖ + ‖A‖ * ‖v₁‖) + m * R * (‖z‖ ^ (m - 1) * ‖v₁‖) := by
        congr 1
        rw [show m * ‖v₁‖ * (‖z‖ ^ m / ‖z‖ * R) = m * ‖z‖ ^ m / ‖z‖ * (R * ‖v₁‖) by ring, hm,
          mul_div_cancel_right₀ _ hzpos.ne']
        ring

variable [FiniteDimensional ℝ W] {χ : ContDiffBump (0 : W)}

/-- The derivative of the correction away from the origin. -/
private theorem hasFDerivAt_branchCorrection {z : ℂ} (hz : z ≠ 0) (w : W)
    (ha : DifferentiableAt ℝ a z) (hr : DifferentiableAt ℝ r z) :
    ∃ T : ℂ × W →L[ℝ] W, HasFDerivAt (branchCorrection χ s m a r) T (z, w) ∧ ∀ v,
      T v = χ ((s / ‖z‖ ^ m) • (w - a z)) • fderiv ℝ r z v.1 +
        fderiv ℝ χ ((s / ‖z‖ ^ m) • (w - a z)) ((s / ‖z‖ ^ m) • (v.2 - fderiv ℝ a z v.1) +
          ((-(s * m) / ‖z‖ ^ (m + 1)) * fderiv ℝ (‖·‖ : ℂ → ℝ) z v.1) • (w - a z)) • r z := by
  have hfst : HasFDerivAt (Prod.fst : ℂ × W → ℂ) (.fst ℝ ℂ W) (z, w) := hasFDerivAt_fst
  have hy := (HasFDerivAt.comp (z, w) (hasFDerivAt_div_norm_pow s m hz) hfst).fun_smul
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := (z, w))).fun_sub
      (HasFDerivAt.comp (z, w) ha.hasFDerivAt hfst))
  have hχ := ((χ.contDiff (n := 1)).differentiable one_ne_zero
    ((s / ‖z‖ ^ m) • (w - a z))).hasFDerivAt
  refine ⟨_, (HasFDerivAt.comp (z, w) hχ hy).fun_smul
    (HasFDerivAt.comp (z, w) hr.hasFDerivAt hfst), fun v ↦ ?_⟩
  simp

/-- The pointwise estimate of the derivative of the correction, in terms of bounds for the
remainder `r`, for the slope of the branch and for the derivative of the cutoff. -/
private theorem norm_fderiv_branchCorrection_le (hs : 0 < s) (hkm : k ≤ m) {B κ : ℝ}
    (hB : ∀ y, ‖fderiv ℝ χ y‖ ≤ B) (hκ : 0 ≤ κ) {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ < 1)
    (hza : DifferentiableAt ℝ a z) (hzr : DifferentiableAt ℝ r z) (hr0 : ‖r z‖ ≤ κ * ‖z‖ ^ m)
    (hr1 : ‖fderiv ℝ r z‖ ≤ κ * ‖z‖ ^ (m - 1)) (ha1 : ‖fderiv ℝ a z‖ ≤ ‖z‖ ^ (k - 1)) (w : W)
    (v : ℂ × W) : ‖fderiv ℝ (branchCorrection χ s m a r) (z, w) v‖ ≤
      κ * (1 + B * (s + m * χ.rOut)) * (‖z‖ ^ (k - 1) * ‖v.1‖ + ‖v.2‖) := by
  obtain ⟨T, hT, hTv⟩ := hasFDerivAt_branchCorrection (χ := χ) (s := s) (m := m) hz w hza hzr
  rw [hT.fderiv, hTv]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hR := χ.rOut_pos
  have hpow : ‖z‖ ^ (m - 1) ≤ ‖z‖ ^ (k - 1) :=
    pow_le_pow_of_le_one (norm_nonneg z) hz1.le (Nat.sub_le_sub_right hkm 1)
  set y := (s / ‖z‖ ^ m) • (w - a z)
  set u := (s / ‖z‖ ^ m) • (v.2 - fderiv ℝ a z v.1) +
    ((-(s * m) / ‖z‖ ^ (m + 1)) * fderiv ℝ (‖·‖ : ℂ → ℝ) z v.1) • (w - a z)
  have h1 : ‖χ y • fderiv ℝ r z v.1‖ ≤ κ * (‖z‖ ^ (k - 1) * ‖v.1‖ + ‖v.2‖) := by
    rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
    calc χ y * ‖fderiv ℝ r z v.1‖ ≤ 1 * (κ * ‖z‖ ^ (k - 1) * ‖v.1‖) := by
          gcongr
          · exact χ.le_one
          · exact ((fderiv ℝ r z).le_opNorm _).trans (by gcongr; exact hr1.trans (by gcongr))
      _ = κ * (‖z‖ ^ (k - 1) * ‖v.1‖) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (norm_nonneg _)
  have h2 : ‖fderiv ℝ χ y u • r z‖ ≤
      κ * (B * (s + m * χ.rOut)) * (‖z‖ ^ (k - 1) * ‖v.1‖ + ‖v.2‖) := by
    by_cases hyR : fderiv ℝ χ y = 0
    · rw [hyR, zero_apply, zero_smul, norm_zero]
      positivity
    have hyR' : ‖y‖ ≤ χ.rOut := by
      have := support_fderiv_subset ℝ (Function.mem_support.2 hyR)
      rwa [χ.tsupport_eq, mem_closedBall_zero_iff] at this
    have hu := norm_cutoff_argument_le (A := fderiv ℝ a z) (v₁ := v.1) (v₂ := v.2) hs hz hyR'
    calc ‖fderiv ℝ χ y u • r z‖ ≤ B * ‖u‖ * (κ * ‖z‖ ^ m) := by
          rw [norm_smul]
          gcongr
          exact ((fderiv ℝ χ y).le_opNorm u).trans (by gcongr; exact hB y)
      _ = κ * B * (‖z‖ ^ m * ‖u‖) := by ring
      _ ≤ κ * B * (s * (‖v.2‖ + ‖z‖ ^ (k - 1) * ‖v.1‖) +
            m * χ.rOut * (‖z‖ ^ (k - 1) * ‖v.1‖ + ‖v.2‖)) := by
          gcongr
          refine hu.trans ?_
          gcongr
          exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans
            (le_add_of_nonneg_right (norm_nonneg _))
      _ = _ := by ring
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- **Corrections along a branch.** If `r` is `o(‖z‖ ^ m)` to first order and the branch `w = a z`
is `o(‖z‖ ^ k)` to first order, with `k ≤ m`, then the correction equal to `r z` near the branch
and cut off at distance comparable with `‖z‖ ^ m` is `o(‖z‖ ^ k)` to first order, uniformly in
`w`. -/
theorem isLittleOPowProd_branchCorrection (hs : 0 < s) (hkm : k ≤ m) (ha : IsC1LittleOPow a k)
    (hr : IsC1LittleOPow r m) : IsLittleOPowProd k (branchCorrection χ s m a r) where
  norm_le ε hε := by
    filter_upwards [isLittleO_iff.1 (hr.mono hkm).isLittleO hε] with z hz w
    simpa using (norm_branchCorrection_le z w).trans hz
  contDiffAt := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ha.eventually_contDiffAt,
      nhdsWithin_le_nhds hr.eventually_contDiffAt] with z (hz : z ≠ 0) hza hzr w
    have hfst : ContDiffAt ℝ 1 (Prod.fst : ℂ × W → ℂ) (z, w) := contDiffAt_fst
    have hnorm : ContDiffAt ℝ 1 (fun p : ℂ × W ↦ s / ‖p.1‖ ^ m) (z, w) :=
      contDiffAt_const.div ((hfst.norm ℝ hz).pow m) (pow_ne_zero m (norm_ne_zero_iff.2 hz))
    exact (χ.contDiff.contDiffAt.comp (z, w)
      (hnorm.smul (contDiffAt_snd.sub (hza.comp (z, w) hfst)))).smul (hzr.comp (z, w) hfst)
  norm_fderiv_le ε hε := by
    obtain ⟨B, hB⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
      ((χ.contDiff (n := 1)).continuous_fderiv one_ne_zero)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    have hR := χ.rOut_pos
    have hC : 0 < 1 + B * (s + m * χ.rOut) := by positivity
    have hκ : 0 < ε / (1 + B * (s + m * χ.rOut)) := by positivity
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ha.eventually_contDiffAt,
      nhdsWithin_le_nhds hr.eventually_contDiffAt,
      nhdsWithin_le_nhds (isLittleO_iff.1 hr.isLittleO hκ),
      nhdsWithin_le_nhds (isLittleO_iff.1 hr.isLittleO_fderiv hκ),
      nhdsWithin_le_nhds (isLittleO_iff.1 ha.isLittleO_fderiv one_pos),
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)]
      with z hz hza hzr hr0 hr1 ha1 hz1 w v
    simp only [norm_pow, norm_norm, one_mul] at hr0 hr1 ha1
    refine (norm_fderiv_branchCorrection_le hs hkm hB hκ.le hz (mem_ball_zero_iff.1 hz1)
      (hza.differentiableAt one_ne_zero) (hzr.differentiableAt one_ne_zero) hr0 hr1 ha1 w
      v).trans_eq ?_
    rw [div_mul_cancel₀ _ hC.ne']

end Estimate

end TauCeti
