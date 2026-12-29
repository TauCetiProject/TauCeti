/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Analysis.Asymptotics.LeadingMonomial
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Functions vanishing to first order and leading monomials

This file contains the two conditions on functions of a complex variable that enter the
Micallef–White theorem on branches `z ↦ (z ^ m, f z)`.

* `TauCeti.IsC1LittleOPow f m`: the function `f` is `C¹` near `0`, `f = o(‖z‖ ^ m)` and
  `Df = o(‖z‖ ^ (m - 1))`. This is what the difference of a branch and its leading polynomial of
  degree `m` satisfies. These functions form a complex vector space, stable under rotations and
  under substitution of a power of the variable (`TauCeti.IsC1LittleOPow.comp_pow`).
* `TauCeti.HasLeadingMonomialOrEventuallyEqZero f`: the function `f` vanishes near `0` or has a
  nonzero leading monomial `z ^ n • a`, in this sense. This is the hypothesis on differences of
  branches. Such a function is either `o(‖z‖ ^ m)`, and then a multiple of `z ^ (m + 1)` to leading
  order (`TauCeti.HasLeadingMonomialOrEventuallyEqZero.exists_isC1LittleOPow_sub_pow_smul`), or
  bounded below by a multiple of `‖z‖ ^ m`
  (`TauCeti.HasLeadingMonomialOrEventuallyEqZero.exists_pos_mul_norm_pow_le`).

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
    IsC1LittleOPow (∑ i ∈ s, f i) m :=
  Finset.sum_induction f (IsC1LittleOPow · m) (fun _ _ ↦ add) (zero m) h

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

/-! ### Leading monomials -/

/-- The function `f` either vanishes near the origin or has a nonzero **leading monomial**
`z ^ n • a`, up to an error which is `o(‖z‖ ^ n)` to first order. The pair `(n, a)` is then unique
(`Asymptotics.eq_and_eq_of_isLittleO_sub_pow_smul`). By the Hartman–Wintner theorem
`TauCeti.eventually_eq_zero_or_exists_isLittleO_sub_pow_smul_of_norm_conjWirtingerDeriv_le`,
this holds for a `C²` map `u` with `‖Δu‖ ≤ K (‖u‖ + ‖Du‖)` vanishing at `0` and satisfying the
Cauchy–Riemann coefficient-order estimate there; its expansion is turned into this predicate by
`TauCeti.IsC1LittleOPow.of_isLittleO_sub_pow_smul`. -/
def HasLeadingMonomialOrEventuallyEqZero (f : ℂ → W) : Prop :=
  (∀ᶠ z in 𝓝 0, f z = 0) ∨
    ∃ (n : ℕ) (a : W), a ≠ 0 ∧ IsC1LittleOPow (fun z ↦ f z - z ^ n • a) n

/-- A function vanishes near the origin or has a leading monomial if and only if its germ at the
origin is zero or it has an expansion `z ^ n • a + o(‖z‖ ^ n)` to first order with `a ≠ 0`. -/
theorem hasLeadingMonomialOrEventuallyEqZero_iff {f : ℂ → W} :
    HasLeadingMonomialOrEventuallyEqZero f ↔ (∀ᶠ z in 𝓝 0, f z = 0) ∨
      ∃ (n : ℕ) (a : W), a ≠ 0 ∧ IsC1LittleOPow (fun z ↦ f z - z ^ n • a) n :=
  .rfl

namespace HasLeadingMonomialOrEventuallyEqZero

variable {f : ℂ → W} {m n : ℕ} {a : W}

/-- A function vanishing near the origin satisfies
`TauCeti.HasLeadingMonomialOrEventuallyEqZero`. -/
theorem of_eventually_eq_zero (hf : ∀ᶠ z in 𝓝 0, f z = 0) :
    HasLeadingMonomialOrEventuallyEqZero f :=
  hasLeadingMonomialOrEventuallyEqZero_iff.2 (.inl hf)

/-- A function with a nonzero leading monomial satisfies
`TauCeti.HasLeadingMonomialOrEventuallyEqZero`. -/
theorem of_isC1LittleOPow (ha : a ≠ 0) (hf : IsC1LittleOPow (fun z ↦ f z - z ^ n • a) n) :
    HasLeadingMonomialOrEventuallyEqZero f :=
  hasLeadingMonomialOrEventuallyEqZero_iff.2 (.inr ⟨n, a, ha, hf⟩)

/-- Having a leading monomial is invariant under multiplication of the variable by a nonzero
constant. -/
theorem comp_const_mul (hf : HasLeadingMonomialOrEventuallyEqZero f) {c : ℂ} (hc : c ≠ 0) :
    HasLeadingMonomialOrEventuallyEqZero fun z ↦ f (c * z) := by
  obtain hf | ⟨n, a, ha, hf⟩ := hasLeadingMonomialOrEventuallyEqZero_iff.1 hf
  · have ht : Tendsto (fun z : ℂ ↦ c * z) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul c).tendsto 0
    exact .of_eventually_eq_zero (ht.eventually hf)
  · refine .of_isC1LittleOPow (n := n) (smul_ne_zero (pow_ne_zero n hc) ha) ?_
    have h := hf.comp_pow one_ne_zero c
    rw [one_mul] at h
    refine h.congr' (.of_forall fun z ↦ ?_)
    simp only [pow_one]
    rw [mul_pow, mul_comm (c ^ n), mul_smul]

/-- If `f` vanishes near `0` or has a leading monomial, and `f = o(‖z‖ ^ m)`, then `f` is a
multiple of `z ^ (m + 1)` to leading order. -/
theorem exists_isC1LittleOPow_sub_pow_smul (hf : HasLeadingMonomialOrEventuallyEqZero f)
    (h : f =o[𝓝 0] fun z ↦ ‖z‖ ^ m) :
    ∃ c, IsC1LittleOPow (fun z ↦ f z - z ^ (m + 1) • c) (m + 1) := by
  obtain hf | ⟨n, a, ha, hf⟩ := hasLeadingMonomialOrEventuallyEqZero_iff.1 hf
  · exact ⟨0, (IsC1LittleOPow.zero _).congr' (hf.mono fun z hz ↦ by simp [hz])⟩
  have hmn := (isLittleO_norm_pow_iff_lt_of_isLittleO_sub_pow_smul ha hf.isLittleO).1 h
  obtain rfl | hlt := (Nat.succ_le_of_lt hmn).eq_or_lt
  · exact ⟨a, hf⟩
  · refine ⟨0, ((hf.mono hlt.le).add
      (IsC1LittleOPow.pow_smul m.succ_ne_zero hlt a)).congr' (.of_forall fun z ↦ ?_)⟩
    simp

/-- If `f` vanishes near `0` or has a leading monomial, and `f` is not `o(‖z‖ ^ m)`, then `f` is
bounded below by a multiple of `‖z‖ ^ m`. -/
theorem exists_pos_mul_norm_pow_le (hf : HasLeadingMonomialOrEventuallyEqZero f)
    (h : ¬ f =o[𝓝 0] fun z ↦ ‖z‖ ^ m) : ∃ c > 0, ∀ᶠ z in 𝓝 0, c * ‖z‖ ^ m ≤ ‖f z‖ := by
  obtain hf | ⟨n, a, ha, hf⟩ := hasLeadingMonomialOrEventuallyEqZero_iff.1 hf
  · exact absurd ((isLittleO_zero _ _).congr' (hf.mono fun z hz ↦ hz.symm) .rfl) h
  rw [isLittleO_norm_pow_iff_lt_of_isLittleO_sub_pow_smul ha hf.isLittleO, not_lt] at h
  have ha' := norm_pos_iff.2 ha
  refine ⟨‖a‖ / 2, half_pos ha', ?_⟩
  filter_upwards [isLittleO_iff.1 hf.isLittleO (half_pos ha'),
    Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz hz1
  rw [mem_ball_zero_iff] at hz1
  rw [norm_pow, norm_norm] at hz
  have h1 : ‖z‖ ^ m ≤ ‖z‖ ^ n := pow_le_pow_of_le_one (norm_nonneg z) hz1.le h
  have h2 : ‖z ^ n • a‖ ≤ ‖f z‖ + ‖f z - z ^ n • a‖ := by
    simpa using norm_sub_le (f z) (f z - z ^ n • a)
  rw [norm_smul, norm_pow] at h2
  nlinarith

/-- If `f` vanishes near `0` or has a leading monomial, then it vanishes near `0` as soon as it is
`o(‖z‖ ^ m)` for one large `m`. -/
theorem eventually_atTop_eventually_eq_zero (hf : HasLeadingMonomialOrEventuallyEqZero f) :
    ∀ᶠ m : ℕ in atTop, (f =o[𝓝 0] fun z ↦ ‖z‖ ^ m) → ∀ᶠ z in 𝓝 0, f z = 0 := by
  obtain hf | ⟨n, a, ha, hf⟩ := hasLeadingMonomialOrEventuallyEqZero_iff.1 hf
  · exact .of_forall fun _ _ ↦ hf
  · filter_upwards [eventually_ge_atTop n] with m hm h
    exact absurd ((isLittleO_norm_pow_iff_lt_of_isLittleO_sub_pow_smul ha hf.isLittleO).1 h)
      hm.not_gt

end HasLeadingMonomialOrEventuallyEqZero

end Complex

end IsC1LittleOPow

end TauCeti
