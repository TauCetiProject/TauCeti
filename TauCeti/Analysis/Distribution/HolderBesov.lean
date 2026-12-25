/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.ContDiff.Scaling
import TauCeti.Analysis.Distribution.TestFunction.Dilation
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder–Besov distributions of negative regularity

For `α < 0`, a distribution `ξ` on `ℝ^m` belongs to the local Hölder–Besov space `𝒞^α` if
`|ξ(φ^λ_x)| ≤ C λ^α` for all test functions `φ` in the class `𝓑_r`, `r = ⌊-α⌋ + 1`, all scales
`λ ∈ (0, 1]` and all `x` in a compact set, with `C` depending only on the compact set. Here
`φ^λ_x (y) = λ^(-m) φ(λ⁻¹ (y - x))` is the rescaling of `φ` around `x`, and `𝓑_r` consists of the
test functions supported in the closed unit ball whose derivatives up to order `r` are bounded
by `1`. This is the scale of spaces in which the reconstruction theorem of regularity structures
is formulated. It is defined here by local scaling bounds; the Besov spaces of
`TauCeti/Analysis/FunctionalSpaces/BesovSpace` are defined by Littlewood–Paley blocks instead,
and the two are not compared here.

## Main definitions

* `TauCeti.testBall m r`: the class `𝓑_r` of test functions on `ℝ^m`.
* `TauCeti.IsRescaled φ ψ x l`: `ψ` is the rescaling `φ^l_x` of `φ`.
* `TauCeti.IsHolderBesov α ξ`: the distribution `ξ` on `ℝ^m` satisfies the bounds defining `𝒞^α`.

## Main results

* `TauCeti.testBall_anti`, `TauCeti.zero_mem_testBall`: the classes `𝓑_r` decrease with `r` and
  contain `0`.
* `TauCeti.exists_isRescaled`, `TauCeti.IsRescaled.eq`: the rescaling exists and is unique.
* `TauCeti.IsRescaled.tsupport_subset`: for `φ ∈ 𝓑_r` and `0 ≤ l`, the rescaling `φ^l_x` is
  supported in the closed ball of radius `l` around `x`.
* `TauCeti.IsRescaled.trans`, `TauCeti.IsRescaled.smul_mem_testBall`: rescalings compose, and for
  `φ ∈ 𝓑_r`, `0 ≤ l` and `‖x‖ + l ≤ 1`, the multiple `l ^ (m + r) • φ^l_x` belongs to `𝓑_r`.
* `TauCeti.IsHolderBesov.mono`: `𝒞^α ⊆ 𝒞^β` for `β ≤ α`.
* `TauCeti.isHolderBesov_delta_iff`: the Dirac mass at a point of `ℝ^m` belongs to `𝒞^α` exactly
  when `α ≤ -m`.
* `TauCeti.isHolderBesov_ofFun_of_abs_le`: a locally bounded function belongs to `𝒞^α`
  for every `α ≤ 0`.
* `TauCeti.IsRescaled.integral_eq`: rescaling at a positive scale preserves the integral.
* `TauCeti.IsRescaled.abs_integral_mul_le`: `|∫ g φ^l_x| ≤ B vol(B₁)` if `|g| ≤ B` on the closed
  ball of radius `l` around `x`.
* `TauCeti.IsRescaled.abs_integral_mul_sub_le`,
  `TauCeti.exists_forall_abs_integral_mul_sub_le_of_holderOnWith`: a locally `α`-Hölder function
  `f` satisfies the scaling bound `|∫ (f - f x) φ^l_x| ≤ C l^α`, locally uniformly in `x`.
* `TauCeti.exists_holderOnWith_of_forall_abs_integral_mul_sub_le`,
  `TauCeti.forall_exists_holderOnWith_iff_forall_abs_integral_mul_sub_le`: conversely, a function
  integrable on the closed `1`-thickening of a set `K` and satisfying this scaling bound on `K` is
  `α`-Hölder on `K`, so for locally integrable functions the two local properties are equivalent.

## References

* P. K. Friz and M. Hairer, *A Course on Rough Paths, with an Introduction to Regularity
  Structures*, 2nd ed., Universitext, Springer, 2020, Chapter 13 (the class `𝓑_r` before
  Definition 13.5, p. 249, and the spaces `𝒞^α` for `α < 0`, p. 253).
-/

public section

open Set Metric MeasureTheory TopologicalSpace
open scoped Distributions NNReal

namespace TauCeti

variable {m r : ℕ} {φ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)}
  {x : EuclideanSpace ℝ (Fin m)} {l : ℝ}

/-! ### The test class -/

/-- The class `𝓑_r` of test functions on `ℝ^m` supported in the closed unit ball whose iterated
derivatives of order at most `r` have norm at most `1` everywhere. -/
def testBall (m r : ℕ) : Set 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ) :=
  {φ | tsupport φ ⊆ closedBall 0 1 ∧ ∀ k ≤ r, ∀ y, ‖iteratedFDeriv ℝ k φ y‖ ≤ 1}

/-- Membership in the class `𝓑_r`, unfolded. -/
theorem mem_testBall_iff :
    φ ∈ testBall m r ↔
      tsupport φ ⊆ closedBall 0 1 ∧ ∀ k ≤ r, ∀ y, ‖iteratedFDeriv ℝ k φ y‖ ≤ 1 :=
  Iff.rfl

/-- The classes `𝓑_r` decrease as the number `r` of controlled derivatives grows. -/
theorem testBall_anti (m : ℕ) : Antitone (testBall m) :=
  fun _ _ h _ hφ ↦ ⟨hφ.1, fun k hk ↦ hφ.2 k (hk.trans h)⟩

/-- The zero test function belongs to every class `𝓑_r`. -/
@[simp]
theorem zero_mem_testBall (m r : ℕ) :
    (0 : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)) ∈ testBall m r := by
  refine mem_testBall_iff.2 ⟨?_, fun k _ y ↦ ?_⟩ <;> simp [FunLike.coe_zero]

/-- A test function in a class `𝓑_r` is bounded by `1`. -/
theorem abs_apply_le_one_of_mem_testBall (hφ : φ ∈ testBall m r)
    (y : EuclideanSpace ℝ (Fin m)) : |φ y| ≤ 1 := by
  simpa using hφ.2 0 (Nat.zero_le r) y

/-- A test function in a class `𝓑_r` vanishes outside the closed unit ball. -/
theorem apply_eq_zero_of_mem_testBall (hφ : φ ∈ testBall m r) {y : EuclideanSpace ℝ (Fin m)}
    (hy : 1 < ‖y‖) : φ y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hy.not_ge (mem_closedBall_zero_iff.1 (hφ.1 h))

/-- Every test function on `ℝ^m` supported in the closed unit ball has a positive multiple in the
class `𝓑_r`: its derivatives up to order `r` are bounded. -/
theorem exists_pos_smul_mem_testBall (hφ : tsupport φ ⊆ closedBall 0 1) (r : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c • φ ∈ testBall m r := by
  have hbound (k : ℕ) : ∃ C, ∀ y, ‖iteratedFDeriv ℝ k φ y‖ ≤ C :=
    (φ.contDiff.continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
      (φ.hasCompactSupport.iteratedFDeriv k)
  choose C hC using hbound
  have hM : 0 < 1 + ∑ k ∈ Finset.range (r + 1), |C k| := by positivity
  refine ⟨(1 + ∑ k ∈ Finset.range (r + 1), |C k|)⁻¹, inv_pos.2 hM, ?_, fun k hk y ↦ ?_⟩
  · rw [FunLike.coe_smul]
    exact (tsupport_smul_subset_right (fun _ : EuclideanSpace ℝ (Fin m) ↦ (_ : ℝ)) φ).trans hφ
  · have hk' : |C k| ≤ 1 + ∑ j ∈ Finset.range (r + 1), |C j| :=
      (Finset.single_le_sum (f := fun j ↦ |C j|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hk))).trans (le_add_of_nonneg_left zero_le_one)
    rw [FunLike.coe_smul, iteratedFDeriv_const_smul_apply
      (φ.contDiff.contDiffAt.of_le (mod_cast le_top)), norm_smul, Real.norm_of_nonneg
        (inv_pos.2 hM).le, inv_mul_le_one₀ hM]
    exact ((hC k y).trans (le_abs_self _)).trans hk'

/-- Every class `𝓑_r` on `ℝ^m` contains a nonnegative test function that is positive at the
origin. -/
theorem exists_mem_testBall_nonneg_apply_zero_pos (m r : ℕ) :
    ∃ φ ∈ testBall m r, (∀ y, 0 ≤ φ y) ∧ 0 < φ 0 := by
  let f : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) := ⟨2⁻¹, 1, by norm_num, by norm_num⟩
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ) :=
    ⟨f, f.contDiff, f.hasCompactSupport, fun _ _ ↦ Opens.mem_top _⟩
  obtain ⟨c, hc, hmem⟩ := exists_pos_smul_mem_testBall (φ := φ) f.tsupport_eq.subset r
  refine ⟨c • φ, hmem, fun y ↦ ?_, ?_⟩ <;> rw [smul_apply, smul_eq_mul]
  · exact mul_nonneg hc.le f.nonneg
  · exact mul_pos hc (f.pos_of_mem_ball (mem_ball_self f.rOut_pos))

/-- Every class `𝓑_r` on `ℝ^m` contains a test function with positive integral. -/
theorem exists_mem_testBall_integral_pos (m r : ℕ) : ∃ φ ∈ testBall m r, 0 < ∫ y, φ y := by
  obtain ⟨φ, hφ, hnonneg, h0⟩ := exists_mem_testBall_nonneg_apply_zero_pos m r
  exact ⟨φ, hφ, φ.contDiff.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    φ.hasCompactSupport hnonneg h0.ne'⟩

/-! ### Rescaling -/

/-- `IsRescaled φ ψ x l` states that `ψ` is the rescaling `φ^l_x` of the test function `φ` on
`ℝ^m` around `x` at scale `l`: `ψ y = l ^ (-m) * φ (l⁻¹ • (y - x))` for all `y`. -/
def IsRescaled (φ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ))
    (x : EuclideanSpace ℝ (Fin m)) (l : ℝ) : Prop :=
  ∀ y, ψ y = l ^ (-(m : ℝ)) * φ (l⁻¹ • (y - x))

/-- The defining formula of a rescaling. -/
theorem isRescaled_iff :
    IsRescaled φ ψ x l ↔ ∀ y, ψ y = l ^ (-(m : ℝ)) * φ (l⁻¹ • (y - x)) :=
  Iff.rfl

/-- The rescaling of a test function around a point at a given scale is unique. -/
theorem IsRescaled.eq {ψ' : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)}
    (h : IsRescaled φ ψ x l) (h' : IsRescaled φ ψ' x l) : ψ = ψ' :=
  TestFunction.ext fun y ↦ (h y).trans (h' y).symm

/-- The zero test function is a rescaling of itself at every centre and scale. -/
@[simp]
theorem isRescaled_zero (x : EuclideanSpace ℝ (Fin m)) (l : ℝ) :
    IsRescaled 0 0 x l := fun y ↦ by simp

/-- Rescaling commutes with addition of test functions. -/
theorem IsRescaled.add {φ' ψ' : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)}
    (h : IsRescaled φ ψ x l) (h' : IsRescaled φ' ψ' x l) :
    IsRescaled (φ + φ') (ψ + ψ') x l := fun y ↦ by
  simp only [add_apply, h y, h' y, mul_add]

/-- Rescaling commutes with scalar multiplication of test functions. -/
theorem IsRescaled.smul (h : IsRescaled φ ψ x l) (c : ℝ) :
    IsRescaled (c • φ) (c • ψ) x l := fun y ↦ by
  simp only [smul_apply, smul_eq_mul, h y, mul_left_comm]

/-- Every test function is its own rescaling around `0` at scale `1`. -/
theorem isRescaled_zero_one (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)) :
    IsRescaled φ φ 0 1 := fun y ↦ by simp

/-- Every test function has a rescaling around every point at every scale. At scale `0` the
formula gives the zero function, or `φ` itself when `m = 0`. -/
theorem exists_isRescaled (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ))
    (x : EuclideanSpace ℝ (Fin m)) (l : ℝ) : ∃ ψ, IsRescaled φ ψ x l := by
  rcases eq_or_ne l 0 with rfl | hl
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨φ, fun y ↦ by simp [Subsingleton.elim y 0]⟩
    · exact ⟨0, fun y ↦ by simp [Real.rpow_neg_natCast, hm.ne']⟩
  have htop {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} :
      MapsTo f ((⊤ : Opens (EuclideanSpace ℝ (Fin m))) : Set (EuclideanSpace ℝ (Fin m)))
        ((⊤ : Opens (EuclideanSpace ℝ (Fin m))) : Set (EuclideanSpace ℝ (Fin m))) :=
    fun _ _ ↦ Opens.mem_top _
  refine ⟨l ^ (-(m : ℝ)) • translateTestFunction (h := x) htop (dilateTestFunction hl htop φ),
    fun y ↦ ?_⟩
  rw [smul_apply, translateTestFunction_apply, dilateTestFunction_apply, smul_eq_mul]

/-- Rescaling is transitive: if `φ'` is the rescaling of `φ` around `x` at scale `s`, then the
rescaling of `φ'` around `y` at scale `l` is that of `φ` around `y + l • x` at scale `l * s`. -/
theorem IsRescaled.trans {φ' : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)}
    {y : EuclideanSpace ℝ (Fin m)} {s : ℝ} (h : IsRescaled φ φ' x s) (h' : IsRescaled φ' ψ y l) :
    IsRescaled φ ψ (y + l • x) (l * s) := fun z ↦ by
  simp only [h' z, h _, Real.rpow_neg_natCast, mul_zpow, mul_assoc]
  rcases eq_or_ne l 0 with rfl | hl
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Subsingleton.elim _ (0 : EuclideanSpace ℝ (Fin 0))]
    · simp [hm.ne']
  · rw [mul_inv_rev, mul_smul, ← sub_sub, smul_sub l⁻¹ (z - y), inv_smul_smul₀ hl]

/-- The rescaling at scale `l ≥ 0` of a test function in a class `𝓑_r` is bounded by `l ^ (-m)`. -/
theorem IsRescaled.abs_apply_le (h : IsRescaled φ ψ x l) (hφ : φ ∈ testBall m r) (hl : 0 ≤ l)
    (y : EuclideanSpace ℝ (Fin m)) : |ψ y| ≤ l ^ (-(m : ℝ)) := by
  rw [h y, abs_mul, abs_of_nonneg (Real.rpow_nonneg hl _)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hl _) (abs_apply_le_one_of_mem_testBall hφ _)

/-- The rescaling around `x` at scale `l ≥ 0` of a test function in a class `𝓑_r` vanishes
outside the closed ball of radius `l` around `x`. -/
theorem IsRescaled.apply_eq_zero (h : IsRescaled φ ψ x l) (hφ : φ ∈ testBall m r) (hl : 0 ≤ l)
    {y : EuclideanSpace ℝ (Fin m)} (hy : l < dist y x) : ψ y = 0 := by
  rcases hl.eq_or_lt with rfl | hl
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact absurd hy (by simp [Subsingleton.elim y x])
    · simp [h y, Real.rpow_neg_natCast, hm.ne']
  rw [h y, apply_eq_zero_of_mem_testBall hφ, mul_zero]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hl.le, ← dist_eq_norm]
  exact (lt_inv_mul_iff₀ hl).2 (by simpa using hy)

/-- The rescaling around `x` at scale `l ≥ 0` of a test function in a class `𝓑_r` is supported in
the closed ball of radius `l` around `x`. -/
theorem IsRescaled.tsupport_subset (h : IsRescaled φ ψ x l) (hφ : φ ∈ testBall m r) (hl : 0 ≤ l) :
    tsupport ψ ⊆ closedBall x l :=
  closure_minimal (fun _ hy ↦ not_lt.1 fun hlt ↦ hy (h.apply_eq_zero hφ hl hlt))
    isClosed_closedBall

/-- If the closed ball of radius `l ≥ 0` around `x` lies in the closed unit ball, in the sense that
`‖x‖ + l ≤ 1`, then the rescaling `φ^l_x` of a test function `φ` in the class `𝓑_r`, multiplied by
`l ^ (m + r)`, is again in `𝓑_r`. -/
theorem IsRescaled.smul_mem_testBall (h : IsRescaled φ ψ x l) (hφ : φ ∈ testBall m r)
    (hl : 0 ≤ l) (hx : ‖x‖ + l ≤ 1) : l ^ (m + r) • ψ ∈ testBall m r := by
  rcases hl.eq_or_lt with rfl | hl'
  · rcases Nat.eq_zero_or_pos (m + r) with hmr | hmr
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 hmr
      have : ψ = φ := TestFunction.ext fun y ↦ by
        rw [h y]
        simp [Subsingleton.elim _ (0 : EuclideanSpace ℝ (Fin 0))]
      simpa [this] using hφ
    · simp [zero_pow hmr.ne']
  have hl1 : l ≤ 1 := (le_add_of_nonneg_left (norm_nonneg x)).trans hx
  have hcoe : ⇑(l ^ (m + r) • ψ) = l ^ r • fun y ↦ φ (l⁻¹ • (y - x)) := by
    ext y
    simp only [Pi.smul_apply, smul_apply, h y, Real.rpow_neg_natCast, zpow_neg, zpow_natCast,
      pow_add, smul_eq_mul]
    field_simp
  refine ⟨closure_minimal (fun y hy ↦ ?_) isClosed_closedBall, fun k hk y ↦ ?_⟩
  · have hψ : ψ y ≠ 0 := fun h0 ↦ hy (by rw [smul_apply, h0, smul_zero])
    have hdist : dist y x ≤ l := not_lt.1 fun hlt ↦ hψ (h.apply_eq_zero hφ hl hlt)
    rw [mem_closedBall_zero_iff]
    rw [dist_eq_norm] at hdist
    linarith [norm_le_norm_add_norm_sub' y x]
  · have hcd : ContDiff ℝ k fun y ↦ φ (l⁻¹ • (y - x)) :=
      (φ.contDiff.of_le (mod_cast le_top)).comp (by fun_prop : ContDiff ℝ k fun y ↦ l⁻¹ • (y - x))
    rw [hcoe, iteratedFDeriv_const_smul_apply hcd.contDiffAt, norm_smul, norm_pow,
      Real.norm_of_nonneg hl]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hl hl1 hk) (norm_nonneg _)).trans ?_
    exact (pow_mul_norm_iteratedFDeriv_comp_inv_smul_sub φ hl' x k y).trans_le (hφ.2 k hk _)

/-- A rescaling at a positive scale has the same integral as the original test function. -/
theorem IsRescaled.integral_eq (h : IsRescaled φ ψ x l) (hl : 0 < l) :
    ∫ y, ψ y = ∫ y, φ y := by
  simp_rw [h _]
  rw [integral_const_mul, integral_sub_right_eq_self (fun y ↦ φ (l⁻¹ • y)) x,
    Measure.integral_comp_inv_smul volume (fun y ↦ φ y) l, finrank_euclideanSpace_fin,
    smul_eq_mul]
  simp [abs_of_pos (pow_pos hl m), Real.rpow_neg_natCast, hl.ne']

/-- If `|g| ≤ B` on the closed ball of radius `l ≥ 0` around `x`, then the integral of `g`
against a rescaling `φ^l_x` of a test function `φ` in a class `𝓑_r` is at most `B` times the
volume of the unit ball. No measurability of `g` is needed. -/
theorem IsRescaled.abs_integral_mul_le (h : IsRescaled φ ψ x l) (hφ : φ ∈ testBall m r)
    (hl : 0 ≤ l) {g : EuclideanSpace ℝ (Fin m) → ℝ} {B : ℝ}
    (hg : ∀ y ∈ closedBall x l, |g y| ≤ B) :
    |∫ y, ψ y * g y| ≤ B * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) := by
  have hsupp : ∀ y ∉ closedBall x l, ψ y * g y = 0 := fun y hy ↦ by
    rw [h.apply_eq_zero hφ hl (by simpa using hy), zero_mul]
  have hB : 0 ≤ B := (abs_nonneg _).trans (hg x (mem_closedBall_self hl))
  have hpow : l ^ (-(m : ℝ)) * l ^ m ≤ 1 := by
    simpa using Real.le_rpow_add hl (-(m : ℝ)) m
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, ← Real.norm_eq_abs]
  calc ‖∫ y in closedBall x l, ψ y * g y‖
      ≤ l ^ (-(m : ℝ)) * B * volume.real (closedBall x l) :=
        norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun y hy ↦ by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul (h.abs_apply_le hφ hl y) (hg y hy) (abs_nonneg _)
            (Real.rpow_nonneg hl _)
    _ = l ^ (-(m : ℝ)) * l ^ m *
          (B * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)) := by
        rw [Measure.addHaar_real_closedBall' volume x hl, finrank_euclideanSpace_fin]
        ring
    _ ≤ B * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :=
        mul_le_of_le_one_left (mul_nonneg hB measureReal_nonneg) hpow

/-- **Hölder functions satisfy the scaling bound.** If `f` is `α`-Hölder with constant `H` on
the closed ball of radius `l ≥ 0` around `x`, then
`|∫ φ^l_x (y) (f y - f x) dy| ≤ H vol(B₁) l ^ α` for every `φ` in a class `𝓑_r`. -/
theorem IsRescaled.abs_integral_mul_sub_le (h : IsRescaled φ ψ x l) (hφ : φ ∈ testBall m r)
    (hl : 0 ≤ l) {f : EuclideanSpace ℝ (Fin m) → ℝ} {H α : ℝ≥0}
    (hf : HolderOnWith H α f (closedBall x l)) :
    |∫ y, ψ y * (f y - f x)| ≤
      H * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) * l ^ (α : ℝ) := by
  rw [mul_right_comm]
  refine h.abs_integral_mul_le hφ hl fun y hy ↦ ?_
  rw [← Real.dist_eq]
  calc dist (f y) (f x) ≤ H * dist y x ^ (α : ℝ) := hf.dist_le hy (mem_closedBall_self hl)
    _ ≤ H * l ^ (α : ℝ) := by gcongr; exact mem_closedBall.1 hy

/-- **Locally Hölder functions satisfy the scaling bound, locally uniformly.** If `f` is
`α`-Hölder on every compact subset of `ℝ^m`, then for every compact `K` there is a constant `C`
with `|∫ φ^l_x (y) (f y - f x) dy| ≤ C l ^ α` for all `x ∈ K`, all scales `l ∈ (0, 1]` and all
`φ` in a class `𝓑_r`. -/
theorem exists_forall_abs_integral_mul_sub_le_of_holderOnWith
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {α : ℝ≥0}
    (hf : ∀ K : Set (EuclideanSpace ℝ (Fin m)), IsCompact K → ∃ H : ℝ≥0, HolderOnWith H α f K)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) (r : ℕ) :
    ∃ C, ∀ x ∈ K, ∀ l ∈ Ioc (0 : ℝ) 1, ∀ φ ∈ testBall m r,
      ∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ), IsRescaled φ ψ x l →
        |∫ y, ψ y * (f y - f x)| ≤ C * l ^ (α : ℝ) := by
  obtain ⟨H, hH⟩ := hf (cthickening 1 K) hK.cthickening
  refine ⟨H * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1),
    fun x hx l hl φ hφ ψ hψ ↦ hψ.abs_integral_mul_sub_le hφ hl.1.le (hH.mono ?_)⟩
  exact (closedBall_subset_closedBall hl.2).trans (closedBall_subset_cthickening hx 1)

/-! ### The scaling bound characterizes local Hölder continuity -/

/-- The scaling bounds at two points `x` and `y`, at the scales `dist x y` and `2 * dist x y`,
bound the increment of `f` from `x` to `y`. -/
private theorem abs_sub_mul_integral_le {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {y : EuclideanSpace ℝ (Fin m)} (hf : IntegrableOn f (closedBall x (dist x y)))
    (hφ : φ ∈ testBall m r) {A B : ℝ}
    (hA : ∀ φ ∈ testBall m r, ∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ),
      IsRescaled φ ψ x (dist x y) → |∫ z, ψ z * (f z - f x)| ≤ A)
    (hB : ∀ φ ∈ testBall m r, ∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ),
      IsRescaled φ ψ y (2 * dist x y) → |∫ z, ψ z * (f z - f y)| ≤ B) :
    |f x - f y| * |∫ z, φ z| ≤ A + 2 ^ (m + r) * B := by
  rcases eq_or_ne x y with rfl | hxy
  · have hA0 : 0 ≤ A := by simpa using hA 0 (zero_mem_testBall m r) 0 (isRescaled_zero _ _)
    have hB0 : 0 ≤ B := by simpa using hB 0 (zero_mem_testBall m r) 0 (isRescaled_zero _ _)
    rw [sub_self, abs_zero, zero_mul]
    positivity
  have hd : 0 < dist x y := dist_pos.2 hxy
  have hd2 : 2 * dist x y ≠ 0 := by positivity
  -- `φ^d_x` is also a rescaling around `y` at scale `2 d`, of the function `φ'` below.
  set w := (2 * dist x y)⁻¹ • (x - y) with hw
  obtain ⟨φ', hφ'⟩ := exists_isRescaled φ w 2⁻¹
  obtain ⟨ψ, hψ⟩ := exists_isRescaled φ' y (2 * dist x y)
  have hψx : IsRescaled φ ψ x (dist x y) := by
    have hscale : 2 * dist x y * 2⁻¹ = dist x y := by ring
    simpa only [hw, smul_inv_smul₀ hd2, add_sub_cancel, hscale] using hφ'.trans hψ
  have hwnorm : ‖w‖ + 2⁻¹ ≤ 1 := by
    have hw' : ‖w‖ = 2⁻¹ := by
      rw [hw, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
      field_simp
    norm_num [hw']
  have h1 := hA φ hφ ψ hψx
  have h2 := hB _ (hφ'.smul_mem_testBall hφ (by norm_num) hwnorm) _ (hψ.smul _)
  simp only [smul_apply, smul_eq_mul, mul_assoc, integral_const_mul] at h2
  rw [abs_mul, abs_of_pos (by positivity), inv_pow, inv_mul_le_iff₀ (by positivity)] at h2
  calc |f x - f y| * |∫ z, φ z|
      = |(∫ z, ψ z * (f z - f y)) - ∫ z, ψ z * (f z - f x)| := by
        have hsub := fun c ↦ ψ.integral_smul_sub_const hf (hψx.tsupport_subset hφ hd.le) c
        simp only [smul_eq_mul] at hsub
        simp only [hsub, hψx.integral_eq hd]
        rw [← abs_mul]
        congr 1
        ring
    _ ≤ |∫ z, ψ z * (f z - f y)| + |∫ z, ψ z * (f z - f x)| := abs_sub _ _
    _ ≤ 2 ^ (m + r) * B + A := add_le_add h2 h1
    _ = A + 2 ^ (m + r) * B := add_comm _ _

/-- A function integrable on the closed `1`-thickening of a set `K` and satisfying the scaling bound
at scale `1`, uniformly on `K`, is bounded on `K`. -/
private theorem exists_forall_abs_le_of_forall_abs_integral_mul_sub_le
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {K : Set (EuclideanSpace ℝ (Fin m))}
    (hf : IntegrableOn f (cthickening 1 K)) {C : ℝ}
    (hC : ∀ x ∈ K, ∀ φ ∈ testBall m r,
      ∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ), IsRescaled φ ψ x 1 →
        |∫ y, ψ y * (f y - f x)| ≤ C) :
    ∃ B, ∀ x ∈ K, |f x| ≤ B := by
  obtain ⟨φ, hφ, hI⟩ := exists_mem_testBall_integral_pos m r
  have hK : MeasurableSet (cthickening 1 K) := isClosed_cthickening.measurableSet
  refine ⟨((∫ y in cthickening 1 K, |f y|) + C) / ∫ y, φ y, fun x hx ↦ (le_div_iff₀ hI).2 ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_isRescaled φ x 1
  have hle : |∫ y, ψ y * f y| ≤ ∫ y in cthickening 1 K, |f y| := by
    rw [← integral_indicator hK, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((integrable_indicator_iff hK).2 hf.abs)
      (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ cthickening 1 K
    · rw [indicator_of_mem hy, norm_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (by simpa using hψ.abs_apply_le hφ zero_le_one y)
    · have hdist : 1 < dist y x := not_le.1 fun h ↦ hy (closedBall_subset_cthickening hx 1 h)
      rw [indicator_of_notMem hy, hψ.apply_eq_zero hφ zero_le_one hdist, zero_mul, norm_zero]
  have hb := hC x hx φ hφ ψ hψ
  have hsub := ψ.integral_smul_sub_const hf ((hψ.tsupport_subset hφ zero_le_one).trans
    (closedBall_subset_cthickening hx 1)) (f x)
  simp only [smul_eq_mul] at hsub
  rw [hsub, hψ.integral_eq one_pos] at hb
  calc |f x| * ∫ y, φ y = |(∫ y, φ y) * f x| := by
        rw [abs_mul, abs_of_pos hI]
        exact mul_comm _ _
    _ ≤ |∫ y, ψ y * f y| + |(∫ y, ψ y * f y) - (∫ y, φ y) * f x| := by
      rw [abs_sub_comm (∫ y, ψ y * f y)]
      linarith [abs_sub_abs_le_abs_sub ((∫ y, φ y) * f x) (∫ y, ψ y * f y)]
    _ ≤ _ := add_le_add hle hb

/-- **The scaling bound implies Hölder continuity.** Let `f` be integrable on the closed
`1`-thickening of a set `K` in `ℝ^m`, for instance `f` locally integrable and `K` bounded. Suppose
that there is a constant `C` with `|∫ φ^l_x (y) (f y - f x) dy| ≤ C l ^ α` for all `x ∈ K`, all
scales `l ∈ (0, 1]` and all `φ` in the class `𝓑_r`. Then `f` is `α`-Hölder on `K`. -/
theorem exists_holderOnWith_of_forall_abs_integral_mul_sub_le
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {α : ℝ≥0}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hf : IntegrableOn f (cthickening 1 K)) {C : ℝ}
    (hC : ∀ x ∈ K, ∀ l ∈ Ioc (0 : ℝ) 1,
      ∀ φ ∈ testBall m r, ∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ),
        IsRescaled φ ψ x l → |∫ y, ψ y * (f y - f x)| ≤ C * l ^ (α : ℝ)) :
    ∃ H : ℝ≥0, HolderOnWith H α f K := by
  obtain ⟨B, hB⟩ := exists_forall_abs_le_of_forall_abs_integral_mul_sub_le (C := C) hf
    fun x hx φ hφ ψ hψ ↦ by simpa using hC x hx 1 (right_mem_Ioc.2 one_pos) φ hφ ψ hψ
  obtain ⟨φ, hφ, hI⟩ := exists_mem_testBall_integral_pos m r
  -- The bounds at the scales `d` and `2 d` for points at distance `d < 1 / 2`.
  set M := (C + 2 ^ (m + r) * (C * 2 ^ (α : ℝ))) / ∫ z, φ z with hM
  refine ⟨_, HolderOnWith.of_dist_lt_of_dist_le (K := M.toNNReal) (D := (B + B).toNNReal)
    (δ := 2⁻¹) (by positivity) (fun x hx y hy hxy ↦ ?_) fun x hx y hy ↦ ?_⟩
  · rcases eq_or_ne x y with rfl | hne
    · rw [dist_self]
      positivity
    have hd : 0 < dist x y := dist_pos.2 hne
    have hd2 : dist x y < 2⁻¹ := by simpa using hxy
    have key := abs_sub_mul_integral_le (hf.mono_set
      ((closedBall_subset_closedBall (by linarith)).trans (closedBall_subset_cthickening hx 1))) hφ
      (hC x hx (dist x y) ⟨hd, by linarith⟩) (hC y hy (2 * dist x y) ⟨by positivity, by linarith⟩)
    rw [abs_of_pos hI, ← le_div_iff₀ hI, Real.mul_rpow zero_le_two hd.le] at key
    calc dist (f x) (f y) ≤ M * dist x y ^ (α : ℝ) := by
          rw [Real.dist_eq]
          refine key.trans_eq ?_
          rw [hM]
          ring
      _ ≤ M.toNNReal * dist x y ^ (α : ℝ) := by gcongr; exact Real.le_coe_toNNReal M
  · rw [Real.dist_eq]
    exact ((abs_sub _ _).trans (add_le_add (hB x hx) (hB y hy))).trans (Real.le_coe_toNNReal _)

/-- **Characterization of local Hölder continuity by scaling.** A locally integrable function `f`
on `ℝ^m` is `α`-Hölder on every compact set if and only if for every compact `K` there is a constant
`C` with `|∫ φ^l_x (y) (f y - f x) dy| ≤ C l ^ α` for all `x ∈ K`, all scales `l ∈ (0, 1]` and
all `φ` in the class `𝓑_r`. The number `r` of controlled derivatives is arbitrary. -/
theorem forall_exists_holderOnWith_iff_forall_abs_integral_mul_sub_le
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {α : ℝ≥0} (hf : LocallyIntegrable f) (r : ℕ) :
    (∀ K : Set (EuclideanSpace ℝ (Fin m)), IsCompact K → ∃ H : ℝ≥0, HolderOnWith H α f K) ↔
      ∀ K : Set (EuclideanSpace ℝ (Fin m)), IsCompact K → ∃ C, ∀ x ∈ K, ∀ l ∈ Ioc (0 : ℝ) 1,
        ∀ φ ∈ testBall m r, ∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ),
          IsRescaled φ ψ x l → |∫ y, ψ y * (f y - f x)| ≤ C * l ^ (α : ℝ) :=
  ⟨fun h _ hK ↦ exists_forall_abs_integral_mul_sub_le_of_holderOnWith h hK r,
    fun h K hK ↦ by
      obtain ⟨_, hC⟩ := h K hK
      exact exists_holderOnWith_of_forall_abs_integral_mul_sub_le
        (hf.integrableOn_isCompact hK.cthickening) hC⟩

/-! ### The Hölder–Besov spaces -/

/-- `IsHolderBesov α ξ` states that the distribution `ξ` on `ℝ^m` satisfies the bounds defining
the local Hölder–Besov space `𝒞^α`, meant for `α < 0`: for every compact `K` there is `C` with
`|ξ(φ^l_x)| ≤ C l ^ α` for all `x ∈ K`, all scales `l ∈ (0, 1]` and all `φ` in the class `𝓑_r`
with `r = ⌊-α⌋₊ + 1`. -/
def IsHolderBesov (α : ℝ) (ξ : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin m)), IsCompact K → ∃ C, ∀ x ∈ K, ∀ l ∈ Ioc (0 : ℝ) 1,
    ∀ φ ∈ testBall m (⌊-α⌋₊ + 1), ∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ),
      IsRescaled φ ψ x l → |ξ ψ| ≤ C * l ^ α

variable {α β : ℝ} {ξ : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)}

/-- The bounds defining the Hölder–Besov space `𝒞^α`, unfolded. -/
theorem isHolderBesov_iff :
    IsHolderBesov α ξ ↔
      ∀ K : Set (EuclideanSpace ℝ (Fin m)), IsCompact K → ∃ C, ∀ x ∈ K, ∀ l ∈ Ioc (0 : ℝ) 1,
        ∀ φ ∈ testBall m (⌊-α⌋₊ + 1), ∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ),
          IsRescaled φ ψ x l → |ξ ψ| ≤ C * l ^ α :=
  Iff.rfl

/-- The Hölder–Besov spaces decrease with the regularity: `𝒞^α ⊆ 𝒞^β` for `β ≤ α`. -/
theorem IsHolderBesov.mono (h : IsHolderBesov α ξ) (hβ : β ≤ α) : IsHolderBesov β ξ := by
  intro K hK
  obtain ⟨C, hC⟩ := h K hK
  refine ⟨max C 0, fun x hx l hl φ hφ ψ hψ ↦ ?_⟩
  have hφ' : φ ∈ testBall m (⌊-α⌋₊ + 1) :=
    testBall_anti m (Nat.succ_le_succ (Nat.floor_le_floor (neg_le_neg hβ))) hφ
  calc |ξ ψ| ≤ C * l ^ α := hC x hx l hl φ hφ' ψ hψ
    _ ≤ max C 0 * l ^ α :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hl.1.le α)
    _ ≤ max C 0 * l ^ β :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hl.1 hl.2 hβ)
        (le_max_right C 0)

/-- The zero distribution belongs to every Hölder–Besov space. -/
@[simp]
theorem isHolderBesov_zero (α : ℝ) :
    IsHolderBesov α (0 : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)) :=
  fun _ _ ↦ ⟨0, fun _ _ _ _ _ _ _ _ ↦ by simp⟩

/-- The sum of two distributions with the same Hölder–Besov regularity has that regularity. -/
theorem IsHolderBesov.add {η : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)}
    (hξ : IsHolderBesov α ξ) (hη : IsHolderBesov α η) : IsHolderBesov α (ξ + η) := by
  intro K hK
  obtain ⟨C, hC⟩ := hξ K hK
  obtain ⟨D, hD⟩ := hη K hK
  refine ⟨C + D, fun x hx l hl φ hφ ψ hψ ↦ ?_⟩
  calc |(ξ + η) ψ| ≤ |ξ ψ| + |η ψ| := by simpa using abs_add_le (ξ ψ) (η ψ)
    _ ≤ C * l ^ α + D * l ^ α := add_le_add (hC x hx l hl φ hφ ψ hψ) (hD x hx l hl φ hφ ψ hψ)
    _ = (C + D) * l ^ α := (add_mul C D _).symm

/-- Scalar multiplication preserves Hölder–Besov regularity. -/
theorem IsHolderBesov.smul (hξ : IsHolderBesov α ξ) (c : ℝ) :
    IsHolderBesov α (c • ξ) := by
  intro K hK
  obtain ⟨C, hC⟩ := hξ K hK
  refine ⟨|c| * C, fun x hx l hl φ hφ ψ hψ ↦ ?_⟩
  simpa [abs_mul, mul_assoc] using
    mul_le_mul_of_nonneg_left (hC x hx l hl φ hφ ψ hψ) (abs_nonneg c)

/-- Negation preserves Hölder–Besov regularity. -/
theorem IsHolderBesov.neg (hξ : IsHolderBesov α ξ) : IsHolderBesov α (-ξ) := by
  simpa using hξ.smul (-1)

/-- A distribution and its negative have the same Hölder–Besov regularity. -/
@[simp]
theorem isHolderBesov_neg_iff : IsHolderBesov α (-ξ) ↔ IsHolderBesov α ξ :=
  ⟨fun h ↦ by simpa using h.neg, IsHolderBesov.neg⟩

/-- Subtraction preserves Hölder–Besov regularity. -/
theorem IsHolderBesov.sub {η : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)}
    (hξ : IsHolderBesov α ξ) (hη : IsHolderBesov α η) : IsHolderBesov α (ξ - η) := by
  simpa [sub_eq_add_neg] using hξ.add hη.neg

/-- The Dirac mass at a point of `ℝ^m` belongs to the Hölder–Besov space `𝒞^(-m)`:
`δ_a(φ^l_x) = l ^ (-m) φ(l⁻¹ (a - x))` is bounded by `l ^ (-m)`. -/
theorem isHolderBesov_delta (a : EuclideanSpace ℝ (Fin m)) :
    IsHolderBesov (-(m : ℝ))
      (Distribution.delta a : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)) :=
  fun _ _ ↦ ⟨1, fun _ _ _ hl _ hφ _ hψ ↦ by
    rw [Distribution.delta_apply, one_mul]
    exact hψ.abs_apply_le hφ hl.1.le a⟩

/-- A function bounded on every compact set defines a distribution in every Hölder–Besov space of
regularity `α ≤ 0`. No measurability is assumed: the distribution of a function that is not locally
integrable is zero. -/
theorem isHolderBesov_ofFun_of_abs_le {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ∀ K : Set (EuclideanSpace ℝ (Fin m)), IsCompact K → ∃ B, ∀ y ∈ K, |g y| ≤ B)
    (hα : α ≤ 0) :
    IsHolderBesov α (Distribution.ofFun ⊤ g volume ⊤) := by
  intro K hK
  obtain ⟨B, hB⟩ := hg (cthickening 1 K) hK.cthickening
  refine ⟨max B 0 * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1),
    fun x hx l hl φ hφ ψ hψ ↦ ?_⟩
  have hB0 : 0 ≤ max B 0 * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    mul_nonneg (le_max_right B 0) measureReal_nonneg
  have hg' (y) (hy : y ∈ closedBall x l) : |g y| ≤ max B 0 :=
    (hB y ((closedBall_subset_closedBall hl.2).trans
      (closedBall_subset_cthickening hx 1) hy)).trans (le_max_left B 0)
  have h1 : 1 ≤ l ^ α := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl.1 hl.2 hα
  rw [Distribution.ofFun_apply_eq_ite]
  split_ifs
  · simp only [smul_eq_mul]
    exact (hψ.abs_integral_mul_le hφ hl.1.le hg').trans (le_mul_of_one_le_right hB0 h1)
  · rw [abs_zero]
    exact mul_nonneg hB0 (Real.rpow_nonneg hl.1.le α)

/-- The Dirac mass at a point of `ℝ^m` belongs to the Hölder–Besov space `𝒞^α` exactly when
`α ≤ -m`. -/
theorem isHolderBesov_delta_iff (a : EuclideanSpace ℝ (Fin m)) :
    IsHolderBesov α (Distribution.delta a : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)) ↔
      α ≤ -(m : ℝ) := by
  refine ⟨fun h ↦ ?_, (isHolderBesov_delta a).mono⟩
  by_contra! hα
  obtain ⟨C, hC⟩ := h {a} isCompact_singleton
  obtain ⟨φ, hφ, -, hφ0⟩ := exists_mem_testBall_nonneg_apply_zero_pos m (⌊-α⌋₊ + 1)
  -- For small `l`, the bound `l ^ (-m) φ(0) ≤ C l ^ α` fails, since `α + m > 0`.
  have hs : 0 < α + m := by linarith
  have htend : Filter.Tendsto (fun l : ℝ ↦ C * l ^ (α + m)) (nhdsWithin 0 (Ioi 0))
      (nhds (C * 0)) :=
    ((Real.zero_rpow hs.ne' ▸ (Real.continuous_rpow_const hs.le).tendsto 0).mono_left
      nhdsWithin_le_nhds).const_mul C
  obtain ⟨l, hlt, hl, hl1⟩ := ((htend.eventually (gt_mem_nhds (by simpa using hφ0))).and
    (Ioc_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨ψ, hψ⟩ := exists_isRescaled φ a l
  have hle := hC a rfl l ⟨hl, hl1⟩ φ hφ ψ hψ
  rw [Distribution.delta_apply, hψ a, sub_self, smul_zero, abs_of_pos
    (mul_pos (Real.rpow_pos_of_pos hl _) hφ0)] at hle
  refine hlt.not_ge ?_
  calc φ 0 = l ^ (-(m : ℝ)) * φ 0 * l ^ (m : ℝ) := by
        simp [Real.rpow_neg_natCast, Real.rpow_natCast, mul_right_comm, hl.ne']
    _ ≤ C * l ^ α * l ^ (m : ℝ) := by gcongr
    _ = C * l ^ (α + m) := by rw [mul_assoc, ← Real.rpow_add hl]

end TauCeti
