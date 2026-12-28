/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.Arens.Regular
public import TauCeti.Analysis.Normed.Algebra.GroupAlgebra.Basic
public import TauCeti.MeasureTheory.Measure.Count.Topology
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# The group algebra `ℓ¹(ℤ)` is not Arens regular

The convolution algebra `ℓ¹(ℤ)` is `TauCeti.L1GroupAlgebra 𝕜 μ` for the counting measure `μ` on
the group `Multiplicative ℤ`. Let `f` be the functional which sums an element of `ℓ¹(ℤ)` over the
negative integers, and let `a m` and `b n` be the point masses at `2 m` and `-2 n - 1`. Then
`a m * b n` is the point mass at `2 (m - n) - 1`, so `f (a m * b n)` is `1` for `m ≤ n` and `0`
otherwise. The two iterated limits are `1` and `0`, and the two Arens products on the bidual of
`ℓ¹(ℤ)` are different.

## References

* H. G. Dales, *Banach Algebras and Automatic Continuity*, §2.6.
-/

public section

open Bornology MeasureTheory MeasureTheory.Measure Multiplicative Set

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The indicator function of a point of `ℤ` is integrable for the counting measure. -/
private theorem integrable_indicator_singleton (k : ℤ) :
    Integrable (indicator {ofAdd k} 1 : Multiplicative ℤ → 𝕜) count :=
  (integrable_indicator_iff (measurableSet_singleton _)).2 <|
    integrableOn_const (by simp) (by simp)

variable (𝕜) in
/-- The point mass at `k` in the convolution algebra `ℓ¹(ℤ)`. -/
private noncomputable def pointMass (k : ℤ) :
    L1GroupAlgebra 𝕜 (count : Measure (Multiplicative ℤ)) :=
  L1GroupAlgebra.toConv ((integrable_indicator_singleton k).toL1 _)

private theorem norm_pointMass_le (k : ℤ) : ‖pointMass 𝕜 k‖ ≤ 1 := by
  rw [pointMass, L1GroupAlgebra.norm_toConv, L1.norm_of_fun_eq_integral_norm]
  simp only [norm_indicator_eq_indicator_norm, Pi.one_apply, norm_one]
  rw [integral_indicator (measurableSet_singleton _)]
  simp

/-- The convolution of the point masses at `k` and `l` is the point mass at `k + l`. -/
private theorem pointMass_mul (k l : ℤ) :
    pointMass 𝕜 k * pointMass 𝕜 l = pointMass 𝕜 (k + l) := by
  ext1
  rw [L1GroupAlgebra.ofConv_mul]
  refine Lp.ext ((Integrable.convolutionL_toLp_ae_eq (integrable_indicator_singleton k)
    (memLp_one_iff_integrable.2 (integrable_indicator_singleton l))).trans
      (.trans (.of_forall fun x ↦ ?_) (integrable_indicator_singleton (k + l)).coeFn_toL1.symm))
  have h (y : Multiplicative ℤ) :
      indicator {ofAdd k} (1 : Multiplicative ℤ → 𝕜) y •
          indicator {ofAdd l} (1 : Multiplicative ℤ → 𝕜) (y⁻¹ * x) =
        indicator {ofAdd k}
          (fun y ↦ indicator {ofAdd l} (1 : Multiplicative ℤ → 𝕜) (y⁻¹ * x)) y := by
    by_cases hy : y = ofAdd k <;> simp [hy]
  simp only [h]
  rw [integral_indicator (measurableSet_singleton _)]
  simp [indicator_apply, inv_mul_eq_iff_eq_mul]

/-- The functional summing an element of `ℓ¹(ℤ)` over the negative integers takes the value `1` or
`0` on the point mass at `k` according to the sign of `k`. -/
private theorem exists_apply_pointMass :
    ∃ f : StrongDual 𝕜 (L1GroupAlgebra 𝕜 (count : Measure (Multiplicative ℤ))),
      ∀ k, f (pointMass 𝕜 k) = if k < 0 then 1 else 0 := by
  refine ⟨(L1.setIntegralCLM 𝕜 {x | x.toAdd < 0}).comp (L1GroupAlgebra.linearIsometryEquiv
    𝕜 𝕜 count).toContinuousLinearEquiv.toContinuousLinearMap, fun k ↦ ?_⟩
  have h : ∫ x in {x | x.toAdd < 0}, (pointMass 𝕜 k).ofConv x ∂count =
      ∫ x in {x : Multiplicative ℤ | x.toAdd < 0}, indicator {ofAdd k} (1 : Multiplicative ℤ → 𝕜) x
        ∂count :=
    integral_congr_ae (ae_restrict_of_ae (integrable_indicator_singleton (𝕜 := 𝕜) k).coeFn_toL1)
  rw [integral_indicator (measurableSet_singleton _),
    Measure.restrict_restrict (measurableSet_singleton _)] at h
  refine Eq.trans (by simp) (h.trans ?_)
  split_ifs with hk
  · rw [inter_eq_left.2 (by simpa using hk)]
    simp
  · rw [singleton_inter_eq_empty.2 (by simpa using hk)]
    simp

variable (𝕜) in
/-- The convolution algebra `ℓ¹(ℤ)` is not Arens regular: its two Arens products are different. -/
theorem not_isArensRegular_mul_l1GroupAlgebra_int :
    ¬ (ContinuousLinearMap.mul 𝕜
      (L1GroupAlgebra 𝕜 (count : Measure (Multiplicative ℤ)))).IsArensRegular := by
  obtain ⟨f, hf⟩ := exists_apply_pointMass (𝕜 := 𝕜)
  have hb (k : ℕ → ℤ) : IsBounded (range fun n ↦ pointMass 𝕜 (k n)) :=
    isBounded_iff_forall_norm_le.2 ⟨1, forall_mem_range.2 fun n ↦ norm_pointMass_le _⟩
  refine not_isArensRegular_mul_of_forall_lt f (hb fun m ↦ 2 * m) (hb fun n ↦ -2 * n - 1)
    one_ne_zero (fun m n hmn ↦ ?_) fun m n hmn ↦ ?_
  · rw [pointMass_mul, hf, ite_eq_left (by lia)]
  · rw [pointMass_mul, hf, ite_eq_right (by lia)]

end TauCeti
