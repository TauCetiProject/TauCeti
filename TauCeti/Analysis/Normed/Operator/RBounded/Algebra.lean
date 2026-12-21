/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
public import TauCeti.Probability.RandomSums.Norm.Contraction
import Mathlib.Algebra.Group.Pointwise.Set.Scalar

/-!
# Algebra of operator-family bounds

Family bounds are homogeneous under scalar multiplication for every coefficient law and
pair of moments. For output exponent `1 ≤ p`, they are subadditive under pointwise sums;
no input moment restriction or probability assumption is needed.

For probability laws and `1 ≤ p`, multiplying operators independently by scalars of norm
at most `M` multiplies the bound by at most `M`: for all scalars if the law is
field-symmetric, and for real scalars if it is only sign-symmetric. For sign-symmetric laws,
family bounds are therefore subadditive under finite unions. These estimates allow every
input exponent and require no finite scalar moment. Consequently, every finite family has
equal-moment bound at most the sum of its operator norms for `1 ≤ p ≤ ∞`.

Recovering finite-test inequalities, including for infinite optimal bounds, requires a
sign-symmetric law with finite scalar moment at a nonzero input exponent. Composition is
submultiplicative through an intermediate exponent with this property, with no restriction
on the original input or output exponent. This includes real signs and complex phases at
every positive intermediate exponent, including infinity, and real and circular complex
Gaussians at every positive finite intermediate exponent. Infinite optimal family bounds are
allowed, with the usual extended-nonnegative-real arithmetic.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.1.b, pp. 170 and 178–179.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Pointwise

namespace TauCeti.RBounded

section NormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {ν : Measure 𝕜} {p q : ℝ≥0∞} {S S' : Set (X →L[𝕜] Y)}

/-- Pointwise sums of operator families have at most the sum of their two-moment bounds
for `1 ≤ p`, with no restriction on the coefficient law or input exponent. -/
theorem familyBound_add_le (hp : 1 ≤ p) :
    familyBound ν p q (S + S') ≤ familyBound ν p q S + familyBound ν p q S' := by
  classical
  rw [familyBound_def]
  refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
  choose A hA B hB hEq using fun i ↦ Set.mem_add.1 (hT i)
  have heq : (fun i ↦ T i (x i)) = (fun i ↦ A i (x i)) + (fun i ↦ B i (x i)) := by
    ext i
    simp [← hEq i]
  rw [heq]
  calc
    _ ≤ (lawNorm ν p (fun i ↦ A i (x i)) + lawNorm ν p (fun i ↦ B i (x i))) /
        lawNorm ν q x := ENNReal.div_le_div_right (lawNorm_add_le hp _ _) _
    _ = _ := ENNReal.add_div
    _ ≤ _ := add_le_add (div_le_familyBound hA x) (div_le_familyBound hB x)

/-- Scaling all operators multiplies the two-moment family bound by at most the scalar
norm. This holds for every coefficient law and exponent. -/
private theorem familyBound_smul_le (c : 𝕜) :
    familyBound ν p q (c • S) ≤ ‖c‖ₑ * familyBound ν p q S := by
  classical
  rw [familyBound_def]
  refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
  choose A hA hEq using fun i ↦ Set.mem_smul_set.1 (hT i)
  have heq : (fun i ↦ T i (x i)) = c • (fun i ↦ A i (x i)) := by
    ext i
    simp [← hEq i]
  rw [heq, lawNorm_smul, mul_div_assoc]
  exact mul_le_mul' le_rfl (div_le_familyBound hA x)

/-- Scaling a family scales its two-moment bound by exactly the scalar norm, including
for the zero scalar and an infinite family bound. -/
@[simp]
theorem familyBound_smul (c : 𝕜) :
    familyBound ν p q (c • S) = ‖c‖ₑ * familyBound ν p q S := by
  refine (familyBound_smul_le c).antisymm ?_
  by_cases hc : c = 0
  · simp [hc]
  have h := familyBound_smul_le (S := c • S) (ν := ν) (p := p) (q := q) c⁻¹
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
  have hmul := mul_le_mul' (le_refl ‖c‖ₑ) h
  simpa [eNorm_inv hc, ← mul_assoc, ENNReal.mul_inv_cancel (eNorm_ne_zero.2 hc) eNorm_ne_top]
    using hmul

end NormedField

variable {𝕜 : Type*} [RCLike 𝕜]
  {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p q r : ℝ≥0∞}
  {S S' : Set (X →L[𝕜] Y)}

/-- For a sign-symmetric law with finite `q`-th scalar moment and `q ≠ 0`, every finite test
satisfies the optimal family bound, even when that bound is infinite. -/
theorem lawNorm_le_familyBound_mul_of_isNegInvariant [ν.IsNegInvariant]
    (hν : MemLp id q ν) (hq : q ≠ 0)
    {k : ℕ} {T : Fin k → X →L[𝕜] Y} (hT : ∀ i, T i ∈ S) (x : Fin k → X) :
    lawNorm ν p (fun i ↦ T i (x i)) ≤ familyBound ν p q S * lawNorm ν q x := by
  by_cases h0 : eLpNorm id q ν = 0
  · have hz := (eLpNorm_eq_zero_iff hq).1 h0
    have hout : lawNorm ν p (fun i ↦ T i (x i)) = 0 := by
      rw [lawNorm_def]
      apply eLpNorm_eq_zero_of_ae_zero
      filter_upwards [ae_eq_pi (fun _ : Fin k ↦ hz)] with z hz
      have hz' : z = 0 := funext fun i ↦ by simpa using congrFun hz i
      simp [hz']
    rw [hout]
    exact bot_le
  rcases eq_or_ne (familyBound ν p q S) ∞ with hS | hS
  · by_cases hx : lawNorm ν q x = 0
    · have hx0 := (lawNorm_eq_zero_iff h0 x).1 hx
      have hout : (fun i ↦ T i (x i)) = 0 := by ext i; simp [hx0]
      rw [hout, lawNorm_zero]
      exact bot_le
    · simp [hS, hx]
  · exact lawNorm_le_familyBound_mul hS hT (hν.lawNorm_ne_top x)

/-- Composition of two families has at most the product of their bounds through a
nonzero intermediate moment `r`, for sign-symmetric coefficients with finite `r`-th scalar
moment. The input and output exponents are unrestricted, and the bounds may be infinite. -/
theorem familyBound_comp_le [ν.IsNegInvariant] (hνr : MemLp id r ν)
    (hr : r ≠ 0) (S : Set (Y →L[𝕜] Z)) (T : Set (X →L[𝕜] Y)) :
    familyBound ν p q (Set.image2 ContinuousLinearMap.comp S T) ≤
      familyBound ν p r S * familyBound ν r q T := by
  classical
  rw [familyBound_def]
  refine iSup_le fun k ↦ iSup_le fun F ↦ iSup_le fun hF ↦ iSup_le fun x ↦ ?_
  choose A hA B hB hEq using fun i ↦ Set.mem_image2.1 (hF i)
  have heq : (fun i ↦ F i (x i)) = fun i ↦ A i (B i (x i)) := by
    ext i
    simp [← hEq i]
  rw [heq]
  calc
    _ ≤ (familyBound ν p r S * lawNorm ν r (fun i ↦ B i (x i))) / lawNorm ν q x :=
      ENNReal.div_le_div_right (lawNorm_le_familyBound_mul_of_isNegInvariant hνr hr hA _) _
    _ = _ := mul_div_assoc _ _ _
    _ ≤ _ := mul_le_mul' le_rfl (div_le_familyBound hB x)

/-- Multiplying each member of a family independently by a scalar of norm at most `M`
multiplies the bound by at most `M`, for field-symmetric coefficients and `1 ≤ p`, with no
restriction on the input exponent or scalar moments. -/
theorem familyBound_set_smul_le (hs : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p)
    {A : Set 𝕜} {M : ℝ≥0} (hA : ∀ c ∈ A, ‖c‖ ≤ M) :
    familyBound ν p q (A • S) ≤ M * familyBound ν p q S := by
  classical
  rw [familyBound_def]
  refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
  choose a ha B hB hEq using fun i ↦ Set.mem_smul.1 (hT i)
  have heq : (fun i ↦ T i (x i)) = fun i ↦ a i • B i (x i) := by
    ext i
    simp [← hEq i]
  rw [heq]
  calc
    _ ≤ (M * lawNorm ν p (fun i ↦ B i (x i))) / lawNorm ν q x :=
      ENNReal.div_le_div_right (lawNorm_fun_smul_le hs hp (fun i ↦ hA _ (ha i)) _) _
    _ = _ := mul_div_assoc _ _ _
    _ ≤ _ := mul_le_mul' le_rfl (div_le_familyBound hB x)

/-- Multiplying each member of a family independently by a real scalar of absolute value at
most `M` multiplies the bound by at most `M`, for sign-symmetric coefficients and `1 ≤ p`,
with no restriction on the input exponent or scalar moments. -/
theorem familyBound_ofReal_set_smul_le [ν.IsNegInvariant] (hp : 1 ≤ p)
    {A : Set ℝ} {M : ℝ≥0} (hA : ∀ c ∈ A, ‖c‖ ≤ M) :
    familyBound ν p q ((((↑) : ℝ → 𝕜) '' A) • S) ≤ M * familyBound ν p q S := by
  classical
  rw [familyBound_def]
  refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
  choose a ha B hB hEq using fun i ↦ Set.mem_smul.1 (hT i)
  choose r hr hra using fun i ↦ Set.mem_image _ _ _ |>.1 (ha i)
  have heq : (fun i ↦ T i (x i)) = fun i ↦ (r i : 𝕜) • B i (x i) := by
    ext i
    simp [← hEq i, ← hra i]
  rw [heq]
  calc
    _ ≤ (M * lawNorm ν p (fun i ↦ B i (x i))) / lawNorm ν q x :=
      ENNReal.div_le_div_right (lawNorm_fun_ofReal_smul_le hp (fun i ↦ hA _ (hr i)) _) _
    _ = _ := mul_div_assoc _ _ _
    _ ≤ _ := mul_le_mul' le_rfl (div_le_familyBound hB x)

/-- A union has at most the sum of the bounds of its two families, for a sign-symmetric
probability coefficient law and `1 ≤ p`, with no restriction on the input exponent or scalar
moments, including when the bounds are infinite. -/
theorem familyBound_union_le [ν.IsNegInvariant] (hp : 1 ≤ p) :
    familyBound ν p q (S ∪ S') ≤ familyBound ν p q S + familyBound ν p q S' := by
  obtain rfl | ⟨A, hA⟩ := S.eq_empty_or_nonempty
  · simp
  obtain rfl | ⟨B, hB⟩ := S'.eq_empty_or_nonempty
  · simp
  have h01 : ∀ c ∈ ({0, 1} : Set ℝ), ‖c‖ ≤ (1 : ℝ≥0) := by
    rintro c (rfl | rfl) <;> simp
  have hsub : S ∪ S' ⊆ (((↑) : ℝ → 𝕜) '' {0, 1}) • S + (((↑) : ℝ → 𝕜) '' {0, 1}) • S' := by
    rintro T (hT | hT)
    · exact Set.mem_add.2 ⟨(1 : 𝕜) • T, Set.smul_mem_smul (by simp) hT,
        (0 : 𝕜) • B, Set.smul_mem_smul (by simp) hB, by simp⟩
    · exact Set.mem_add.2 ⟨(0 : 𝕜) • A, Set.smul_mem_smul (by simp) hA,
        (1 : 𝕜) • T, Set.smul_mem_smul (by simp) hT, by simp⟩
  simpa using (familyBound_mono hsub).trans ((familyBound_add_le hp).trans
    (add_le_add (familyBound_ofReal_set_smul_le hp h01)
      (familyBound_ofReal_set_smul_le hp h01)))

/-- A finite family has equal-moment bound at most the sum of its operator norms,
for sign-symmetric probability coefficients and `1 ≤ p`, without a scalar moment assumption. -/
theorem familyBound_finset_le_sum [ν.IsNegInvariant] (hp : 1 ≤ p)
    (s : Finset (X →L[𝕜] Y)) :
    familyBound ν p p (s : Set (X →L[𝕜] Y)) ≤ ∑ T ∈ s, ‖T‖ₑ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert T s hT ih =>
    rw [Finset.coe_insert, ← Set.singleton_union, Finset.sum_insert hT]
    exact (familyBound_union_le hp).trans
      (add_le_add (familyBound_singleton_le T) ih)

/-- Every finite operator family has finite equal-moment bound for a sign-symmetric
coefficient law and `1 ≤ p`, without a scalar moment assumption. -/
theorem familyBound_lt_top_of_finite [ν.IsNegInvariant] (hp : 1 ≤ p) (hS : S.Finite) :
    familyBound ν p p S < ∞ := by
  classical
  have h := familyBound_finset_le_sum (ν := ν) hp hS.toFinset
  rw [hS.coe_toFinset] at h
  exact h.trans_lt (ENNReal.sum_lt_top.2 fun _ _ ↦ lt_top_iff_ne_top.2 eNorm_ne_top)

end TauCeti.RBounded
