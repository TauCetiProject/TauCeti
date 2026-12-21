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

For any two moments `p, q`, family bounds are subadditive under pointwise sums and
homogeneous under scalar multiplication. For field-symmetric laws they are also subadditive
under finite unions, submultiplicative under composition through an intermediate moment, and
multiplying the operators independently by scalars of norm at most `M` multiplies the bound by
at most `M`. Consequently, at equal moments, every finite family is bounded by the sum of its
operator norms.

The symmetric-law results require a finite scalar moment at the input exponent and exponents
at least one. This includes real signs and complex phases at every `1 ≤ p ≤ ∞`, and real and
circular complex Gaussians at every finite `p ≥ 1`. Infinite optimal family bounds are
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

/-- Pointwise sums of operator families have at most the sum of their two-moment bounds,
for a probability coefficient law with finite `q`-th scalar moment and `1 ≤ p`; no symmetry
is needed. -/
theorem familyBound_add_le [IsProbabilityMeasure ν] (hν : MemLp id q ν) (hp : 1 ≤ p) :
    familyBound ν p q (S + S') ≤ familyBound ν p q S + familyBound ν p q S' := by
  classical
  by_cases hS : familyBound ν p q S = ∞
  · simp [hS]
  by_cases hS' : familyBound ν p q S' = ∞
  · simp [hS']
  refine familyBound_le_of_forall fun k T hT x ↦ ?_
  choose A hA B hB hEq using hT
  have heq : (fun i ↦ T i (x i)) = (fun i ↦ A i (x i)) + (fun i ↦ B i (x i)) := by
    ext i
    simp [← hEq i]
  rw [heq, add_mul]
  exact (lawNorm_add_le hp _ _).trans <| add_le_add
    (lawNorm_le_familyBound_mul hS hA (hν.lawNorm_ne_top x))
    (lawNorm_le_familyBound_mul hS' hB (hν.lawNorm_ne_top x))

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

/-- For a symmetric law with finite `q`-th scalar moment and `1 ≤ q`, every finite test
satisfies the optimal family bound, even when that bound is infinite. -/
theorem lawNorm_le_familyBound_mul_of_symmetricLaw (hs : SymmetricLaw 𝕜 id ν)
    (hν : MemLp id q ν) (hq : 1 ≤ q)
    {k : ℕ} {T : Fin k → X →L[𝕜] Y} (hT : ∀ i, T i ∈ S) (x : Fin k → X) :
    lawNorm ν p (fun i ↦ T i (x i)) ≤ familyBound ν p q S * lawNorm ν q x := by
  by_cases h0 : eLpNorm id q ν = 0
  · have hz := (eLpNorm_eq_zero_iff (zero_lt_one.trans_le hq).ne').1 h0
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
    · have hx0 := (lawNorm_eq_zero_iff hs hq h0 x).1 hx
      have hout : (fun i ↦ T i (x i)) = 0 := by ext i; simp [hx0]
      rw [hout, lawNorm_zero]
      exact bot_le
    · simp [hS, hx]
  · exact lawNorm_le_familyBound_mul hS hT (hν.lawNorm_ne_top x)

/-- Composition of two families has at most the product of their bounds through an
intermediate moment `r`, for symmetric coefficients with finite `r`-th and `q`-th scalar
moments and `1 ≤ r`, `1 ≤ q`. The bounds themselves may be infinite. -/
theorem familyBound_comp_le (hs : SymmetricLaw 𝕜 id ν) (hνr : MemLp id r ν)
    (hνq : MemLp id q ν) (hr : 1 ≤ r) (hq : 1 ≤ q)
    (S : Set (Y →L[𝕜] Z)) (T : Set (X →L[𝕜] Y)) :
    familyBound ν p q (Set.image2 ContinuousLinearMap.comp S T) ≤
      familyBound ν p r S * familyBound ν r q T := by
  classical
  refine familyBound_le_of_forall fun k F hF x ↦ ?_
  choose A hA B hB hEq using fun i ↦ Set.mem_image2.1 (hF i)
  have heq : (fun i ↦ F i (x i)) = fun i ↦ A i (B i (x i)) := by
    ext i
    simp [← hEq i]
  rw [heq, mul_assoc]
  exact (lawNorm_le_familyBound_mul_of_symmetricLaw hs hνr hr hA _).trans
    (mul_le_mul' le_rfl (lawNorm_le_familyBound_mul_of_symmetricLaw hs hνq hq hB x))

/-- Multiplying each member of a family independently by a scalar of norm at most `M`
multiplies the bound by at most `M`, for symmetric coefficients with finite `q`-th scalar
moment and `1 ≤ p`, `1 ≤ q`. -/
theorem familyBound_set_smul_le (hs : SymmetricLaw 𝕜 id ν) (hν : MemLp id q ν)
    (hp : 1 ≤ p) (hq : 1 ≤ q) {A : Set 𝕜} {M : ℝ≥0}
    (hA : ∀ c ∈ A, ‖c‖ ≤ M) :
    familyBound ν p q (A • S) ≤ M * familyBound ν p q S := by
  classical
  refine familyBound_le_of_forall fun k T hT x ↦ ?_
  choose a ha B hB hEq using hT
  have heq : (fun i ↦ T i (x i)) = fun i ↦ a i • B i (x i) := by
    ext i
    simp [← hEq i]
  rw [heq, mul_assoc]
  exact (lawNorm_fun_smul_le hs hp (fun i ↦ hA _ (ha i)) _).trans
    (mul_le_mul' le_rfl (lawNorm_le_familyBound_mul_of_symmetricLaw hs hν hq hB x))

/-- A union has at most the sum of the bounds of its two families, for a field-symmetric
coefficient law with finite `q`-th scalar moment and `1 ≤ p`, `1 ≤ q`, including when the
bounds are infinite. -/
theorem familyBound_union_le (hs : SymmetricLaw 𝕜 id ν) (hν : MemLp id q ν)
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    familyBound ν p q (S ∪ S') ≤ familyBound ν p q S + familyBound ν p q S' := by
  classical
  obtain rfl | ⟨A, hA⟩ := S.eq_empty_or_nonempty
  · simp
  obtain rfl | ⟨B, hB⟩ := S'.eq_empty_or_nonempty
  · simp
  refine familyBound_le_of_forall fun k T hT x ↦ ?_
  let a (i : Fin k) : 𝕜 := if T i ∈ S then 1 else 0
  let b (i : Fin k) : 𝕜 := if T i ∈ S then 0 else 1
  let U i := if T i ∈ S then T i else A
  let V i := if T i ∈ S then B else T i
  have hU : ∀ i, U i ∈ S := by
    intro i
    dsimp only [U]
    split_ifs with hi
    · exact hi
    · exact hA
  have hV : ∀ i, V i ∈ S' := by
    intro i
    dsimp only [V]
    split_ifs with hi
    · exact hB
    · exact (hT i).resolve_left hi
  have heq : (fun i ↦ T i (x i)) =
      (fun i ↦ U i (a i • x i)) + (fun i ↦ V i (b i • x i)) := by
    ext i
    by_cases hi : T i ∈ S <;> simp [U, V, a, b, hi]
  have ha : lawNorm ν q (fun i ↦ a i • x i) ≤ lawNorm ν q x := by
    simpa using lawNorm_fun_smul_le hs hq (M := 1)
      (a := a) (by intro i; simp [a]; split_ifs <;> simp) x
  have hb : lawNorm ν q (fun i ↦ b i • x i) ≤ lawNorm ν q x := by
    simpa using lawNorm_fun_smul_le hs hq (M := 1)
      (a := b) (by intro i; simp [b]; split_ifs <;> simp) x
  rw [heq, add_mul]
  exact (lawNorm_add_le hp _ _).trans <| add_le_add
    ((lawNorm_le_familyBound_mul_of_symmetricLaw hs hν hq hU _).trans
      (mul_le_mul' le_rfl ha))
    ((lawNorm_le_familyBound_mul_of_symmetricLaw hs hν hq hV _).trans
      (mul_le_mul' le_rfl hb))

/-- A finite family has equal-moment bound at most the sum of its operator norms,
for symmetric coefficients with finite scalar moment. -/
theorem familyBound_finset_le_sum (hs : SymmetricLaw 𝕜 id ν) (hν : MemLp id p ν)
    (hp : 1 ≤ p) (s : Finset (X →L[𝕜] Y)) :
    familyBound ν p p (s : Set (X →L[𝕜] Y)) ≤ ∑ T ∈ s, ‖T‖ₑ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert T s hT ih =>
    rw [Finset.coe_insert, ← Set.singleton_union, Finset.sum_insert hT]
    exact (familyBound_union_le hs hν hp hp).trans
      (add_le_add (familyBound_singleton_le T) ih)

/-- Every finite operator family has finite equal-moment bound for a symmetric coefficient
law with finite scalar moment. -/
theorem familyBound_lt_top_of_finite (hs : SymmetricLaw 𝕜 id ν) (hν : MemLp id p ν)
    (hp : 1 ≤ p) (hS : S.Finite) :
    familyBound ν p p S < ∞ := by
  classical
  have h := familyBound_finset_le_sum hs hν hp hS.toFinset
  rw [hS.coe_toFinset] at h
  exact h.trans_lt (ENNReal.sum_lt_top.2 fun _ _ ↦ lt_top_iff_ne_top.2 eNorm_ne_top)

end TauCeti.RBounded
