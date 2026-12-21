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

Equal-moment family bounds are subadditive under pointwise sums and finite unions,
submultiplicative under composition, and homogeneous under scalar multiplication.
For field-symmetric laws, multiplying the operators independently by scalars in the unit
ball does not increase the bound. Consequently every finite family is bounded.

The symmetric-law results require a finite scalar moment and an exponent at least
one. This includes real signs and complex phases at the essential supremum, and real and
circular complex Gaussians at every finite moment at least one. Infinite optimal family
bounds are allowed, with the usual extended-nonnegative-real arithmetic.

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

/-- Pointwise sums of operator families have at most the sum of their two-moment bounds.
Only finiteness of the scalar moment is required of the coefficient law. -/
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
    rw [← hEq i]
    rfl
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
    rw [← hEq i]
    rfl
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
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p : ℝ≥0∞}
  {S S' : Set (X →L[𝕜] Y)}

/-- For a symmetric law with finite scalar moment, every finite test satisfies
the optimal family bound, even when that bound is infinite. -/
theorem lawNorm_le_familyBound_mul_of_symmetricLaw (hs : SymmetricLaw 𝕜 id ν)
    (hν : MemLp id p ν) (hp : 1 ≤ p)
    {k : ℕ} {T : Fin k → X →L[𝕜] Y} (hT : ∀ i, T i ∈ S) (x : Fin k → X) :
    lawNorm ν p (fun i ↦ T i (x i)) ≤ familyBound ν p p S * lawNorm ν p x := by
  by_cases h0 : eLpNorm id p ν = 0
  · have hz := (eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp).ne').1 h0
    have hout : lawNorm ν p (fun i ↦ T i (x i)) = 0 := by
      rw [lawNorm_def]
      apply eLpNorm_eq_zero_of_ae_zero
      filter_upwards [ae_eq_pi (fun _ : Fin k ↦ hz)] with z hz
      have hz' : z = 0 := hz
      simp [hz']
    rw [hout]
    exact bot_le
  rcases eq_or_ne (familyBound ν p p S) ∞ with hS | hS
  · by_cases hx : lawNorm ν p x = 0
    · have hx0 := (lawNorm_eq_zero_iff hs hp h0 x).1 hx
      have hout : (fun i ↦ T i (x i)) = 0 := by ext i; simp [hx0]
      rw [hout, lawNorm_zero]
      exact bot_le
    · simp [hS, hx]
  · exact lawNorm_le_familyBound_mul hS hT (hν.lawNorm_ne_top x)

/-- Composition of two families has at most the product of their equal-moment bounds
for symmetric coefficients. The bounds themselves may be infinite. -/
theorem familyBound_comp_le (hs : SymmetricLaw 𝕜 id ν) (hν : MemLp id p ν)
    (hp : 1 ≤ p)
    (S : Set (Y →L[𝕜] Z)) (T : Set (X →L[𝕜] Y)) :
    familyBound ν p p {F | ∃ A ∈ S, ∃ B ∈ T, F = A.comp B} ≤
      familyBound ν p p S * familyBound ν p p T := by
  classical
  refine familyBound_le_of_forall fun k F hF x ↦ ?_
  choose A hA B hB hEq using hF
  have heq : (fun i ↦ F i (x i)) = fun i ↦ A i (B i (x i)) := by
    ext i
    simp [hEq i]
  rw [heq, mul_assoc]
  exact (lawNorm_le_familyBound_mul_of_symmetricLaw hs hν hp hA _).trans
    (mul_le_mul' le_rfl (lawNorm_le_familyBound_mul_of_symmetricLaw hs hν hp hB x))

/-- Multiplying each member of a family independently by a scalar in a set contained in
the closed unit ball cannot increase the equal-moment bound for symmetric coefficients. -/
theorem familyBound_set_smul_le (hs : SymmetricLaw 𝕜 id ν) (hν : MemLp id p ν)
    (hp : 1 ≤ p) {A : Set 𝕜}
    (hA : ∀ c ∈ A, ‖c‖ ≤ 1) :
    familyBound ν p p (A • S) ≤ familyBound ν p p S := by
  classical
  refine familyBound_le_of_forall fun k T hT x ↦ ?_
  choose a ha B hB hEq using hT
  have heq : (fun i ↦ T i (x i)) = fun i ↦ a i • B i (x i) := by
    ext i
    rw [← hEq i]
    rfl
  rw [heq]
  exact (lawNorm_smul_le hs hp (M := 1) (fun i ↦ hA _ (ha i)) _).trans
    (by simpa using lawNorm_le_familyBound_mul_of_symmetricLaw hs hν hp hB x)

/-- A union has at most the sum of the equal-moment bounds of its two families.
The estimate uses contraction to split each input tuple between the two families. -/
theorem familyBound_union_le (hs : SymmetricLaw 𝕜 id ν) (hν : MemLp id p ν)
    (hp : 1 ≤ p) :
    familyBound ν p p (S ∪ S') ≤ familyBound ν p p S + familyBound ν p p S' := by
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
  have ha : lawNorm ν p (fun i ↦ a i • x i) ≤ lawNorm ν p x := by
    simpa using lawNorm_smul_le hs hp (M := 1)
      (a := a) (by intro i; simp [a]; split_ifs <;> simp) x
  have hb : lawNorm ν p (fun i ↦ b i • x i) ≤ lawNorm ν p x := by
    simpa using lawNorm_smul_le hs hp (M := 1)
      (a := b) (by intro i; simp [b]; split_ifs <;> simp) x
  rw [heq, add_mul]
  exact (lawNorm_add_le hp _ _).trans <| add_le_add
    ((lawNorm_le_familyBound_mul_of_symmetricLaw hs hν hp hU _).trans
      (mul_le_mul' le_rfl ha))
    ((lawNorm_le_familyBound_mul_of_symmetricLaw hs hν hp hV _).trans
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
    exact (familyBound_union_le hs hν hp).trans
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
