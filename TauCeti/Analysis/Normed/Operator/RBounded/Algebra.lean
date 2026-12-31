/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
public import TauCeti.Probability.RandomSums.Norm.Sign
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Normed.Operator.LinearIsometry
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.Probability.RandomSums.Norm.Map

/-!
# Algebra of operator-family bounds

This file proves the algebraic rules for the bound `TauCeti.RBounded.familyBound ν p q S` of a
family `S` of bounded operators, with output moment `p` and input moment `q`.

* `TauCeti.RBounded.familyBound_add_le`: the pointwise sum `S + S'` has bound at most the sum of
  the two bounds, for every coefficient law and `1 ≤ p`.
* `TauCeti.RBounded.familyBound_le_eNorm_add_familyBound_image_sub`: a family has
  equal-moment bound at most `‖L‖ₑ` plus the bound of its translate by `-L`, for every coefficient
  law and `1 ≤ p`.
* `TauCeti.RBounded.familyBound_smul`: scaling a family by `c` multiplies its bound by `‖c‖ₑ`,
  for every coefficient law and pair of moments.
* `TauCeti.RBounded.familyBound_singleton_zero`: the family consisting of the zero operator has
  bound zero, for every coefficient law and pair of moments.
* `TauCeti.RBounded.familyBound_image_comp_right_le`: composing every member on the right with a
  fixed operator `L` multiplies the bound by at most `‖L‖ₑ`, for every coefficient law and pair
  of moments.
* `TauCeti.RBounded.familyBound_image_smulRight`: the rank-one operators `x ↦ f x • y`, with `y`
  fixed and `f` in a family of functionals, have bound `‖y‖ₑ` times the bound of the functionals,
  for every coefficient law and pair of moments.
* `LinearIsometry.familyBound_image_postcomp`: composing every operator of a family on the left
  with a linear isometry preserves its bound, for every coefficient law and pair of moments.
* `TauCeti.RBounded.familyBound_union_le`: over `ℝ` or `ℂ`, a union has bound at most the sum of
  the two bounds, for a σ-finite coefficient law invariant under negation and `1 ≤ p`.
* `TauCeti.RBounded.familyBound_iUnion_le_tsum`: under the same hypotheses, a union over any index
  type has bound at most the sum of the bounds.
* `TauCeti.RBounded.forall_familyBound_lt_top_iff_exists_forall_le_mul`: under the same hypotheses
  on a law `ν`, finiteness of the `ν`-bound implies finiteness of the bound for another
  coefficient law `μ` for all families from `X` to `Y` exactly when one finite constant compares
  the two bounds for all these families.
* `TauCeti.RBounded.familyBound_insert_zero`: under the same hypotheses, adding the zero operator
  to a family does not change its bound.
* `TauCeti.RBounded.lawNorm_le_familyBound_mul_of_memLp`: for a probability law invariant under
  negation with a finite nonzero scalar moment of order `q`, over a field in which `2 ≠ 0`, every
  finite test holds with the optimal constant, even when that constant is infinite.
* `TauCeti.RBounded.familyBound_comp_le`: the family of composites has bound at most the product
  of the two bounds through an intermediate moment `r`, for a probability law invariant under
  negation with a finite nonzero scalar moment of order `r`, over a field in which `2 ≠ 0`. At
  equal moments no assumption on the scalar moment is needed
  (`TauCeti.RBounded.familyBound_comp_le_of_moment_eq`).
* `TauCeti.RBounded.familyBound_finset_le_sum` and `TauCeti.RBounded.familyBound_lt_top_of_finite`:
  over `ℝ` or `ℂ`, for a σ-finite coefficient law invariant under negation and `1 ≤ p`, a finite
  family has equal-moment bound at most the sum of the operator norms, so finite families are
  bounded at equal moments.

The input moment is arbitrary in the rules for sums, scalars, unions and composites, and no
scalar moment is needed for sums, scalars and unions. The hypotheses cover real signs and
complex phases at every exponent `1 ≤ p ≤ ∞`, and real and circular complex Gaussian
coefficients at every finite exponent `1 ≤ p < ∞`. All bounds take values in `ℝ≥0∞`, and the
rules hold also for infinite bounds.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.1.b, 8.1.7–8.1.8, p. 170, and 8.1.19, pp. 178–179.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Pointwise

namespace TauCeti.RBounded

section NontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {ν : Measure 𝕜} {p q : ℝ≥0∞} {S S' : Set (X →L[𝕜] Y)}

/-- The pointwise sum of two operator families has bound at most the sum of their bounds, for
every coefficient law, every input moment and output moment `1 ≤ p`. -/
theorem familyBound_add_le (hp : 1 ≤ p) :
    familyBound ν p q (S + S') ≤ familyBound ν p q S + familyBound ν p q S' := by
  rw [familyBound_def]
  refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
  choose A hA B hB hAB using fun i ↦ Set.mem_add.1 (hT i)
  have heq : (fun i ↦ T i (x i)) = (fun i ↦ A i (x i)) + fun i ↦ B i (x i) := by
    ext i
    simp [← hAB i]
  rw [heq]
  calc
    _ ≤ (lawNorm ν p (fun i ↦ A i (x i)) + lawNorm ν p fun i ↦ B i (x i)) / lawNorm ν q x :=
      ENNReal.div_le_div_right (lawNorm_add_le hp _ _) _
    _ = _ := ENNReal.add_div
    _ ≤ _ := add_le_add (div_le_familyBound hA x) (div_le_familyBound hB x)

/-- A family of operators has equal-moment bound at most `‖L‖ₑ` plus the bound of the family of
differences `T - L`, for every fixed operator `L`, every coefficient law and every moment
`1 ≤ p`. -/
theorem familyBound_le_eNorm_add_familyBound_image_sub (hp : 1 ≤ p) (L : X →L[𝕜] Y) :
    familyBound ν p p S ≤ ‖L‖ₑ + familyBound ν p p ((· - L) '' S) :=
  calc familyBound ν p p S ≤ familyBound ν p p ({L} + (· - L) '' S) :=
        familyBound_mono fun T hT ↦
          Set.mem_add.2 ⟨L, rfl, T - L, Set.mem_image_of_mem _ hT, add_sub_cancel L T⟩
    _ ≤ ‖L‖ₑ + familyBound ν p p ((· - L) '' S) :=
        (familyBound_add_le hp).trans (add_le_add_left (familyBound_singleton_le L) _)

/-- Scaling every operator of a family by `c` multiplies its bound by at most `‖c‖ₑ`. -/
private theorem familyBound_smul_le (c : 𝕜) :
    familyBound ν p q (c • S) ≤ ‖c‖ₑ * familyBound ν p q S := by
  rw [familyBound_def]
  refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
  choose A hA hcA using fun i ↦ Set.mem_smul_set.1 (hT i)
  have heq : (fun i ↦ T i (x i)) = c • fun i ↦ A i (x i) := by
    ext i
    simp [← hcA i]
  rw [heq, lawNorm_smul, mul_div_assoc]
  exact mul_le_mul_right (div_le_familyBound hA x) _

/-- Scaling every operator of a family by `c` multiplies its bound by exactly `‖c‖ₑ`, for every
coefficient law and pair of moments, including `c = 0` and infinite bounds. -/
@[simp]
theorem familyBound_smul (c : 𝕜) :
    familyBound ν p q (c • S) = ‖c‖ₑ * familyBound ν p q S := by
  refine (familyBound_smul_le c).antisymm ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h := familyBound_smul_le (ν := ν) (p := p) (q := q) (S := c • S) c⁻¹
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, eNorm_inv hc] at h
  exact (ENNReal.mul_le_iff_le_inv (eNorm_ne_zero.2 hc) eNorm_ne_top).2 h

/-- The family consisting of the zero operator has bound zero, for every coefficient law and pair
of moments. -/
@[simp]
theorem familyBound_singleton_zero : familyBound ν p q ({0} : Set (X →L[𝕜] Y)) = 0 := by
  -- The zero family is its own multiple by zero.
  have h := familyBound_smul (ν := ν) (p := p) (q := q) (S := {(0 : X →L[𝕜] Y)}) (0 : 𝕜)
  rwa [Set.smul_set_singleton, smul_zero, eNorm_zero, zero_mul] at h

/-- Composing every operator of a family on the right with a fixed bounded operator `L`
multiplies its bound by at most `‖L‖ₑ`, for every coefficient law and pair of moments, including
infinite bounds. In particular a contraction does not increase the bound. -/
theorem familyBound_image_comp_right_le [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] (L : W →L[𝕜] X) :
    familyBound ν p q ((fun T ↦ T ∘L L) '' S) ≤ ‖L‖ₑ * familyBound ν p q S := by
  rw [familyBound_def]
  refine iSup_le fun k ↦ iSup_le fun F ↦ iSup_le fun hF ↦ iSup_le fun x ↦ ?_
  choose T hT hTF using hF
  obtain rfl : (fun i ↦ T i ∘L L) = F := funext hTF
  rcases eq_or_ne L 0 with rfl | hL
  · simp [← Pi.zero_def]
  have hL0 : ‖L‖ₑ ≠ 0 := by simp [hL]
  have hin : lawNorm ν q (fun i ↦ L (x i)) ≤ ‖L‖ₑ * lawNorm ν q x := by
    simpa using L.toLinearMap.lawNorm_comp_le (ν := ν) (s := q) L.le_opNorm x
  calc
    _ = ‖L‖ₑ * (lawNorm ν p (fun i ↦ T i (L (x i))) / (‖L‖ₑ * lawNorm ν q x)) := by
      rw [← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hL0 eNorm_ne_top]
      simp only [ContinuousLinearMap.comp_apply]
    _ ≤ ‖L‖ₑ * (lawNorm ν p (fun i ↦ T i (L (x i))) / lawNorm ν q fun i ↦ L (x i)) := by gcongr
    _ ≤ _ := by gcongr; exact div_le_familyBound hT _

/-- The rank-one operators `x ↦ f x • y`, with a fixed vector `y` and `f` in a family of
functionals, have bound `‖y‖ₑ` times the bound of the functionals, for every coefficient law and
pair of moments, including `y = 0` and infinite bounds. -/
@[simp]
theorem familyBound_image_smulRight [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
    (y : Y) (S : Set (StrongDual 𝕜 X)) :
    familyBound ν p q ((fun f : StrongDual 𝕜 X ↦ f.smulRight y) '' S) =
      ‖y‖ₑ * familyBound ν p q S := by
  have hratio {k : ℕ} (f : Fin k → StrongDual 𝕜 X) (x : Fin k → X) :
      lawNorm ν p (fun i ↦ (f i).smulRight y (x i)) / lawNorm ν q x =
        ‖y‖ₑ * (lawNorm ν p (fun i ↦ f i (x i)) / lawNorm ν q x) := by
    simp only [ContinuousLinearMap.smulRight_apply, lawNorm_smul_const]
    rw [mul_comm, mul_div_assoc]
  -- A tuple in the image family is the image of a tuple in `S`.
  simp only [familyBound_def, ENNReal.mul_iSup, ← Set.mem_univ_pi, ← Set.piMap_image_univ_pi,
    iSup_image, Pi.map_apply, hratio]

end NontriviallyNormedField

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {ν : Measure 𝕜} [ν.IsNegInvariant] {p q : ℝ≥0∞} {S S' : Set (X →L[𝕜] Y)}

/-- A union of two operator families has bound at most the sum of their bounds, for a σ-finite
coefficient law invariant under negation, every input moment and output moment `1 ≤ p`. -/
theorem familyBound_union_le [SigmaFinite ν] (hp : 1 ≤ p) :
    familyBound ν p q (S ∪ S') ≤ familyBound ν p q S + familyBound ν p q S' := by
  classical
  obtain rfl | ⟨A, hA⟩ := S.eq_empty_or_nonempty
  · simp
  obtain rfl | ⟨B, hB⟩ := S'.eq_empty_or_nonempty
  · simp
  rw [familyBound_def]
  refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
  -- Complete the operators from `S` and from `S'` separately to full tuples of each family,
  -- and split the output into the two blocks.
  let s : Set (Fin k) := {i | T i ∈ S}
  let T₁ : Fin k → X →L[𝕜] Y := fun i ↦ if T i ∈ S then T i else A
  let T₂ : Fin k → X →L[𝕜] Y := fun i ↦ if T i ∈ S then B else T i
  have hT₁ (i : Fin k) : T₁ i ∈ S := by
    by_cases h : T i ∈ S <;> simp [T₁, h, hA]
  have hT₂ (i : Fin k) : T₂ i ∈ S' := by
    by_cases h : T i ∈ S
    · simp [T₂, h, hB]
    · simpa [T₂, h] using (hT i).resolve_left h
  have heq : (fun i ↦ T i (x i)) =
      s.indicator (fun i ↦ T₁ i (x i)) + sᶜ.indicator fun i ↦ T₂ i (x i) := by
    ext i
    by_cases h : T i ∈ S <;> simp [s, T₁, T₂, h]
  rw [heq]
  calc
    _ ≤ (lawNorm ν p (fun i ↦ T₁ i (x i)) + lawNorm ν p fun i ↦ T₂ i (x i)) / lawNorm ν q x :=
      ENNReal.div_le_div_right ((lawNorm_add_le hp _ _).trans
        (add_le_add (lawNorm_indicator_le hp _ _) (lawNorm_indicator_le hp _ _))) _
    _ = _ := ENNReal.add_div
    _ ≤ _ := add_le_add (div_le_familyBound hT₁ x) (div_le_familyBound hT₂ x)

/-- Adding the zero operator to a family does not change its bound, for a σ-finite coefficient
law invariant under negation, every input moment and output moment `1 ≤ p`. -/
@[simp]
theorem familyBound_insert_zero [SigmaFinite ν] (hp : 1 ≤ p) (S : Set (X →L[𝕜] Y)) :
    familyBound ν p q (insert 0 S) = familyBound ν p q S := by
  refine le_antisymm ?_ (familyBound_mono (Set.subset_insert 0 S))
  simpa only [Set.insert_eq, familyBound_singleton_zero, zero_add] using
    familyBound_union_le (ν := ν) (q := q) (S := {0}) (S' := S) hp

/-- A union of operator families over any index type has bound at most the sum of their bounds,
for a σ-finite coefficient law invariant under negation, every input moment and output moment
`1 ≤ p`. Every finite test is contained in a finite subunion. -/
theorem familyBound_iUnion_le_tsum [SigmaFinite ν] (hp : 1 ≤ p) {ι : Type*}
    (F : ι → Set (X →L[𝕜] Y)) :
    familyBound ν p q (⋃ i, F i) ≤ ∑' i, familyBound ν p q (F i) := by
  classical
  rw [familyBound_def]
  refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
  choose σ hσ using fun j ↦ Set.mem_iUnion.1 (hT j)
  calc
    _ ≤ familyBound ν p q (⋃ i ∈ Finset.univ.image σ, F i) :=
      div_le_familyBound (fun j ↦ Set.mem_biUnion (by simp) (hσ j)) x
    _ ≤ ∑ i ∈ Finset.univ.image σ, familyBound ν p q (F i) :=
      Finset.apply_union_le_sum familyBound_empty (familyBound_union_le hp) _
    _ ≤ _ := sum_le_tsum _

/-- **Qualitative and uniform comparison of family bounds agree.** Let `ν` be a σ-finite
coefficient law invariant under negation, `μ` any coefficient law, and `1 ≤ p`. If every family of
operators from `X` to `Y` with finite `ν`-bound (output moment `p`, input moment `q`) has finite
`μ`-bound (output moment `r`, input moment `s`), then one finite constant compares the two bounds
for all families, and conversely. -/
theorem forall_familyBound_lt_top_iff_exists_forall_le_mul [SigmaFinite ν] {μ : Measure 𝕜}
    {r s : ℝ≥0∞} (hp : 1 ≤ p) :
    (∀ S : Set (X →L[𝕜] Y), familyBound ν p q S < ∞ → familyBound μ r s S < ∞) ↔
      ∃ C : ℝ≥0, ∀ S : Set (X →L[𝕜] Y), familyBound μ r s S ≤ C * familyBound ν p q S := by
  refine ⟨fun h ↦ ?_, fun ⟨C, hC⟩ S hS ↦
    (hC S).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hS)⟩
  -- Otherwise rescaled counterexamples with summable `ν`-bounds and unbounded `μ`-bounds have a
  -- union contradicting `h`.
  by_contra! hcon
  have hex (n : ℕ) : ∃ S : Set (X →L[𝕜] Y),
      familyBound ν p q S ≤ 2⁻¹ ^ n ∧ (2 : ℝ≥0∞) ^ n ≤ familyBound μ r s S := by
    obtain ⟨S, hS⟩ := hcon (4 ^ n)
    have hSν : familyBound ν p q S < ∞ :=
      ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_lt hS) (by simp)
    have hb := (h S hSν).ne
    have hb0 : familyBound μ r s S ≠ 0 := (zero_le.trans_lt hS).ne'
    -- Scale the `μ`-bound to be exactly `2 ^ n`.
    let c : ℝ≥0∞ := 2 ^ n / familyBound μ r s S
    have hc : c ≠ ∞ := ENNReal.div_ne_top (by finiteness) hb0
    have hcn : ‖((c.toReal : ℝ) : 𝕜)‖ₑ = c := by
      rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hc]
    refine ⟨((c.toReal : ℝ) : 𝕜) • S, ?_, ?_⟩
    · rw [familyBound_smul, hcn, ← ENNReal.inv_pow, ENNReal.le_inv_iff_mul_le]
      calc
        c * familyBound ν p q S * 2 ^ n
            = (4 ^ n * familyBound ν p q S) / familyBound μ r s S := by
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_pow]
          simp only [c, div_eq_mul_inv]
          ring
        _ ≤ 1 := ENNReal.div_le_of_le_mul (by simpa using hS.le)
    · rw [familyBound_smul, hcn, ENNReal.div_mul_cancel hb0 hb]
  choose F hFν hFμ using hex
  have hν : familyBound ν p q (⋃ n, F n) < ∞ := calc
    _ ≤ ∑' n, familyBound ν p q (F n) := familyBound_iUnion_le_tsum hp F
    _ ≤ ∑' n, (2⁻¹ : ℝ≥0∞) ^ n := tsum_le_tsum hFν
    _ < ∞ := by simp [ENNReal.tsum_geometric]
  obtain ⟨n, hn⟩ := ((ENNReal.tendsto_pow_atTop_nhds_top_iff.2 ENNReal.one_lt_two).eventually
    (lt_mem_nhds (h _ hν))).exists
  exact hn.not_ge ((hFμ n).trans (familyBound_mono (Set.subset_iUnion F n)))

/-- A finite family has equal-moment bound at most the sum of its operator norms, for a
σ-finite coefficient law invariant under negation and `1 ≤ p`. -/
theorem familyBound_finset_le_sum [SigmaFinite ν] (hp : 1 ≤ p) (s : Finset (X →L[𝕜] Y)) :
    familyBound ν p p (s : Set (X →L[𝕜] Y)) ≤ ∑ T ∈ s, ‖T‖ₑ := by
  have h := Finset.apply_union_le_sum (f := familyBound ν p p) familyBound_empty
    (familyBound_union_le hp) (s := fun T ↦ {T}) s
  rw [← Finset.set_biUnion_coe, Set.biUnion_of_singleton] at h
  exact h.trans (Finset.sum_le_sum fun T _ ↦ familyBound_singleton_le T)

/-- Every finite operator family has finite equal-moment bound, for a σ-finite coefficient law
invariant under negation and `1 ≤ p`. -/
theorem familyBound_lt_top_of_finite [SigmaFinite ν] (hp : 1 ≤ p) (hS : S.Finite) :
    familyBound ν p p S < ∞ := by
  have h := familyBound_finset_le_sum (ν := ν) hp hS.toFinset
  rw [hS.coe_toFinset] at h
  exact h.trans_lt (ENNReal.sum_lt_top.2 fun _ _ ↦ eNorm_lt_top)

end RCLike

section NontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  [SecondCountableTopology 𝕜] [NeZero (2 : 𝕜)]
  {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  {ν : Measure 𝕜} [ν.IsNegInvariant] [IsProbabilityMeasure ν] {p q r : ℝ≥0∞}
  {S : Set (X →L[𝕜] Y)}

/-- For a sign-symmetric probability coefficient law with a finite nonzero scalar moment of
order `q`, over a field in which `2 ≠ 0`, every finite test holds with the optimal constant
`familyBound ν p q S`, even when that constant is infinite. -/
theorem lawNorm_le_familyBound_mul_of_memLp (hν : MemLp id q ν) (h0 : eLpNorm id q ν ≠ 0)
    {k : ℕ} {T : Fin k → X →L[𝕜] Y} (hT : ∀ i, T i ∈ S) (x : Fin k → X) :
    lawNorm ν p (fun i ↦ T i (x i)) ≤ familyBound ν p q S * lawNorm ν q x := by
  rcases eq_or_ne (familyBound ν p q S) ∞ with hS | hS
  · rcases eq_or_ne x 0 with rfl | hx
    · simp [← Pi.zero_def]
    · rw [hS, ENNReal.top_mul ((lawNorm_eq_zero_iff h0).not.2 hx)]
      exact le_top
  · exact lawNorm_le_familyBound_mul hS hT (hν.lawNorm_ne_top x)

/-- The family of composites `A ∘ B` with `A ∈ U` and `B ∈ S` has bound at most the product of
the two bounds through an intermediate moment `r`, for a sign-symmetric probability coefficient
law with a finite nonzero scalar moment of order `r`, over a field in which `2 ≠ 0`. The input
and output moments are arbitrary, and the bounds may be infinite. -/
theorem familyBound_comp_le (hν : MemLp id r ν) (h0 : eLpNorm id r ν ≠ 0)
    (U : Set (Y →L[𝕜] Z)) (S : Set (X →L[𝕜] Y)) :
    familyBound ν p q (Set.image2 ContinuousLinearMap.comp U S) ≤
      familyBound ν p r U * familyBound ν r q S := by
  rw [familyBound_def]
  refine iSup_le fun k ↦ iSup_le fun F ↦ iSup_le fun hF ↦ iSup_le fun x ↦ ?_
  choose A hA B hB hAB using fun i ↦ Set.mem_image2.1 (hF i)
  have heq : (fun i ↦ F i (x i)) = fun i ↦ A i (B i (x i)) := by
    ext i
    simp [← hAB i]
  rw [heq]
  calc
    _ ≤ familyBound ν p r U * lawNorm ν r (fun i ↦ B i (x i)) / lawNorm ν q x :=
      ENNReal.div_le_div_right (lawNorm_le_familyBound_mul_of_memLp hν h0 hA _) _
    _ = _ := mul_div_assoc _ _ _
    _ ≤ _ := mul_le_mul_right (div_le_familyBound hB x) _

/-- At equal moments, the family of composites `A ∘ B` with `A ∈ U` and `B ∈ S` has bound at most
the product of the two bounds, for every sign-symmetric probability coefficient law over a field in
which `2 ≠ 0`. The scalar moment may vanish or be infinite, since then every bound is zero. -/
theorem familyBound_comp_le_of_moment_eq (U : Set (Y →L[𝕜] Z)) (S : Set (X →L[𝕜] Y)) :
    familyBound ν p p (Set.image2 ContinuousLinearMap.comp U S) ≤
      familyBound ν p p U * familyBound ν p p S := by
  rcases eq_or_ne (eLpNorm id p ν) 0 with h0 | h0
  · rw [familyBound_eq_zero_of_eLpNorm_eq_zero h0]
    exact zero_le
  rcases eq_or_ne (eLpNorm id p ν) ∞ with htop | htop
  · rw [familyBound_eq_zero_of_eLpNorm_eq_top htop]
    exact zero_le
  exact familyBound_comp_le (memLp_iff_eLpNorm_of_isFiniteMeasure.2 htop.lt_top) h0 U S

end NontriviallyNormedField

end TauCeti.RBounded

namespace LinearIsometry

open TauCeti.RBounded

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜]
  {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  {ν : Measure 𝕜} {p q : ℝ≥0∞}

/-- Composing every operator of a family on the left with a linear isometry preserves its bound,
for every coefficient law and pair of moments. In particular, the bound does not change when the
codomain is replaced by its completion. -/
@[simp]
theorem familyBound_image_postcomp (J : Y →ₗᵢ[𝕜] Z) (S : Set (X →L[𝕜] Y)) :
    familyBound ν p q (J.postcomp '' S) = familyBound ν p q S := by
  have hJ {k : ℕ} (T : Fin k → X →L[𝕜] Y) (x : Fin k → X) :
      lawNorm ν p (fun i ↦ J.postcomp (T i) (x i)) = lawNorm ν p fun i ↦ T i (x i) := by
    -- `J` commutes with the random sum. Since `J` is an embedding, `J.eLpNorm_comp` needs no
    -- measurability, whereas `J.lawNorm_comp` assumes that `𝕜` is second countable.
    simp only [lawNorm_def, postcomp_apply, ← J.map_smul, ← _root_.map_sum J, J.eLpNorm_comp]
  simp only [familyBound_def, ← Set.mem_univ_pi, ← Set.piMap_image_univ_pi, iSup_image,
    Pi.map_apply, hJ]

end LinearIsometry
