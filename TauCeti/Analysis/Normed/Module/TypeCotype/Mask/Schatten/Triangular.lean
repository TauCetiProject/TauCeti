/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Mask.Schatten
import Mathlib.Analysis.Normed.Ring.Finite
import TauCeti.Analysis.Matrix.Schatten.Holder
import TauCeti.Analysis.Matrix.Schatten.Transference
import TauCeti.Probability.RandomSums.Norm.Double.Rotation

/-!
# The triangular truncation constant of the Schatten classes

Let `S_p = S_p(E, F)` be the Schatten class of exponent `1 ≤ p ≤ ∞` between two Hilbert spaces,
where `S_∞` is the class of compact operators, and let `Δ` be its triangular truncation constant
`TauCeti.TypeCotype.maskConst S_p .lower ν s` for a coefficient law `ν` and a moment `s`.

* For `1 < p < ∞` with conjugate exponent `q` and every σ-finite law `ν` invariant under the
  scalars of norm one, `Δ ≤ (π / 2)⁴ · 2 (2 max(p, q) - 1)` at the moment `s = p`, for all Hilbert
  spaces (`TauCeti.TypeCotype.maskConst_schattenClass_lower_le`). The same bound holds for real
  signs, viewed as scalars in `ℝ` or `ℂ`
  (`TauCeti.TypeCotype.maskConst_schattenClass_lower_map_ofReal_rademacherMeasure_le`).
* For `1 < p < ∞` and such a law, `Δ < ∞` at every moment `0 < s < ∞`
  (`TauCeti.TypeCotype.maskConst_schattenClass_lower_lt_top`).
* If `E` and `F` are infinite-dimensional and `ν` is a unit probability law, then `Δ < ∞` at a
  moment `0 < s < ∞` exactly for `1 < p < ∞`
  (`TauCeti.TypeCotype.maskConst_schattenClass_lower_lt_top_iff`).

For infinite-dimensional spaces, a unit probability law and the moment two, the class `S_p` with
`p ≠ 2` in `(1, ∞)` thus has `Δ < ∞`, but infinite full mask constant by
`TauCeti.TypeCotype.maskConst_schattenClass_full_lt_top_iff`.

## Proof

The double random sum of an array of operators has operator coefficients, so the bound for
triangular truncation of scalar matrices does not apply directly. It is transferred with the
characters of a finite cyclic group. For complex matrices,
`TauCeti.SchattenMatrix.sum_norm_sum_ite_rpow_le` bounds the average over the rotations by these
characters, and rotating rows and columns costs an absolute factor in the double random norm with
real signs (`MeasureTheory.Measure.doubleNorm_rademacherMeasure_le_of_sum_rpow_le`). The embedding
of real into complex matrices gives real scalars. The bound passes to all Hilbert spaces since
finite arrays in `S_p(E, F)` are limits of arrays of matrices
(`TauCeti.TypeCotype.maskConst_schattenClass_le_of_forall_euclideanSpace`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.5.6, pp. 135–136, and 7.5.10–7.5.14, pp. 137–140.
-/

public section

open MeasureTheory MeasureTheory.Measure Matrix
open TauCeti.Probability
open scoped ENNReal Real

namespace TauCeti.TypeCotype

/-! ### The bound for matrices -/

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {p q : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem maskConst_schattenMatrix_lower_le [p.HolderConjugate q] (hp : 1 < p)
    (hp' : p ≠ ∞) : maskConst (SchattenMatrix ℂ n p) .lower rademacherMeasure p ≤
      .ofReal (π / 2) ^ 4 * .ofReal (2 * (2 * max p.toReal q.toReal - 1)) := by
  rw [maskConst_lower_eq]
  refine iSup₂_le fun k x ↦ ENNReal.div_le_of_le_mul ?_
  obtain ⟨y, rfl⟩ : ∃ y : Fin k × Fin k → Matrix n n ℂ,
      (fun ij ↦ SchattenMatrix.ofMatrix ℂ n p (y ij)) = x :=
    ⟨fun ij ↦ (SchattenMatrix.ofMatrix ℂ n p).symm (x ij), by simp⟩
  have h1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp.le
  have : NeZero (4 * (k + 1)) := ⟨by omega⟩
  refine doubleNorm_rademacherMeasure_le_of_sum_rpow_le (T := ZMod (4 * (k + 1))) hp.le hp'
    (by linarith [le_max_left p.toReal q.toReal])
    (α := fun (t : ZMod (4 * (k + 1))) (i : Fin k) ↦
      ZMod.stdAddChar (-(((i : ℕ) : ZMod (4 * (k + 1))) * t)))
    (β := fun (t : ZMod (4 * (k + 1))) (j : Fin k) ↦
      ZMod.stdAddChar (((j : ℕ) : ZMod (4 * (k + 1))) * t))
    (fun _ _ ↦ AddChar.norm_apply _ _) (fun _ _ ↦ AddChar.norm_apply _ _) fun a b _ _ ↦ ?_
  have h := SchattenMatrix.sum_norm_sum_ite_rpow_le (q := q) hp hp' (k.le_succ)
    fun ij ↦ ((a ij.1 * b ij.2 : ℝ) : ℂ) • y ij
  simp only [_root_.map_sum, map_smul, apply_ite (SchattenMatrix.ofMatrix ℂ n p), map_zero] at h
  simpa only [Complex.coe_smul, smul_ite, smul_zero] using h

end Matrix

/-! ### The bound for Hilbert spaces -/

variable {𝕜 : Type*} [RCLike 𝕜] {p q s : ℝ≥0∞} [Fact (1 ≤ p)] {ν : Measure 𝕜}
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **Triangular truncation in the Schatten classes for real signs.** Let `1 < p < ∞` with conjugate
exponent `q`. For real signs, viewed as scalars in `𝕜 = ℝ` or `ℂ`, and the moment `p`, the
triangular truncation constant of the Schatten class `S_p` between two Hilbert spaces over `𝕜` is at
most `(π / 2)⁴ · 2 (2 max(p, q) - 1)`. For `𝕜 = ℂ` this law is not invariant under all scalars of
norm one, so it is not covered by `TauCeti.TypeCotype.maskConst_schattenClass_lower_le`. -/
theorem maskConst_schattenClass_lower_map_ofReal_rademacherMeasure_le [p.HolderConjugate q]
    (hp : 1 < p) (hp' : p ≠ ∞) :
    maskConst (SchattenClass 𝕜 p E F) .lower (rademacherMeasure.map (RCLike.ofReal : ℝ → 𝕜)) p ≤
      .ofReal (π / 2) ^ 4 * .ofReal (2 * (2 * max p.toReal q.toReal - 1)) := by
  have hν : MemLp id p (rademacherMeasure.map (RCLike.ofReal : ℝ → 𝕜)) :=
    .of_bound aestronglyMeasurable_id 1
      (ae_norm_eq_one_map_ofReal_rademacherMeasure.mono fun _ hz ↦ hz.le)
  refine maskConst_schattenClass_le_of_forall_euclideanSpace hν fun n ↦ ?_
  refine le_trans ?_ (maskConst_schattenMatrix_lower_le (n := Fin n) (q := q) hp hp')
  -- Matrices over `𝕜` embed isometrically into complex matrices.
  let f : SchattenClass 𝕜 p (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin n)) →+
      SchattenMatrix ℂ (Fin n) p :=
    AddMonoidHom.mk' (fun X ↦ .ofMatrix ℂ (Fin n) p
      ((toEuclideanCLM (𝕜 := 𝕜)).symm X.toContinuousLinearMap).toComplex) fun X Y ↦ by
        rw [OperatorGauge.Carrier.toContinuousLinearMap_add, map_add, toComplex_add, map_add]
  refine f.maskConst_lower_map_ofReal_le_of_isometry (fun X ↦ ?_) rademacherMeasure p
  simp only [f, AddMonoidHom.mk'_apply]
  rw [norm_schattenMatrixOfMatrix_toComplex, ← norm_toSchattenClass]
  exact congrArg _ (OperatorGauge.Carrier.toContinuousLinearMap_injective (by simp))

variable [SigmaFinite ν]

/-- **Triangular truncation of double random sums in the Schatten classes.** Let `1 < p < ∞` with
conjugate exponent `q`, and let the coefficient law be σ-finite and invariant under the scalars of
norm one, for instance a unit probability law or a standard Gaussian law. At the moment `p`, the
triangular truncation constant of the Schatten class `S_p` between two Hilbert spaces is at most
`(π / 2)⁴ · 2 (2 max(p, q) - 1)`. -/
theorem maskConst_schattenClass_lower_le [p.HolderConjugate q] (hν : SymmetricLaw 𝕜 id ν)
    (hp : 1 < p) (hp' : p ≠ ∞) :
    maskConst (SchattenClass 𝕜 p E F) .lower ν p ≤
      .ofReal (π / 2) ^ 4 * .ofReal (2 * (2 * max p.toReal q.toReal - 1)) :=
  (maskConst_le_maskConst_of_symmetricLaw hν ae_norm_eq_one_map_ofReal_rademacherMeasure).trans
    (maskConst_schattenClass_lower_map_ofReal_rademacherMeasure_le hp hp')

/-- For `1 < p < ∞`, a σ-finite coefficient law invariant under the scalars of norm one and every
positive finite moment, the triangular truncation constant of the Schatten class `S_p` between two
Hilbert spaces is finite. -/
theorem maskConst_schattenClass_lower_lt_top (hν : SymmetricLaw 𝕜 id ν) (hp : 1 < p) (hp' : p ≠ ∞)
    (hs : s ≠ 0) (hs' : s ≠ ∞) : maskConst (SchattenClass 𝕜 p E F) .lower ν s < ∞ := by
  have hη := maskConst_schattenClass_lower_map_ofReal_rademacherMeasure_le (𝕜 := 𝕜) (E := E)
    (F := F) (q := p.conjExponent) hp hp'
  -- For real signs, finiteness does not depend on the moment.
  have h := maskConst_lower_map_ofReal_rademacherMeasure_lt_top_iff (𝕜 := 𝕜)
    (E := SchattenClass 𝕜 p E F) (ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp')
    (ENNReal.toReal_pos hs hs')
  rw [ENNReal.ofReal_toReal hp', ENNReal.ofReal_toReal hs'] at h
  exact (maskConst_le_maskConst_of_symmetricLaw hν
    ae_norm_eq_one_map_ofReal_rademacherMeasure).trans_lt (h.1 (hη.trans_lt (by finiteness)))

omit [SigmaFinite ν] in
/-- **Triangular truncation on the Schatten scale.** For a unit probability law and every positive
finite moment, the triangular truncation constant of the Schatten class `S_p` between
infinite-dimensional Hilbert spaces, `1 ≤ p ≤ ∞`, is finite exactly for `1 < p < ∞`. -/
theorem maskConst_schattenClass_lower_lt_top_iff [IsProbabilityMeasure ν]
    (hE : ¬FiniteDimensional 𝕜 E) (hF : ¬FiniteDimensional 𝕜 F) (hν : IsUnitLaw ν) (hs : s ≠ 0)
    (hs' : s ≠ ∞) : maskConst (SchattenClass 𝕜 p E F) .lower ν s < ∞ ↔ 1 < p ∧ p < ∞ := by
  have := hν.symmetricLaw.isNegInvariant
  refine ⟨fun h ↦ ?_, fun h ↦
    maskConst_schattenClass_lower_lt_top hν.symmetricLaw h.1 h.2.ne hs hs'⟩
  refine ⟨(Fact.out : 1 ≤ p).lt_of_ne fun hp ↦ ?_, lt_top_iff_ne_top.2 fun hp ↦ ?_⟩
  · exact h.ne (maskConst_schattenClass_lower_eq_top hE hF hν.ae_norm_eq_one hs (.inl hp.symm))
  · exact h.ne (maskConst_schattenClass_lower_eq_top hE hF hν.ae_norm_eq_one hs (.inr hp))

end TauCeti.TypeCotype
