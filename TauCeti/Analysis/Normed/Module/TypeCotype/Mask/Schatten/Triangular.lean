/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Mask.Schatten
import Mathlib.Analysis.Normed.Ring.Finite
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.OfFinrankEq
import TauCeti.Analysis.Matrix.Schatten.Holder
import TauCeti.Analysis.Matrix.Schatten.Transference
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Density
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.Probability.RandomSums.FiniteSpace
import TauCeti.Probability.RandomSums.Norm.Double.Rotation

/-!
# The triangular truncation constant of the Schatten classes

Let `S_p = S_p(E, F)` be the Schatten class of exponent `1 ≤ p ≤ ∞` between two Hilbert spaces,
where `S_∞` is the class of compact operators, and let `Δ` be its triangular truncation constant
`TauCeti.TypeCotype.maskConst S_p .lower ν s` for a coefficient law `ν` and a moment `s`.

* For `1 < p < ∞` with conjugate exponent `q` and every law `ν` invariant under the scalars of norm
  one, `Δ ≤ (π / 2)⁴ · 2 (2 max(p, q) - 1)` at the moment `s = p`, for all Hilbert spaces
  (`TauCeti.TypeCotype.maskConst_schattenClass_lower_le`).
* For `1 < p < ∞` and such a law, `Δ < ∞` at every moment `0 < s < ∞`
  (`TauCeti.TypeCotype.maskConst_schattenClass_lower_lt_top`).
* If `E` and `F` are infinite-dimensional and `ν` is a unit probability law, then `Δ < ∞` at a
  moment `0 < s < ∞` exactly for `1 < p < ∞`
  (`TauCeti.TypeCotype.maskConst_schattenClass_lower_lt_top_iff`).

For infinite-dimensional spaces and `p ≠ 2` in `(1, ∞)`, the class `S_p` thus has `Δ < ∞`, but
infinite full mask constant by `TauCeti.TypeCotype.maskConst_schattenClass_full_lt_top_iff`.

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

/-! ### Reduction to operators between Euclidean spaces -/

section Reduction

variable {𝕜 : Type*} [RCLike 𝕜] {p s : ℝ≥0∞} [Fact (1 ≤ p)] {ν : Measure 𝕜}
  [IsProbabilityMeasure ν] [ν.IsNegInvariant] {M : Mask}
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- For a sign-symmetric unimodular probability law and a moment at least one, a bound for a mask
constant of the Schatten classes of operators on Euclidean spaces, uniform in the dimension, holds
for the Schatten class of any two Hilbert spaces. -/
theorem maskConst_schattenClass_le_of_forall_euclideanSpace (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hs : 1 ≤ s)
    {C : ℝ≥0∞} (h : ∀ n : ℕ, maskConst
      (SchattenClass 𝕜 p (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin n))) M ν s ≤ C) :
    maskConst (SchattenClass 𝕜 p E F) M ν s ≤ C := by
  -- Embed operators between Euclidean spaces of different dimensions into a square class.
  have hrect (m n : ℕ) : maskConst
      (SchattenClass 𝕜 p (EuclideanSpace 𝕜 (Fin m)) (EuclideanSpace 𝕜 (Fin n))) M ν s ≤ C := by
    have hiso {l : ℕ} (hl : l ≤ max m n) :
        Nonempty (EuclideanSpace 𝕜 (Fin l) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin (max m n))) :=
      nonempty_linearIsometry_of_finrank_le_rank <| by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
        exact_mod_cast hl
    obtain ⟨W⟩ := hiso (le_max_left m n)
    obtain ⟨U⟩ := hiso (le_max_right m n)
    exact (maskConst_schattenClass_le_of_linearIsometry W U).trans (h _)
  rcases eq_or_ne C ∞ with rfl | hC
  · exact le_top
  refine maskConst_le_of_forall fun k X a ha ↦ ?_
  -- The arrays that satisfy the bound form a closed set.
  have hclosed : IsClosed {X : Fin k × Fin k → SchattenClass 𝕜 p E F |
      doubleNorm ν s (a • X) ≤ C * doubleNorm ν s X} := by
    have : Fact (1 ≤ s) := ⟨hs⟩
    have hcont : Continuous fun X : Fin k × Fin k → SchattenClass 𝕜 p E F ↦ doubleNorm ν s X :=
      (MemLp.of_bound aestronglyMeasurable_id 1 (hν.mono fun _ hz ↦ hz.le)).continuous_doubleNorm
    exact isClosed_le (hcont.comp (continuous_const_smul a))
      ((ENNReal.continuous_const_mul hC).comp hcont)
  refine hclosed.closure_subset_iff.2 ?_ (SchattenClass.dense_setOf_exists_schattenClassMap p X)
  rintro _ ⟨m, n, V, W, Y, rfl⟩
  have hsmul : (a • fun ij ↦ V.schattenClassMap W (Y ij)) =
      fun ij ↦ V.schattenClassMap W ((a • Y) ij) := by
    funext ij
    rw [Pi.smul_apply', Pi.smul_apply', map_smul]
  rw [Set.mem_ofPred_eq, hsmul, LinearIsometry.doubleNorm_comp, LinearIsometry.doubleNorm_comp]
  exact (maskConst_le_iff hν).1 (hrect m n) k Y a ha

end Reduction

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
    (fun _ _ ↦ AddChar.norm_apply _ _) (fun _ _ ↦ AddChar.norm_apply _ _) fun a b ↦ ?_
  have h := SchattenMatrix.sum_norm_sum_ite_rpow_le (q := q) hp hp' (k.le_succ)
    fun ij ↦ ((a ij.1 * b ij.2 : ℝ) : ℂ) • y ij
  simp only [_root_.map_sum, map_smul, apply_ite (SchattenMatrix.ofMatrix ℂ n p), map_zero] at h
  simpa only [Complex.coe_smul, smul_ite, smul_zero] using h

end Matrix

/-! ### Real signs as scalars -/

section RealSigns

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {r s : ℝ≥0∞}

/-- A real-linear isometry into a complex space bounds the triangular truncation constant for real
signs, viewed as scalars in `𝕜`. -/
private theorem maskConst_lower_map_ofReal_le_of_isometry {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] (f : X →+ Y) (hf : ∀ v, ‖f v‖ = ‖v‖)
    (hsmul : ∀ (c : ℝ) v, f ((c : 𝕜) • v) = (c : ℂ) • f v) :
    maskConst X .lower (rademacherMeasure.map (RCLike.ofReal : ℝ → 𝕜)) s ≤
      maskConst Y .lower rademacherMeasure s := by
  let _ := NormedSpace.restrictScalars ℝ 𝕜 X
  let _ := IsScalarTower.restrictScalars ℝ 𝕜 X
  let g : X →ₗ[ℝ] Y :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun c v ↦ by
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), hsmul, Complex.coe_smul, RingHom.id_apply] }
  have hg (v : X) : ‖g v‖ = ‖v‖ := hf v
  rw [maskConst_lower_map_ofReal]
  simpa using maskConst_le_of_distortion (M := .lower) (ν := rademacherMeasure) (s := s) g
    (b := 1) (D := 1) one_pos (fun v ↦ by simp [hg]) (fun v ↦ by simp [hg])

/-- For real signs, viewed as scalars in `𝕜`, finiteness of the triangular truncation constant
does not depend on the positive finite moment. -/
private theorem maskConst_lower_map_ofReal_lt_top (hr : r ≠ 0) (hr' : r ≠ ∞) (hs : s ≠ 0)
    (hs' : s ≠ ∞)
    (h : maskConst X .lower (rademacherMeasure.map (RCLike.ofReal : ℝ → 𝕜)) r < ∞) :
    maskConst X .lower (rademacherMeasure.map (RCLike.ofReal : ℝ → 𝕜)) s < ∞ := by
  let _ := NormedSpace.restrictScalars ℝ 𝕜 X
  let _ := IsScalarTower.restrictScalars ℝ 𝕜 X
  rw [maskConst_lower_map_ofReal, ← ENNReal.ofReal_toReal hr'] at h
  rw [maskConst_lower_map_ofReal, ← ENNReal.ofReal_toReal hs']
  exact (maskConst_rademacherMeasure_lt_top_iff (ENNReal.toReal_pos hr hr')
    (ENNReal.toReal_pos hs hs')).1 h

end RealSigns

/-! ### The bound for Hilbert spaces -/

variable {𝕜 : Type*} [RCLike 𝕜] {p q s : ℝ≥0∞} [Fact (1 ≤ p)] {ν : Measure 𝕜}
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The bound for real signs, viewed as scalars in `𝕜`. -/
private theorem maskConst_schattenClass_lower_map_ofReal_le [p.HolderConjugate q] (hp : 1 < p)
    (hp' : p ≠ ∞) :
    maskConst (SchattenClass 𝕜 p E F) .lower (rademacherMeasure.map (RCLike.ofReal : ℝ → 𝕜)) p ≤
      .ofReal (π / 2) ^ 4 * .ofReal (2 * (2 * max p.toReal q.toReal - 1)) := by
  have : (rademacherMeasure.map (RCLike.ofReal : ℝ → 𝕜)).IsNegInvariant :=
    Measure.isNegInvariant_map rademacherMeasure (f := RCLike.ofRealCLM (K := 𝕜)) (by fun_prop)
  refine maskConst_schattenClass_le_of_forall_euclideanSpace
    ae_norm_eq_one_map_ofReal_rademacherMeasure hp.le fun n ↦ ?_
  refine le_trans ?_ (maskConst_schattenMatrix_lower_le (n := Fin n) (q := q) hp hp')
  -- Matrices over `𝕜` embed isometrically into complex matrices.
  let f : SchattenClass 𝕜 p (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin n)) →+
      SchattenMatrix ℂ (Fin n) p :=
    AddMonoidHom.mk' (fun X ↦ .ofMatrix ℂ (Fin n) p
      ((toEuclideanCLM (𝕜 := 𝕜)).symm X.toContinuousLinearMap).toComplex) fun X Y ↦ by
        rw [OperatorGauge.Carrier.toContinuousLinearMap_add, map_add, toComplex_add, map_add]
  refine maskConst_lower_map_ofReal_le_of_isometry f (fun X ↦ ?_) fun c X ↦ ?_
  · refine (SchattenMatrix.norm_ofMatrix_toComplex _).trans ?_
    rw [← norm_toSchattenClass]
    exact congrArg _ (OperatorGauge.Carrier.toContinuousLinearMap_injective (by simp))
  · simp only [f, AddMonoidHom.mk'_apply]
    rw [OperatorGauge.Carrier.toContinuousLinearMap_smul, map_smul,
      ← RCLike.real_smul_eq_coe_smul (K := 𝕜), toComplex_smul, map_smul]

variable [SigmaFinite ν]

/-- **Triangular truncation of double random sums in the Schatten classes.** Let `1 < p < ∞` with
conjugate exponent `q`, and let the coefficient law be σ-finite and invariant under the scalars of
norm one, for instance a unit law or a standard Gaussian law. At the moment `p`, the triangular
truncation constant of the Schatten class `S_p` between two Hilbert spaces is at most
`(π / 2)⁴ · 2 (2 max(p, q) - 1)`. -/
theorem maskConst_schattenClass_lower_le [p.HolderConjugate q] (hν : SymmetricLaw 𝕜 id ν)
    (hp : 1 < p) (hp' : p ≠ ∞) :
    maskConst (SchattenClass 𝕜 p E F) .lower ν p ≤
      .ofReal (π / 2) ^ 4 * .ofReal (2 * (2 * max p.toReal q.toReal - 1)) :=
  (maskConst_le_maskConst_of_symmetricLaw hν ae_norm_eq_one_map_ofReal_rademacherMeasure).trans
    (maskConst_schattenClass_lower_map_ofReal_le hp hp')

/-- For `1 < p < ∞`, a σ-finite coefficient law invariant under the scalars of norm one and every
positive finite moment, the triangular truncation constant of the Schatten class `S_p` between two
Hilbert spaces is finite. -/
theorem maskConst_schattenClass_lower_lt_top (hν : SymmetricLaw 𝕜 id ν) (hp : 1 < p) (hp' : p ≠ ∞)
    (hs : s ≠ 0) (hs' : s ≠ ∞) : maskConst (SchattenClass 𝕜 p E F) .lower ν s < ∞ := by
  have hη := maskConst_schattenClass_lower_map_ofReal_le (𝕜 := 𝕜) (E := E) (F := F)
    (q := p.conjExponent) hp hp'
  -- For real signs, finiteness does not depend on the moment.
  exact (maskConst_le_maskConst_of_symmetricLaw hν
    ae_norm_eq_one_map_ofReal_rademacherMeasure).trans_lt <|
      maskConst_lower_map_ofReal_lt_top (zero_lt_one.trans hp).ne' hp' hs hs'
        (hη.trans_lt (by finiteness))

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
