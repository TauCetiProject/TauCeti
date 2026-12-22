/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Congruence
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.ScaledEichler
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Finite
import TauCeti.Data.Matrix.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# The measure of the top floor at a finite place

Let `A` be a finite place with ring of integers `O` (`TauCeti.HermitianPlace.IsFinitePlace`), and
let the Gram matrix `J = splitGram ϱ T` be invertible over `O`. Suppose that the middle block has an
integral hyperbolic basis for which the coordinate at the last frame vector `z` is the coefficient
at the second vector of the first pair. This file constructs a measure on the unitary group `G` of
`J`, carried by the fixer of the basis vectors of floor below `ϱ`, whose image under `σ ↦ σ⁻¹ z` is
the quadric measure of the top floor, and which gives the group `K` of integral isometries at least
the volume of the units of `O`.

The quadric measure is the image of `dt dw dν(a)` under a chart `φ`, and the first vector of the
basis pairs with `φ(t, w, a)` to `t`. For almost all parameters `t` is a unit; then the scaled
Eichler map (`Matrix.unitaryGroupOf.scaledEichler`) along that vector is an isometry `Φ(t, w, a)`
with `Φ⁻¹ z = φ(t, w, a)`. The measure is the image of `dt dw dν(a)` under `Φ`. If `t` is a unit of
`O` and `w` and `a` are integral, `Φ(t, w, a)` lies in `K`.

## Main results

* `TauCeti.HyperbolicBasis.exists_measure_floorFixingSubgroup`: the measure of the top floor.
* `TauCeti.HermitianPlace.IsFinitePlace.quadricChart_mem`: integrality of the chart of a quadric.

## Attribution

Adapted from `New.Floors.IntegralPlace.exists_measure_floorGroup_top` and the lemmas before it in
`src/New/Spanning/Frames/StandardLevel.lean`, and from `New.measurable_topEichler` and
`New.topEichler_mem_floorGroup` in `src/Lib/SiegelWeil/OneVector/FinitePlaceDensity.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0), which
descends from https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC).
In the source the isotropic vector is a separate datum; here it is the first basis vector.
-/

public section

open MeasureTheory Matrix Measure
open scoped ENNReal

namespace TauCeti

section Measurable

variable {A n : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [ContinuousStar A] [MeasurableSpace A] [PolishSpace A] [BorelSpace A] [Fintype n] [DecidableEq n]
  {J : Matrix n n A} {u z : n → A} {τ : A}

/-- The scaled Eichler map is measurable in its target vector. -/
theorem _root_.Matrix.unitaryGroupOf.measurable_scaledEichler (hJ : J.IsHermitian) (hJu : IsUnit J)
    (hu : star u ⬝ᵥ J *ᵥ u = 0) (huz : star u ⬝ᵥ J *ᵥ z = 1) (hτ : τ + star τ = 1) :
    Measurable (unitaryGroupOf.scaledEichler hJ hJu hu huz hτ) := by
  refine (unitaryGroupOf.isClosedEmbedding_val hJu).measurableEmbedding.measurable_comp_iff.1 ?_
  refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
  have h_inv : Measurable fun e : n → A ↦ Ring.inverse (star u ⬝ᵥ J *ᵥ e) :=
    Ring.measurable_inverse.comp (by fun_prop : Continuous fun e ↦ star u ⬝ᵥ J *ᵥ e).measurable
  have h_poly : Continuous fun e : n → A ↦
      (vecMulVec ((star u ⬝ᵥ J *ᵥ e) • u) (star (e - z) ᵥ* J) -
        vecMulVec (e - z + (star (e - z) ⬝ᵥ J *ᵥ e -
          τ * (star e ⬝ᵥ J *ᵥ e - star z ⬝ᵥ J *ᵥ z)) • u) (star u ᵥ* J)) i j := by
    simp only [Matrix.sub_apply, vecMulVec_apply]
    fun_prop
  have h := (h_inv.mul h_poly.measurable).const_add ((1 : Matrix n n A) i j)
  simpa only [Function.comp_def, unitaryGroupOf.val_scaledEichler, scaledEichlerMatrix_def,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.mul_apply] using h

end Measurable

variable {A : Type*} [CommRing A] [StarRing A] {ϱ : ℕ} {κ ι : Type*} [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {m : ℕ}

/-- If the coordinates of `u`, `z` and `e` of floor below `ϱ` vanish, the scaled Eichler map fixes
the basis vectors of floor below `ϱ`. -/
theorem scaledEichler_mem_floorFixingSubgroup {u z e : BesselIndex ϱ κ → A} {τ : A}
    (hJ : (splitGram ϱ T).IsHermitian) (hJu : IsUnit (splitGram ϱ T))
    (hu : star u ⬝ᵥ splitGram ϱ T *ᵥ u = 0) (huz : star u ⬝ᵥ splitGram ϱ T *ᵥ z = 1)
    (hτ : τ + star τ = 1) (hu0 : ∀ i, besselFloor i < ϱ → u i = 0)
    (hz0 : ∀ i, besselFloor i < ϱ → z i = 0) (he0 : ∀ i, besselFloor i < ϱ → e i = 0) :
    unitaryGroupOf.scaledEichler hJ hJu hu huz hτ e ∈ floorFixingSubgroup ϱ T ϱ := by
  have h_row {w : BesselIndex ϱ κ → A} (hw : ∀ i, besselFloor i < ϱ → w i = 0)
      (j : BesselIndex ϱ κ) (hj : besselFloor j < ϱ) : (star w ᵥ* splitGram ϱ T) j = 0 := by
    rcases j with a | (j | j) | a
    · simp [vecMul, dotProduct, splitGram, Fintype.sum_sum_type, Matrix.one_apply,
        hw (.inr (.inr a)) (by simp)]
    · simp at hj
    · simp at hj
    · simp [vecMul, dotProduct, splitGram, Fintype.sum_sum_type, Matrix.one_apply,
        hw (.inl a) (by simp)]
  refine (mem_floorFixingSubgroup ϱ T).2 fun i j hj ↦ ?_
  rw [unitaryGroupOf.val_scaledEichler, scaledEichlerMatrix_def, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, vecMulVec_apply, h_row hu0 j hj,
    h_row (w := e - z) (fun i hi ↦ by simp [he0 i hi, hz0 i hi]) j hj]
  simp

variable [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [MeasureSpace A]
  [ContinuousStar A] [PolishSpace A] [BorelSpace A] {P : HermitianPlace A} {O : Subring A}

omit [ContinuousStar A] [PolishSpace A] [BorelSpace A] in
/-- At a finite place, the chart of the quadric `h(v, v) = δ⁻¹β` is integral at integral parameters
whose first coordinate is a unit of `O`, for an integral form and an integral `β`. -/
theorem HermitianPlace.IsFinitePlace.quadricChart_mem (hP : P.IsFinitePlace O)
    {J : Matrix ι ι A} (hJ : J ∈ O.matrix) {β : skewAdjoint A} (hβ : (β : A) ∈ O)
    {p : A × (ι → A) × skewAdjoint A} (ht : p.1 ∈ O) (ht' : Ring.inverse p.1 ∈ O)
    (hw : ∀ i, p.2.1 i ∈ O) (ha : (p.2.2 : A) ∈ O) (i : SplitIndex 1 ι) :
    P.quadricChart J β p i ∈ O := by
  rcases i with i | i | i
  · rw [quadricChart_inl, Ring.inverse_star]
    exact O.add_mem (O.mul_mem (O.mul_mem (hP.star_mem _ ht') hP.τ_mem)
      (O.sub_mem (O.mul_mem hP.δ_inv_mem hβ)
        (star_dotProduct_mulVec_mem hP.star_mem (Subring.mem_matrix.1 hJ) hw hw)))
      (O.mul_mem ht ha)
  · simpa using hw i
  · simpa using ht

omit [LocallyCompactSpace A] [MeasureSpace A] [IsTopologicalRing A] [TopologicalSpace A]
  [ContinuousStar A] [PolishSpace A] [BorelSpace A] in
/-- The scaled Eichler map lies in the group `K` of integral isometries when the Gram matrix is
invertible over `O`, the data are integral and `h(u, e)` is a unit of `O`. -/
theorem scaledEichler_mem_besselCongruenceSubgroup {u z e : BesselIndex ϱ κ → A} {τ : A}
    (hO : ∀ x ∈ O, star x ∈ O) (hJ : splitGram ϱ T ∈ O.matrix)
    (hJ' : ∃ V ∈ O.matrix, splitGram ϱ T * V = 1) (hJh : (splitGram ϱ T).IsHermitian)
    (hJu : IsUnit (splitGram ϱ T)) (hu : star u ⬝ᵥ splitGram ϱ T *ᵥ u = 0)
    (huz : star u ⬝ᵥ splitGram ϱ T *ᵥ z = 1) (hτ : τ + star τ = 1) (hτO : τ ∈ O)
    (huO : ∀ i, u i ∈ O) (hzO : ∀ i, z i ∈ O) (heO : ∀ i, e i ∈ O)
    (hc : Ring.inverse (star u ⬝ᵥ splitGram ϱ T *ᵥ e) ∈ O) :
    unitaryGroupOf.scaledEichler hJh hJu hu huz hτ e ∈ besselCongruenceSubgroup ϱ T O 1 := by
  refine mem_besselCongruenceSubgroup_one_of_mem_matrix hO hJ hJ' ?_
  rw [unitaryGroupOf.val_scaledEichler]
  exact scaledEichlerMatrix_mem_matrix hO hJ hτO huO hzO heO hc

omit [ContinuousStar A] [PolishSpace A] [BorelSpace A] in
/-- The point `v` of the quadric of floor `b` with parameters `p` has `h(v, v) = δ⁻¹ β`, when the
first coordinate of `p` is a unit. -/
theorem HyperbolicBasis.star_floorBasis_mulVec_quadricChart (B : HyperbolicBasis T ι m) (b : ℕ)
    (β : skewAdjoint A) {p : A × (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m → A) × skewAdjoint A}
    (hp : IsUnit p.1) :
    star (B.floorBasis ϱ b *ᵥ P.quadricChart (hyperbolicGram _ (1 : Matrix ι ι A)) β p) ⬝ᵥ
      splitGram ϱ T *ᵥ
        (B.floorBasis ϱ b *ᵥ P.quadricChart (hyperbolicGram _ (1 : Matrix ι ι A)) β p) =
      ↑P.δ⁻¹ * β := by
  rw [← P.star_quadricChart_dotProduct_splitGram_mulVec β
    (isHermitian_hyperbolicGram isHermitian_one) hp, ← B.gram_floorBasis b]
  simp only [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_assoc]

omit [ContinuousStar A] [PolishSpace A] [BorelSpace A] in
/-- At a finite place, the point of the quadric of floor `b` with integral parameters, the first of
them a unit of `O`, is integral, for an integral hyperbolic basis and an integral `β`. -/
theorem HyperbolicBasis.floorBasis_mulVec_quadricChart_mem (hP : P.IsFinitePlace O)
    (B : HyperbolicBasis T ι m) (hB : ∀ i j, B.basisMatrix i j ∈ O) (b : ℕ) {β : skewAdjoint A}
    (hβ : (β : A) ∈ O) {p : A × (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m → A) × skewAdjoint A}
    (ht : p.1 ∈ O) (ht' : Ring.inverse p.1 ∈ O) (hw : ∀ i, p.2.1 i ∈ O) (ha : (p.2.2 : A) ∈ O)
    (i : BesselIndex ϱ κ) :
    (B.floorBasis ϱ b *ᵥ P.quadricChart (hyperbolicGram _ (1 : Matrix ι ι A)) β p) i ∈ O :=
  O.sum_mem fun j _ ↦ O.mul_mem (B.floorBasis_mem hB b i j)
    (hP.quadricChart_mem (hyperbolicGram_mem_matrix (one_mem _)) hβ ht ht' hw ha j)

section TopFloorIsometry

variable (P) (hT : T.IsHermitian) (B : HyperbolicBasis T ι m)
  (hz : B.basisMatrix (.inr ()) = Pi.single (.inr (.inr 0)) 1) (hJu : IsUnit (splitGram ϱ T))

/-- The point with parameters `p` of the quadric of the top floor through the last frame vector
`z`. -/
private noncomputable def topFloorPoint
    (p : A × (FloorPairs ϱ ϱ m ⊕ ι ⊕ FloorPairs ϱ ϱ m → A) × skewAdjoint A) :
    BesselIndex ϱ κ → A :=
  B.floorBasis ϱ ϱ *ᵥ P.quadricChart (hyperbolicGram _ (1 : Matrix ι ι A))
    (P.frameSkew hT (Fin.last ϱ)) p

/-- The scaled Eichler map along the first basis vector that carries `topFloorPoint P hT B p` to
the last frame vector `z`. -/
private noncomputable def topFloorIsometry
    (p : A × (FloorPairs ϱ ϱ m ⊕ ι ⊕ FloorPairs ϱ ϱ m → A) × skewAdjoint A) :
    unitaryGroupOf (splitGram ϱ T) :=
  unitaryGroupOf.scaledEichler (z := Pi.single (besselFrame (Fin.last ϱ)) 1)
    (isHermitian_hyperbolicGram hT) hJu
    ((B.star_middleVector_dotProduct_splitGram_mulVec hz _).trans
      (B.middleVector_besselFrame_last hz))
    ((B.star_middleVector_dotProduct_splitGram_mulVec hz _).trans (Pi.single_eq_same _ _))
    P.τ_add_star (topFloorPoint P hT B p)

private theorem measurable_topFloorIsometry :
    Measurable (topFloorIsometry P hT B hz hJu) := by
  refine (unitaryGroupOf.measurable_scaledEichler _ _ _ _ _).comp ?_
  exact (by fun_prop : Continuous fun x ↦ B.floorBasis ϱ ϱ *ᵥ x).measurable.comp
    (P.measurable_quadricChart _ _)

omit [ContinuousStar A] [PolishSpace A] [BorelSpace A] in
private theorem topFloorIsometry_mem_floorFixingSubgroup
    (p : A × (FloorPairs ϱ ϱ m ⊕ ι ⊕ FloorPairs ϱ ϱ m → A) × skewAdjoint A) :
    topFloorIsometry P hT B hz hJu p ∈ floorFixingSubgroup ϱ T ϱ := by
  refine scaledEichler_mem_floorFixingSubgroup _ _ _ _ _ ?_ ?_ ?_
  · rintro (a | (i | i) | a) hi <;> simp_all
  · rintro (a | (i | i) | a) hi <;> simp_all [BesselIndex.z]
  · exact fun i hi ↦ B.floorBasis_mulVec_apply_eq_zero le_rfl _
      ((splitFloor_lt_iff_besselFloor_lt le_rfl i).2 hi)

omit [ContinuousStar A] [PolishSpace A] [BorelSpace A] in
/-- The pairing of the first basis vector with a point of the quadric is the first parameter. -/
private theorem star_middleVector_dotProduct_topFloorPoint
    (p : A × (FloorPairs ϱ ϱ m ⊕ ι ⊕ FloorPairs ϱ ϱ m → A) × skewAdjoint A) :
    star (B.middleVector (ϱ := ϱ) (.inl 0)) ⬝ᵥ splitGram ϱ T *ᵥ topFloorPoint P hT B p = p.1 :=
  (B.star_middleVector_dotProduct_floorBasis_mulVec ϱ _).trans (P.quadricChart_inr_inr _ _ p 0)

omit [ContinuousStar A] [PolishSpace A] [BorelSpace A] in
/-- If the first parameter is a unit, the inverse of the isometry carries `z` to the point of the
quadric. -/
private theorem frameOrbitPoint_topFloorIsometry
    {p : A × (FloorPairs ϱ ϱ m ⊕ ι ⊕ FloorPairs ϱ ϱ m → A) × skewAdjoint A} (hp : IsUnit p.1) :
    frameOrbitPoint (Fin.last ϱ) (topFloorIsometry P hT B hz hJu p) = topFloorPoint P hT B p := by
  refine (frameOrbitPoint_def _ _).trans (unitaryGroupOf.inv_scaledEichler_mulVec _ _ _ _ _ ?_ ?_)
  · exact (B.star_floorBasis_mulVec_quadricChart ϱ _ hp).trans (by simp)
  · rwa [star_middleVector_dotProduct_topFloorPoint]

omit [ContinuousStar A] [PolishSpace A] [BorelSpace A] in
/-- At integral parameters, the first of them a unit of `O`, the isometry is integral. -/
private theorem topFloorIsometry_mem_besselCongruenceSubgroup (hP : P.IsFinitePlace O)
    (hB : ∀ i j, B.basisMatrix i j ∈ O) (hJ : splitGram ϱ T ∈ O.matrix)
    (hJ' : ∃ V ∈ O.matrix, splitGram ϱ T * V = 1) (t : Oˣ)
    {w : FloorPairs ϱ ϱ m ⊕ ι ⊕ FloorPairs ϱ ϱ m → A} (hw : ∀ i, w i ∈ O) {a : skewAdjoint A}
    (ha : (a : A) ∈ O) : topFloorIsometry P hT B hz hJu (((t : O) : A), w, a) ∈
      besselCongruenceSubgroup ϱ T O 1 := by
  have ht_inv : Ring.inverse ((t : O) : A) ∈ O := by
    have h : Ring.inverse ((t : O) : A) = ((↑t⁻¹ : O) : A) :=
      Ring.inverse_unit (Units.map O.subtype.toMonoidHom t)
    exact h ▸ (↑t⁻¹ : O).property
  have hβ : (P.frameSkew hT (Fin.last ϱ) : A) ∈ O := by
    rw [P.coe_frameSkew hT (Fin.last ϱ)]
    exact O.mul_mem hP.δ_mem (Subring.mem_matrix.1 hJ _ _)
  refine scaledEichler_mem_besselCongruenceSubgroup hP.star_mem hJ hJ' _ _ _ _ _ hP.τ_mem ?_ ?_
    (B.floorBasis_mulVec_quadricChart_mem hP hB ϱ hβ (t : O).property ht_inv hw ha) ?_
  · rintro (i | i | i) <;> simp [hB]
  · intro i
    rw [Pi.single_apply]
    split_ifs
    exacts [O.one_mem, O.zero_mem]
  · rwa [star_middleVector_dotProduct_topFloorPoint]

end TopFloorIsometry

/-- **The measure of the top floor at a finite place.** Let `B` be an integral hyperbolic basis of
the middle block for which the coordinate at `z` is the coefficient at the second vector of the
first pair, and let the Gram matrix be invertible over `O`. There is an s-finite measure on the
unitary group, carried by the fixer of the basis vectors of floor below `ϱ`, whose image under
`σ ↦ σ⁻¹ z` is the quadric measure of the top floor, and which gives the group of integral
isometries at least the volume of the units of `O`. -/
theorem HyperbolicBasis.exists_measure_floorFixingSubgroup (hP : P.IsFinitePlace O)
    (hT : T.IsHermitian) (B : HyperbolicBasis T ι m) (hB : ∀ i j, B.basisMatrix i j ∈ O)
    (hz : B.basisMatrix (.inr ()) = Pi.single (.inr (.inr 0)) 1)
    (hJ : splitGram ϱ T ∈ O.matrix) (hJ' : ∃ V ∈ O.matrix, splitGram ϱ T * V = 1) :
    ∃ θ : Measure (unitaryGroupOf (splitGram ϱ T)), SFinite θ ∧
      (∀ᵐ σ ∂θ, σ ∈ floorFixingSubgroup ϱ T ϱ) ∧
      θ.map (frameOrbitPoint (Fin.last ϱ)) =
        B.floorQuadricMeasure P ϱ ϱ (P.frameSkew hT (Fin.last ϱ)) ∧
      volume {a : A | ∃ u : Oˣ, ((u : O) : A) = a} ≤
        θ (besselCongruenceSubgroup ϱ T O 1) := by
  have := P.isAddHaarMeasure_volume
  have hJu : IsUnit (splitGram ϱ T) := hJ'.elim fun V hV ↦ IsUnit.of_mul_eq_one V hV.2
  let Φ := topFloorIsometry P hT B hz hJu
  have hΦ : Measurable Φ := measurable_topFloorIsometry P hT B hz hJu
  refine ⟨((volume : Measure A).prod ((volume : Measure _).prod P.ν)).map Φ, inferInstance, ?_, ?_,
    ?_⟩
  · exact (ae_map_iff hΦ.aemeasurable (measurableSet_floorFixingSubgroup T ϱ)).2
      (.of_forall (topFloorIsometry_mem_floorFixingSubgroup P hT B hz hJu))
  · rw [Measure.map_map (measurable_frameOrbitPoint _) hΦ, floorQuadricMeasure_def,
      P.quadricMeasure_def, Measure.map_map (by fun_prop) (P.measurable_quadricChart _ _)]
    -- the first coordinate is almost always a unit
    exact Measure.map_congr ((Measure.quasiMeasurePreserving_fst.ae P.ae_isUnit).mono
      fun p hp ↦ frameOrbitPoint_topFloorIsometry P hT B hz hJu hp)
  · have h_sub : {a : A | ∃ u : Oˣ, ((u : O) : A) = a} ×ˢ
        ((Set.univ.pi fun _ ↦ (O : Set A)) ×ˢ {a : skewAdjoint A | (a : A) ∈ O}) ⊆
          Φ ⁻¹' besselCongruenceSubgroup ϱ T O 1 := by
      rintro ⟨_, w, a⟩ ⟨⟨t, rfl⟩, hw, ha⟩
      exact topFloorIsometry_mem_besselCongruenceSubgroup P hT B hz hJu hP hB hJ hJ' t
        (fun i ↦ hw i trivial) ha
    refine le_trans ?_ (le_map_apply hΦ.aemeasurable _)
    refine le_trans (le_of_eq ?_) (measure_mono h_sub)
    rw [Measure.prod_prod, Measure.prod_prod, volume_pi_pi, hP.ν_setOf_mem]
    simp [hP.volume_eq_one]

end TauCeti
