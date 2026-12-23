/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Congruence
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Finite
import TauCeti.Analysis.Matrix.UnitaryGroup.ScaledEichler
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.ScaledEichler
import TauCeti.MeasureTheory.Measure.HermitianPlace.Quadric.Finite
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# The measure of the top floor at a finite place

Let `A` be a finite place with ring of integers `O` (`TauCeti.HermitianPlace.IsFinitePlace`), and
let the Gram matrix `J = splitGram ϱ T` be integral. Suppose that the middle block has an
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
* `TauCeti.HyperbolicBasis.floorBasis_mulVec_quadricChart_mem`: integrality of the points of the
  quadric of a floor.

## Attribution

Adapted from `New.Floors.IntegralPlace.exists_measure_floorGroup_top` and the lemmas before it in
`src/New/Spanning/Frames/StandardLevel.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0), which
descends from https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC).
In the source the isotropic vector is a separate datum; here it is the first basis vector.
-/

public section

open MeasureTheory Matrix Measure
open scoped ENNReal

namespace TauCeti

variable {A : Type*} [CommRing A] [StarRing A] {ϱ : ℕ} {κ ι : Type*} [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {m : ℕ}
  [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [MeasureSpace A]
  [ContinuousStar A] [PolishSpace A] [BorelSpace A] {P : HermitianPlace A} {O : Subring A}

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
  · exact (B.star_floorBasis_mulVec_quadricChart_dotProduct_splitGram_mulVec P ϱ _ _
      hp).trans (by simp)
  · rwa [star_middleVector_dotProduct_topFloorPoint]

omit [ContinuousStar A] [PolishSpace A] [BorelSpace A] in
/-- At integral parameters, the first of them a unit of `O`, the isometry is integral. -/
private theorem topFloorIsometry_mem_besselCongruenceSubgroup (hP : P.IsFinitePlace O)
    (hB : ∀ i j, B.basisMatrix i j ∈ O) (hJ : splitGram ϱ T ∈ O.matrix) (t : Oˣ)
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
  refine scaledEichler_mem_besselCongruenceSubgroup hP.star_mem hJ _ _ _ _ _ hP.τ_mem ?_ ?_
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
first pair, and let the Gram matrix be integral. There is an s-finite measure on the
unitary group, carried by the fixer of the basis vectors of floor below `ϱ`, whose image under
`σ ↦ σ⁻¹ z` is the quadric measure of the top floor, and which gives the group of integral
isometries at least the volume of the units of `O`. -/
theorem HyperbolicBasis.exists_measure_floorFixingSubgroup (hP : P.IsFinitePlace O)
    (hT : T.IsHermitian) (B : HyperbolicBasis T ι m) (hB : ∀ i j, B.basisMatrix i j ∈ O)
    (hz : B.basisMatrix (.inr ()) = Pi.single (.inr (.inr 0)) 1)
    (hJ : splitGram ϱ T ∈ O.matrix) :
    ∃ θ : Measure (unitaryGroupOf (splitGram ϱ T)), SFinite θ ∧
      (∀ᵐ σ ∂θ, σ ∈ floorFixingSubgroup ϱ T ϱ) ∧
      θ.map (frameOrbitPoint (Fin.last ϱ)) =
        B.floorQuadricMeasure P ϱ ϱ (P.frameSkew hT (Fin.last ϱ)) ∧
      volume {a : A | ∃ u : Oˣ, ((u : O) : A) = a} ≤
        θ (besselCongruenceSubgroup ϱ T O 1) := by
  have := P.isAddHaarMeasure_volume
  have hJu : IsUnit (splitGram ϱ T) := isUnit_splitGram ϱ B.isUnit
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
      exact topFloorIsometry_mem_besselCongruenceSubgroup P hT B hz hJu hP hB hJ t
        (fun i ↦ hw i trivial) ha
    refine le_trans ?_ (le_map_apply hΦ.aemeasurable _)
    refine le_trans (le_of_eq ?_) (measure_mono h_sub)
    rw [Measure.prod_prod, Measure.prod_prod, volume_pi_pi, hP.ν_setOf_mem]
    simp [hP.volume_eq_one]

end TauCeti
