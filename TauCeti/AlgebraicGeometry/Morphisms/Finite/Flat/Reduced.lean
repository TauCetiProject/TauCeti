/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.RingTheory.Flat.Reduced.Basic

/-!
# Flatness of finite morphisms over reduced schemes

A finite morphism to a reduced scheme is flat if the lengths of its residue-field fibres
are locally constant.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

/-- A finite morphism to a reduced scheme is flat when its residue-field fibre lengths
are locally constant. -/
theorem Scheme.Hom.flat_of_isLocallyConstant_finrank_fiber (f : X ⟶ Y) [IsFinite f] [IsReduced Y]
    (h : IsLocallyConstant fun y : Y ↦
      (f.fiberToSpecResidueField y).finrank (IsLocalRing.closedPoint (Y.residueField y))) :
    Flat f := by
  have : IsZariskiLocalAtTarget @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Flat.{u} (Q := @RingHom.Flat)
  wlog hY : ∃ R, Y = Spec R generalizing X Y with H
  · rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @Flat.{u}) Y.affineCover]
    intro i
    let v := Y.affineCover.f i
    have : IsReduced (Y.affineCover.X i) := isReduced_of_isOpenImmersion v
    apply H (pullback.snd f v) _ ⟨_, rfl⟩
    convert h.comp_continuous v.continuous using 1
    funext y
    exact (IsPullback.of_hasPullback f v).finrank_fiberToSpecResidueField y
  obtain ⟨R, rfl⟩ := hY
  wlog hX : ∃ A, X = Spec A generalizing X with H
  · have : IsAffine X := isAffine_of_isAffineHom f
    have hpb : IsPullback X.isoSpec.inv (X.isoSpec.inv ≫ f) f (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by simp⟩
    have : Flat (X.isoSpec.inv ≫ f) := H _ (by
      convert h using 1
      funext y
      exact hpb.finrank_fiberToSpecResidueField y)
      ⟨_, rfl⟩
    rw [← X.isoSpec.hom_inv_id_assoc f]
    infer_instance
  obtain ⟨A, rfl⟩ := hX
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  let : Algebra R A := φ.hom.toAlgebra
  have : _root_.IsReduced R := (affine_isReduced_iff R).mp inferInstance
  have : Module.Finite R A := RingHom.finite_algebraMap.mp
    ((IsFinite.SpecMap_iff _).mp inferInstance)
  rw [Flat.SpecMap_iff, ← RingHom.algebraMap_toAlgebra φ.hom, RingHom.flat_algebraMap_iff]
  apply Module.flat_of_isLocallyConstant_finrank_fiber
  have heq : (fun y : Spec R ↦
      ((Spec.map φ).fiberToSpecResidueField y).finrank
        (IsLocalRing.closedPoint ((Spec R).residueField y))) =
      (fun p : PrimeSpectrum R ↦ Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber A)) :=
    funext fun y ↦ Scheme.Hom.finrank_fiberToSpecResidueField_SpecMap_algebraMap R A y _
  exact heq ▸ h

end AlgebraicGeometry
