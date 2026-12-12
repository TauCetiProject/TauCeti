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

variable {X Y Z S : Scheme.{u}}

private theorem finrank_fiber_of_isPullback {a : Z ⟶ X} {f : X ⟶ S}
    {b : Z ⟶ Y} {g : Y ⟶ S} [IsFinite f] (h : IsPullback a b f g) (y : Y) :
    (b.fiberToSpecResidueField y).finrank (IsLocalRing.closedPoint (Y.residueField y)) =
      (f.fiberToSpecResidueField (g y)).finrank
        (IsLocalRing.closedPoint (S.residueField (g y))) := by
  have h' := isPullback_fiberToSpecResidueField_of_isPullback h y
  have hflat : Flat (f.fiberToSpecResidueField (g y)) :=
    inferInstanceAs (Flat (pullback.snd f (S.fromSpecResidueField (g y))))
  exact (@Scheme.Hom.finrank_of_isPullback _ _ _ _ _ _ _ _ h' hflat
    (inferInstanceAs (IsFinite (pullback.snd f (S.fromSpecResidueField (g y))))) _).trans
      (congrArg _ (Subsingleton.elim _ _))

private theorem finrank_fiber_SpecMap_algebraMap (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] [Module.Finite R A] (p : PrimeSpectrum R)
    (y : Spec ((Spec (.of R)).residueField p)) :
    ((Spec.map (CommRingCat.ofHom (algebraMap R A))).fiberToSpecResidueField p).finrank y =
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber A) := by
  let e := Spec.fiberToSpecResidueFieldIso R A p
  let g := Spec.map (CommRingCat.ofHom (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber A)))
  have : IsFinite g := (IsFinite.SpecMap_iff _).mpr
    (RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite _ _))
  have : IsIso e.hom.left := inferInstance
  have : IsIso e.hom.right := inferInstance
  have h := Scheme.Hom.finrank_of_isPullback e.hom.left _ g e.hom.right
    (IsPullback.of_horiz_isIso ⟨e.hom.w⟩) y
  let x : PrimeSpectrum p.asIdeal.ResidueField := e.hom.right y
  exact h.trans ((Scheme.Hom.finrank_SpecMap_algebraMap _ _ x).trans
    (congrFun (Module.rankAtStalk_eq_finrank_of_free (M := p.asIdeal.Fiber A)) x))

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
    exact finrank_fiber_of_isPullback (IsPullback.of_hasPullback f v) y
  obtain ⟨R, rfl⟩ := hY
  wlog hX : ∃ A, X = Spec A generalizing X with H
  · have : IsAffine X := isAffine_of_isAffineHom f
    have hpb : IsPullback X.isoSpec.inv (X.isoSpec.inv ≫ f) f (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by simp⟩
    have : Flat (X.isoSpec.inv ≫ f) := H _ (by
      convert h using 1
      funext y
      exact finrank_fiber_of_isPullback hpb y)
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
    funext fun y ↦ finrank_fiber_SpecMap_algebraMap R A y _
  exact heq ▸ h

end AlgebraicGeometry
