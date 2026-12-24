/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.LocalLattice

/-!
# Modifying a rational difference connection

A rational change of bundle transports the connection by the gauge formula.
Two changes give the same regular model up to a unique isomorphism inducing the
prescribed comparison exactly when their lattices in the original generic fiber agree.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X]

namespace RationalDifferenceConnection

open FiniteLocallyFreeSheaf

variable {σ : X ≅ X} (E : RationalDifferenceConnection σ)
    {F H : FiniteLocallyFreeSheaf X}
    (g : (genericFiber X).obj E.bundle ≅ (genericFiber X).obj F)

/-- Modify the underlying bundle by a rational isomorphism, transporting
the connection by the gauge formula `(σ* g) A g⁻¹`. -/
@[expose] def modify : RationalDifferenceConnection σ :=
  mk F (g.symm ≪≫ E.connectionIso ≪≫ pullbackGenericIso σ.hom g)

@[simp] theorem modify_bundle : (E.modify g).bundle = F := rfl

theorem modify_connectionIso :
    (E.modify g).connectionIso = g.symm ≪≫ E.connectionIso ≪≫ pullbackGenericIso σ.hom g :=
  mk_connectionIso _ _

/-- The modifying map is a rational horizontal isomorphism. -/
def modifyIso : (toWithRationalHom σ).obj E ≅ (toWithRationalHom σ).obj (E.modify g) :=
  WithRationalHom.isoMk g (by
    change E.connectionIso.hom.hom ≫ pullbackGenericMap σ.hom g.hom =
      g.hom.hom ≫ (E.modify g).connectionIso.hom.hom
    rw [modify_connectionIso]
    simp)

@[simp] theorem modify_refl : E.modify (Iso.refl _) = E := by
  change mk E.bundle _ = E
  conv_rhs => rw [← mk_bundle_connectionIso E]
  apply congrArg (mk E.bundle)
  apply Iso.ext
  apply ObjectProperty.hom_ext
  simp

theorem modify_trans (h : (genericFiber X).obj F ≅ (genericFiber X).obj H) :
    (E.modify g).modify h = E.modify (g ≪≫ h) := by
  change mk H (h.symm ≪≫ (E.modify g).connectionIso ≪≫ pullbackGenericIso σ.hom h) = _
  rw [modify_connectionIso]
  apply congrArg (mk H)
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv]
  apply ObjectProperty.hom_ext
  simp [pullbackGenericMap_comp]

@[simp] theorem modify_symm : (E.modify g).modify g.symm = E := by
  rw [modify_trans, Iso.self_symm_id, modify_refl]

@[simp] theorem fiberMap_modifyIso_hom :
    WithRationalHom.fiberMap (E.modifyIso g).hom = g.hom :=
  WithRationalHom.fiberMap_isoMk_hom _ _

@[simp] theorem fiberMap_modifyIso_inv :
    WithRationalHom.fiberMap (E.modifyIso g).inv = g.inv :=
  WithRationalHom.fiberMap_isoMk_inv _ _

/-- The modified lattice, expressed in the original generic fiber. -/
def modifiedLattice (x : X) :
    Submodule (X.stalkSubring x) ((genericFiber X).obj E.bundle).obj :=
  (F.localLattice x).map (g.inv.hom.hom.restrictScalars (X.stalkSubring x))

/-- The rational comparison extends uniquely exactly when the two modifications
prescribe the same lattices inside the original generic fiber. -/
theorem existsUnique_toWithRationalHom_mapIso_eq_iff_modifiedLattice_eq
    (h : (genericFiber X).obj E.bundle ≅ (genericFiber X).obj H) :
    (∃! φ : E.modify g ≅ E.modify h,
      (toWithRationalHom σ).mapIso φ = (E.modifyIso g).symm ≪≫ E.modifyIso h) ↔
      ∀ x : X, E.modifiedLattice g x = E.modifiedLattice h x := by
  rw [existsUnique_toWithRationalHom_mapIso_eq_iff_forall_point]
  refine forall_congr' fun x ↦ ?_
  simp only [Iso.trans_hom, Iso.symm_hom, WithRationalHom.fiberMap_comp,
    fiberMap_modifyIso_inv, fiberMap_modifyIso_hom, modify_bundle, modifiedLattice]
  have hi : Function.Injective (h.inv.hom.hom.restrictScalars (X.stalkSubring x)) :=
    ((finiteProjectiveModules _).ι.mapIso h.symm).toLinearEquiv.injective
  change (F.localLattice x).map
    ((g.inv ≫ h.hom).hom.hom.restrictScalars (X.stalkSubring x)) = H.localLattice x ↔ _
  refine (Submodule.map_injective_of_injective hi).eq_iff.symm.trans ?_
  rw [← Submodule.map_comp]
  have e : (g.inv ≫ h.hom) ≫ h.inv = g.inv := by simp
  exact iff_of_eq (congrArg (fun f ↦ (F.localLattice x).map
    (f.hom.hom.restrictScalars (X.stalkSubring x)) = _) e)

/-- Changes supported on disjoint sets commute up to the unique regular isomorphism
inducing the rational comparison. The hypotheses describe the two orders of replacement
in the fixed generic fiber, for any choices of bundles realizing those replacements. -/
theorem existsUnique_toWithRationalHom_mapIso_eq_of_disjoint
    (h : (genericFiber X).obj E.bundle ≅ (genericFiber X).obj H)
    {S T : Set X} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)] (hd : Disjoint S T)
    (L M : ∀ x : X, Submodule (X.stalkSubring x) ((genericFiber X).obj E.bundle).obj)
    (hg : ∀ x, E.modifiedLattice g x =
      if x ∈ T then M x else if x ∈ S then L x else E.bundle.localLattice x)
    (hh : ∀ x, E.modifiedLattice h x =
      if x ∈ S then L x else if x ∈ T then M x else E.bundle.localLattice x) :
    ∃! φ : E.modify g ≅ E.modify h,
      (toWithRationalHom σ).mapIso φ = (E.modifyIso g).symm ≪≫ E.modifyIso h := by
  apply (E.existsUnique_toWithRationalHom_mapIso_eq_iff_modifiedLattice_eq g h).mpr
  intro x
  rw [hg, hh]
  by_cases hx : x ∈ S
  · simp [hx, Set.disjoint_left.mp hd hx]
  · simp [hx]

end RationalDifferenceConnection

end

end TauCeti.AlgebraicGeometry
