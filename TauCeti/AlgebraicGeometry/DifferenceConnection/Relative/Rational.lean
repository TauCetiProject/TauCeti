/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Basic
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.GenericFiber.Open
import TauCeti.CategoryTheory.Functor.Basic

/-!
# Relative difference connections as rational connections

On an integral scheme a connection defined on a nonempty pole complement induces a
rational connection on the same bundle. Its generic isomorphism is unchanged by
enlarging the allowed poles. Faithfulness of evaluation at the generic point of the
ambient scheme identifies the two horizontal equations on bundle maps, so
`RelativeDifferenceConnection.toRational` is fully faithful for regular horizontal maps.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X]

open FiniteLocallyFreeSheaf

namespace RelativeDifferenceConnection

section Endomorphism

variable {σ : X ⟶ X} {I : X.IdealSheafData} [Nonempty I.support.compl]

/-- View the structure isomorphism on the complement of the pole divisor as a rational
isomorphism. The complement need not be invariant under the shift. -/
def rationalIso (E : RelativeDifferenceConnection σ I) :
    (genericFiber X).obj E.sheaf ≅
      (genericFiber X).obj ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf) :=
  let c := genericFiberOnOpenIso I.support.compl
  (c.app E.sheaf).symm ≪≫ (genericFiberOnOpen I.support.compl).mapIso E.iso ≪≫
    c.app ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf)

theorem rationalIso_hom (E : RelativeDifferenceConnection σ I) :
    E.rationalIso.hom =
      (genericFiberOnOpenIso I.support.compl).inv.app E.sheaf ≫
        (genericFiberOnOpen I.support.compl).map E.iso.hom ≫
        (genericFiberOnOpenIso I.support.compl).hom.app
          ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf) := (rfl)

theorem rationalIso_inv (E : RelativeDifferenceConnection σ I) :
    E.rationalIso.inv =
      ((genericFiberOnOpenIso I.support.compl).inv.app
        ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf) ≫
        (genericFiberOnOpen I.support.compl).map E.iso.inv) ≫
        (genericFiberOnOpenIso I.support.compl).hom.app E.sheaf := (rfl)

/-- A regular bundle map is horizontal on the complement of the divisor exactly when it
is horizontal at the generic point. -/
theorem rationalIso_comm_iff (E F : RelativeDifferenceConnection σ I)
    (f : E.sheaf ⟶ F.sheaf) :
    (genericFiber X).map f ≫ F.rationalIso.hom =
        E.rationalIso.hom ≫ (genericFiber X).map ((FiniteLocallyFreeSheaf.pullback σ).map f) ↔
      E.iso.hom ≫ (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
          ((FiniteLocallyFreeSheaf.pullback σ).map f) =
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map f ≫ F.iso.hom := by
  let c := genericFiberOnOpenIso I.support.compl
  rw [eq_comm, ← (genericFiberOnOpen I.support.compl).map_injective.eq_iff,
    Functor.map_comp, Functor.map_comp]
  rw [rationalIso_hom, rationalIso_hom]
  -- The whiskered comparison evaluates at the pullback of each bundle.
  exact NatIso.naturality_conj_iff c.symm
    (Functor.isoWhiskerLeft (FiniteLocallyFreeSheaf.pullback σ) c)
    ((genericFiberOnOpen _).map E.iso.hom) ((genericFiberOnOpen _).map F.iso.hom) f

/-- For a structure isomorphism defined everywhere, the comparison just takes its
generic fiber, independently of the allowed poles. -/
@[simp] theorem rationalIso_mk_mapIso (E : FiniteLocallyFreeSheaf X)
    (g : E ≅ (FiniteLocallyFreeSheaf.pullback σ).obj E) :
    (mk (σ := σ) (I := I) E
      ((FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).mapIso g)).rationalIso =
      (genericFiber X).mapIso g := by
  apply Iso.ext
  rw [rationalIso_hom, mk_iso, Functor.mapIso_hom]
  -- The comparison for the inverse natural isomorphism exchanges its components.
  exact NatIso.naturality_2 (genericFiberOnOpenIso I.support.compl).symm g.hom

/-- Enlarging the allowed poles leaves the rational isomorphism unchanged. -/
@[simp] theorem rationalIso_enlarge {J : X.IdealSheafData} [Nonempty J.support.compl]
    (h : J.support.compl ≤ I.support.compl) (E : RelativeDifferenceConnection σ I) :
    ((enlarge σ h).obj E).rationalIso = E.rationalIso := by
  apply Iso.ext
  rw [rationalIso_hom, rationalIso_hom, enlarge_obj_iso, enlargeIso_hom_eq_restrictOpenHom]
  -- Enlargement retains the same underlying bundle.
  exact genericFiberOnOpen_restrictOpenHom h E.iso.hom

end Endomorphism

variable (σ : X ≅ X) (I : X.IdealSheafData) [Nonempty I.support.compl]

/-- Pass from a connection defined off the poles to a rational connection, keeping
the underlying bundle and regular horizontal maps. -/
-- The underlying bundles must reduce in the statements about connection isomorphisms.
@[expose]
def toRational : RelativeDifferenceConnection σ.hom I ⥤ RationalDifferenceConnection σ where
  obj E := RationalDifferenceConnection.mk E.sheaf E.rationalIso
  map {E F} f := ObjectProperty.homMk
    ⟨f.hom.hom, (rationalIso_comm_iff E F _).mpr (comm f)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem toRational_obj_bundle (E : RelativeDifferenceConnection σ.hom I) :
    ((toRational σ I).obj E).bundle = E.sheaf := rfl

@[simp] theorem toRational_obj_connectionIso (E : RelativeDifferenceConnection σ.hom I) :
    ((toRational σ I).obj E).connectionIso = E.rationalIso :=
  RationalDifferenceConnection.mk_connectionIso _ _

@[simp] theorem toRational_map_hom_hom {E F : RelativeDifferenceConnection σ.hom I} (f : E ⟶ F) :
    ((toRational σ I).map f).hom.hom = f.hom.hom := rfl

instance : (toRational σ I).Faithful where
  map_injective h := by
    have hh := congrArg (RationalDifferenceConnection.forgetBundle σ).map h
    simp only [RationalDifferenceConnection.forgetBundle_map, toRational_map_hom_hom] at hh
    exact hom_ext hh

instance : (toRational σ I).Full where
  map_surjective {E F} f := by
    refine ⟨homMk f.hom.hom ((rationalIso_comm_iff E F _).mp ?_), ?_⟩
    · have h := RationalDifferenceConnection.comm f
      rw [toRational_obj_connectionIso, toRational_obj_connectionIso,
        RationalDifferenceConnection.forgetBundle_map] at h
      exact h
    · apply (RationalDifferenceConnection.forgetBundle σ).map_injective
      rw [RationalDifferenceConnection.forgetBundle_map, toRational_map_hom_hom]
      -- The map of rational bundles is a map E.sheaf ⟶ F.sheaf after unfolding toRational.
      erw [homMk_hom_hom, RationalDifferenceConnection.forgetBundle_map]

/-- Passing to the generic point commutes with enlarging the allowed poles. -/
def enlargeToRationalIso {J : X.IdealSheafData} [Nonempty J.support.compl]
    (h : J.support.compl ≤ I.support.compl) :
    enlarge σ.hom h ⋙ toRational σ J ≅ toRational σ I :=
  NatIso.ofComponents (fun E ↦ RationalDifferenceConnection.isoMk (Iso.refl E.sheaf) (by
    simp only [Functor.comp_obj, toRational_obj_connectionIso,
      rationalIso_enlarge, Iso.refl_hom]
    -- Both rational objects have E.sheaf as their bundle.
    change (genericFiber X).map (𝟙 E.sheaf) ≫ E.rationalIso.hom =
      E.rationalIso.hom ≫ (genericFiber X).map
        ((FiniteLocallyFreeSheaf.pullback σ.hom).map (𝟙 E.sheaf))
    simp)) (by
    intro E F f
    apply (RationalDifferenceConnection.forgetBundle σ).map_injective
    rw [Functor.map_comp, Functor.map_comp]
    simp only [↓RationalDifferenceConnection.forgetBundle_map, Functor.comp_map,
      toRational_map_hom_hom, enlarge_map_hom]
    -- The bundle of the enlarged rational object reduces to the original sheaf only
    -- after unfolding both toRational and enlarge, which ordinary rw does not do.
    erw [RationalDifferenceConnection.isoMk_hom_hom_hom,
      RationalDifferenceConnection.isoMk_hom_hom_hom, Iso.refl_hom, Iso.refl_hom,
      Category.id_comp, Category.comp_id])

@[simp] theorem enlargeToRationalIso_hom_app_hom_hom
    {J : X.IdealSheafData} [Nonempty J.support.compl]
    (h : J.support.compl ≤ I.support.compl) (E : RelativeDifferenceConnection σ.hom I) :
    ((enlargeToRationalIso σ I h).hom.app E).hom.hom = 𝟙 E.sheaf := by
  simp only [enlargeToRationalIso, NatIso.ofComponents_hom_app]
  -- Unfolding toRational and enlarge identifies both bundles with E.sheaf.
  exact RationalDifferenceConnection.isoMk_hom_hom_hom
    (E := (toRational σ J).obj ((enlarge σ.hom h).obj E)) (F := (toRational σ I).obj E)
    (Iso.refl E.sheaf) _

@[simp] theorem enlargeToRationalIso_inv_app_hom_hom
    {J : X.IdealSheafData} [Nonempty J.support.compl]
    (h : J.support.compl ≤ I.support.compl) (E : RelativeDifferenceConnection σ.hom I) :
    ((enlargeToRationalIso σ I h).inv.app E).hom.hom = 𝟙 E.sheaf := by
  simp only [enlargeToRationalIso, NatIso.ofComponents_inv_app]
  -- Unfolding toRational and enlarge identifies both bundles with E.sheaf.
  exact RationalDifferenceConnection.isoMk_inv_hom_hom
    (E := (toRational σ J).obj ((enlarge σ.hom h).obj E)) (F := (toRational σ I).obj E)
    (Iso.refl E.sheaf) _

end RelativeDifferenceConnection

end

end TauCeti.AlgebraicGeometry
