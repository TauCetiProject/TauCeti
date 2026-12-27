/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Basic
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative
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
  unfold rationalIso
  rw [mk_iso]
  exact NatIso.naturality_2 (genericFiberOnOpenIso I.support.compl).symm g.hom

/-- Enlarging the allowed poles leaves the rational isomorphism unchanged. -/
@[simp] theorem rationalIso_enlarge {J : X.IdealSheafData} [Nonempty J.support.compl]
    (h : J.support.compl ≤ I.support.compl) (E : RelativeDifferenceConnection σ I) :
    ((enlarge σ h).obj E).rationalIso = E.rationalIso := by
  apply Iso.ext
  dsimp only [rationalIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom]
  rw [enlarge_obj_iso, enlargeIso_hom_eq_restrictOpenHom]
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
  map_injective h := hom_ext (congrArg (RationalDifferenceConnection.forgetBundle σ).map h)

instance : (toRational σ I).Full where
  map_surjective {E F} f := by
    refine ⟨homMk f.hom.hom ((rationalIso_comm_iff E F _).mp ?_), ?_⟩
    · have h := RationalDifferenceConnection.comm f
      rw [toRational_obj_connectionIso, toRational_obj_connectionIso] at h
      exact h
    · exact (RationalDifferenceConnection.forgetBundle σ).map_injective rfl

end RelativeDifferenceConnection

end

end TauCeti.AlgebraicGeometry
