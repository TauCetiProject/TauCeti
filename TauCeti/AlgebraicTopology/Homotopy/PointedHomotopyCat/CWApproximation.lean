/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.WeakEquivalence
import Mathlib.CategoryTheory.Localization.Adjunction
import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Sigma
import TauCeti.CategoryTheory.Functor.KanExtension.Adjunction
import TauCeti.Topology.Homotopy.Extension.Basepoint
import TauCeti.Topology.Homotopy.Extension.CWComplex
import TauCeti.Topology.PathComponent

/-!
# Pointed CW approximation

Every based space `V` receives a weak homotopy equivalence `q : QV → V` from a pointed CW complex, a
Hausdorff CW complex based at a `0`-cell
(`TauCeti.BasedTopologicalSpace.exists_isPointedCW_isWeakHomotopyEquivalence`). It is obtained from
the CW approximation of the underlying space, whose map sends some `0`-cell into the path component
of the basepoint, by moving the image of that `0`-cell to the basepoint of `V` with the homotopy
extension property.

Composition with `q` is a bijection `[K, QV]_* → [K, V]_*` for every pointed CW complex `K`. So the
pointed homotopy category of pointed CW complexes is coreflective in the pointed homotopy category
of all based spaces, and pointed CW approximation is the coreflection
`TauCeti.PointedHomotopyCat.cwApproximation`, with counit `q`. This contains the usual statements:

* `QV` is unique up to a unique pointed homotopy class of pointed homotopy equivalences compatible
  with the maps to `V` (`TauCeti.PointedCWHomotopyCat.existsUnique_iso_comp_eq`);
* `Q` is functorial, and `q` is natural, on pointed homotopy classes;
* `Q` sends a based map to a pointed homotopy equivalence exactly when it is a weak homotopy
  equivalence (`TauCeti.PointedHomotopyCat.isIso_cwApproximation_map_iff`), and it is the
  localization of the pointed homotopy category at the weak homotopy equivalences.

Consequently every functor `F` on the pointed homotopy category has a left derived functor with
respect to the weak homotopy equivalences, computed by the **derived model** `V ↦ F(QV)`
(`TauCeti.PointedHomotopyCat.derivedModel`,
`TauCeti.PointedHomotopyCat.isLeftDerivedFunctor_derivedModelCounit`). It depends only on the weak
homotopy type of `V` (`TauCeti.PointedHomotopyCat.isIso_derivedModel_map`), and it is `F(V)` when
`V` is a pointed CW complex (`TauCeti.PointedHomotopyCat.isIso_derivedModelCounit_app`). For
instance the derived reduced suspension, James reduced product and loop space of the suspension of
`V` are the derived models of `TauCeti.PointedHomotopyCat.reducedSuspension`,
`TauCeti.PointedHomotopyCat.jamesReducedProduct` and
`TauCeti.PointedHomotopyCat.reducedSuspension ⋙ TauCeti.PointedHomotopyCat.mooreLoopSpace`.

## Main definitions

* `TauCeti.PointedHomotopyCat.cwApproximation`: pointed CW approximation, as a functor from the
  pointed homotopy category to that of pointed CW complexes.
* `TauCeti.PointedHomotopyCat.cwApproximationAdjunction`: it is right adjoint to the inclusion.
* `TauCeti.PointedHomotopyCat.derivedModel`: the derived model `V ↦ F(QV)` of a functor.

## Main results

* `TauCeti.BasedTopologicalSpace.exists_isPointedCW_isWeakHomotopyEquivalence`: existence of pointed
  CW approximations.
* `TauCeti.PointedCWHomotopyCat.existsUnique_iso_comp_eq`: uniqueness.
* `TauCeti.PointedHomotopyCat.isLeftDerivedFunctor_derivedModelCounit`: derived models are left
  derived functors.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.1,
  Propositions 4.13, 4.18 and 4.22.
-/

public section

noncomputable section

universe u

open CategoryTheory Set Topology Topology.RelCWComplex

namespace TauCeti

namespace BasedTopologicalSpace

/-- **Existence of pointed CW approximations** (Hatcher, Proposition 4.13). Every based space
receives a based map from a pointed CW complex which is a weak homotopy equivalence. The space need
not be path-connected. -/
theorem exists_isPointedCW_isWeakHomotopyEquivalence (V : BasedTopologicalSpace.{u}) :
    ∃ (K : BasedTopologicalSpace.{u}) (q : K ⟶ V), isPointedCW K ∧
      q.toContinuousMap.IsWeakHomotopyEquivalence := by
  let X := TopCat.of V.carrier
  let c : ZerothHomotopy X := ZerothHomotopy.mk V.basepoint
  let b : sigmaCWApproximation X := ⟨c, cwApproximationBasepoint X c.out⟩
  have hb : b ∈ skeletonLT (univ : Set (sigmaCWApproximation X)) 1 :=
    sigmaMk_cwApproximationBasepoint_mem_skeletonLT_one X c
  -- The approximating map sends `b` to a point joined to the basepoint of `V` by a path `γ`.
  obtain ⟨γ⟩ : Joined (sigmaCWApproximationMap X b) V.basepoint := by
    rw [sigmaCWApproximationMap_mk, cwApproximationMap_cwApproximationBasepoint]
    exact ZerothHomotopy.mk_eq_mk_iff.1 (Quotient.out_eq c)
  -- Move the image of `b` along `γ`.
  obtain ⟨q, hq, H, -⟩ := (hasHomotopyExtensionProperty_singleton_of_cwComplex b
    ).exists_mapOfEq_eq_fundamentalGroupMulEquivOfPath_map isClosed_singleton _ γ
  exact ⟨⟨sigmaCWApproximation X, b⟩, ⟨q, hq⟩, isPointedCW_of_cwComplex _ hb,
    (isWeakHomotopyEquivalence_sigmaCWApproximationMap X).of_homotopic ⟨H⟩⟩

end BasedTopologicalSpace

namespace PointedHomotopyCat

/-- A pointed CW approximation of `V`, chosen by
`TauCeti.BasedTopologicalSpace.exists_isPointedCW_isWeakHomotopyEquivalence`. -/
private def cwApproximationObj (V : PointedHomotopyCat.{u}) : PointedCWHomotopyCat.{u} :=
  .of _ V.as.exists_isPointedCW_isWeakHomotopyEquivalence.choose_spec.choose_spec.1

/-- The class of the chosen map from the pointed CW approximation of `V` to `V`. -/
private def cwApproximationObjMap (V : PointedHomotopyCat.{u}) :
    (cwApproximationObj V).obj ⟶ V :=
  quotient.map V.as.exists_isPointedCW_isWeakHomotopyEquivalence.choose_spec.choose

private theorem weakEquivalences_cwApproximationObjMap (V : PointedHomotopyCat.{u}) :
    weakEquivalences (cwApproximationObjMap V) :=
  weakEquivalences_quotient_map_iff.2
    V.as.exists_isPointedCW_isWeakHomotopyEquivalence.choose_spec.choose_spec.2

/-- Pointed homotopy classes of maps from a pointed CW complex `K` to `V` are those of maps from `K`
to the chosen pointed CW approximation of `V`. -/
private def cwApproximationHomEquiv (K : PointedCWHomotopyCat.{u}) (V : PointedHomotopyCat.{u}) :
    (isPointedCW.ι.obj K ⟶ V) ≃ (K ⟶ cwApproximationObj V) :=
  (isPointedCW.fullyFaithfulι.homEquiv.trans
    (Equiv.ofBijective _ (bijective_comp_of_weakEquivalences K.property
      (weakEquivalences_cwApproximationObjMap V)))).symm

/-- The class of maps to `V` corresponding to `χ : K → QV` is the composite of `χ` with `QV → V`. -/
private theorem cwApproximationHomEquiv_symm_apply (K : PointedCWHomotopyCat.{u})
    (V : PointedHomotopyCat.{u}) (χ : K ⟶ cwApproximationObj V) :
    (cwApproximationHomEquiv K V).symm χ = χ.hom ≫ cwApproximationObjMap V :=
  -- The inverse of `cwApproximationHomEquiv` is this composition by construction.
  rfl

private theorem cwApproximationHomEquiv_naturality (K' K : PointedCWHomotopyCat.{u})
    (V : PointedHomotopyCat.{u}) (φ : K' ⟶ K) (ψ : isPointedCW.ι.obj K ⟶ V) :
    cwApproximationHomEquiv K' V (isPointedCW.ι.map φ ≫ ψ) =
      φ ≫ cwApproximationHomEquiv K V ψ := by
  obtain ⟨χ, rfl⟩ := (cwApproximationHomEquiv K V).symm.surjective ψ
  rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply, cwApproximationHomEquiv_symm_apply,
    cwApproximationHomEquiv_symm_apply, ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
    ObjectProperty.ι_map]

/-- **Pointed CW approximation**, as a functor from the pointed homotopy category to the pointed
homotopy category of pointed CW complexes. It is right adjoint to the inclusion
(`TauCeti.PointedHomotopyCat.cwApproximationAdjunction`), and the counit `QV → V` is a weak homotopy
equivalence (`TauCeti.PointedHomotopyCat.weakEquivalences_cwApproximationAdjunction_counit_app`). -/
def cwApproximation : PointedHomotopyCat.{u} ⥤ PointedCWHomotopyCat.{u} :=
  Adjunction.rightAdjointOfEquiv cwApproximationHomEquiv cwApproximationHomEquiv_naturality

/-- **The pointed CW complexes are coreflective in the pointed homotopy category**: pointed CW
approximation is right adjoint to the inclusion. -/
def cwApproximationAdjunction : isPointedCW.{u}.ι ⊣ cwApproximation :=
  Adjunction.adjunctionOfEquivRight cwApproximationHomEquiv cwApproximationHomEquiv_naturality

instance : Coreflective isPointedCW.{u}.ι where
  R := cwApproximation
  adj := cwApproximationAdjunction

/-- **The map `QV → V` from the pointed CW approximation is a weak homotopy equivalence.** -/
theorem weakEquivalences_cwApproximationAdjunction_counit_app (V : PointedHomotopyCat.{u}) :
    weakEquivalences (cwApproximationAdjunction.counit.app V) := by
  have h : cwApproximationAdjunction.counit.app V = cwApproximationObjMap V := by
    rw [cwApproximationAdjunction, Adjunction.adjunctionOfEquivRight_counit_app,
      cwApproximationHomEquiv_symm_apply, ObjectProperty.FullSubcategory.id_hom, Category.id_comp]
  rw [h]
  exact weakEquivalences_cwApproximationObjMap V

/-- **Pointed CW approximation detects weak homotopy equivalences**: it sends a morphism of the
pointed homotopy category to an isomorphism, that is to a pointed homotopy equivalence, exactly when
the morphism is a weak homotopy equivalence. -/
@[simp]
theorem isIso_cwApproximation_map_iff {V V' : PointedHomotopyCat.{u}} (φ : V ⟶ V') :
    IsIso (cwApproximation.map φ) ↔ weakEquivalences φ := by
  have h : (cwApproximation.map φ).hom ≫ cwApproximationAdjunction.counit.app V' =
      cwApproximationAdjunction.counit.app V ≫ φ := by
    simpa using cwApproximationAdjunction.counit.naturality φ
  rw [PointedCWHomotopyCat.isIso_iff_weakEquivalences,
    ← weakEquivalences.postcomp_iff _ _
      (weakEquivalences_cwApproximationAdjunction_counit_app V'),
    ← weakEquivalences.precomp_iff _ φ
      (weakEquivalences_cwApproximationAdjunction_counit_app V), h]

/-- The morphisms inverted by pointed CW approximation are the weak homotopy equivalences. -/
theorem inverseImage_isomorphisms_cwApproximation :
    (MorphismProperty.isomorphisms _).inverseImage cwApproximation = weakEquivalences.{u} :=
  MorphismProperty.ext _ _ fun _ _ φ ↦ isIso_cwApproximation_map_iff φ

/-- **Pointed CW approximation is the localization of the pointed homotopy category at the weak
homotopy equivalences.** -/
instance : cwApproximation.IsLocalization weakEquivalences.{u} :=
  inverseImage_isomorphisms_cwApproximation ▸ cwApproximationAdjunction.isLocalization'

/-- For a pointed CW complex `V`, the map `QV → V` is an isomorphism of the pointed homotopy
category. -/
theorem isIso_cwApproximationAdjunction_counit_app {V : PointedHomotopyCat.{u}}
    (hV : isPointedCW V) : IsIso (cwApproximationAdjunction.counit.app V) :=
  -- `V` is the image of `⟨V, hV⟩` under the inclusion by definition (`ObjectProperty.ι_obj`).
  inferInstanceAs (IsIso (cwApproximationAdjunction.counit.app (isPointedCW.ι.obj ⟨V, hV⟩)))

/-- The pointed CW approximation of a based space is path-connected exactly when the space is. -/
theorem pathConnectedSpace_cwApproximation_obj_iff (V : PointedHomotopyCat.{u}) :
    PathConnectedSpace (cwApproximation.obj V).obj.as.carrier ↔
      PathConnectedSpace V.as.carrier :=
  have ⟨_, _, h⟩ := weakEquivalences_iff.1 (weakEquivalences_cwApproximationAdjunction_counit_app V)
  h.pathConnectedSpace_iff

section Derived

variable {H : Type*} [Category* H] (F : PointedHomotopyCat.{u} ⥤ H)

/-- The **derived model** `V ↦ F(QV)` of a functor `F` on the pointed homotopy category: the value
of `F` at the pointed CW approximation of a based space. -/
abbrev derivedModel : PointedHomotopyCat.{u} ⥤ H :=
  cwApproximation ⋙ isPointedCW.ι ⋙ F

/-- The comparison `F(QV) ⟶ F(V)` of the derived model of `F` with `F`, induced by `QV → V`. -/
def derivedModelCounit : derivedModel F ⟶ F :=
  (Functor.associator cwApproximation isPointedCW.ι F).inv ≫
    Functor.whiskerRight cwApproximationAdjunction.counit F ≫ F.leftUnitor.hom

@[simp]
theorem derivedModelCounit_app (V : PointedHomotopyCat.{u}) :
    (derivedModelCounit F).app V = F.map (cwApproximationAdjunction.counit.app V) := by
  simp [derivedModelCounit]

/-- **The derived model depends only on the weak homotopy type**: it sends weak homotopy
equivalences to isomorphisms. -/
theorem isIso_derivedModel_map {V V' : PointedHomotopyCat.{u}} {φ : V ⟶ V'}
    (hφ : weakEquivalences φ) : IsIso ((derivedModel F).map φ) := by
  have := (isIso_cwApproximation_map_iff φ).2 hφ
  rw [Functor.comp_map]
  infer_instance

/-- On a pointed CW complex the derived model of `F` agrees with `F`. -/
theorem isIso_derivedModelCounit_app {V : PointedHomotopyCat.{u}} (hV : isPointedCW V) :
    IsIso ((derivedModelCounit F).app V) := by
  have := isIso_cwApproximationAdjunction_counit_app hV
  rw [derivedModelCounit_app]
  infer_instance

/-- **Derived models are left derived functors.** Every functor `F` on the pointed homotopy category
has a left derived functor with respect to the weak homotopy equivalences: the restriction of `F` to
the pointed CW complexes, which are the localization, whose value at the image of `V` is the derived
model `F(QV)`. -/
instance isLeftDerivedFunctor_derivedModelCounit :
    (isPointedCW.ι ⋙ F).IsLeftDerivedFunctor (derivedModelCounit F) weakEquivalences :=
  ⟨cwApproximationAdjunction.isRightKanExtension F⟩

instance hasLeftDerivedFunctor : F.HasLeftDerivedFunctor weakEquivalences :=
  .mk' (isPointedCW.ι ⋙ F) (derivedModelCounit F)

end Derived

end PointedHomotopyCat

namespace PointedCWHomotopyCat

open PointedHomotopyCat

/-- **Uniqueness of pointed CW approximations** (Hatcher, after Proposition 4.18). Two weak homotopy
equivalences `q : K → V` and `q' : K' → V` from pointed CW complexes to the same based space differ
by a unique isomorphism of `TauCeti.PointedCWHomotopyCat`: there is a pointed homotopy equivalence
`e : K → K'`, unique up to pointed homotopy, with `q' ∘ e` pointed homotopic to `q`. -/
theorem existsUnique_iso_comp_eq {K K' : PointedCWHomotopyCat.{u}} {V : PointedHomotopyCat.{u}}
    {q : K.obj ⟶ V} {q' : K'.obj ⟶ V} (hq : weakEquivalences q) (hq' : weakEquivalences q') :
    ∃! e : K ≅ K', e.hom.hom ≫ q' = q := by
  obtain ⟨φ, hφ : φ ≫ q' = q⟩ := (bijective_comp_of_weakEquivalences K.property hq').2 q
  have : IsIso (ObjectProperty.homMk φ : K ⟶ K') :=
    (isIso_iff_weakEquivalences _).2 (weakEquivalences.of_postcomp φ q' hq' (hφ ▸ hq))
  -- The underlying morphism of `asIso (ObjectProperty.homMk φ)` is `φ` by definition.
  refine ⟨asIso (ObjectProperty.homMk φ), hφ, fun e he ↦ Iso.ext (ObjectProperty.hom_ext _ ?_)⟩
  exact (bijective_comp_of_weakEquivalences K.property hq').1 (he.trans hφ.symm)

end PointedCWHomotopyCat

end TauCeti
