/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Congr
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Modules.Pullback.Coherence
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Modules.Pullback.Free
import TauCeti.AlgebraicGeometry.Modules.Pullback.Identity

/-!
# Functorial pullback of finite locally free sheaves

Pulling back a finite locally free sheaf along the identity is naturally isomorphic to the
original sheaf; `pullbackIsoIdOfEq` is this comparison for a morphism equal to the identity.
Pullback along a composite is naturally isomorphic to successive pullback, and
`pullbackCompIsoOfEq` is this comparison for a commutative triangle `f ≫ g = h`. The pullback of
the structure sheaf is the structure sheaf. Pullback along a flat surjective morphism is faithful
(`FiniteLocallyFreeSheaf.faithful_pullback_of_flat`), and pullbacks along jointly surjective flat
morphisms are jointly faithful (`FiniteLocallyFreeSheaf.jointlyFaithful_pullback_of_flat`).
Comparison around a commutative square gives the data needed for base-change naturality
of the vector-bundle equivalence. The comparisons for the identity, for a composite, along a
commutative triangle, for two maps that compose to the identity (`pullbackCompIsoId`) and around a
commutative square are isomorphisms of monoidal functors (`isMonoidal_pullbackId_hom`,
`isMonoidal_pullbackComp_hom`, `isMonoidal_pullbackCompIsoOfEq_hom`,
`isMonoidal_pullbackCompIsoId_hom` and `isMonoidal_pullbackCompIsoOfCommSq_hom`). They are
compatible with the identifications of the pullbacks of a free sheaf with free sheaves
(`pullbackIsoIdOfEq_hom_app_free`,
`pullbackCompIsoOfEq_hom_app_free_comp_pullbackFreeIso_hom`,
`pullbackCompIsoOfCommSq_hom_app_free_comp_map_pullbackFreeIso_hom`), so that pulling back a
morphism to a free sheaf is functorial
(`pullbackCompIsoOfEq_inv_app_comp_map_comp_pullbackFreeIso_hom`).

A finite locally free sheaf is in the essential image of `f^*` if and only if its underlying module
is the pullback of a finite locally free module (`mem_essImage_pullback_iff_exists`), and being in
the essential image is stable under base change (`mem_essImage_pullback_of_commSq`).

The construction follows the full-subcategory comparisons for invertible sheaves in
`TauCeti/AlgebraicGeometry/LineBundle/Functoriality.lean`; finite local freeness replaces
invertibility throughout.
-/

public section

open CategoryTheory Limits MonoidalCategory Functor.OplaxMonoidal

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

namespace FiniteLocallyFreeSheaf

variable {X Y Z W : Scheme.{u}}

/-- A finite locally free sheaf on `X` is in the essential image of `f^*` if and only if its
underlying module is isomorphic to the pullback of a finite locally free module on `Y`. -/
theorem mem_essImage_pullback_iff_exists {f : X ⟶ Y} {E : FiniteLocallyFreeSheaf X} :
    (pullback f).essImage E ↔ ∃ F : Y.Modules, Scheme.Modules.isFiniteLocallyFree Y F ∧
      Nonempty ((Scheme.Modules.pullback f).obj F ≅ E.obj) := by
  constructor
  · rintro ⟨F, ⟨e⟩⟩
    exact ⟨F.obj, F.property,
      ⟨((pullbackCompιIso f).app F).symm ≪≫ (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso e⟩⟩
  · rintro ⟨F, hF, ⟨e⟩⟩
    exact ⟨⟨F, hF⟩, ⟨ObjectProperty.isoMk _ ((pullbackCompιIso f).app ⟨F, hF⟩ ≪≫ e)⟩⟩

/-- Pullback of finite locally free sheaves along a flat surjective morphism is faithful. -/
instance faithful_pullback_of_flat (f : X ⟶ Y) [Flat f] [Surjective f] :
    (pullback f).Faithful where
  map_injective {E F} u v huv := by
    replace huv := congr(($huv).hom)
    rw [pullback_map_hom, pullback_map_hom, cancel_epi, cancel_mono] at huv
    exact ObjectProperty.hom_ext _ ((Scheme.Modules.pullback f).map_injective huv)

/-- Morphisms of finite locally free sheaves are determined by their pullbacks along a jointly
surjective family of flat morphisms, for instance along the inclusions of an open cover. -/
theorem jointlyFaithful_pullback_of_flat {J : Type*} {Z : J → Scheme.{u}} (g : ∀ i, Z i ⟶ X)
    [∀ i, Flat (g i)] (hg : ∀ x, ∃ i, x ∈ Set.range (g i)) :
    JointlyFaithful fun i ↦ pullback (g i) where
  map_injective {E F φ ψ} h := ObjectProperty.hom_ext _ <|
    (Scheme.Modules.jointlyFaithful_pullback_of_flat g hg).map_injective fun i ↦ by
      rw [← toModuleHom_map, ← toModuleHom_map, h i]

/-- Pullback along the identity is naturally isomorphic to the identity functor on finite locally
free sheaves. -/
def pullbackId (X : Scheme.{u}) : pullback (𝟙 X) ≅ 𝟭 (FiniteLocallyFreeSheaf X) :=
  NatIso.ofComponents (fun E ↦
    ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree X)
      ((eqToIso (pullback_obj_obj (𝟙 X) E)) ≪≫
        (Scheme.Modules.pullbackId X).app E.obj)) (by
    intro E F φ
    apply ObjectProperty.hom_ext
    simp [ObjectProperty.isoMk, ObjectProperty.homMk, pullback_map_hom,
      Category.assoc, (Scheme.Modules.pullbackId X).hom.naturality φ.hom])

/-- On underlying modules, the identity comparison is Mathlib's pullback identity comparison. -/
@[simp]
theorem pullbackId_app_hom_hom (X : Scheme.{u}) (E : FiniteLocallyFreeSheaf X) :
    ((pullbackId X).hom.app E).hom =
      eqToHom (pullback_obj_obj (𝟙 X) E) ≫
        (Scheme.Modules.pullbackId X).hom.app E.obj := by
  simp only [pullbackId, NatIso.ofComponents_hom_app, ObjectProperty.isoMk_hom,
    Iso.trans_hom, eqToIso.hom, ObjectProperty.homMk_hom, Iso.app_hom]

/-- The inverse identity comparison on underlying modules is Mathlib's inverse comparison. -/
@[simp]
theorem pullbackId_inv_app_hom (X : Scheme.{u}) (E : FiniteLocallyFreeSheaf X) :
    ((pullbackId X).inv.app E).hom =
      (Scheme.Modules.pullbackId X).inv.app E.obj ≫
        eqToHom (pullback_obj_obj (𝟙 X) E).symm := by
  simp only [pullbackId, NatIso.ofComponents_inv_app, ObjectProperty.isoMk_inv,
    Iso.trans_inv, eqToIso.inv, ObjectProperty.homMk_hom, Iso.app_inv]

private lemma pullbackComp_obj_obj (f : X ⟶ Y) (g : Y ⟶ Z)
    (E : FiniteLocallyFreeSheaf Z) :
    ((pullback g ⋙ pullback f).obj E).obj =
      (Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f).obj E.obj :=
  (pullback_obj_obj f ((pullback g).obj E)).trans
    (congrArg (Scheme.Modules.pullback f).obj (pullback_obj_obj g E))

/-- Pullback along a composite is naturally isomorphic to successive pullback of finite locally
free sheaves. -/
def pullbackComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullback g ⋙ pullback f ≅ pullback (f ≫ g) :=
  NatIso.ofComponents (fun E ↦
    ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree X)
      ((eqToIso (pullbackComp_obj_obj f g E)) ≪≫
        (Scheme.Modules.pullbackComp f g).app E.obj ≪≫
        eqToIso (pullback_obj_obj (f ≫ g) E).symm)) (by
    intro E F φ
    apply ObjectProperty.hom_ext
    simp only [Functor.comp_obj, Functor.comp_map, ObjectProperty.isoMk_hom,
      Iso.trans_hom, eqToIso.hom, Iso.app_hom, ObjectProperty.FullSubcategory.comp_hom,
      pullback_map_hom, Functor.map_comp, Category.assoc, ObjectProperty.homMk_hom,
      eqToHom_trans_assoc, eqToHom_refl, eqToHom_map, eqToHom_trans,
      Category.id_comp]
    -- Regroup the composites so module-pullback naturality applies inside the transports.
    have h := (Scheme.Modules.pullbackComp f g).hom.naturality φ.hom
    simp only [Functor.comp_map] at h
    calc
      _ = eqToHom (pullbackComp_obj_obj f g E) ≫
          ((Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map φ.hom) ≫
            (Scheme.Modules.pullbackComp f g).hom.app F.obj) ≫
          eqToHom (pullback_obj_obj (f ≫ g) F).symm := by simp only [Category.assoc]
      _ = _ := by rw [h]; simp only [Category.assoc])

/-- On underlying modules, the composition comparison is Mathlib's pullback composition
comparison. -/
@[simp]
theorem pullbackComp_app_hom_hom (f : X ⟶ Y) (g : Y ⟶ Z)
    (E : FiniteLocallyFreeSheaf Z) :
    ((pullbackComp f g).hom.app E).hom =
      eqToHom (by simp only [Functor.comp_obj, pullback_obj_obj]) ≫
        (Scheme.Modules.pullbackComp f g).hom.app E.obj ≫
        eqToHom (pullback_obj_obj (f ≫ g) E).symm := by
  simp only [pullbackComp, NatIso.ofComponents_hom_app, ObjectProperty.isoMk_hom,
    Iso.trans_hom, eqToIso.hom, ObjectProperty.homMk_hom, Iso.app_hom]

/-- The inverse composition comparison on underlying modules is Mathlib's inverse comparison. -/
@[simp]
theorem pullbackComp_inv_app_hom (f : X ⟶ Y) (g : Y ⟶ Z)
    (E : FiniteLocallyFreeSheaf Z) :
    ((pullbackComp f g).inv.app E).hom =
      eqToHom (pullback_obj_obj (f ≫ g) E) ≫
        (Scheme.Modules.pullbackComp f g).inv.app E.obj ≫
        -- Reconstruct this equality because the comparison lemma above is private.
        eqToHom (show (Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f).obj E.obj =
          ((pullback g ⋙ pullback f).obj E).obj by
            simp only [Functor.comp_obj, pullback_obj_obj]) := by
  simp only [pullbackComp, NatIso.ofComponents_inv_app, ObjectProperty.isoMk_inv,
    Iso.trans_inv, eqToIso.inv, ObjectProperty.homMk_hom, Iso.app_inv,
    Category.assoc]

/-- The composition comparison of pullback of finite locally free sheaves along a commutative
triangle `f ≫ g = h`. -/
def pullbackCompIsoOfEq {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h) :
    pullback g ⋙ pullback f ≅ pullback h :=
  pullbackComp f g ≪≫ eqToIso (congrArg (fun k ↦ pullback k) w)

/-- `pullbackCompIsoOfEq` is the composition comparison followed by the transport along
`f ≫ g = h`. -/
theorem pullbackCompIsoOfEq_def {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h) :
    pullbackCompIsoOfEq w = pullbackComp f g ≪≫ eqToIso (congrArg (fun k ↦ pullback k) w) :=
  (rfl)

/-- The components of `pullbackCompIsoOfEq` are those of `pullbackComp`, followed by the transport
along `f ≫ g = h`. -/
@[simp]
theorem pullbackCompIsoOfEq_hom_app {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h)
    (E : FiniteLocallyFreeSheaf Z) :
    (pullbackCompIsoOfEq w).hom.app E =
      (pullbackComp f g).hom.app E ≫ eqToHom (congrArg (fun k ↦ (pullback k).obj E) w) := by
  simp [pullbackCompIsoOfEq_def]

/-- The inverse components of `pullbackCompIsoOfEq` are the transport along `f ≫ g = h`, followed
by those of the inverse of `pullbackComp`. -/
@[simp]
theorem pullbackCompIsoOfEq_inv_app {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h)
    (E : FiniteLocallyFreeSheaf Z) :
    (pullbackCompIsoOfEq w).inv.app E =
      eqToHom (congrArg (fun k ↦ (pullback k).obj E) w.symm) ≫ (pullbackComp f g).inv.app E := by
  simp [pullbackCompIsoOfEq_def]

/-- For the triangle `f ≫ g = f ≫ g`, the comparison `pullbackCompIsoOfEq` is `pullbackComp`. -/
@[simp]
theorem pullbackCompIsoOfEq_rfl (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullbackCompIsoOfEq (rfl : f ≫ g = f ≫ g) = pullbackComp f g := by
  simp [pullbackCompIsoOfEq_def]

/-- On underlying modules, `pullbackCompIsoOfEq` is the comparison
`Scheme.Modules.pullbackCompIsoOfEq`, up to the object transports for the pullbacks. -/
theorem pullbackCompIsoOfEq_hom_app_hom {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h)
    (E : FiniteLocallyFreeSheaf Z) :
    ((pullbackCompIsoOfEq w).hom.app E).hom =
      eqToHom (by simp only [Functor.comp_obj, pullback_obj_obj]) ≫
        (Scheme.Modules.pullbackCompIsoOfEq w).hom.app E.obj ≫
          eqToHom (pullback_obj_obj h E).symm := by
  subst w
  simp

/-- On underlying modules, the inverse of `pullbackCompIsoOfEq` is the inverse of
`Scheme.Modules.pullbackCompIsoOfEq`, up to the object transports for the pullbacks. -/
theorem pullbackCompIsoOfEq_inv_app_hom {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h)
    (E : FiniteLocallyFreeSheaf Z) :
    ((pullbackCompIsoOfEq w).inv.app E).hom =
      eqToHom (pullback_obj_obj h E) ≫
        (Scheme.Modules.pullbackCompIsoOfEq w).inv.app E.obj ≫
          eqToHom (by simp only [Functor.comp_obj, pullback_obj_obj]) := by
  subst w
  simp

/-- Pullback of finite locally free sheaves along a morphism `g = 𝟙 X` is isomorphic to the
identity. -/
def pullbackIsoIdOfEq {g : X ⟶ X} (h : g = 𝟙 X) : pullback g ≅ 𝟭 _ :=
  eqToIso (congrArg (fun k ↦ pullback k) h) ≪≫ pullbackId X

/-- `pullbackIsoIdOfEq` is the transport along `g = 𝟙 X` followed by the identity comparison. -/
theorem pullbackIsoIdOfEq_def {g : X ⟶ X} (h : g = 𝟙 X) :
    pullbackIsoIdOfEq h = eqToIso (congrArg (fun k ↦ pullback k) h) ≪≫ pullbackId X :=
  (rfl)

/-- The components of `pullbackIsoIdOfEq` are the transport along `g = 𝟙 X`, followed by those of
`pullbackId`. -/
@[simp]
theorem pullbackIsoIdOfEq_hom_app {g : X ⟶ X} (h : g = 𝟙 X) (E : FiniteLocallyFreeSheaf X) :
    (pullbackIsoIdOfEq h).hom.app E =
      eqToHom (congrArg (fun k ↦ (pullback k).obj E) h) ≫ (pullbackId X).hom.app E := by
  simp [pullbackIsoIdOfEq_def]

/-- The inverse components of `pullbackIsoIdOfEq` are those of the inverse of `pullbackId`, followed
by the transport along `g = 𝟙 X`. -/
@[simp]
theorem pullbackIsoIdOfEq_inv_app {g : X ⟶ X} (h : g = 𝟙 X) (E : FiniteLocallyFreeSheaf X) :
    (pullbackIsoIdOfEq h).inv.app E =
      (pullbackId X).inv.app E ≫ eqToHom (congrArg (fun k ↦ (pullback k).obj E) h.symm) := by
  simp [pullbackIsoIdOfEq_def]

/-- For the equality `𝟙 X = 𝟙 X`, the comparison `pullbackIsoIdOfEq` is `pullbackId`. -/
@[simp]
theorem pullbackIsoIdOfEq_rfl : pullbackIsoIdOfEq (rfl : 𝟙 X = 𝟙 X) = pullbackId X := by
  simp [pullbackIsoIdOfEq_def]

/-- Two successive pullbacks recover the original sheaf when the maps compose to the identity. -/
def pullbackCompIsoId {X Y : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X) :
    pullback g ⋙ pullback f ≅ 𝟭 _ :=
  pullbackComp f g ≪≫ pullbackIsoIdOfEq h

lemma pullbackCompIsoId_hom_app {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X)
    (E : FiniteLocallyFreeSheaf X) :
    (pullbackCompIsoId h).hom.app E =
      (pullbackComp f g).hom.app E ≫
        (eqToHom (congrArg (fun k ↦ pullback k) h)).app E ≫ (pullbackId X).hom.app E := (rfl)

lemma pullbackCompIsoId_inv_app {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X)
    (E : FiniteLocallyFreeSheaf X) :
    (pullbackCompIsoId h).inv.app E =
      ((pullbackId X).inv.app E ≫
        (eqToHom (congrArg (fun k ↦ pullback k) h).symm).app E) ≫
        (pullbackComp f g).inv.app E := by
  simp only [pullbackCompIsoId, pullbackIsoIdOfEq, Iso.trans_inv, NatTrans.comp_app, eqToIso.inv,
    Category.assoc]

section SplitEpi

variable (π : Y ⟶ X) [IsSplitEpi π]

instance pullback_faithful_of_isSplitEpi : (pullback π).Faithful :=
  Functor.Faithful.of_comp_iso (pullbackCompIsoId (IsSplitEpi.id π))

instance pullback_reflectsIsomorphisms_of_isSplitEpi : (pullback π).ReflectsIsomorphisms := by
  have := reflectsIsomorphisms_of_iso (pullbackCompIsoId (IsSplitEpi.id π)).symm
  exact reflectsIsomorphisms_of_comp _ (pullback (section_ π))

/-- A pullback along a morphism with a section detects isomorphism classes of bundles. -/
@[simp] theorem nonempty_iso_pullback_iff_of_isSplitEpi (E F : FiniteLocallyFreeSheaf X) :
    Nonempty ((pullback π).obj E ≅ (pullback π).obj F) ↔ Nonempty (E ≅ F) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, Nonempty.map (pullback π).mapIso⟩
  let a := pullbackCompIsoId (IsSplitEpi.id π)
  exact ⟨(a.app E).symm ≪≫ (pullback (section_ π)).mapIso e ≪≫ a.app F⟩

/-- A bundle becomes free after pullback along a split epimorphism exactly when it was
already free with the same basis type. -/
@[simp] theorem nonempty_iso_pullback_free_iff_of_isSplitEpi (E : FiniteLocallyFreeSheaf X)
    (J : Type u) [Finite J] :
    Nonempty ((pullback π).obj E ≅ free Y J) ↔ Nonempty (E ≅ free X J) := by
  rw [← nonempty_iso_pullback_iff_of_isSplitEpi π E (free X J)]
  exact (Iso.isoCongrRight (pullbackFreeIso π J).symm).nonempty_congr

end SplitEpi

/-- The comparison `t^* r^* ≅ l^* b^*` around a commutative square of schemes, obtained by
lifting `Scheme.Modules.pullbackCompIsoOfCommSq` to finite locally free sheaves. -/
def pullbackCompIsoOfCommSq {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}
    (sq : CommSq t l r b) : pullback r ⋙ pullback t ≅ pullback b ⋙ pullback l :=
  pullbackComp t r ≪≫ eqToIso (congrArg (fun k ↦ pullback k) sq.w) ≪≫ (pullbackComp l b).symm

/-- The comparison around a square is the comparison for one side followed by the inverse of the
comparison for the other. -/
lemma pullbackCompIsoOfCommSq_eq {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}
    (sq : CommSq t l r b) : pullbackCompIsoOfCommSq sq =
      pullbackCompIsoOfEq sq.w ≪≫ (pullbackCompIsoOfEq (rfl : l ≫ b = l ≫ b)).symm := by
  rw [pullbackCompIsoOfCommSq, pullbackCompIsoOfEq_rfl, pullbackCompIsoOfEq_def, Iso.trans_assoc]

/-- On underlying modules the forward comparison around a square is the module comparison,
with the object transports for the two composite pullbacks. -/
@[simp]
lemma pullbackCompIsoOfCommSq_hom_app_hom {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}
    (sq : CommSq t l r b) (E : FiniteLocallyFreeSheaf Z) :
    ((pullbackCompIsoOfCommSq sq).hom.app E).hom =
      eqToHom (by simp only [Functor.comp_obj, pullback_obj_obj]) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app E.obj ≫
        eqToHom (by simp only [Functor.comp_obj, pullback_obj_obj]) := by
  simp [pullbackCompIsoOfCommSq, Scheme.Modules.pullbackCongr]

/-- On underlying modules the inverse comparison around a square is the inverse module
comparison, with the object transports for the two composite pullbacks. -/
@[simp]
lemma pullbackCompIsoOfCommSq_inv_app_hom {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}
    (sq : CommSq t l r b) (E : FiniteLocallyFreeSheaf Z) :
    ((pullbackCompIsoOfCommSq sq).inv.app E).hom =
      eqToHom (by simp only [Functor.comp_obj, pullback_obj_obj]) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq sq).inv.app E.obj ≫
        eqToHom (by simp only [Functor.comp_obj, pullback_obj_obj]) := by
  simp [pullbackCompIsoOfCommSq, Scheme.Modules.pullbackCongr]

/-- Reversing the square inverts its pullback comparison. -/
lemma pullbackCompIsoOfCommSq_inv_eq_flip {a : X ⟶ Y} {b : Y ⟶ Z}
    {c : X ⟶ W} {d : W ⟶ Z} (h : CommSq a c b d) :
    (pullbackCompIsoOfCommSq h).inv = (pullbackCompIsoOfCommSq h.flip).hom := by
  ext1
  funext F
  apply ObjectProperty.hom_ext
  rw [pullbackCompIsoOfCommSq_inv_app_hom, pullbackCompIsoOfCommSq_hom_app_hom,
    Scheme.Modules.pullbackCompIsoOfCommSq_inv_app_eq_flip]

/-- Being a pullback from the target is stable under base change: in a commutative square
`g' ≫ f = f' ≫ g`, if `E` is a pullback along `f`, then `g'^* E` is a pullback along `f'`. -/
theorem mem_essImage_pullback_of_commSq {X' Y' : Scheme.{u}} {f : X ⟶ Y} {g' : X' ⟶ X}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} (sq : CommSq g' f' f g) {E : FiniteLocallyFreeSheaf X}
    (hE : (pullback f).essImage E) :
    (pullback f').essImage ((pullback g').obj E) := by
  obtain ⟨F, ⟨e⟩⟩ := hE
  exact ⟨_, ⟨((pullbackCompIsoOfCommSq sq).app F).symm ≪≫ (pullback g').mapIso e⟩⟩

/-- On underlying modules, `pullbackCompIsoId` agrees with `Scheme.Modules.pullbackCompIsoId`
up to the object transport for the composite pullback. -/
@[simp]
theorem pullbackCompIsoId_hom_app_hom {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X)
    (E : FiniteLocallyFreeSheaf X) :
    ((pullbackCompIsoId h).hom.app E).hom =
      eqToHom (by simp only [Functor.comp_obj, pullback_obj_obj]) ≫
        (Scheme.Modules.pullbackCompIsoId h).hom.app E.obj := by
  simp [pullbackCompIsoId, Scheme.Modules.pullbackCongr]

/-- On underlying modules, the inverse of `pullbackCompIsoId` agrees with the inverse of
`Scheme.Modules.pullbackCompIsoId` up to the object transport for the composite pullback. -/
@[simp]
theorem pullbackCompIsoId_inv_app_hom {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X)
    (E : FiniteLocallyFreeSheaf X) :
    ((pullbackCompIsoId h).inv.app E).hom =
      (Scheme.Modules.pullbackCompIsoId h).inv.app E.obj ≫
        eqToHom (by simp only [Functor.comp_obj, pullback_obj_obj]) := by
  simp [pullbackCompIsoId, Scheme.Modules.pullbackCongr]

/-- Pulling back along a scheme isomorphism induces an equivalence of categories of finite locally
free sheaves. -/
@[expose]
def pullbackEquivOfIso (e : X ≅ Y) : FiniteLocallyFreeSheaf Y ≌ FiniteLocallyFreeSheaf X where
  functor := pullback e.hom
  inverse := pullback e.inv
  unitIso := (pullbackCompIsoId e.inv_hom_id).symm
  counitIso := pullbackCompIsoId e.hom_inv_id
  functor_unitIso_comp E := by
    apply ObjectProperty.hom_ext
    simp only [Iso.symm_hom, ObjectProperty.FullSubcategory.comp_hom, pullback_map_hom,
      pullbackCompIsoId_inv_app_hom, pullbackCompIsoId_hom_app_hom, Functor.map_comp,
      Category.assoc, eqToHom_trans_assoc, eqToHom_map, ObjectProperty.FullSubcategory.id_hom]
    have aux (N : X.Modules) (h : N = (Scheme.Modules.pullback e.hom).obj E.obj) :
        eqToHom h ≫ (Scheme.Modules.pullback e.hom).map
          ((Scheme.Modules.pullbackCompIsoId e.inv_hom_id).inv.app E.obj) ≫
          eqToHom (congrArg (Scheme.Modules.pullback e.inv ⋙ Scheme.Modules.pullback e.hom).obj
            h.symm) ≫ (Scheme.Modules.pullbackCompIsoId e.hom_inv_id).hom.app N = 𝟙 N := by
      subst N
      simp only [eqToHom_refl, Category.id_comp]
      exact Scheme.Modules.pullback_map_pullbackCompIsoId_inv_app e E.obj
    exact aux _ (pullback_obj_obj e.hom E)

@[simp] lemma pullbackEquivOfIso_unitIso (e : X ≅ Y) :
    (pullbackEquivOfIso e).unitIso = (pullbackCompIsoId e.inv_hom_id).symm := rfl

@[simp] lemma pullbackEquivOfIso_counitIso (e : X ≅ Y) :
    (pullbackEquivOfIso e).counitIso = pullbackCompIsoId e.hom_inv_id := rfl

@[simp]
lemma pullbackEquivOfIso_functor (e : X ≅ Y) :
    (pullbackEquivOfIso e).functor = pullback e.hom := (rfl)

@[simp]
lemma pullbackEquivOfIso_inverse (e : X ≅ Y) :
    (pullbackEquivOfIso e).inverse = pullback e.inv := (rfl)

instance pullback_isEquivalence_of_isIso (f : X ⟶ Y) [IsIso f] : (pullback f).IsEquivalence := by
  have := (pullbackEquivOfIso (asIso f)).isEquivalence_functor
  simpa only [pullbackEquivOfIso_functor, asIso_hom] using this

/-- Restriction to an open subscheme `U` which is all of `X` is an equivalence. -/
lemma isEquivalence_pullback_ι_of_eq_top {U : X.Opens} (hU : U = ⊤) :
    (pullback U.ι).IsEquivalence := by
  have : IsIso U.ι := by rw [hU, ← Scheme.topIso_hom]; infer_instance
  infer_instance

/-- The pullback of the structure sheaf, the unit `𝒪_Y` of finite locally free sheaves on `Y`, is
the structure sheaf `𝒪_X`: the identification `f^* 𝒪_Y ≅ 𝒪_X` of
`Scheme.Modules.pullbackObjUnitIso`, as finite locally free sheaves. -/
def pullbackUnitIso (f : X ⟶ Y) :
    (pullback f).obj (𝟙_ (FiniteLocallyFreeSheaf Y)) ≅ 𝟙_ (FiniteLocallyFreeSheaf X) :=
  ObjectProperty.isoMk _
    (eqToIso (pullback_obj_obj f _) ≪≫ Scheme.Modules.pullbackObjUnitIso f)

/-- On underlying modules, the unit comparison is `Scheme.Modules.pullbackObjUnitIso`. -/
@[simp]
theorem pullbackUnitIso_hom_hom (f : X ⟶ Y) :
    (pullbackUnitIso f).hom.hom =
      eqToHom (pullback_obj_obj f (𝟙_ _)) ≫ (Scheme.Modules.pullbackObjUnitIso f).hom := by
  simp only [pullbackUnitIso, ObjectProperty.isoMk_hom, Iso.trans_hom, eqToIso.hom,
    ObjectProperty.homMk_hom]

/-- On underlying modules, the inverse unit comparison is the inverse of
`Scheme.Modules.pullbackObjUnitIso`. -/
@[simp]
theorem pullbackUnitIso_inv_hom (f : X ⟶ Y) :
    (pullbackUnitIso f).inv.hom =
      (Scheme.Modules.pullbackObjUnitIso f).inv ≫ eqToHom (pullback_obj_obj f (𝟙_ _)).symm := by
  simp only [pullbackUnitIso, ObjectProperty.isoMk_inv, Iso.trans_inv, eqToIso.inv,
    ObjectProperty.homMk_hom]

/-- On underlying modules, transport of pullback along equal scheme maps is the module pullback
comparison. -/
lemma eqToHom_pullback_obj_hom {σ τ : X ⟶ Y} (h : σ = τ)
    (E : FiniteLocallyFreeSheaf Y) :
    (eqToHom (congrArg (fun k ↦ (FiniteLocallyFreeSheaf.pullback k).obj E) h)).hom =
      eqToHom (pullback_obj_obj σ E) ≫
        (Scheme.Modules.pullbackCongr h).hom.app E.obj ≫
        eqToHom (pullback_obj_obj τ E).symm := by
  simp [Scheme.Modules.pullbackCongr]

/-- Pulling back the inverse identity comparison along `σ`, then applying the composition
comparison and transport along `σ ≫ 𝟙 Y = σ`, gives the identity. -/
@[reassoc (attr := simp)]
lemma pullbackComp_id_hom (σ : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y) :
    (FiniteLocallyFreeSheaf.pullback σ).map ((FiniteLocallyFreeSheaf.pullbackId Y).inv.app E) ≫
      (pullbackComp σ (𝟙 Y)).hom.app E ≫
      eqToHom (congrArg (fun k ↦ (FiniteLocallyFreeSheaf.pullback k).obj E)
        (Category.comp_id σ)) = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom,
    eqToHom_pullback_obj_hom (Category.comp_id σ) E]
  simp [eqToHom_map, Scheme.Modules.pullbackComp_id_hom_assoc]

/-- The comparison around vertically pasted squares is the composite of the two comparisons,
up to the pullback composition isomorphisms. -/
@[reassoc]
lemma pullbackCompIsoOfCommSq_vert_comp_hom_app
    {Y Z W W' Z' : Scheme.{u}}
    {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z} {l' : W ⟶ W'} {r' : Z ⟶ Z'}
    {b' : W' ⟶ Z'} (sq : CommSq t l r b) (sq' : CommSq b l' r' b')
    (M : FiniteLocallyFreeSheaf Z') :
    (pullback t).map ((pullbackComp r r').hom.app M) ≫
        (pullbackCompIsoOfCommSq (sq.vert_comp sq')).hom.app M =
      (pullbackCompIsoOfCommSq sq).hom.app ((pullback r').obj M) ≫
        (pullback l).map ((pullbackCompIsoOfCommSq sq').hom.app M) ≫
          (pullbackComp l l').hom.app ((pullback b').obj M) := by
  apply ObjectProperty.hom_ext
  have hn := (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.naturality
    (eqToHom (pullback_obj_obj r' M))
  have hm := (Scheme.Modules.pullbackComp l l').hom.naturality
    (eqToHom (pullback_obj_obj b' M).symm)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn hm
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullback_map_hom,
    pullbackComp_app_hom_hom, pullbackCompIsoOfCommSq_hom_app_hom, Category.assoc,
    Functor.map_comp, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [Scheme.Modules.pullbackCompIsoOfCommSq_vert_comp_hom_app_assoc sq sq' M.obj]
  simp only [eqToHom_map] at hn hm
  rw [← reassoc_of% hn, reassoc_of% hm]
  simp only [eqToHom_trans_assoc, eqToHom_trans]

/-- The inverse comparisons for two pasted squares transport a composite pullback. -/
lemma pullbackCompIsoOfCommSq_vert_comp_inv_app
    {Y Z W W' Z' : Scheme.{u}}
    {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z} {l' : W ⟶ W'} {r' : Z ⟶ Z'}
    {b' : W' ⟶ Z'} (sq : CommSq t l r b) (sq' : CommSq b l' r' b')
    (M : FiniteLocallyFreeSheaf Z') :
    (pullback l).map ((pullbackCompIsoOfCommSq sq').inv.app M) ≫
        (pullbackCompIsoOfCommSq sq).inv.app ((pullback r').obj M) ≫
          (pullback t).map ((pullbackComp r r').hom.app M) =
      (pullbackComp l l').hom.app ((pullback b').obj M) ≫
        (pullbackCompIsoOfCommSq (sq.vert_comp sq')).inv.app M := by
  rw [← cancel_mono ((pullbackCompIsoOfCommSq (sq.vert_comp sq')).hom.app M)]
  simp only [Category.assoc, pullbackCompIsoOfCommSq_vert_comp_hom_app sq sq',
    Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, ← Functor.map_comp_assoc]
  simp

lemma pullbackCompIsoOfCommSq_inv_app_eq_flip {Y Z W : Scheme.{u}}
    {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}
    (sq : CommSq t l r b) (M : FiniteLocallyFreeSheaf Z) :
    (pullbackCompIsoOfCommSq sq).inv.app M = (pullbackCompIsoOfCommSq sq.flip).hom.app M := by
  apply ObjectProperty.hom_ext
  rw [pullbackCompIsoOfCommSq_hom_app_hom, pullbackCompIsoOfCommSq_inv_app_hom,
    Scheme.Modules.pullbackCompIsoOfCommSq_inv_app_eq_flip]

/-- The identity square acts by the two identity pullback comparisons. -/
lemma pullbackCompIsoOfCommSq_id_inv_app (σ : X ⟶ Y)
    (hcomm : 𝟙 X ≫ σ = σ ≫ 𝟙 Y) (M : FiniteLocallyFreeSheaf Y) :
    (pullbackCompIsoOfCommSq ⟨hcomm.symm⟩).inv.app M =
      (pullbackId X).hom.app ((pullback σ).obj M) ≫
        (pullback σ).map ((pullbackId Y).inv.app M) := by
  apply ObjectProperty.hom_ext
  simp only [pullbackCompIsoOfCommSq_inv_app_hom, ObjectProperty.FullSubcategory.comp_hom,
    pullback_map_hom, pullbackId_app_hom_hom, pullbackId_inv_app_hom,
    Scheme.Modules.pullbackCompIsoOfCommSq_id_inv_app σ hcomm, Functor.map_comp, eqToHom_map,
    Category.assoc, eqToHom_trans]
  have hn := (Scheme.Modules.pullbackId X).hom.naturality (eqToHom (pullback_obj_obj σ M))
  simp only [Functor.id_map, eqToHom_map] at hn
  rw [← reassoc_of% hn, eqToHom_trans_assoc]

/-- The comparison around a square whose two paths consist of propositionally equal maps is the
transport along these equalities. -/
lemma pullbackCompIsoOfCommSq_hom_app_of_eq {t l : X ⟶ Y} {r b : Y ⟶ Z} (h : t = l) (h' : r = b)
    (sq : CommSq t l r b) (M : FiniteLocallyFreeSheaf Z) :
    (pullbackCompIsoOfCommSq sq).hom.app M =
      (pullback t).map (eqToHom (congrArg (fun k ↦ (pullback k).obj M) h')) ≫
        eqToHom (congrArg (fun k ↦ (pullback k).obj ((pullback b).obj M)) h) := by
  subst h h'
  simp [pullbackCompIsoOfCommSq]

/-- The comparison around a square whose vertical maps are propositionally identities is given by
the two identity comparisons. For the identity square itself this is
`pullbackCompIsoOfCommSq_id_inv_app`. -/
lemma pullbackCompIsoOfCommSq_hom_app_of_eq_id {σ : X ⟶ Y} {l : X ⟶ X} {r : Y ⟶ Y}
    (hl : l = 𝟙 X) (hr : r = 𝟙 Y) (sq : CommSq σ l r σ) (M : FiniteLocallyFreeSheaf Y) :
    (pullbackCompIsoOfCommSq sq).hom.app M ≫
        (pullbackIsoIdOfEq hl).hom.app ((pullback σ).obj M) =
      (pullback σ).map ((pullbackIsoIdOfEq hr).hom.app M) := by
  subst hl hr
  rw [← cancel_epi ((pullbackCompIsoOfCommSq sq).inv.app M), Iso.inv_hom_id_app_assoc,
    pullbackCompIsoOfCommSq_id_inv_app σ sq.w.symm]
  simp [← Functor.map_comp]

/-- The comparison around a square whose vertical maps are propositionally the composites of those
of two pasted squares is the composite of the two comparisons, up to the pullback composition
isomorphisms. For the pasted square itself this is `pullbackCompIsoOfCommSq_vert_comp_hom_app`. -/
lemma pullbackCompIsoOfCommSq_hom_app_of_comp_eq
    {Y Z W W' Z' : Scheme.{u}}
    {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z} {l' : W ⟶ W'} {r' : Z ⟶ Z'}
    {b' : W' ⟶ Z'} {l'' : X ⟶ W'} {r'' : Y ⟶ Z'} (hl : l ≫ l' = l'') (hr : r ≫ r' = r'')
    (sq : CommSq t l r b) (sq' : CommSq b l' r' b') (sq'' : CommSq t l'' r'' b')
    (M : FiniteLocallyFreeSheaf Z') :
    (pullback t).map ((pullbackCompIsoOfEq hr).hom.app M) ≫
        (pullbackCompIsoOfCommSq sq'').hom.app M =
      (pullbackCompIsoOfCommSq sq).hom.app ((pullback r').obj M) ≫
        (pullback l).map ((pullbackCompIsoOfCommSq sq').hom.app M) ≫
          (pullbackCompIsoOfEq hl).hom.app ((pullback b').obj M) := by
  subst hl hr
  simpa using pullbackCompIsoOfCommSq_vert_comp_hom_app sq sq' M

/-- **Conjugating by comparisons of pullbacks, for a pasted square.** Let `sq''` be the pasting of
the commutative squares `sq` and `sq'` along `b`. For a morphism `φ` over `Z`, the pullback along
`t` of `r^* φ` conjugated by the comparison for `r ≫ r' = r''` is the pullback along `l` of `b^* φ`
conjugated by the comparison for `sq'`, up to the comparisons for `sq''` and `l ≫ l' = l''`. -/
lemma pullback_map_conj_comp_pullbackCompIsoOfCommSq_hom_app
    {Y Z W W' Z' : Scheme.{u}}
    {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z} {l' : W ⟶ W'} {r' : Z ⟶ Z'}
    {b' : W' ⟶ Z'} {l'' : X ⟶ W'} {r'' : Y ⟶ Z'} (hl : l ≫ l' = l'') (hr : r ≫ r' = r'')
    (sq : CommSq t l r b) (sq' : CommSq b l' r' b') (sq'' : CommSq t l'' r'' b')
    {E F : FiniteLocallyFreeSheaf Z'} (φ : (pullback r').obj E ⟶ (pullback r').obj F) :
    (pullback t).map ((pullbackCompIsoOfEq hr).inv.app E ≫ (pullback r).map φ ≫
        (pullbackCompIsoOfEq hr).hom.app F) ≫ (pullbackCompIsoOfCommSq sq'').hom.app F =
      (pullbackCompIsoOfCommSq sq'').hom.app E ≫
        (pullbackCompIsoOfEq hl).inv.app ((pullback b').obj E) ≫
          (pullback l).map ((pullbackCompIsoOfCommSq sq').inv.app E ≫ (pullback b).map φ ≫
            (pullbackCompIsoOfCommSq sq').hom.app F) ≫
              (pullbackCompIsoOfEq hl).hom.app ((pullback b').obj F) := by
  have hE := pullbackCompIsoOfCommSq_hom_app_of_comp_eq hl hr sq sq' sq'' E
  have hF := pullbackCompIsoOfCommSq_hom_app_of_comp_eq hl hr sq sq' sq'' F
  have hn := (pullbackCompIsoOfCommSq sq).hom.naturality φ
  simp only [Functor.comp_map] at hn
  rw [← cancel_epi ((pullback t).map ((pullbackCompIsoOfEq hr).hom.app E)), reassoc_of% hE]
  simp only [Functor.map_comp, Category.assoc, hF, reassoc_of% hn, Iso.hom_inv_id_app_assoc]
  simp only [← Functor.map_comp_assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc]
  simp

/-- The two ways of identifying `f^* g^* h^* E` with the pullback of `E` along `f ≫ g ≫ h` agree. -/
@[reassoc]
theorem pullback_map_pullbackCompIsoOfEq_hom_app_comp_pullbackCompIsoOfEq_hom_app
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W} {fg : X ⟶ Z} {gh : Y ⟶ W} {l : X ⟶ W}
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hl : f ≫ gh = l) (hl' : fg ≫ h = l)
    (E : FiniteLocallyFreeSheaf W) :
    (pullback f).map ((pullbackCompIsoOfEq hgh).hom.app E) ≫ (pullbackCompIsoOfEq hl).hom.app E =
      (pullbackCompIsoOfEq hfg).hom.app ((pullback h).obj E) ≫
        (pullbackCompIsoOfEq hl').hom.app E := by
  apply ObjectProperty.hom_ext
  have hn := (Scheme.Modules.pullbackCompIsoOfEq hfg).hom.naturality
    (eqToHom (pullback_obj_obj h E))
  simp only [Functor.comp_map, eqToHom_map] at hn
  have ha :=
    Scheme.Modules.pullback_map_pullbackCompIsoOfEq_hom_app_comp_pullbackCompIsoOfEq_hom_app
      hfg hgh hl hl' E.obj
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullback_map_hom,
    pullbackCompIsoOfEq_hom_app_hom, Category.assoc, Functor.map_comp,
    eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% ha, ← reassoc_of% hn]
  simp

/-- On components, `pullbackCompIsoId` is the comparison along `f ≫ g = 𝟙 X` followed by the
comparison for the identity. -/
theorem pullbackCompIsoId_hom_app_eq {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X)
    (E : FiniteLocallyFreeSheaf X) :
    (pullbackCompIsoId h).hom.app E =
      (pullbackCompIsoOfEq h).hom.app E ≫ (pullbackId X).hom.app E := by
  rw [pullbackCompIsoId, pullbackIsoIdOfEq_def, pullbackCompIsoOfEq_def]
  simp

/-- The comparison along `𝟙 X ≫ f = f` is the comparison for the identity of `X` at `f^* E`. -/
theorem pullbackCompIsoOfEq_id_comp_hom_app (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y) :
    (pullbackCompIsoOfEq (Category.id_comp f)).hom.app E =
      (pullbackId X).hom.app ((pullback f).obj E) := by
  have h := pullback_map_pullbackCompIsoOfEq_hom_app_comp_pullbackCompIsoOfEq_hom_app
    (Category.id_comp (𝟙 X)) (Category.id_comp f) (Category.id_comp f) (Category.id_comp f) E
  have h' : (pullbackCompIsoOfEq (Category.id_comp (𝟙 X))).hom.app ((pullback f).obj E) =
      (pullback (𝟙 X)).map ((pullbackId X).hom.app ((pullback f).obj E)) := by
    have := pullbackComp_id_hom (𝟙 X) ((pullback f).obj E)
    rw [← cancel_epi ((pullback (𝟙 X)).map ((pullbackId X).inv.app _)), ← Functor.map_comp,
      Iso.inv_hom_id_app, pullbackCompIsoOfEq_hom_app]
    exact this.trans ((pullback (𝟙 X)).map_id _).symm
  rw [h', cancel_mono] at h
  have hn := (pullbackId X).hom.naturality ((pullbackCompIsoOfEq (Category.id_comp f)).hom.app E)
  have hn' := (pullbackId X).hom.naturality ((pullbackId X).hom.app ((pullback f).obj E))
  rw [h] at hn
  simpa using hn.symm.trans hn'

/-- If `f ≫ g = 𝟙 X`, the two identifications of `f^* g^* h^* E` with `h^* E`, for `g ≫ h = k` and
`f ≫ k = h`, agree. -/
theorem pullback_map_pullbackCompIsoOfEq_hom_app_comp_of_comp_eq_id {f : X ⟶ Y} {g : Y ⟶ X}
    {h : X ⟶ Z} {k : Y ⟶ Z} (hfg : f ≫ g = 𝟙 X) (hgh : g ≫ h = k) (hk : f ≫ k = h)
    (E : FiniteLocallyFreeSheaf Z) :
    (pullback f).map ((pullbackCompIsoOfEq hgh).hom.app E) ≫ (pullbackCompIsoOfEq hk).hom.app E =
      (pullbackCompIsoId hfg).hom.app ((pullback h).obj E) := by
  rw [pullback_map_pullbackCompIsoOfEq_hom_app_comp_pullbackCompIsoOfEq_hom_app hfg hgh hk
    (Category.id_comp h), pullbackCompIsoOfEq_id_comp_hom_app, pullbackCompIsoId_hom_app_eq]

/-- For mutually inverse `f` and `g`, the two identifications of `f^* g^* f^* E` with `f^* E`
agree. -/
theorem pullback_map_pullbackCompIsoId_hom_app {f : X ⟶ Y} {g : Y ⟶ X} (hfg : f ≫ g = 𝟙 X)
    (hgf : g ≫ f = 𝟙 Y) (E : FiniteLocallyFreeSheaf Y) :
    (pullback f).map ((pullbackCompIsoId hgf).hom.app E) =
      (pullbackCompIsoId hfg).hom.app ((pullback f).obj E) := by
  -- This is the triangle identity of the equivalence `pullbackEquivOfIso`.
  have h := (pullbackEquivOfIso ⟨f, g, hfg, hgf⟩).functor_unitIso_comp E
  rw [pullbackEquivOfIso_unitIso, pullbackEquivOfIso_counitIso] at h
  rw [← cancel_epi ((pullback f).map ((pullbackCompIsoId hgf).inv.app E)), ← Functor.map_comp,
    Iso.inv_hom_id_app]
  exact ((pullback f).map_id E).trans h.symm

/-- For a commutative square and morphisms `r ≫ v = r'` and `b ≫ v = b'`, the two identifications
of `t^* r^* v^* E` with the pullback of `E` along the composite agree. -/
theorem pullbackCompIsoOfCommSq_hom_app_comp_map_pullbackCompIsoOfEq {V : Scheme.{u}}
    {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z} {v : Z ⟶ V} {r' : Y ⟶ V} {b' : W ⟶ V}
    {d : X ⟶ V} (sq : CommSq t l r b) (hr : r ≫ v = r') (hb : b ≫ v = b') (ht : t ≫ r' = d)
    (hl : l ≫ b' = d) (E : FiniteLocallyFreeSheaf V) :
    (pullbackCompIsoOfCommSq sq).hom.app ((pullback v).obj E) ≫
        (pullback l).map ((pullbackCompIsoOfEq hb).hom.app E) ≫ (pullbackCompIsoOfEq hl).hom.app E =
      (pullback t).map ((pullbackCompIsoOfEq hr).hom.app E) ≫
        (pullbackCompIsoOfEq ht).hom.app E := by
  have hd : (l ≫ b) ≫ v = d := by rw [Category.assoc, hb, hl]
  rw [pullback_map_pullbackCompIsoOfEq_hom_app_comp_pullbackCompIsoOfEq_hom_app rfl hb hl hd,
    pullback_map_pullbackCompIsoOfEq_hom_app_comp_pullbackCompIsoOfEq_hom_app sq.w hr ht hd,
    pullbackCompIsoOfCommSq_eq]
  simp

/-- If the vertical composites of two pasted squares are identities, the comparisons around the
squares are compatible with the identifications of the composite pullbacks with the identity. -/
theorem pullbackCompIsoOfCommSq_hom_app_comp_map_hom_app_comp_pullbackCompIsoId
    {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z} {l' : W ⟶ X} {r' : Z ⟶ Y}
    (sq : CommSq t l r b) (sq' : CommSq b l' r' t) (hl : l ≫ l' = 𝟙 X) (hr : r ≫ r' = 𝟙 Y)
    (E : FiniteLocallyFreeSheaf Y) :
    (pullbackCompIsoOfCommSq sq).hom.app ((pullback r').obj E) ≫
        (pullback l).map ((pullbackCompIsoOfCommSq sq').hom.app E) ≫
          (pullbackCompIsoId hl).hom.app ((pullback t).obj E) =
      (pullback t).map ((pullbackCompIsoId hr).hom.app E) := by
  have h₁ := pullbackCompIsoOfCommSq_hom_app_of_comp_eq hl hr sq sq'
    ⟨(Category.comp_id t).trans (Category.id_comp t).symm⟩ E
  have h₂ := pullbackCompIsoOfCommSq_hom_app_of_eq_id rfl rfl
    ⟨(Category.comp_id t).trans (Category.id_comp t).symm⟩ E
  rw [pullbackIsoIdOfEq_rfl, pullbackIsoIdOfEq_rfl] at h₂
  rw [pullbackCompIsoId_hom_app_eq, pullbackCompIsoId_hom_app_eq, Functor.map_comp, ← h₂,
    reassoc_of% h₁]

/-! For a commutative square `t ≫ r = l ≫ b`, a morphism `e : b^* E ⟶ F` induces the morphism
`t^* r^* E ≅ l^* b^* E ⟶ l^* F`. This construction is functorial in `e` and compatible with pasting
of squares. -/

/-- The morphism `t^* r^* E ⟶ l^* F` induced by a morphism `e : b^* E ⟶ F` and a commutative square
`t ≫ r = l ≫ b` is natural in `e`. -/
theorem pullbackCompIsoOfCommSq_hom_app_comp_map_naturality {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z}
    {b : W ⟶ Z} (sq : CommSq t l r b) {E E' : FiniteLocallyFreeSheaf Z}
    {F F' : FiniteLocallyFreeSheaf W} {e : (pullback b).obj E ⟶ F} {e' : (pullback b).obj E' ⟶ F'}
    {u : E ⟶ E'} {v : F ⟶ F'} (h : e ≫ v = (pullback b).map u ≫ e') :
    ((pullbackCompIsoOfCommSq sq).hom.app E ≫ (pullback l).map e) ≫ (pullback l).map v =
      (pullback t).map ((pullback r).map u) ≫
        (pullbackCompIsoOfCommSq sq).hom.app E' ≫ (pullback l).map e' := by
  have hn := (pullbackCompIsoOfCommSq sq).hom.naturality u
  simp only [Functor.comp_map] at hn
  rw [Category.assoc, ← Functor.map_comp, h, Functor.map_comp, reassoc_of% hn]

/-- For two squares pasted vertically, the morphism `t^* r''^* E ⟶ l''^* F` induced by a morphism
`e : b'^* E ⟶ F` and the pasted square is induced by the two squares in turn, up to the comparisons
of the composite pullbacks. -/
theorem pullbackCompIsoOfCommSq_hom_app_comp_map_of_comp_eq
    {Y Z W W' Z' : Scheme.{u}}
    {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z} {l' : W ⟶ W'} {r' : Z ⟶ Z'}
    {b' : W' ⟶ Z'} {l'' : X ⟶ W'} {r'' : Y ⟶ Z'} (hl : l ≫ l' = l'') (hr : r ≫ r' = r'')
    (sq : CommSq t l r b) (sq' : CommSq b l' r' b') (sq'' : CommSq t l'' r'' b')
    {E : FiniteLocallyFreeSheaf Z'} {F : FiniteLocallyFreeSheaf W'}
    (e : (pullback b').obj E ⟶ F) :
    ((pullbackCompIsoOfCommSq sq).hom.app ((pullback r').obj E) ≫
        (pullback l).map ((pullbackCompIsoOfCommSq sq').hom.app E ≫ (pullback l').map e)) ≫
          (pullbackCompIsoOfEq hl).hom.app F =
      (pullback t).map ((pullbackCompIsoOfEq hr).hom.app E) ≫
        (pullbackCompIsoOfCommSq sq'').hom.app E ≫ (pullback l'').map e := by
  have h := (pullbackCompIsoOfEq hl).hom.naturality e
  simp only [Functor.comp_map] at h
  have h' := pullbackCompIsoOfCommSq_hom_app_of_comp_eq hl hr sq sq' sq'' E
  simp only [Functor.map_comp, Category.assoc, h, reassoc_of% h']

/-- For a morphism `g = 𝟙 X`, the identification of the pullback of a free sheaf with a free sheaf
is the comparison of pullback along `g` with the identity functor. -/
theorem pullbackIsoIdOfEq_hom_app_free {g : X ⟶ X} (hg : g = 𝟙 X) (J : Type u) [Finite J] :
    (pullbackIsoIdOfEq hg).hom.app (free X J) = (pullbackFreeIso g J).hom := by
  subst hg
  refine ObjectProperty.hom_ext _ ?_
  rw [pullbackIsoIdOfEq_rfl, pullbackId_app_hom_hom, pullbackFreeIso_hom_hom,
    Scheme.Modules.pullbackObjFreeIso_id]
  -- The module underlying `free X J` is Mathlib's free module by definition.
  rfl

/-- The identifications of the pullbacks of a free sheaf with free sheaves are compatible with
composition of pullbacks. -/
@[reassoc]
theorem pullbackCompIsoOfEq_hom_app_free_comp_pullbackFreeIso_hom {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} (w : f ≫ g = h) (J : Type u) [Finite J] :
    (pullbackCompIsoOfEq w).hom.app (free Z J) ≫ (pullbackFreeIso h J).hom =
      (pullback f).map (pullbackFreeIso g J).hom ≫ (pullbackFreeIso f J).hom := by
  subst w
  rw [pullbackCompIsoOfEq_rfl]
  -- The module underlying `free S J` is Mathlib's free module by definition. The identifications of
  -- modules are read as morphisms `e` of `S.Modules`, so that they compose with the comparisons.
  let e {S T : Scheme.{u}} (q : S ⟶ T) :
      (Scheme.Modules.pullback q).obj (free T J).obj ⟶ (free S J).obj :=
    (SheafOfModules.pullbackObjFreeIso q.toRingCatSheafHom J).hom
  have he {S T : Scheme.{u}} (q : S ⟶ T) :
      (pullbackFreeIso q J).hom.hom = eqToHom (pullback_obj_obj q _) ≫ e q :=
    pullbackFreeIso_hom_hom q J
  have h : (Scheme.Modules.pullbackComp f g).inv.app (free Z J).obj ≫
      (Scheme.Modules.pullback f).map (e g) ≫ e f = e (f ≫ g) :=
    Scheme.Modules.pullbackObjFreeIso_comp f g J
  refine (Iso.eq_inv_comp ((pullbackComp f g).app (free Z J))).1 (ObjectProperty.hom_ext _ ?_)
  simp only [Iso.app_inv, ObjectProperty.FullSubcategory.comp_hom, pullback_map_hom,
    pullbackComp_inv_app_hom, he, ← h]
  simp [eqToHom_map]

/-- The identifications of the pullbacks of a free sheaf with free sheaves are compatible with the
comparison of pullbacks around a commutative square. -/
@[reassoc]
theorem pullbackCompIsoOfCommSq_hom_app_free_comp_map_pullbackFreeIso_hom {t : X ⟶ Y} {l : X ⟶ W}
    {r : Y ⟶ Z} {b : W ⟶ Z} (sq : CommSq t l r b) (J : Type u) [Finite J] :
    (pullbackCompIsoOfCommSq sq).hom.app (free Z J) ≫
        (pullback l).map (pullbackFreeIso b J).hom ≫ (pullbackFreeIso l J).hom =
      (pullback t).map (pullbackFreeIso r J).hom ≫ (pullbackFreeIso t J).hom := by
  rw [← pullbackCompIsoOfEq_hom_app_free_comp_pullbackFreeIso_hom sq.w,
    ← pullbackCompIsoOfEq_hom_app_free_comp_pullbackFreeIso_hom rfl, pullbackCompIsoOfCommSq_eq]
  simp

/-- Let `e` be a morphism from `h^* E` to a free sheaf, for instance a trivialization. Pulling `e`
back along `g` and then along `f` is pulling it back along `f ≫ g`, when pullbacks of free sheaves
are identified with free sheaves. -/
@[reassoc]
theorem pullbackCompIsoOfEq_inv_app_comp_map_comp_pullbackFreeIso_hom
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W} {fg : X ⟶ Z} {gh : Y ⟶ W} {l : X ⟶ W}
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hl : f ≫ gh = l) (hl' : fg ≫ h = l)
    {E : FiniteLocallyFreeSheaf W} {J : Type u} [Finite J] (e : (pullback h).obj E ⟶ free Z J) :
    (pullbackCompIsoOfEq hl).inv.app E ≫
        (pullback f).map ((pullbackCompIsoOfEq hgh).inv.app E ≫
          (pullback g).map e ≫ (pullbackFreeIso g J).hom) ≫ (pullbackFreeIso f J).hom =
      (pullbackCompIsoOfEq hl').inv.app E ≫ (pullback fg).map e ≫ (pullbackFreeIso fg J).hom := by
  have hn := (pullbackCompIsoOfEq hfg).hom.naturality e
  simp only [Functor.comp_map] at hn
  rw [← cancel_epi ((pullbackCompIsoOfEq hl).hom.app E), Iso.hom_inv_id_app_assoc,
    ← cancel_epi ((pullback f).map ((pullbackCompIsoOfEq hgh).hom.app E)),
    pullback_map_pullbackCompIsoOfEq_hom_app_comp_pullbackCompIsoOfEq_hom_app_assoc hfg hgh hl hl',
    Iso.hom_inv_id_app_assoc, ← reassoc_of% hn,
    pullbackCompIsoOfEq_hom_app_free_comp_pullbackFreeIso_hom]
  simp only [← Functor.map_comp_assoc, Iso.hom_inv_id_app_assoc]

/-- Let `e` be a morphism from `b^* E` to a free sheaf, for instance a trivialization. For squares
`t ≫ r = l ≫ b` and `t' ≫ r = l' ≫ b'` that are related by a square `q ≫ l = l' ≫ v`, pulling `e`
back along `l` and then along `q` agrees with pulling it back along `v` and then along `l'`. -/
@[reassoc]
theorem pullback_map_pullbackCompIsoOfCommSq_comp_pullbackFreeIso_hom_of_comp_eq
    {X' W' : Scheme.{u}} {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z} {q : X' ⟶ X}
    {t' : X' ⟶ Y} {l' : X' ⟶ W'} {v : W' ⟶ W} {b' : W' ⟶ Z} (sq : CommSq t l r b)
    (sq' : CommSq t' l' r b') (sq'' : CommSq q l' l v) (ht : q ≫ t = t') (hb : v ≫ b = b')
    {E : FiniteLocallyFreeSheaf Z} {J : Type u} [Finite J] (e : (pullback b).obj E ⟶ free W J) :
    (pullbackCompIsoOfEq ht).inv.app ((pullback r).obj E) ≫
        (pullback q).map ((pullbackCompIsoOfCommSq sq).hom.app E ≫
          (pullback l).map e ≫ (pullbackFreeIso l J).hom) ≫ (pullbackFreeIso q J).hom =
      (pullbackCompIsoOfCommSq sq').hom.app E ≫
        (pullback l').map ((pullbackCompIsoOfEq hb).inv.app E ≫
          (pullback v).map e ≫ (pullbackFreeIso v J).hom) ≫ (pullbackFreeIso l' J).hom := by
  have hl : q ≫ l ≫ b = l' ≫ b' := by rw [sq''.w_assoc, hb]
  -- Both sides are the pullback of `e` along `q ≫ l = l' ≫ v`, preceded by the comparison of
  -- `t'^* r^* E` with `(l' ≫ b')^* E`.
  simp only [pullbackCompIsoOfCommSq_eq, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Category.assoc]
  rw [pullbackCompIsoOfEq_inv_app_comp_map_comp_pullbackFreeIso_hom sq''.w.symm hb rfl
      (by rw [Category.assoc, hl]),
    ← pullbackCompIsoOfEq_inv_app_comp_map_comp_pullbackFreeIso_hom rfl rfl hl
      (by rw [Category.assoc, hl]), Functor.map_comp, Category.assoc,
    ← cancel_epi ((pullbackCompIsoOfEq ht).hom.app ((pullback r).obj E)),
    ← pullback_map_pullbackCompIsoOfEq_hom_app_comp_pullbackCompIsoOfEq_hom_app_assoc ht sq.w hl]
  simp only [Iso.hom_inv_id_app_assoc]

/-- The identity comparison `pullbackId X` is an isomorphism of monoidal functors. -/
instance isMonoidal_pullbackId_hom (X : Scheme.{u}) : NatTrans.IsMonoidal (pullbackId X).hom := by
  have h : Functor.whiskerRight (pullbackId X).hom (Scheme.Modules.isFiniteLocallyFree X).ι =
      (pullbackCompιIso (𝟙 X)).hom ≫ Functor.whiskerLeft (Scheme.Modules.isFiniteLocallyFree X).ι
        (Scheme.Modules.pullbackId X).hom ≫
          (Functor.rightUnitor _).hom ≫ (Functor.leftUnitor _).inv := by
    ext E : 2
    simp
  have : NatTrans.IsMonoidal
      (Functor.whiskerRight (pullbackId X).hom (Scheme.Modules.isFiniteLocallyFree X).ι) := by
    rw [h]
    infer_instance
  exact .of_whiskerRight _ (Scheme.Modules.isFiniteLocallyFree X).ι

/-- The composition comparison `pullbackComp f g` is an isomorphism of monoidal functors. -/
instance isMonoidal_pullbackComp_hom (f : X ⟶ Y) (g : Y ⟶ Z) :
    NatTrans.IsMonoidal (pullbackComp f g).hom := by
  -- The underlying isomorphism `(f^* g^* E).obj ≅ f^* g^* E.obj`, which is monoidal.
  let a := Functor.associator (pullback g) (pullback f) (Scheme.Modules.isFiniteLocallyFree X).ι ≪≫
    Functor.isoWhiskerLeft (pullback g) (pullbackCompιIso f)
  let b := (Functor.associator (pullback g) (Scheme.Modules.isFiniteLocallyFree Y).ι
      (Scheme.Modules.pullback f)).symm ≪≫
    Functor.isoWhiskerRight (pullbackCompιIso g) (Scheme.Modules.pullback f) ≪≫
      Functor.associator _ _ _
  let c := a ≪≫ b
  have ha : NatTrans.IsMonoidal a.hom := by
    dsimp only [a, Iso.trans_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  have hb : NatTrans.IsMonoidal b.hom := by
    dsimp only [b, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
    infer_instance
  have hc : NatTrans.IsMonoidal c.hom := inferInstanceAs (NatTrans.IsMonoidal (a.hom ≫ b.hom))
  have h : Functor.whiskerRight (pullbackComp f g).hom (Scheme.Modules.isFiniteLocallyFree X).ι =
      c.hom ≫ Functor.whiskerLeft (Scheme.Modules.isFiniteLocallyFree Z).ι
        (Scheme.Modules.pullbackComp f g).hom ≫ (pullbackCompιIso (f ≫ g)).inv := by
    ext E : 2
    simp [a, b, c, eqToHom_map]
  have : NatTrans.IsMonoidal
      (Functor.whiskerRight (pullbackComp f g).hom (Scheme.Modules.isFiniteLocallyFree X).ι) := by
    rw [h]
    infer_instance
  exact .of_whiskerRight _ (Scheme.Modules.isFiniteLocallyFree X).ι

/-- The comparison for a morphism equal to the identity is an isomorphism of monoidal functors. -/
instance isMonoidal_pullbackIsoIdOfEq_hom {g : X ⟶ X} (h : g = 𝟙 X) :
    NatTrans.IsMonoidal (pullbackIsoIdOfEq h).hom := by
  subst h
  rw [pullbackIsoIdOfEq_rfl]
  infer_instance

/-- The comparison for two maps that compose to the identity is an isomorphism of monoidal
functors. -/
instance isMonoidal_pullbackCompIsoId_hom {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X) :
    NatTrans.IsMonoidal (pullbackCompIsoId h).hom := by
  rw [pullbackCompIsoId, Iso.trans_hom]
  infer_instance

/-- The composition comparison along a commutative triangle is an isomorphism of monoidal
functors. -/
instance isMonoidal_pullbackCompIsoOfEq_hom {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h) :
    NatTrans.IsMonoidal (pullbackCompIsoOfEq w).hom := by
  subst w
  rw [pullbackCompIsoOfEq_rfl]
  infer_instance

/-- The comparison around a commutative square is an isomorphism of monoidal functors. -/
instance isMonoidal_pullbackCompIsoOfCommSq_hom {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}
    (sq : CommSq t l r b) : NatTrans.IsMonoidal (pullbackCompIsoOfCommSq sq).hom := by
  rw [pullbackCompIsoOfCommSq_eq, Iso.trans_hom, Iso.symm_hom]
  infer_instance

end FiniteLocallyFreeSheaf

end

end AlgebraicGeometry

end TauCeti
