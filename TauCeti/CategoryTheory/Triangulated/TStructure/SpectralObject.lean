/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Triangulated.TStructure.SpectralObject
public import Mathlib.Algebra.Homology.SpectralObject.FirstPage
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import TauCeti.Algebra.Homology.SpectralObject.Abutment
public import TauCeti.Algebra.Homology.SpectralObject.ConvergenceBounds
public import TauCeti.CategoryTheory.Triangulated.TStructure.Bounds

/-!
# The spectral sequence of a homological functor on a t-structure

Let `t` be a t-structure on a triangulated category `C`, let `X` be an object of `C` and let
`H : C ⥤ A` be a homological functor to an abelian category, with its shift sequence
`n ↦ H.shift n`, `(H.shift n).obj Y ≅ H.obj (Y⟦n⟧)` (`H.isoShift n`). The truncations of `X`
form Mathlib's spectral object `t.spectralObject X` in `C`, and applying `H` gives the spectral
object `(t.spectralObject X).mapHomologicalFunctor H` in `A`, whose value `H^n(a ≤ b)` is
`(H.shift n).obj (τ_{≥a} τ_{<b} X)` (`mapHomologicalFunctor_spectralObject_H_obj_mk₁`). Its
abutment is `H^n(⊥ ≤ ⊤) ≅ (H.shift n).obj X` (`abutmentMapHomologicalFunctorSpectralObjectIso`),
because `τ_{≥⊥} τ_{<⊤}` is the identity, and the objects of the first page of its `E₂` spectral
sequence are the values `(H.shift (p + q)).obj (τ_{≥q} τ_{<q+1} X)` of `H` on the `t`-cohomology
objects of `X`. For the canonical t-structure on a derived category this is the hypercohomology
spectral sequence `E₂^{p,q} = Hᵖ(Hᵠ(X)) ⇒ H^{p+q}(X)` (see
`TauCeti.Algebra.Homology.DerivedCategory.SpectralObject`); applied to the derived pushforward
`X = Rf_* F` of a sheaf and to the represented functor `Hom(Z, -)` with `Z` the constant sheaf
`ℤ` placed in degree `0`, which computes global sections, it gives the Leray spectral sequence.

The spectral object is first quadrant in the sense of Mathlib's `IsFirstQuadrant`
(`isFirstQuadrant_mapHomologicalFunctor_spectralObject`) as soon as `X` is `≥ 0` and `H` vanishes
on the objects `≥ 1`: then `τ_{<b} X = 0` for `b ≤ 0`
(`isZero_mapHomologicalFunctor_spectralObject_H_obj`), and
`(H.shift n).obj (τ_{≥a} Y) ≅ H.obj ((τ_{≥a} Y)⟦n⟧)` vanishes for `n < a`
(`isZero_shift_obj_of_isGE`, which more generally allows `H` vanishing on the objects `≥ b` and
`n + b ≤ a`). The filtration of its abutment is then finite in each degree, with
`F_q H^n = 0` for `q ≤ 0` and `F_q H^n = H^n` for `q > n` (Tau Ceti's
`CategoryTheory.Abelian.SpectralObject.isZero_abutmentFiltration` and
`CategoryTheory.Abelian.SpectralObject.isIso_abutmentFiltrationι`), and the pages stabilize to
its graded pieces (`CategoryTheory.Abelian.SpectralObject.spectralSequencePageXIsoEInfty`). The
vanishing condition holds for the represented functor `H = Hom(Z, -)` when `Z` is `≤ 0`, since
`Hom(Z, -)` vanishes on the objects `≥ q` when `Z` is `≤ p` for some `p < q`
(`isZero_preadditiveCoyoneda_obj_of_isLE_of_isGE`), and the spectral object is then first
quadrant by an instance. For `X` only bounded below, `X ≥ a`, the spectral object is no longer
first quadrant when `a < 0`, but its filtrations are still finite: for `H` vanishing on the
objects `≥ b` it has convergence bounds `a` and `n + b` in each degree `n`
(`hasConvergenceBounds_mapHomologicalFunctor_spectralObject`), so its spectral sequence still
converges strongly. Its page-two terms `E₂^{p,q}` vanish for `p + b ≤ 0`
(`isZero_mapHomologicalFunctor_spectralObject_spectralSequence_page_two_X_of_add_le`).

## Main results

* `CategoryTheory.Triangulated.TStructure.isFirstQuadrant_mapHomologicalFunctor_spectralObject`:
  the spectral object of `X ≥ 0` under a homological functor vanishing on the objects `≥ 1` is
  first quadrant.
* `TStructure.hasConvergenceBounds_mapHomologicalFunctor_spectralObject`: the same spectral object
  for `X ≥ a`, under `H` vanishing on the objects `≥ b`, has convergence bounds `a` and `n + b` in
  degree `n`.
* `CategoryTheory.Triangulated.TStructure.abutmentMapHomologicalFunctorSpectralObjectIso`: its
  abutment is `(H.shift n).obj X`, through which the map `H^n(⊥ ≤ b) ⟶ H^n(⊥ ≤ ⊤)` is induced by
  `τ_{<b} X ⟶ X`
  (`mapHomologicalFunctor_spectralObject_H_map_twoδ₂Toδ₁_comp_abutmentIso_hom`).

## References

* J.-L. Verdier, *Des catégories dérivées des catégories abéliennes*, Astérisque 239 (1996), II.4.
* [The Stacks Project, Section 21.14](https://stacks.math.columbia.edu/tag/072X), for the Leray
  spectral sequence.
-/

public section

namespace CategoryTheory.Triangulated.TStructure

open Limits

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- The functor `Hom(Z, -)` vanishes on the objects `≥ q` when `Z` is `≤ p` for some `p < q`. -/
lemma isZero_preadditiveCoyoneda_obj_of_isLE_of_isGE (Z Y : C) {p q : ℤ} (hpq : p < q)
    [t.IsLE Z p] [t.IsGE Y q] : IsZero ((preadditiveCoyoneda.obj (Opposite.op Z)).obj Y) :=
  have : Subsingleton (Z ⟶ Y) := ⟨fun f g ↦ (t.zero f p q).trans (t.zero g p q).symm⟩
  @AddCommGrpCat.isZero_of_subsingleton _ this

variable [IsTriangulated C] {A : Type*} [Category* A] [Abelian A] (H : C ⥤ A) [H.IsHomological]
  [H.ShiftSequence ℤ]

/-- The value `H^n(i ≤ j)` of the spectral object of the truncations of `X` under `H` is
`(H.shift n).obj (τ_{≥i} τ_{<j} X)`. -/
lemma mapHomologicalFunctor_spectralObject_H_obj_mk₁ (X : C) (n : ℤ) {i j : EInt} (hij : i ≤ j) :
    (((t.spectralObject X).mapHomologicalFunctor H).H n).obj
        (ComposableArrows.mk₁ (homOfLE hij)) =
      (H.shift n).obj ((t.eTruncGE.obj i).obj ((t.eTruncLT.obj j).obj X)) := by
  simp only [SpectralObject.mapHomologicalFunctor_H, spectralObject_ω₁, Functor.comp_obj,
    evaluation_obj_obj, ω₁_obj, ComposableArrows.mk₁_obj, ComposableArrows.Mk₁.obj]

/-- On a morphism of intervals, the spectral object of the truncations of `X` under `H`
is `H.shift n` applied to the corresponding morphism of truncations evaluated at `X`. -/
lemma mapHomologicalFunctor_spectralObject_H_map (X : C) (n : ℤ)
    {I J : ComposableArrows EInt 1} (φ : I ⟶ J) :
    (((t.spectralObject X).mapHomologicalFunctor H).H n).map φ =
      (H.shift n).map ((t.ω₁.map φ).app X) := by
  simp only [SpectralObject.mapHomologicalFunctor_H, spectralObject_ω₁, Functor.comp_map,
    evaluation_obj_map]

/-- The component at `i ≤ j` of the morphism of spectral objects induced by `f : X ⟶ X'` under
`H` is the value of `H.shift n` on the map `τ_{≥i} τ_{<j} X ⟶ τ_{≥i} τ_{<j} X'` induced by `f`. -/
lemma mapHomologicalFunctorFunctor_map_spectralObjectFunctor_map_hom_app_mk₁ {X X' : C}
    (f : X ⟶ X') (n : ℤ) {i j : EInt} (hij : i ≤ j) :
    (((SpectralObject.mapHomologicalFunctorFunctor H EInt).map
        (t.spectralObjectFunctor.map f)).hom n).app (ComposableArrows.mk₁ (homOfLE hij)) =
      (H.shift n).map ((t.eTruncGE.obj i).map ((t.eTruncLT.obj j).map f)) := by
  simp only [SpectralObject.mapHomologicalFunctorFunctor_map_hom, spectralObjectFunctor_map_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, evaluation_map_app, ω₁_obj, Functor.comp_map,
    ComposableArrows.mk₁_obj, ComposableArrows.Mk₁.obj]

/-- For integer bounds `a ≤ b`, the value `H^n(a ≤ b)` of the spectral object of the truncations
of `X` under `H` is `(H.shift n).obj (τ_{≥a} τ_{<b} X)`, for the truncation functors
`t.truncGE a` and `t.truncLT b`. -/
lemma mapHomologicalFunctor_spectralObject_H_obj_mk₁_coe (X : C) (n : ℤ) {a b : ℤ}
    (hab : (a : EInt) ≤ b) :
    (((t.spectralObject X).mapHomologicalFunctor H).H n).obj
        (ComposableArrows.mk₁ (homOfLE hab)) =
      (H.shift n).obj ((t.truncGE a).obj ((t.truncLT b).obj X)) := by
  rw [mapHomologicalFunctor_spectralObject_H_obj_mk₁, eTruncGE_obj_coe, eTruncLT_obj_coe]

/-- For integer bounds `a ≤ b`, the component at `a ≤ b` of the morphism of spectral objects
induced by `f : X ⟶ X'` under `H` is, through the identifications
`mapHomologicalFunctor_spectralObject_H_obj_mk₁_coe` of its source and target, the value of
`H.shift n` on the map `τ_{≥a} τ_{<b} X ⟶ τ_{≥a} τ_{<b} X'` induced by `f`. -/
@[reassoc]
lemma mapHomologicalFunctorFunctor_map_spectralObjectFunctor_map_hom_app_mk₁_comp_eqToHom
    {X X' : C} (f : X ⟶ X') (n : ℤ) {a b : ℤ} (hab : (a : EInt) ≤ b) :
    (((SpectralObject.mapHomologicalFunctorFunctor H EInt).map
        (t.spectralObjectFunctor.map f)).hom n).app (ComposableArrows.mk₁ (homOfLE hab)) ≫
        eqToHom (t.mapHomologicalFunctor_spectralObject_H_obj_mk₁_coe H X' n hab) =
      eqToHom (t.mapHomologicalFunctor_spectralObject_H_obj_mk₁_coe H X n hab) ≫
        (H.shift n).map ((t.truncGE a).map ((t.truncLT b).map f)) := by
  rw [mapHomologicalFunctorFunctor_map_spectralObjectFunctor_map_hom_app_mk₁,
    Functor.congr_hom (t.eTruncGE_obj_coe a), Functor.congr_hom (t.eTruncLT_obj_coe b)]
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- For an object `X ≥ a`, the value `H^n(i ≤ j)` of the spectral object of the truncations of
`X` under `H` vanishes when `j ≤ a`, since then `τ_{<j} X = 0`. -/
lemma isZero_mapHomologicalFunctor_spectralObject_H_obj (X : C) {a : ℤ} [t.IsGE X a] (n : ℤ)
    {i j : EInt} (hij : i ≤ j) (hj : j ≤ a) :
    IsZero ((((t.spectralObject X).mapHomologicalFunctor H).H n).obj
      (ComposableArrows.mk₁ (homOfLE hij))) := by
  rw [mapHomologicalFunctor_spectralObject_H_obj_mk₁]
  exact (H.shift n).map_isZero ((t.eTruncGE.obj i).map_isZero (t.isZero_eTruncLT_obj_obj X a j hj))

/-- For a homological functor `H` vanishing on the objects `≥ b`, the value `H^n(i ≤ j)` of the
spectral object of the truncations of any object `X` under `H` vanishes when `n + b ≤ i`, since
`τ_{≥i} τ_{<j} X` is `≥ i`. -/
lemma isZero_mapHomologicalFunctor_spectralObject_H_obj_of_add_le {b : ℤ}
    (hH : ∀ Y : C, t.IsGE Y b → IsZero (H.obj Y)) (X : C) (n : ℤ) {i j : EInt} (hij : i ≤ j)
    (hi : ((n + b : ℤ) : EInt) ≤ i) :
    IsZero ((((t.spectralObject X).mapHomologicalFunctor H).H n).obj
      (ComposableArrows.mk₁ (homOfLE hij))) := by
  rw [mapHomologicalFunctor_spectralObject_H_obj_mk₁]
  induction i using WithBotTop.rec with
  | bot => simp at hi
  | coe a =>
    have : t.IsGE ((t.eTruncGE.obj a).obj ((t.eTruncLT.obj j).obj X)) a :=
      t.isGE_eTruncGE_obj_obj a a le_rfl _
    exact t.isZero_shift_obj_of_isGE H hH ((t.eTruncGE.obj a).obj ((t.eTruncLT.obj j).obj X))
      (by simpa using hi : n + b ≤ a)
  | top =>
    rw [eTruncGE_obj_top]
    exact (H.shift n).map_isZero (Functor.zero_obj _)

/-- The spectral object of the truncations of an object `X ≥ 0` under a homological functor
vanishing on the objects `≥ 1` is first quadrant. -/
lemma isFirstQuadrant_mapHomologicalFunctor_spectralObject
    (hH : ∀ Y : C, t.IsGE Y 1 → IsZero (H.obj Y)) (X : C) [t.IsGE X 0] :
    ((t.spectralObject X).mapHomologicalFunctor H).IsFirstQuadrant where
  isZero₁ _ _ hij hj n := t.isZero_mapHomologicalFunctor_spectralObject_H_obj H X n hij hj
  isZero₂ i _ hij n hi :=
    t.isZero_mapHomologicalFunctor_spectralObject_H_obj_of_add_le H hH X n hij (by
      induction i using WithBotTop.rec with
      | bot => simp at hi
      | coe a => simp only [WithBotTop.coe_lt_coe] at hi; simp only [WithBotTop.coe_le_coe]; lia
      | top => exact le_top)

/-- **Convergence bounds for a bounded below object.** For an object `X ≥ a` and a homological
functor `H` vanishing on the objects `≥ b`, the spectral object of the truncations of `X` under
`H` has convergence bounds `a` and `n + b` in every degree `n`: the filtration of its abutment
`(H.shift n).obj X` is finite, with `F_q H^n = 0` for `q ≤ a` and `F_q H^n = H^n` for
`q ≥ n + b`. For `a = 0` and `b = 1` they sharpen the first-quadrant bounds `min 0 (n + 1)` and
`n + 1` (`CategoryTheory.Abelian.SpectralObject.hasConvergenceBounds_of_isFirstQuadrant`). -/
lemma hasConvergenceBounds_mapHomologicalFunctor_spectralObject {b : ℤ}
    (hH : ∀ Y : C, t.IsGE Y b → IsZero (H.obj Y)) (X : C) {a : ℤ} [t.IsGE X a] (n : ℤ) :
    ((t.spectralObject X).mapHomologicalFunctor H).HasConvergenceBounds n a (n + b) :=
  .of_isZero
    (fun _ hi ↦ t.isZero_mapHomologicalFunctor_spectralObject_H_obj H X n _ (by simpa using hi))
    (fun _ hi ↦ t.isZero_mapHomologicalFunctor_spectralObject_H_obj H X (n + 1) _
      (by simpa using hi))
    (fun _ hj ↦ t.isZero_mapHomologicalFunctor_spectralObject_H_obj_of_add_le H hH X (n - 1) _
      (by simp; lia))
    (fun _ hj ↦ t.isZero_mapHomologicalFunctor_spectralObject_H_obj_of_add_le H hH X n _
      (by simp; lia))

/-- For a homological functor `H` vanishing on the objects `≥ b`, the term `E₂^{p,q}` of the
spectral sequence of the truncations of any object `X` under `H` vanishes when `p + b ≤ 0`: it is
`H^{p+q}(q ≤ q + 1)`, the value of `H.shift (p + q)` on an object `≥ q`. For `b = 1` these are
the columns `p < 0`. -/
lemma isZero_mapHomologicalFunctor_spectralObject_spectralSequence_page_two_X_of_add_le {b : ℤ}
    (hH : ∀ Y : C, t.IsGE Y b → IsZero (H.obj Y)) (X : C) {p : ℤ} (hp : p + b ≤ 0) (q : ℤ) :
    IsZero (((((t.spectralObject X).mapHomologicalFunctor H).spectralSequence
      Abelian.SpectralObject.coreE₂Cohomological).page 2).X (p, q)) :=
  (t.isZero_mapHomologicalFunctor_spectralObject_H_obj_of_add_le H hH X (p + q) _
    (by simp; lia)).of_iso
    (((t.spectralObject X).mapHomologicalFunctor H).spectralSequenceFirstPageXIso
      Abelian.SpectralObject.coreE₂Cohomological (p, q) q (q + 1 : ℤ) rfl rfl (p + q) rfl)

/-- The spectral object of the truncations of an object `X ≥ 0` under the functor `Hom(Z, -)`,
for `Z ≤ 0`, is first quadrant. -/
instance (Z X : C) [t.IsLE Z 0] [t.IsGE X 0] :
    ((t.spectralObject X).mapHomologicalFunctor
      (preadditiveCoyoneda.obj (Opposite.op Z))).IsFirstQuadrant :=
  t.isFirstQuadrant_mapHomologicalFunctor_spectralObject _
    (fun Y (_ : t.IsGE Y 1) ↦ t.isZero_preadditiveCoyoneda_obj_of_isLE_of_isGE Z Y zero_lt_one) X

/-- The abutment `H^n(⊥ ≤ ⊤)` of the spectral object of the truncations of `X` under a
homological functor `H` is `(H.shift n).obj X`: the truncations `τ_{<⊤}` and `τ_{≥⊥}` are the
identity (`eTruncLT_obj_top`, `eTruncGE_obj_bot`). -/
noncomputable def abutmentMapHomologicalFunctorSpectralObjectIso (X : C) (n : ℤ) :
    ((t.spectralObject X).mapHomologicalFunctor H).abutment n ≅ (H.shift n).obj X :=
  eqToIso (by
    rw [Abelian.SpectralObject.abutment, mapHomologicalFunctor_spectralObject_H_obj_mk₁,
      eTruncLT_obj_top, eTruncGE_obj_bot, Functor.id_obj, Functor.id_obj])

/-- The abutment identification is natural in `X`: the component at `⊥ ≤ ⊤` of the morphism
of spectral objects induced by `f : X ⟶ X'` corresponds to `(H.shift n).map f`. -/
@[reassoc]
lemma abutmentMapHomologicalFunctorSpectralObjectIso_hom_naturality {X X' : C}
    (f : X ⟶ X') (n : ℤ) :
    (((SpectralObject.mapHomologicalFunctorFunctor H EInt).map
        (t.spectralObjectFunctor.map f)).hom n).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
        (t.abutmentMapHomologicalFunctorSpectralObjectIso H X' n).hom =
      (t.abutmentMapHomologicalFunctorSpectralObjectIso H X n).hom ≫ (H.shift n).map f := by
  dsimp only [abutmentMapHomologicalFunctorSpectralObjectIso, eqToIso.hom]
  rw [mapHomologicalFunctorFunctor_map_spectralObjectFunctor_map_hom_app_mk₁,
    Functor.congr_hom t.eTruncGE_obj_bot, Functor.congr_hom t.eTruncLT_obj_top]
  simp only [Functor.id_map, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact Category.comp_id _

/-- The abutment identification read through an identification `e : L ⋙ H.shift n ≅ Ψ` is
natural: the component at `⊥ ≤ ⊤` of the morphism of spectral objects induced by `L.map f`
corresponds to `Ψ.map f`. -/
@[reassoc]
lemma abutmentMapHomologicalFunctorSpectralObjectIso_trans_hom_naturality {B : Type*}
    [Category* B] {L : B ⥤ C} {Ψ : B ⥤ A} {X X' : B} (f : X ⟶ X') (n : ℤ)
    (e : L ⋙ H.shift n ≅ Ψ) :
    (((SpectralObject.mapHomologicalFunctorFunctor H EInt).map
        (t.spectralObjectFunctor.map (L.map f))).hom n).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
        (t.abutmentMapHomologicalFunctorSpectralObjectIso H (L.obj X') n ≪≫ e.app X').hom =
      (t.abutmentMapHomologicalFunctorSpectralObjectIso H (L.obj X) n ≪≫ e.app X).hom ≫
        Ψ.map f := by
  have he := e.hom.naturality f
  simp only [Functor.comp_map] at he
  rw [Iso.trans_hom, Iso.trans_hom, Iso.app_hom, Iso.app_hom,
    reassoc_of% t.abutmentMapHomologicalFunctorSpectralObjectIso_hom_naturality, Category.assoc,
    he]

/-- Through the identification of the abutment with `(H.shift n).obj X`, the map
`H^n(⊥ ≤ b) ⟶ H^n(⊥ ≤ ⊤)` of the spectral object of the truncations of `X` is the value of
`H.shift n` on `τ_{<b} X ⟶ X`. -/
@[reassoc]
lemma mapHomologicalFunctor_spectralObject_H_map_twoδ₂Toδ₁_comp_abutmentIso_hom (X : C)
    (n b : ℤ) :
    (((t.spectralObject X).mapHomologicalFunctor H).H n).map
        (ComposableArrows.twoδ₂Toδ₁ (homOfLE (bot_le : (⊥ : EInt) ≤ b))
          (homOfLE (le_top : (b : EInt) ≤ ⊤)) (homOfLE bot_le) (Subsingleton.elim _ _)) ≫
      (t.abutmentMapHomologicalFunctorSpectralObjectIso H X n).hom =
    (H.shift n).map ((t.truncLTι b).app X) := by
  dsimp only [abutmentMapHomologicalFunctorSpectralObjectIso, eqToIso.hom]
  rw [eqToHom_refl, Category.comp_id]
  rw [mapHomologicalFunctor_spectralObject_H_map]
  congr 1
  simp [ω₁_map]

end CategoryTheory.Triangulated.TStructure
