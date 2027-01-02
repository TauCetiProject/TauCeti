/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.GradedObject.Monoidal
public import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.SetTheory.Cardinal.Arithmetic
import TauCeti.CategoryTheory.Functor.ReflectsIso.Evaluation
import TauCeti.CategoryTheory.GradedObject.Projection

/-!
# Exactness and reindexing for tensor products of graded objects

The tensor product of two graded objects `X` and `Y` has the coproduct of the `X i ⊗ Y j` with
`i + j = n` in degree `n` (`CategoryTheory.GradedObject.Monoidal.tensorObj`).  This file records
facts about these coproducts which are used to compare homology of tensor products of complexes.

* The map of coproducts over the fibres of a map induced by a morphism of graded objects is a
  map of colimits of discrete diagrams (`CategoryTheory.GradedObject.mapMap_eq_colimMap`).
* A family of monomorphisms induces a monomorphism on coproducts over the fibres of a map, when
  colimits of that shape preserve monomorphisms (`CategoryTheory.GradedObject.mono_mapMap`), and
  a family of epimorphisms induces an epimorphism (`CategoryTheory.GradedObject.epi_mapMap`).
  When these coproducts are exact, a family of exact sequences induces an exact sequence
  (`CategoryTheory.GradedObject.exact_mapMap`), and likewise a family of short exact sequences
  induces a short exact sequence (`CategoryTheory.GradedObject.shortExact_mapMap`).  In particular
  the tensor product of morphisms of graded objects is a monomorphism in a degree whose
  coproducts preserve monomorphisms as soon as each summand is
  (`CategoryTheory.GradedObject.Monoidal.mono_tensorHom`), for instance in a degree with finitely
  many summands, or for graded modules.  Tensoring with an identity is the map of coproducts
  induced by the whiskerings (`CategoryTheory.GradedObject.Monoidal.id_tensorHom_eq_mapMap`), so
  these facts apply to it.
* The inclusion of a summand `X i ⊗ Y j` into the tensor product is a split monomorphism in a
  category with zero morphisms (`CategoryTheory.GradedObject.Monoidal.isSplitMono_ιTensorObj`).
  It is an isomorphism when one factor vanishes outside a single degree
  (`CategoryTheory.GradedObject.Monoidal.isIso_ιTensorObj_of_isZero_right`,
  `CategoryTheory.GradedObject.Monoidal.isIso_ιTensorObj_of_isZero_left`), and the tensor
  product vanishes in a degree when one factor vanishes in every degree contributing to it
  (`CategoryTheory.GradedObject.Monoidal.isZero_tensorObj_of_isZero_right`,
  `CategoryTheory.GradedObject.Monoidal.isZero_tensorObj_of_isZero_left`). For any bifunctor
  `F`, `CategoryTheory.GradedObject.mapBifunctorMapObj` vanishes in a degree all of whose summands
  vanish (`CategoryTheory.GradedObject.isZero_mapBifunctorMapObj`), and the inclusion of a summand
  is an isomorphism when the other summands of its degree vanish
  (`CategoryTheory.GradedObject.isIso_ιMapBifunctorMapObj_of_isZero`).
* If `Y` vanishes in the degrees which are not of the form `q + 1`, for instance in degree `0` for
  graded objects indexed by `ℕ`, then the summands of `X ⊗ Y` in degree `m + 1` are those of `X`
  tensored with `Y` shifted down by one, in degree `m`
  (`CategoryTheory.GradedObject.Monoidal.tensorObjSuccIso`), and symmetrically for `X` when the
  indices commute (`CategoryTheory.GradedObject.Monoidal.succTensorObjIso`).  This identifies the
  degree shift of a connecting morphism between tensor products.
* For graded objects indexed by a type with an addition and antidiagonals, such as `ℕ`, the
  coproduct over `i + j = n` defining `CategoryTheory.GradedObject.mapBifunctorMapObj` is the
  biproduct indexed by `Finset.antidiagonal n`
  (`CategoryTheory.GradedObject.mapBifunctorMapObjIsoBiproduct`), and so is the tensor product in
  degree `n` (`CategoryTheory.GradedObject.Monoidal.tensorObjIsoBiproduct`).
* For graded objects indexed by an additive commutative group, such as `ℤ`, the coproduct over
  `p + q = m` defining `CategoryTheory.GradedObject.mapBifunctorMapObj` for `X` and `Y` reindexed
  by `p ↦ -p` is the coproduct over `a + b = n` for `X` and `Y`, when `m + n = 0`
  (`CategoryTheory.GradedObject.mapBifunctorMapObjNegIso`).
* For graded objects indexed by an additive group, tensoring with a graded object which is the
  tensor unit in every degree gives, in each degree, the coproduct of all the terms of the other
  factor (`CategoryTheory.GradedObject.Monoidal.tensorObjIsoSigmaOfIsoTensorUnit`). If it is the
  tensor unit in the degrees satisfying a predicate `S` and zero in the others, the tensor product
  in degree `n` is the coproduct of the terms `Y q` with `S (n - q)`
  (`CategoryTheory.GradedObject.Monoidal.tensorObjIsoSigmaOfIsoTensorUnitOfIsZero`).
* For an additive group `I`, left tensoring that preserves pair sums with constant right factor
  `𝟙_ C` preserves all `I`-indexed coproducts
  (`TauCeti.preservesColimitsOfShape_discrete_tensorLeft_of_hasGoodTensorTensor₂₃`).
  For infinite `I` this includes the triple sums
  (`hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃`).
* The inclusions of summands of a tensor product with equal bidegrees agree up to the
  identification of the summands (`CategoryTheory.GradedObject.Monoidal.eqToHom_comp_ιTensorObj`),
  and the unitors of graded objects act on the summands of bidegrees `(0, j)` and `(j, 0)` by the
  unitors of `C` (`CategoryTheory.GradedObject.Monoidal.ιTensorObj_leftUnitor_hom`,
  `CategoryTheory.GradedObject.Monoidal.ιTensorObj_rightUnitor_hom`). The identifications of the
  units of two gradings in degree `0` with `𝟙_ C` agree
  (`CategoryTheory.GradedObject.Monoidal.eqToHom_comp_tensorUnit₀_hom`).
* The tensor product of morphisms and the unitors of the monoidal category of graded objects are
  those of the namespace `CategoryTheory.GradedObject.Monoidal`
  (`CategoryTheory.GradedObject.tensorHom_eq`, `CategoryTheory.GradedObject.leftUnitor_eq`,
  `CategoryTheory.GradedObject.rightUnitor_eq`).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.GradedObject

variable {I J C : Type*} [Category* C]

/-- The map of coproducts over the fibre of `p : I → J` over `j` induced by a morphism of graded
objects is the map of colimits of the corresponding discrete diagrams. -/
lemma mapMap_eq_colimMap {X Y : GradedObject I C} (φ : X ⟶ Y) (p : I → J) [X.HasMap p]
    [Y.HasMap p] (j : J) :
    mapMap φ p j = colimMap (Discrete.natTrans fun i ↦ φ i.as.val :
      Discrete.functor (X.mapObjFun p j) ⟶ Discrete.functor (Y.mapObjFun p j)) := by
  refine mapObj_ext _ _ _ _ fun i hi ↦ ?_
  rw [ι_mapMap]
  -- `ιMapObj` is the colimit inclusion `Sigma.ι` of the discrete diagram `mapObjFun`
  exact (ι_colimMap (Discrete.natTrans fun i ↦ φ i.as.val :
    Discrete.functor (X.mapObjFun p j) ⟶ Discrete.functor (Y.mapObjFun p j)) ⟨⟨i, hi⟩⟩).symm

/-- A morphism of graded objects which is a monomorphism in each degree induces a monomorphism on
the coproducts over the fibre of `p : I → J` over `j`, when colimits of that shape preserve
monomorphisms. -/
lemma mono_mapMap {X Y : GradedObject I C} (φ : X ⟶ Y) (p : I → J) [X.HasMap p]
    [Y.HasMap p] (j : J) [HasColimitsOfShape (Discrete (p ⁻¹' {j})) C]
    [(colim : (Discrete (p ⁻¹' {j}) ⥤ C) ⥤ C).PreservesMonomorphisms]
    [hφ : ∀ i, Mono (φ i)] : Mono (mapMap φ p j) := by
  let α : Discrete.functor (X.mapObjFun p j) ⟶ Discrete.functor (Y.mapObjFun p j) :=
    Discrete.natTrans fun i ↦ φ i.as.val
  have : ∀ i, Mono (α.app i) := fun i ↦ inferInstanceAs (Mono (φ i.as.val))
  have : Mono α := NatTrans.mono_of_mono_app _
  rw [mapMap_eq_colimMap, ← colim_map]
  exact CategoryTheory.Functor.map_mono colim α

/-- A morphism of graded objects which is an epimorphism in each degree induces an epimorphism on
the coproducts over the fibre of `p : I → J` over `j`. -/
lemma epi_mapMap {X Y : GradedObject I C} (φ : X ⟶ Y) (p : I → J) [X.HasMap p]
    [Y.HasMap p] (j : J) [∀ i, Epi (φ i)] : Epi (mapMap φ p j) where
  left_cancellation g₁ g₂ h := mapObj_ext _ _ _ _ fun i hi ↦ by
    rw [← cancel_epi (φ i), ← ι_mapMap_assoc φ p i j hi, h, ι_mapMap_assoc]

/-- A morphism of graded objects which is an isomorphism in the degrees of the fibre of `p : I → J`
over `j` induces an isomorphism on the coproducts over that fibre. -/
lemma isIso_mapMap {X Y : GradedObject I C} (φ : X ⟶ Y) (p : I → J) [X.HasMap p]
    [Y.HasMap p] (j : J) (h : ∀ i, p i = j → IsIso (φ i)) : IsIso (mapMap φ p j) := by
  refine ⟨Y.descMapObj p fun i hi ↦ have := h i hi; inv (φ i) ≫ X.ιMapObj p i j hi, ?_, ?_⟩ <;>
  · ext i hi
    simp

/-- The map induced on `⨁_{r (i, j) = k} F(Xᵢ, Yⱼ)` by morphisms `f : X ⟶ X'` and `g : Y ⟶ Y'` of
graded objects is an isomorphism when `F(fᵢ, gⱼ)` is one for all `i` and `j` with `r (i, j) = k`. -/
lemma isIso_mapBifunctorMapMap {C₁ C₂ K : Type*} [Category* C₁] [Category* C₂]
    (F : C₁ ⥤ C₂ ⥤ C) (r : I × J → K) {X X' : GradedObject I C₁} {Y Y' : GradedObject J C₂}
    (f : X ⟶ X') (g : Y ⟶ Y') [(((mapBifunctor F I J).obj X).obj Y).HasMap r]
    [(((mapBifunctor F I J).obj X').obj Y').HasMap r] (k : K)
    (h : ∀ i j, r (i, j) = k → IsIso ((F.map (f i)).app (Y j) ≫ (F.obj (X' i)).map (g j))) :
    IsIso (mapBifunctorMapMap F r f g k) :=
  isIso_mapMap _ r k fun ⟨i, j⟩ hij ↦ h i j hij

/-- A short complex of graded objects which is exact in each degree induces an exact sequence on
the coproducts over the fibre of `p : I → J` over `j`, when coproducts of that shape are exact. -/
lemma exact_mapMap [Abelian C] (S : ShortComplex (GradedObject I C)) (p : I → J)
    [S.X₁.HasMap p] [S.X₂.HasMap p] [S.X₃.HasMap p] (j : J)
    [HasColimitsOfShape (Discrete (p ⁻¹' {j})) C]
    [HasExactColimitsOfShape (Discrete (p ⁻¹' {j})) C]
    (hS : ∀ i, (ShortComplex.mk (S.f i) (S.g i) (congr_fun S.zero i)).Exact) :
    (ShortComplex.mk (mapMap S.f p j) (mapMap S.g p j) (by
      rw [← Pi.comp_apply, ← mapMap_comp, S.zero]; ext; simp)).Exact := by
  -- the coproducts over the fibre are the colimits of the corresponding discrete diagrams, and
  -- `colim` is exact
  let T : ShortComplex (Discrete (p ⁻¹' {j}) ⥤ C) :=
    ShortComplex.mk (X₁ := Discrete.functor (S.X₁.mapObjFun p j))
      (X₂ := Discrete.functor (S.X₂.mapObjFun p j)) (X₃ := Discrete.functor (S.X₃.mapObjFun p j))
      (Discrete.natTrans fun i ↦ S.f i.as.val) (Discrete.natTrans fun i ↦ S.g i.as.val)
      (by ext i; exact congr_fun S.zero i.as.val)
  have hT : T.Exact := by
    rw [(jointlyReflectIsomorphisms_evaluation (Discrete (p ⁻¹' {j})) C).exact_iff]
    exact fun i ↦ hS i.as.val
  exact colim.exact_mapShortComplex hT (colimit.isColimit _) (colimit.isColimit _)
    (colimit.isColimit _) (mapMap S.f p j) (mapMap S.g p j)
    (fun i ↦ ι_mapMap S.f p i.as.val j i.as.property) (fun i ↦ ι_mapMap S.g p i.as.val j
        i.as.property)

/-- A short complex of graded objects which is short exact in each degree induces a short exact
sequence on the coproducts over the fibre of `p : I → J` over `j`, when coproducts of that shape
are exact. -/
lemma shortExact_mapMap [Abelian C] (S : ShortComplex (GradedObject I C)) (p : I → J)
    [S.X₁.HasMap p] [S.X₂.HasMap p] [S.X₃.HasMap p] (j : J)
    [HasColimitsOfShape (Discrete (p ⁻¹' {j})) C]
    [HasExactColimitsOfShape (Discrete (p ⁻¹' {j})) C]
    (hS : ∀ i, (ShortComplex.mk (S.f i) (S.g i) (congr_fun S.zero i)).ShortExact) :
    (ShortComplex.mk (mapMap S.f p j) (mapMap S.g p j) (by
      rw [← Pi.comp_apply, ← mapMap_comp, S.zero]; ext; simp)).ShortExact :=
  have (i : I) : Mono (S.f i) := (hS i).mono_f
  have (i : I) : Epi (S.g i) := (hS i).epi_g
  { exact := exact_mapMap S p j fun i ↦ (hS i).exact
    mono_f := mono_mapMap S.f p j
    epi_g := epi_mapMap S.g p j }

section Single

variable {I J K : Type*} {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  [HasZeroMorphisms C₃] (F : C₁ ⥤ C₂ ⥤ C₃) (r : I × J → K) (X : GradedObject I C₁)
  (Y : GradedObject J C₂) [HasMap (((mapBifunctor F I J).obj X).obj Y) r]

/-- `mapBifunctorMapObj F r X Y k` vanishes when each of its summands `(F.obj (X i)).obj (Y j)`
with `r (i, j) = k` vanishes. -/
lemma isZero_mapBifunctorMapObj {k : K}
    (h : ∀ i j, r ⟨i, j⟩ = k → IsZero ((F.obj (X i)).obj (Y j))) :
    IsZero (mapBifunctorMapObj F r X Y k) :=
  (IsZero.iff_id_eq_zero _).2 <| mapBifunctorMapObj_ext F r fun i j hij ↦
    (h i j hij).eq_of_src _ _

/-- The inclusion of the summand `(F.obj (X i)).obj (Y j)` into `mapBifunctorMapObj F r X Y k` is
an isomorphism when every other summand vanishes. -/
lemma isIso_ιMapBifunctorMapObj_of_isZero {i : I} {j : J} {k : K} (hij : r ⟨i, j⟩ = k)
    (h : ∀ i' j', r ⟨i', j'⟩ = k → (i', j') ≠ (i, j) → IsZero ((F.obj (X i')).obj (Y j'))) :
    IsIso (ιMapBifunctorMapObj F r X Y i j k hij) := by
  classical
  refine ⟨mapBifunctorMapObjDesc fun i' j' _ ↦ if hh : (i', j') = (i, j) then
      eqToHom (by obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hh; rfl) else 0,
    by simp, mapBifunctorMapObj_ext F r fun i' j' h' ↦ ?_⟩
  by_cases hh : (i', j') = (i, j)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hh
    simp
  · exact (h i' j' h' hh).eq_of_src _ _

end Single

namespace Monoidal

/-- In a degree `n`, the tensor product of two morphisms of graded objects is a monomorphism as soon
as each of its summands `f i ⊗ g j` is, when coproducts over the pairs `i + j = n` preserve
monomorphisms; for instance when there are finitely many such pairs in a category with finite
biproducts, or in a category of modules. -/
lemma mono_tensorHom [AddMonoid I] [MonoidalCategory C] {X₁ X₂ Y₁ Y₂ : GradedObject I C}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) [HasTensor X₁ Y₁] [HasTensor X₂ Y₂] (n : I)
    [HasColimitsOfShape (Discrete ((fun x : I × I ↦ x.1 + x.2) ⁻¹' {n})) C]
    [(colim : (Discrete ((fun x : I × I ↦ x.1 + x.2) ⁻¹' {n}) ⥤ C) ⥤ C).PreservesMonomorphisms]
    [∀ i j, Mono (f i ⊗ₘ g j)] : Mono (tensorHom f g n) := by
  unfold tensorHom mapBifunctorMapMap
  refine mono_mapMap _ _ n (hφ := fun ⟨i, j⟩ ↦ ?_)
  -- Compute the component of the bifunctor map to identify it with the tensor product.
  rw [Pi.comp_apply]
  dsimp only [mapBifunctor, curriedTensor]
  rw [← MonoidalCategory.tensorHom_def]
  infer_instance

/-- Tensoring a morphism of graded objects with the identity of `X` is, in each degree, the map of
coproducts induced by the morphisms `X i ◁ g j`. -/
lemma id_tensorHom_eq_mapMap [AddMonoid I] [MonoidalCategory C] (X : GradedObject I C)
    {Y Y' : GradedObject I C} (g : Y ⟶ Y') [HasTensor X Y] [HasTensor X Y'] (n : I) :
    tensorHom (𝟙 X) g n =
      mapMap (((mapBifunctor (curriedTensor C) I I).obj X).map g) (fun x ↦ x.1 + x.2) n := by
  dsimp [tensorHom, mapBifunctorMapMap]
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]

/-- Tensoring a morphism of graded objects with the identity of `Y` is, in each degree, the map of
coproducts induced by the morphisms `f i ▷ Y j`. -/
lemma tensorHom_id_eq_mapMap [AddMonoid I] [MonoidalCategory C] {X X' : GradedObject I C}
    (f : X ⟶ X') (Y : GradedObject I C) [HasTensor X Y] [HasTensor X' Y] (n : I) :
    tensorHom f (𝟙 Y) n =
      mapMap (((mapBifunctor (curriedTensor C) I I).map f).app Y) (fun x ↦ x.1 + x.2) n := by
  dsimp [tensorHom, mapBifunctorMapMap]
  simp only [CategoryTheory.Functor.map_id, Category.comp_id]

/-- The inclusion of the summand `X₁ i₁ ⊗ X₂ i₂` into the tensor product of graded objects in
degree `i₁ + i₂` is a split monomorphism in a category with zero morphisms, being a coprojection
into a coproduct. -/
instance isSplitMono_ιTensorObj [AddMonoid I] [MonoidalCategory C] [HasZeroMorphisms C]
    (X₁ X₂ : GradedObject I C) [HasTensor X₁ X₂] (i₁ i₂ i₁₂ : I) (h : i₁ + i₂ = i₁₂) :
    IsSplitMono (ιTensorObj X₁ X₂ i₁ i₂ i₁₂ h) :=
  -- `ιTensorObj` is the inclusion `ιMapObj` of the graded object `(i, j) ↦ X₁ i ⊗ X₂ j` by
  -- definition.
  isSplitMono_ιMapObj _ _ (i₁, i₂) i₁₂ h

/-- If `Y` vanishes outside degree `j`, the summand `X i ⊗ Y j` is all of the tensor product of
graded objects in degree `i + j`. -/
lemma isIso_ιTensorObj_of_isZero_right [AddMonoid I] [IsRightCancelAdd I] [MonoidalCategory C]
    [HasZeroMorphisms C] (X Y : GradedObject I C) [HasTensor X Y]
    [∀ i, (tensorLeft (X i)).PreservesZeroMorphisms] {j : I} (hY : ∀ j' ≠ j, IsZero (Y j'))
    (i n : I) (h : i + j = n) : IsIso (ιTensorObj X Y i j n h) :=
  isIso_ιMapBifunctorMapObj_of_isZero _ _ _ _ h fun i' j' h' hne ↦ (tensorLeft _).map_isZero <|
    hY j' fun hj ↦ hne <| by
      subst hj
      exact Prod.ext (add_right_cancel (h'.trans h.symm)) rfl

/-- If `X` vanishes outside degree `i`, the summand `X i ⊗ Y j` is all of the tensor product of
graded objects in degree `i + j`. -/
lemma isIso_ιTensorObj_of_isZero_left [AddMonoid I] [IsLeftCancelAdd I] [MonoidalCategory C]
    [HasZeroMorphisms C] (X Y : GradedObject I C) [HasTensor X Y]
    [∀ j, (tensorRight (Y j)).PreservesZeroMorphisms] {i : I} (hX : ∀ i' ≠ i, IsZero (X i'))
    (j n : I) (h : i + j = n) : IsIso (ιTensorObj X Y i j n h) :=
  isIso_ιMapBifunctorMapObj_of_isZero _ _ _ _ h fun i' j' h' hne ↦ (tensorRight _).map_isZero <|
    hX i' fun hi ↦ hne <| by
      subst hi
      exact Prod.ext rfl (add_left_cancel (h'.trans h.symm))

/-- If `Y` vanishes in every degree `j` with `i + j = n` for some `i`, the tensor product of graded
objects vanishes in degree `n`. -/
lemma isZero_tensorObj_of_isZero_right [AddMonoid I] [MonoidalCategory C] [HasZeroMorphisms C]
    (X Y : GradedObject I C) [HasTensor X Y] [∀ i, (tensorLeft (X i)).PreservesZeroMorphisms]
    {n : I} (hY : ∀ i j, i + j = n → IsZero (Y j)) : IsZero (tensorObj X Y n) :=
  isZero_mapBifunctorMapObj _ _ _ _ fun i j h ↦ (tensorLeft (X i)).map_isZero (hY i j h)

/-- If `X` vanishes in every degree `i` with `i + j = n` for some `j`, the tensor product of graded
objects vanishes in degree `n`. -/
lemma isZero_tensorObj_of_isZero_left [AddMonoid I] [MonoidalCategory C] [HasZeroMorphisms C]
    (X Y : GradedObject I C) [HasTensor X Y] [∀ j, (tensorRight (Y j)).PreservesZeroMorphisms]
    {n : I} (hX : ∀ i j, i + j = n → IsZero (X i)) : IsZero (tensorObj X Y n) :=
  isZero_mapBifunctorMapObj _ _ _ _ fun i j h ↦ (tensorRight (Y j)).map_isZero (hX i j h)

section SuccRight

variable [AddRightCancelMonoid I] [One I] [HasZeroMorphisms C] [MonoidalCategory C]
  (X Y : GradedObject I C) [HasTensor X (fun q ↦ Y (q + 1))]

open Classical in
/-- The component of the inverse of `tensorObjSuccIso` on the summand `X p ⊗ Y q` of degree
`m + 1`: the inclusion of the same summand of degree `m` if `q` is of the form `q' + 1`, and zero
otherwise. -/
private def tensorObjSuccInvComponent (m p q : I) (h : p + q = m + 1) :
    X p ⊗ Y q ⟶ tensorObj X (fun q ↦ Y (q + 1)) m :=
  if hq : ∃ q', q' + 1 = q then
    eqToHom (by rw [hq.choose_spec]) ≫ ιTensorObj X (fun q ↦ Y (q + 1)) p hq.choose m
      (add_right_cancel (by rw [add_assoc, hq.choose_spec, h]))
  else 0

private lemma tensorObjSuccInvComponent_add_one (m p q : I) (h : p + (q + 1) = m + 1)
    (h' : p + q = m) :
    tensorObjSuccInvComponent X Y m p (q + 1) h = ιTensorObj X (fun q ↦ Y (q + 1)) p q m h' := by
  -- the chosen predecessor of `q + 1` is `q`, by cancellation
  have key (a : I) (ha : a + 1 = q + 1) (h₁ : X p ⊗ Y (q + 1) = X p ⊗ Y (a + 1))
      (h₂ : p + a = m) : eqToHom h₁ ≫ ιTensorObj X (fun q ↦ Y (q + 1)) p a m h₂ =
        ιTensorObj X (fun q ↦ Y (q + 1)) p q m h' := by
    obtain rfl := add_right_cancel ha
    simp
  rw [tensorObjSuccInvComponent]
  split_ifs with hq
  · exact key _ hq.choose_spec _ _
  · exact absurd ⟨q, rfl⟩ hq

variable [∀ p, (tensorLeft (X p)).PreservesZeroMorphisms]
  (hY : ∀ q, (∀ q', q' + 1 ≠ q) → IsZero (Y q)) [HasTensor X Y] (m : I)

/-- If `Y` vanishes in every degree which is not of the form `q + 1`, as for graded objects indexed
by `ℕ` with `Y 0 = 0`, then the tensor product of `X` with `Y` shifted down by one in degree `m`
is the tensor product of `X` and `Y` in degree `m + 1`: both are the coproduct of the
`X p ⊗ Y (q + 1)` with `p + q = m`. -/
def tensorObjSuccIso : tensorObj X (fun q ↦ Y (q + 1)) m ≅ tensorObj X Y (m + 1) where
  hom := tensorObjDesc fun p q h ↦ ιTensorObj X Y p (q + 1) (m + 1) (by rw [← add_assoc, h])
  inv := tensorObjDesc (tensorObjSuccInvComponent X Y m)
  hom_inv_id := by
    ext p q h
    simp [tensorObjSuccInvComponent_add_one _ _ _ _ _ _ h]
  inv_hom_id := by
    ext p q h
    by_cases hq : ∃ q', q' + 1 = q
    · obtain ⟨q, rfl⟩ := hq
      have h' : p + q = m := add_right_cancel (b := 1) (by rw [add_assoc, h])
      simp [tensorObjSuccInvComponent_add_one _ _ _ _ _ _ h']
    · exact ((tensorLeft _).map_isZero (hY q (not_exists.1 hq))).eq_of_src _ _

/-- `tensorObjSuccIso` sends the summand `X p ⊗ Y (q + 1)` of degree `m` to the same summand of
degree `m + 1`. -/
@[reassoc (attr := simp)]
lemma ι_tensorObjSuccIso_hom (p q : I) (h : p + q = m) :
    ιTensorObj X (fun q ↦ Y (q + 1)) p q m h ≫ (tensorObjSuccIso X Y hY m).hom =
      ιTensorObj X Y p (q + 1) (m + 1) (by rw [← add_assoc, h]) := by
  simp [tensorObjSuccIso]

/-- The inverse of `tensorObjSuccIso` sends the summand `X p ⊗ Y (q + 1)` of degree `m + 1` to the
same summand of degree `m`. -/
@[reassoc (attr := simp)]
lemma ι_tensorObjSuccIso_inv (p q : I) (h : p + (q + 1) = m + 1) :
    ιTensorObj X Y p (q + 1) (m + 1) h ≫ (tensorObjSuccIso X Y hY m).inv =
      ιTensorObj X (fun q ↦ Y (q + 1)) p q m
        (add_right_cancel (b := 1) (by rw [add_assoc, h])) := by
  have h' : p + q = m := add_right_cancel (b := 1) (by rw [add_assoc, h])
  simp [tensorObjSuccIso, tensorObjSuccInvComponent_add_one _ _ _ _ _ _ h']

end SuccRight

section SuccLeft

variable [AddCancelCommMonoid I] [One I] [HasZeroMorphisms C] [MonoidalCategory C]
  (X Y : GradedObject I C) [HasTensor (fun p ↦ X (p + 1)) Y]

/-- `(p + 1) + q = (p + q) + 1` in an additive commutative monoid. -/
private lemma succ_add_eq {p q m : I} (h : p + q = m) : p + 1 + q = m + 1 := by
  rw [add_right_comm, h]

/-- `p + q = m` if `(p + 1) + q = m + 1` in an additive cancellative commutative monoid. -/
private lemma add_eq_of_succ_add_eq {p q m : I} (h : p + 1 + q = m + 1) : p + q = m :=
  add_right_cancel (b := 1) (by rw [← h, add_right_comm])

open Classical in
/-- The component of the inverse of `succTensorObjIso` on the summand `X p ⊗ Y q` of degree
`m + 1`: the inclusion of the same summand of degree `m` if `p` is of the form `p' + 1`, and zero
otherwise. -/
private def succTensorObjInvComponent (m p q : I) (h : p + q = m + 1) :
    X p ⊗ Y q ⟶ tensorObj (fun p ↦ X (p + 1)) Y m :=
  if hp : ∃ p', p' + 1 = p then
    eqToHom (by rw [hp.choose_spec]) ≫ ιTensorObj (fun p ↦ X (p + 1)) Y hp.choose q m
      (add_eq_of_succ_add_eq (by rw [hp.choose_spec, h]))
  else 0

private lemma succTensorObjInvComponent_add_one (m p q : I) (h : p + 1 + q = m + 1)
    (h' : p + q = m) :
    succTensorObjInvComponent X Y m (p + 1) q h = ιTensorObj (fun p ↦ X (p + 1)) Y p q m h' := by
  -- the chosen predecessor of `p + 1` is `p`, by cancellation
  have key (a : I) (ha : a + 1 = p + 1) (h₁ : X (p + 1) ⊗ Y q = X (a + 1) ⊗ Y q)
      (h₂ : a + q = m) : eqToHom h₁ ≫ ιTensorObj (fun p ↦ X (p + 1)) Y a q m h₂ =
        ιTensorObj (fun p ↦ X (p + 1)) Y p q m h' := by
    obtain rfl := add_right_cancel ha
    simp
  rw [succTensorObjInvComponent]
  split_ifs with hp
  · exact key _ hp.choose_spec _ _
  · exact absurd ⟨p, rfl⟩ hp

variable [∀ q, (tensorRight (Y q)).PreservesZeroMorphisms]
  (hX : ∀ p, (∀ p', p' + 1 ≠ p) → IsZero (X p)) [HasTensor X Y] (m : I)

/-- If `X` vanishes in every degree which is not of the form `p + 1`, as for graded objects indexed
by `ℕ` with `X 0 = 0`, then the tensor product of `X` shifted down by one with `Y` in degree `m` is
the tensor product of `X` and `Y` in degree `m + 1`: both are the coproduct of the
`X (p + 1) ⊗ Y q` with `p + q = m`.  This is the counterpart of `tensorObjSuccIso` for the first
factor. -/
def succTensorObjIso : tensorObj (fun p ↦ X (p + 1)) Y m ≅ tensorObj X Y (m + 1) where
  hom := tensorObjDesc fun p q h ↦ ιTensorObj X Y (p + 1) q (m + 1) (succ_add_eq h)
  inv := tensorObjDesc (succTensorObjInvComponent X Y m)
  hom_inv_id := by
    ext p q h
    simp [succTensorObjInvComponent_add_one _ _ _ _ _ _ h]
  inv_hom_id := by
    ext p q h
    by_cases hp : ∃ p', p' + 1 = p
    · obtain ⟨p, rfl⟩ := hp
      simp [succTensorObjInvComponent_add_one _ _ _ _ _ _ (add_eq_of_succ_add_eq h)]
    · exact ((tensorRight _).map_isZero (hX p (not_exists.1 hp))).eq_of_src _ _

/-- `succTensorObjIso` sends the summand `X (p + 1) ⊗ Y q` of degree `m` to the same summand of
degree `m + 1`. -/
@[reassoc (attr := simp)]
lemma ι_succTensorObjIso_hom (p q : I) (h : p + q = m) :
    ιTensorObj (fun p ↦ X (p + 1)) Y p q m h ≫ (succTensorObjIso X Y hX m).hom =
      ιTensorObj X Y (p + 1) q (m + 1) (by rw [add_right_comm, h]) := by
  simp [succTensorObjIso]

/-- The inverse of `succTensorObjIso` sends the summand `X (p + 1) ⊗ Y q` of degree `m + 1` to the
same summand of degree `m`. -/
@[reassoc (attr := simp)]
lemma ι_succTensorObjIso_inv (p q : I) (h : p + 1 + q = m + 1) :
    ιTensorObj X Y (p + 1) q (m + 1) h ≫ (succTensorObjIso X Y hX m).inv =
      ιTensorObj (fun p ↦ X (p + 1)) Y p q m
        (add_right_cancel (b := 1) (by rw [← h, add_right_comm])) := by
  simp [succTensorObjIso, succTensorObjInvComponent_add_one _ _ _ _ _ _ (add_eq_of_succ_add_eq h)]

end SuccLeft

end Monoidal

section EqToHom

variable {I J K : Type*} {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  (F : C₁ ⥤ C₂ ⥤ C₃) (r : I × J → K) (X : GradedObject I C₁) (Y : GradedObject J C₂)
  [HasMap (((mapBifunctor F I J).obj X).obj Y) r]

/-- The inclusions `ιMapBifunctorMapObj` of the summands of indices `(i, j)` and `(i', j')` with
`i = i'` and `j = j'` agree up to the identification of the summands. -/
@[reassoc]
lemma eqToHom_comp_ιMapBifunctorMapObj {i i' : I} {j j' : J} {k : K} (hi : i = i') (hj : j = j')
    (h : (F.obj (X i)).obj (Y j) = (F.obj (X i')).obj (Y j')) (h' : r ⟨i', j'⟩ = k)
    (h'' : r ⟨i, j⟩ = k) :
    eqToHom h ≫ ιMapBifunctorMapObj F r X Y i' j' k h' = ιMapBifunctorMapObj F r X Y i j k h'' := by
  subst hi hj
  simp

end EqToHom

namespace Monoidal

/-- The inclusions of the summands of bidegrees `(i, j)` and `(i', j')` of a tensor product of
graded objects agree when `i = i'` and `j = j'`, up to the identification of the summands. -/
@[reassoc]
lemma eqToHom_comp_ιTensorObj [AddMonoid I] [MonoidalCategory C] (X Y : GradedObject I C)
    [HasTensor X Y] {i i' j j' : I} (hi : i = i') (hj : j = j') (h : X i ⊗ Y j = X i' ⊗ Y j')
    (n : I) (h' : i' + j' = n) :
    eqToHom h ≫ ιTensorObj X Y i' j' n h' = ιTensorObj X Y i j n (by rw [hi, hj, h']) := by
  subst hi hj
  simp

end Monoidal

section Antidiagonal

/-! ### Graded objects indexed by a type with antidiagonals as finite biproducts -/

variable {I : Type*} [Add I] [Finset.HasAntidiagonal I]
  {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃] [HasZeroMorphisms C₃]
  (F : C₁ ⥤ C₂ ⥤ C₃) (X : GradedObject I C₁) (Y : GradedObject I C₂)
  [HasMap (((mapBifunctor F I I).obj X).obj Y) (fun x ↦ x.1 + x.2)] (n : I)
  [HasBiproduct fun x : Finset.antidiagonal n ↦ (F.obj (X x.val.1)).obj (Y x.val.2)]

/-- For graded objects indexed by a type with an addition and antidiagonals, such as `ℕ`, the
coproduct of the `(F.obj (X i)).obj (Y j)` with `i + j = n` is the biproduct of these objects
indexed by `Finset.antidiagonal n`. -/
noncomputable def mapBifunctorMapObjIsoBiproduct :
    mapBifunctorMapObj F (fun x ↦ x.1 + x.2) X Y n ≅
      ⨁ fun x : Finset.antidiagonal n ↦ (F.obj (X x.val.1)).obj (Y x.val.2) :=
  -- By definition, `((mapBifunctor F I I).obj X).obj Y` has the value `(F.obj (X i)).obj (Y j)` at
  -- `(i, j)`, and `mapBifunctorMapObj` is its `mapObj`.
  haveI : HasBiproduct fun x : Finset.antidiagonal n ↦ ((mapBifunctor F I I).obj X).obj Y x.val :=
    ‹HasBiproduct fun x : Finset.antidiagonal n ↦ (F.obj (X x.val.1)).obj (Y x.val.2)›
  (((mapBifunctor F I I).obj X).obj Y).mapObjIsoBiproduct (s := Subtype.val) Subtype.val_injective
    (fun x ↦ Finset.mem_antidiagonal.1 x.property)
    fun i hi hi' ↦ (hi' ⟨⟨i, Finset.mem_antidiagonal.2 hi⟩, rfl⟩).elim

/-- `mapBifunctorMapObjIsoBiproduct` sends the summand `(F.obj (X i)).obj (Y j)` to the
corresponding summand of the biproduct. -/
@[reassoc (attr := simp)]
lemma ι_mapBifunctorMapObjIsoBiproduct_hom (i j : I) (h : i + j = n) :
    ιMapBifunctorMapObj F (fun x ↦ x.1 + x.2) X Y i j n h ≫
        (mapBifunctorMapObjIsoBiproduct F X Y n).hom =
      biproduct.ι (fun x : Finset.antidiagonal n ↦ (F.obj (X x.val.1)).obj (Y x.val.2))
        ⟨(i, j), Finset.mem_antidiagonal.2 h⟩ :=
  -- As in the definition, and `ιMapBifunctorMapObj` is `ιMapObj` by definition.
  haveI : HasBiproduct fun x : Finset.antidiagonal n ↦ ((mapBifunctor F I I).obj X).obj Y x.val :=
    ‹HasBiproduct fun x : Finset.antidiagonal n ↦ (F.obj (X x.val.1)).obj (Y x.val.2)›
  (((mapBifunctor F I I).obj X).obj Y).ιMapObj_mapObjIsoBiproduct_hom (p := fun x ↦ x.1 + x.2)
    (j := n) Subtype.val_injective (fun x ↦ Finset.mem_antidiagonal.1 x.property) _
    ⟨(i, j), Finset.mem_antidiagonal.2 h⟩

/-- The inverse of `mapBifunctorMapObjIsoBiproduct` sends each summand of the biproduct to the
corresponding summand of `mapBifunctorMapObj`. -/
@[reassoc (attr := simp)]
lemma ι_mapBifunctorMapObjIsoBiproduct_inv (x : Finset.antidiagonal n) :
    biproduct.ι (fun x : Finset.antidiagonal n ↦ (F.obj (X x.val.1)).obj (Y x.val.2)) x ≫
        (mapBifunctorMapObjIsoBiproduct F X Y n).inv =
      ιMapBifunctorMapObj F _ X Y x.val.1 x.val.2 n (Finset.mem_antidiagonal.1 x.property) := by
  rw [Iso.comp_inv_eq, ι_mapBifunctorMapObjIsoBiproduct_hom]

end Antidiagonal

section Neg

/-! ### Reindexing by negation -/

variable {I : Type*} [AddCommGroup I]
  {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  (F : C₁ ⥤ C₂ ⥤ C₃) (X : GradedObject I C₁) (Y : GradedObject I C₂)
  [HasMap (((mapBifunctor F I I).obj X).obj Y) (fun x ↦ x.1 + x.2)]
  [HasMap (((mapBifunctor F I I).obj (fun p ↦ X (-p))).obj (fun q ↦ Y (-q)))
    (fun x ↦ x.1 + x.2)]
  {m n : I} (h : m + n = 0)

include h in
private lemma neg_add_neg_eq {p q : I} (hpq : p + q = m) : -p + -q = n := by
  rw [← neg_add, hpq, neg_eq_of_add_eq_zero_right h]

/-- The component of the inverse of `mapBifunctorMapObjNegIso` on the summand
`(F.obj (X p)).obj (Y q)`: the summand of `-p` and `-q`, read through `- -p = p` and `- -q = q`. -/
private noncomputable def mapBifunctorMapObjNegInvComponent (p q : I) (hpq : p + q = n) :
    (F.obj (X p)).obj (Y q) ⟶
      mapBifunctorMapObj F (fun x ↦ x.1 + x.2) (fun p ↦ X (-p)) (fun q ↦ Y (-q)) m :=
  eqToHom (by rw [neg_neg, neg_neg]) ≫
    ιMapBifunctorMapObj F _ (fun p ↦ X (-p)) (fun q ↦ Y (-q)) (-p) (-q) m
      (neg_add_neg_eq (n := m) (by rw [add_comm, h]) hpq)

/-- **Reindexing by negation**: for `m + n = 0`, the coproduct of the
`(F.obj (X (-p))).obj (Y (-q))` with `p + q = m` is the coproduct of the `(F.obj (X a)).obj (Y b)`
with `a + b = n`, the summand of `p` and `q` going to that of `-p` and `-q`. This identifies the
graded pieces of a bifunctor applied to graded objects indexed by `ℤ` when the grading is reversed,
as in passing between chain and cochain complexes. -/
noncomputable def mapBifunctorMapObjNegIso :
    mapBifunctorMapObj F (fun x ↦ x.1 + x.2) (fun p ↦ X (-p)) (fun q ↦ Y (-q)) m ≅
      mapBifunctorMapObj F (fun x ↦ x.1 + x.2) X Y n where
  hom := mapBifunctorMapObjDesc fun p q hpq ↦
    ιMapBifunctorMapObj F _ X Y (-p) (-q) n (neg_add_neg_eq h hpq)
  inv := mapBifunctorMapObjDesc (mapBifunctorMapObjNegInvComponent F X Y h)
  hom_inv_id := mapBifunctorMapObj_ext F _ fun p q hpq ↦ by
    simp only [ι_mapBifunctorMapObjDesc_assoc, ι_mapBifunctorMapObjDesc,
      mapBifunctorMapObjNegInvComponent, Category.comp_id]
    exact eqToHom_comp_ιMapBifunctorMapObj F _ (fun p ↦ X (-p)) (fun q ↦ Y (-q))
      (neg_neg p).symm (neg_neg q).symm _ _ hpq
  inv_hom_id := mapBifunctorMapObj_ext F _ fun p q hpq ↦ by
    simp only [ι_mapBifunctorMapObjDesc_assoc, mapBifunctorMapObjNegInvComponent,
      Category.assoc, ι_mapBifunctorMapObjDesc, Category.comp_id]
    exact eqToHom_comp_ιMapBifunctorMapObj F _ X Y (neg_neg p).symm (neg_neg q).symm _ _ hpq

/-- `mapBifunctorMapObjNegIso` sends the summand of `p` and `q` to the summand of `-p` and `-q`. -/
@[reassoc (attr := simp)]
lemma ι_mapBifunctorMapObjNegIso_hom (p q : I) (hpq : p + q = m) :
    ιMapBifunctorMapObj F (fun x ↦ x.1 + x.2) (fun p ↦ X (-p)) (fun q ↦ Y (-q)) p q m hpq ≫
        (mapBifunctorMapObjNegIso F X Y h).hom =
      ιMapBifunctorMapObj F (fun x ↦ x.1 + x.2) X Y (-p) (-q) n
        (by rw [← neg_add, hpq, neg_eq_of_add_eq_zero_right h]) := by
  simp [mapBifunctorMapObjNegIso]

/-- The inverse of `mapBifunctorMapObjNegIso` sends the summand of `a` and `b` to the summand of
`-a` and `-b`, read through `- -a = a` and `- -b = b`. -/
@[reassoc (attr := simp)]
lemma ι_mapBifunctorMapObjNegIso_inv (a b : I) (hab : a + b = n) :
    ιMapBifunctorMapObj F (fun x ↦ x.1 + x.2) X Y a b n hab ≫
        (mapBifunctorMapObjNegIso F X Y h).inv =
      eqToHom (by rw [neg_neg, neg_neg]) ≫
        ιMapBifunctorMapObj F (fun x ↦ x.1 + x.2) (fun p ↦ X (-p)) (fun q ↦ Y (-q)) (-a) (-b) m
          (by rw [← neg_add, hab, neg_eq_of_add_eq_zero_left h]) := by
  simp [mapBifunctorMapObjNegIso, mapBifunctorMapObjNegInvComponent]

end Neg

namespace Monoidal

section Antidiagonal

variable {I : Type*} [AddMonoid I] [Finset.HasAntidiagonal I] [MonoidalCategory C]
  [HasZeroMorphisms C] (X Y : GradedObject I C) [HasTensor X Y] (n : I)
  [HasBiproduct fun x : Finset.antidiagonal n ↦ X x.val.1 ⊗ Y x.val.2]

-- The summands `X i ⊗ Y j` are by definition those of `curriedTensor C`.
private instance : HasBiproduct fun x : Finset.antidiagonal n ↦
    ((curriedTensor C).obj (X x.val.1)).obj (Y x.val.2) :=
  ‹HasBiproduct fun x : Finset.antidiagonal n ↦ X x.val.1 ⊗ Y x.val.2›

/-- For graded objects indexed by an additive monoid with antidiagonals, such as `ℕ`, the tensor
product in degree `n` is the biproduct of the `X i ⊗ Y j` indexed by `Finset.antidiagonal n`. -/
noncomputable def tensorObjIsoBiproduct :
    tensorObj X Y n ≅ ⨁ fun x : Finset.antidiagonal n ↦ X x.val.1 ⊗ Y x.val.2 :=
  mapBifunctorMapObjIsoBiproduct (curriedTensor C) X Y n

/-- `tensorObjIsoBiproduct` sends the summand `X i ⊗ Y j` to the corresponding summand of the
biproduct. -/
@[reassoc (attr := simp)]
lemma ι_tensorObjIsoBiproduct_hom (i j : I) (h : i + j = n) :
    ιTensorObj X Y i j n h ≫ (tensorObjIsoBiproduct X Y n).hom =
      biproduct.ι (fun x : Finset.antidiagonal n ↦ X x.val.1 ⊗ Y x.val.2)
        ⟨(i, j), Finset.mem_antidiagonal.2 h⟩ :=
  ι_mapBifunctorMapObjIsoBiproduct_hom (curriedTensor C) X Y n i j h

/-- The inverse of `tensorObjIsoBiproduct` sends each summand of the biproduct to the
corresponding summand of the tensor product. -/
@[reassoc (attr := simp)]
lemma ι_tensorObjIsoBiproduct_inv (x : Finset.antidiagonal n) :
    biproduct.ι (fun x : Finset.antidiagonal n ↦ X x.val.1 ⊗ Y x.val.2) x ≫
        (tensorObjIsoBiproduct X Y n).inv =
      ιTensorObj X Y x.val.1 x.val.2 n (Finset.mem_antidiagonal.1 x.property) :=
  ι_mapBifunctorMapObjIsoBiproduct_inv (curriedTensor C) X Y n x

end Antidiagonal

section TensorUnit

variable [AddGroup I] [MonoidalCategory C] (X Y : GradedObject I C) [HasTensor X Y]
  [HasCoproduct Y]

/-- **Tensoring with a graded object which is the unit in every degree.** If every `X p` is
isomorphic to the tensor unit, the tensor product `X ⊗ Y` in degree `n` is the coproduct of all
the `Y q`: the summand `X (n - q) ⊗ Y q ≅ 𝟙_ C ⊗ Y q ≅ Y q` goes to the summand `Y q`. -/
def tensorObjIsoSigmaOfIsoTensorUnit (eX : ∀ p, X p ≅ 𝟙_ C) (n : I) :
    tensorObj X Y n ≅ ∐ Y where
  hom := tensorObjDesc fun p q _ ↦ (eX p).hom ▷ Y q ≫ (λ_ (Y q)).hom ≫ Sigma.ι Y q
  inv := Sigma.desc fun q ↦ (λ_ (Y q)).inv ≫ (eX (n - q)).inv ▷ Y q ≫
    ιTensorObj X Y (n - q) q n (sub_add_cancel n q)
  hom_inv_id := by
    refine tensorObj_ext _ _ fun p q h ↦ ?_
    obtain rfl : p = n - q := eq_sub_of_add_eq h
    simp [ι_tensorObjDesc_assoc, ← comp_whiskerRight_assoc]
  inv_hom_id := by
    refine Sigma.hom_ext _ _ fun q ↦ ?_
    simp [ι_tensorObjDesc, ← comp_whiskerRight_assoc]

/-- On the summand `X p ⊗ Y q`, the isomorphism `tensorObjIsoSigmaOfIsoTensorUnit` is
`X p ⊗ Y q ≅ 𝟙_ C ⊗ Y q ≅ Y q` followed by the inclusion of the summand `Y q`. -/
@[reassoc (attr := simp)]
lemma ι_tensorObjIsoSigmaOfIsoTensorUnit_hom (eX : ∀ p, X p ≅ 𝟙_ C) (p q n : I)
    (h : p + q = n) :
    ιTensorObj X Y p q n h ≫ (tensorObjIsoSigmaOfIsoTensorUnit X Y eX n).hom =
      (eX p).hom ▷ Y q ≫ (λ_ (Y q)).hom ≫ Sigma.ι Y q := by
  simp [tensorObjIsoSigmaOfIsoTensorUnit]

/-- On the summand `Y q`, the inverse of `tensorObjIsoSigmaOfIsoTensorUnit` is
`Y q ≅ 𝟙_ C ⊗ Y q ≅ X (n - q) ⊗ Y q` followed by the inclusion of the summand `X (n - q) ⊗ Y q`. -/
@[reassoc (attr := simp)]
lemma ι_tensorObjIsoSigmaOfIsoTensorUnit_inv (eX : ∀ p, X p ≅ 𝟙_ C) (n q : I) :
    Sigma.ι Y q ≫ (tensorObjIsoSigmaOfIsoTensorUnit X Y eX n).inv =
      (λ_ (Y q)).inv ≫ (eX (n - q)).inv ▷ Y q ≫
        ιTensorObj X Y (n - q) q n (sub_add_cancel n q) := by
  simp [tensorObjIsoSigmaOfIsoTensorUnit]

end TensorUnit

section TensorUnitOfIsZero

variable [AddGroup I] [MonoidalCategory C] [HasZeroMorphisms C] (X Y : GradedObject I C)
  [HasTensor X Y] [∀ q, (tensorRight (Y q)).PreservesZeroMorphisms] (S : I → Prop)
  [DecidablePred S] (n : I) [HasCoproduct fun q : {q // S (n - q)} ↦ Y q]

/-- **Tensoring with a graded object which is the unit in some degrees and zero in the others.**
If `X p` is isomorphic to the tensor unit when `S p` holds and is zero otherwise, the tensor
product `X ⊗ Y` in degree `n` is the coproduct of the `Y q` with `S (n - q)`: the summand
`X (n - q) ⊗ Y q ≅ 𝟙_ C ⊗ Y q ≅ Y q` goes to the summand `Y q`, and the other summands vanish. -/
def tensorObjIsoSigmaOfIsoTensorUnitOfIsZero (eX : ∀ p, S p → (X p ≅ 𝟙_ C))
    (hX : ∀ p, ¬S p → IsZero (X p)) :
    tensorObj X Y n ≅ ∐ fun q : {q // S (n - q)} ↦ Y q where
  hom := tensorObjDesc fun p q h ↦
    if hp : S p then
      (eX p hp).hom ▷ Y q ≫ (λ_ (Y q)).hom ≫
        Sigma.ι (fun q : {q // S (n - q)} ↦ Y q) ⟨q, eq_sub_of_add_eq h ▸ hp⟩
    else 0
  inv := Sigma.desc fun q ↦ (λ_ (Y q.val)).inv ≫ (eX (n - q.val) q.property).inv ▷ Y q.val ≫
    ιTensorObj X Y (n - q.val) q.val n (sub_add_cancel n q.val)
  hom_inv_id := by
    refine tensorObj_ext _ _ fun p q h ↦ ?_
    obtain rfl : p = n - q := eq_sub_of_add_eq h
    by_cases hp : S (n - q)
    · simp [ι_tensorObjDesc_assoc, hp, ← comp_whiskerRight_assoc]
    · exact ((tensorRight (Y q)).map_isZero (hX _ hp)).eq_of_src _ _
  inv_hom_id := by
    refine Sigma.hom_ext _ _ fun q ↦ ?_
    simp [ι_tensorObjDesc, q.property, ← comp_whiskerRight_assoc]

/-- On a summand `X p ⊗ Y q` with `S p`, the isomorphism
`tensorObjIsoSigmaOfIsoTensorUnitOfIsZero` is `X p ⊗ Y q ≅ 𝟙_ C ⊗ Y q ≅ Y q` followed by the
inclusion of the summand `Y q`. -/
@[reassoc (attr := simp)]
lemma ι_tensorObjIsoSigmaOfIsoTensorUnitOfIsZero_hom (eX : ∀ p, S p → (X p ≅ 𝟙_ C))
    (hX : ∀ p, ¬S p → IsZero (X p)) (p q : I) (h : p + q = n) (hp : S p) :
    ιTensorObj X Y p q n h ≫ (tensorObjIsoSigmaOfIsoTensorUnitOfIsZero X Y S n eX hX).hom =
      (eX p hp).hom ▷ Y q ≫ (λ_ (Y q)).hom ≫
        Sigma.ι (fun q : {q // S (n - q)} ↦ Y q) ⟨q, eq_sub_of_add_eq h ▸ hp⟩ := by
  simp [tensorObjIsoSigmaOfIsoTensorUnitOfIsZero, ι_tensorObjDesc, hp]

/-- On the summand `Y q`, the inverse of `tensorObjIsoSigmaOfIsoTensorUnitOfIsZero` is
`Y q ≅ 𝟙_ C ⊗ Y q ≅ X (n - q) ⊗ Y q` followed by the inclusion of the summand
`X (n - q) ⊗ Y q`. -/
@[reassoc (attr := simp)]
lemma ι_tensorObjIsoSigmaOfIsoTensorUnitOfIsZero_inv (eX : ∀ p, S p → (X p ≅ 𝟙_ C))
    (hX : ∀ p, ¬S p → IsZero (X p)) (q : {q // S (n - q)}) :
    Sigma.ι (fun q : {q // S (n - q)} ↦ Y q) q ≫
        (tensorObjIsoSigmaOfIsoTensorUnitOfIsZero X Y S n eX hX).inv =
      (λ_ (Y q.val)).inv ≫ (eX (n - q.val) q.property).inv ▷ Y q.val ≫
        ιTensorObj X Y (n - q.val) q.val n (sub_add_cancel n q.val) := by
  simp [tensorObjIsoSigmaOfIsoTensorUnitOfIsZero]

end TensorUnitOfIsZero

section Unitor

variable [AddMonoid I] [DecidableEq I] [MonoidalCategory C] [HasInitial C]

/-- The identifications `tensorUnit₀` of the units of graded objects in degree `0` with `𝟙_ C`
agree for any two gradings, up to the identification of the units in degree `0`. -/
@[reassoc (attr := simp)]
lemma eqToHom_comp_tensorUnit₀_hom {K : Type*} [AddMonoid K] [DecidableEq K]
    (h : (tensorUnit : GradedObject I C) 0 = (tensorUnit : GradedObject K C) 0) :
    eqToHom h ≫ tensorUnit₀.hom = tensorUnit₀.hom :=
  -- Both `tensorUnit₀` are `eqToIso` by definition of `singleObjApplyIsoOfEq`.
  eqToHom_trans h (by simp [tensorUnit, single])

/-- The left unitor of graded objects on the summand `tensorUnit 0 ⊗ X j` of degree `j`. -/
@[reassoc]
lemma ιTensorObj_leftUnitor_hom
    [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
    (X : GradedObject I C) (j : I) :
    ιTensorObj tensorUnit X 0 j j (zero_add j) ≫ (leftUnitor X).hom j =
      tensorUnit₀.hom ▷ X j ≫ (λ_ (X j)).hom := by
  rw [← cancel_mono ((leftUnitor X).inv j), Category.assoc, Iso.hom_inv_id_eval,
    Category.comp_id, leftUnitor_inv_apply]
  simp [← comp_whiskerRight_assoc]

/-- The right unitor of graded objects on the summand `X j ⊗ tensorUnit 0` of degree `j`. -/
@[reassoc]
lemma ιTensorObj_rightUnitor_hom
    [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
    (X : GradedObject I C) (j : I) :
    ιTensorObj X tensorUnit j 0 j (add_zero j) ≫ (rightUnitor X).hom j =
      X j ◁ tensorUnit₀.hom ≫ (ρ_ (X j)).hom := by
  rw [← cancel_mono ((rightUnitor X).inv j), Category.assoc, Iso.hom_inv_id_eval,
    Category.comp_id, rightUnitor_inv_apply]
  simp [← whiskerLeft_comp_assoc]

end Unitor

end Monoidal

section MonoidalCategory

variable [AddMonoid I] [MonoidalCategory C]
  [∀ X₁ X₂ : GradedObject I C, HasTensor X₁ X₂]
  [∀ X₁ X₂ X₃ : GradedObject I C, HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject I C, HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [DecidableEq I] [HasInitial C]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject I C, HasTensor₄ObjExt X₁ X₂ X₃ X₄]

/-- The tensor product of morphisms in the monoidal category of graded objects is
`GradedObject.Monoidal.tensorHom`, for which the formulas on summands are stated. -/
lemma tensorHom_eq {X₁ X₂ Y₁ Y₂ : GradedObject I C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    f ⊗ₘ g = Monoidal.tensorHom f g :=
  rfl

/-- The left unitor of the monoidal category of graded objects is
`GradedObject.Monoidal.leftUnitor`, for which the formulas on summands are stated. -/
lemma leftUnitor_eq (X : GradedObject I C) : λ_ X = Monoidal.leftUnitor X :=
  rfl

/-- The right unitor of the monoidal category of graded objects is
`GradedObject.Monoidal.rightUnitor`, for which the formulas on summands are stated. -/
lemma rightUnitor_eq (X : GradedObject I C) : ρ_ X = Monoidal.rightUnitor X :=
  rfl

end MonoidalCategory

variable [MonoidalCategory C]

/-- If tensoring on the left by `M` preserves the pair sums with constant right factor `𝟙_ C`,
it preserves all coproducts indexed by `I`. -/
lemma _root_.TauCeti.preservesColimitsOfShape_discrete_tensorLeft_of_hasGoodTensorTensor₂₃
    [AddGroup I] (M : C)
    [H : ∀ U, HasGoodTensorTensor₂₃ (fun _ : I ↦ M) U (fun _ ↦ 𝟙_ C)] :
    PreservesColimitsOfShape (Discrete I) (tensorLeft M) := by
  let A := {p : I × I // p.1 + p.2 = 0}
  let e : A ≃ I :=
    ⟨fun p ↦ p.val.1, fun k ↦ ⟨(k, -k), by simp⟩,
      fun p ↦ Subtype.ext (Prod.ext rfl (eq_neg_of_add_eq_zero_right p.property).symm),
      fun _ ↦ rfl⟩
  apply +allowSynthFailures preservesColimitsOfShape_of_equiv (Discrete.equivalence e)
  refine ⟨fun {K} ↦ ?_⟩
  -- The degree-zero pair diagram for U and the constant unit recovers K by the right unitor.
  let U : GradedObject I C := fun k ↦ K.obj ⟨e.symm k⟩
  let J := Discrete.functor fun p : A ↦ U (e p) ⊗ 𝟙_ C
  have : PreservesColimit J (tensorLeft M) := H U 0 0
  refine preservesColimit_of_iso_diagram _ (K₁ := J) (Discrete.natIso fun p ↦ ?_)
  exact (ρ_ (U (e p.as))) ≪≫ K.mapIso (eqToIso (by simp))

/-- For an infinite grading group, if tensoring on the left by each component of `W` preserves the
pair sums with constant right factor `𝟙_ C`, it preserves the triple sums. This is the
`HasTensor₄ObjExt` hypothesis of fourfold tensor extensionality (`tensorObj₄_ext`), which also
requires `HasGoodTensorTensor₂₃ X Y Z`. -/
lemma hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃ [AddGroup I] [Infinite I]
    (W X Y Z : GradedObject I C)
    [H : ∀ U, HasGoodTensorTensor₂₃ W U (fun _ ↦ 𝟙_ C)] : HasTensor₄ObjExt W X Y Z := by
  intro i j
  -- The first two coordinates determine a triple with sum `j`, and `I × I` has as many elements
  -- as `I`.
  let f : I × I ≃ {p : I × I × I // p.1 + p.2.1 + p.2.2 = j} :=
    ⟨fun q ↦ ⟨(q.1, q.2, -(q.1 + q.2) + j), add_neg_cancel_left _ _⟩,
      fun p ↦ (p.val.1, p.val.2.1), fun _ ↦ rfl,
      fun p ↦ Subtype.ext (Prod.ext rfl (Prod.ext rfl (neg_add_eq_of_eq_add p.property.symm)))⟩
  obtain ⟨g⟩ : Nonempty (I ≃ I × I) :=
    Cardinal.eq.1 (by simp [Cardinal.mul_eq_self (Cardinal.aleph0_le_mk I)])
  let e := g.trans f
  have := TauCeti.preservesColimitsOfShape_discrete_tensorLeft_of_hasGoodTensorTensor₂₃
    (I := I) (W i) (H := fun U _ ↦ H U i)
  have := preservesColimitsOfShape_of_equiv (Discrete.equivalence e) (tensorLeft (W i))
  infer_instance

end CategoryTheory.GradedObject
