/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakEquivalence
public import TauCeti.CategoryTheory.Exact.QConstruction.Functor
public import TauCeti.CategoryTheory.Exact.Resolving.Dimension
import Mathlib.CategoryTheory.MorphismProperty.Comma
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Op
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Properties
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.TheoremA
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.MappingSpace
import TauCeti.CategoryTheory.EssentialImage
import TauCeti.CategoryTheory.Exact.QConstruction.DirectedUnion
import TauCeti.CategoryTheory.Exact.QConstruction.Opposite

/-!
# The Resolution theorem for the Q-construction

Let `E` be an exact category and `P` a resolving property of its objects: `P` is closed under
extensions and under kernels of deflations between its objects, and every object `X` has a finite
resolution by objects of `P`. Then the inclusion of the full exact subcategory on `P` induces a
homotopy equivalence `BQ(P) → BQ(E)` (Quillen). The lengths of the resolutions need not be bounded.

The result is stated for a fully faithful functor `F : B ⥤ C` from an exact category `E'` to an
exact category `E` that preserves and reflects conflations and whose essential image is resolving.

A deflation `P₀ ↠ X` from an object of `P` onto each `X`, without finite resolutions, is not
enough: for the finitely generated modules over `k[ε]/(ε²)`, with `P` the free modules, the
Grothendieck groups of `P` and of all modules are both `ℤ`, but the inclusion induces multiplication
by two.

## Outline of the proof

The objects with a `P`-resolution of length at most `n` form an exact category `Hₙ`, with `H₀ = P`.
Every object of `Hₙ₊₁` has an `Hₙ`-resolution of length at most one, and `Q(E)` is the colimit of
the categories `Q(Hₙ)`. So it suffices to treat resolutions of length at most one. In that case `P`
is closed under all admissible subobjects, not only under kernels of deflations between objects of
`P`, and the proof uses this throughout.

Let `Q_P` be the full subcategory of `Q(E)` on the objects in the essential image `P` of `F`. The
functor `Q(E') ⥤ Q(E)` factors through `Q_P`, and Quillen's Theorem A applies to both factors.

* For `Q(E') ⥤ Q_P` and an object `Y` of `Q_P`, an object of the comma category over `Y` is a
  Q-morphism `F W ↞ F M ↣ Y`, whose middle term lies in the image of `F` because `P` is closed
  under admissible subobjects. Since Q-morphisms are monomorphisms, the comma category is a
  preorder, and it contracts by `(F W ↞ F M ↣ Y) ≤ (F M = F M ↣ Y) ≥ (0 = 0 ↣ Y)`.
* For the inclusion `Q_P ⥤ Q(E)` and an object `X` of `Q(E)`, an object of the comma category under
  `X` is a Q-morphism `X ↞ M ↣ Y` with `M` and `Y` in `P`. Those of the form `X ↞ M = M` are
  coreflective, and form the opposite of the category of deflations `M ↠ X` with `M` in `P`. The
  latter contracts by `M ↞ M ×_X P₀ ↠ P₀` for a conflation `P₁ ↣ P₀ ↠ X` with `P₀` and `P₁` in `P`.

## Main definitions

* `TauCeti.ExactStructure.QConstruction.mapHomotopyEquivOfIsResolving`: the homotopy equivalence
  `BQ(E') ≃ BQ(E)` induced by `F`.
* `TauCeti.ExactStructure.QConstruction.resolvingSubcategoryHomotopyEquiv`: the homotopy equivalence
  `BQ(P) ≃ BQ(E)` induced by the inclusion of a resolving subcategory.
* `TauCeti.ExactStructure.QConstruction.admitsFiniteResolutionHomotopyEquiv`: the homotopy
  equivalence from `BQ(P)` for a preresolving `P` to `BQ` of the objects with finite resolutions.

## Main results

* `TauCeti.ExactStructure.QConstruction.weakEquivalence_nerveMap_map_of_isResolving`: the functor
  `Q(E') ⥤ Q(E)` induces a weak equivalence of nerves.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §4, Theorem 3 and its Corollary 1, pp. 108--111.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter V, Section 3.
-/

public section

open CategoryTheory CategoryTheory.Functor Limits ZeroObject HomotopicalAlgebra
  SSet.modelCategoryQuillen TauCeti.CategoryTheory TauCeti.CategoryTheory.classifyingSpace

universe v u

namespace TauCeti.ExactStructure.QConstruction

/-! ### Deflations from objects of `P` onto a fixed object -/

section Cover

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P : ObjectProperty C} {X : C}

variable (E P X) in
/-- The category of deflations `V ↠ X` from an object `V` of `P`, whose morphisms are the
deflations over `X`. -/
private abbrev Cover : Type (max u v) :=
  MorphismProperty.CostructuredArrow E.deflations (E.deflations.inverseImage P.ι) P.ι X

/-- If `X` is the quotient of a conflation `P₁ ↣ P₀ ↠ X` with `P₀` and `P₁` in `P`, then the
deflations onto `X` from objects of `P` form a category with contractible classifying space: the
projections `V ↞ V ×_X P₀ ↠ P₀` join the identity functor to a constant functor. -/
private theorem contractibleSpace_classifyingSpace_cover [E.IsResolving P] {S : ShortComplex C}
    (hS : E.Conflation S) (h₁ : P S.X₁) (h₂ : P S.X₂) :
    ContractibleSpace (classifyingSpace (Cover E P S.X₃)) := by
  have hpb (A : Cover E P S.X₃) : HasPullback A.hom S.g :=
    have := E.hasPullbacks_deflations.hasPullback A.hom (E.isDeflation_g hS)
    hasPullback_symmetry _ _
  have hfst (A : Cover E P S.X₃) : E.IsDeflation (pullback.fst A.hom S.g) :=
    E.deflations.pullback_fst _ _ (E.isDeflation_g hS)
  -- The kernel of the first projection is `S.X₁`, so the fibre product lies in `P`.
  have hP (A : Cover E P S.X₃) : P (pullback A.hom S.g) := by
    have := E.conflation_baseChange hS (IsPullback.of_hasPullback A.hom S.g).flip
    rw [baseChange_def] at this
    exact (IsResolving.isExtensionClosed (E := E)).prop_X₂ this h₁ A.left.property
  have hw {A A' : Cover E P S.X₃} (f : A ⟶ A') : f.left.hom ≫ A'.hom = A.hom := by simp
  let m {A A' : Cover E P S.X₃} (f : A ⟶ A') : pullback A.hom S.g ⟶ pullback A'.hom S.g :=
    pullback.lift (pullback.fst _ _ ≫ f.left.hom) (pullback.snd _ _)
      (by rw [Category.assoc, hw, pullback.condition])
  have hm {A A' A'' : Cover E P S.X₃} (f : A ⟶ A') (g : A' ⟶ A'') : m (f ≫ g) = m f ≫ m g := by
    apply pullback.hom_ext <;> simp [m]
  -- `CostructuredArrow.homMk_left` does not rewrite the morphisms below, whose objects are built by
  -- `.mk`, so the identities between them are given as terms in `C`.
  let T : Cover E P S.X₃ ⥤ Cover E P S.X₃ :=
    { obj A := .mk _ (A := ⟨pullback A.hom S.g, hP A⟩) (pullback.fst A.hom S.g ≫ A.hom)
        (E.isDeflation_comp _ _ (hfst A) A.prop)
      map f := MorphismProperty.CostructuredArrow.homMk (ObjectProperty.homMk (m f))
        (E.deflations.pullbackLift_fst_snd _ (hw f).symm f.prop_hom_left) (by simp [m, hw])
      map_id A := by ext; simp [m]
      map_comp f g := by ext; exact hm f g }
  let α : T ⟶ 𝟭 _ :=
    { app A := MorphismProperty.CostructuredArrow.homMk
        (ObjectProperty.homMk (pullback.fst A.hom S.g)) (hfst A)
      naturality _ _ _ := by ext; exact pullback.lift_fst _ _ _ }
  let β : T ⟶ (Functor.const _).obj (.mk _ (A := ⟨S.X₂, h₂⟩) S.g (E.isDeflation_g hS)) :=
    { app A := MorphismProperty.CostructuredArrow.homMk
        (ObjectProperty.homMk (pullback.snd A.hom S.g))
        (E.deflations.pullback_snd _ _ A.prop)
        pullback.condition.symm
      naturality _ _ _ := by
        ext; exact (pullback.lift_snd _ _ _).trans (Category.comp_id _).symm }
  exact contractibleSpace_classifyingSpace_of_zigzag ((Zigzag.of_inv α).trans (Zigzag.of_hom β))

end Cover

/-! ### The full subcategory of the Q-construction on the objects of `P` -/

/-- The objects of `Q(E)` satisfying a property `P` of the objects of `C`. -/
private abbrev objProp {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] (E : ExactStructure C) (P : ObjectProperty C) :
    ObjectProperty E.QConstruction :=
  fun Z ↦ P Z.obj

section Under

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P : ObjectProperty C}

/-! An object `Z` of `Q(E)` and `mk E Z.obj` agree only by unfolding `mk` and `obj`, and so do
`(map hF).obj (mk E' W)` and `mk E (F.obj W)`. Rewriting does not see through this, so below the
identities between Q-morphisms are composed as terms. -/

/-- The object `X ↞ V` of the comma category under `X` given by a deflation `V ↠ X`. -/
private noncomputable abbrev coverObj {X : C} (A : Cover E P X) :
    StructuredArrow (mk E X) (objProp E P).ι :=
  StructuredArrow.mk (S := mk E X) (T := (objProp E P).ι)
    (Y := ⟨mk E A.left.obj, A.left.property⟩) (ofDeflation A.hom A.prop)

variable (E P) in
/-- The functor sending a deflation `V ↠ X` to the reversed Q-morphism `X ↞ V`. -/
private noncomputable def coverFunctor (X : C) :
    (Cover E P X)ᵒᵖ ⥤ StructuredArrow (mk E X) (objProp E P).ι where
  obj A := coverObj A.unop
  map {A A'} f := StructuredArrow.homMk (f := coverObj A.unop) (f' := coverObj A'.unop)
    (ObjectProperty.homMk (ofDeflation (X := A'.unop.left.obj) (Y := A.unop.left.obj)
      f.unop.left.hom f.unop.prop_hom_left))
    ((ofDeflation_comp f.unop.prop_hom_left A.unop.prop).symm.trans
      (ofDeflation_inj.2 (by simp)))
  map_id A := by ext; exact ofDeflation_id _
  map_comp f g := by ext; exact ofDeflation_comp _ _

/-- The Q-morphism underlying the image under `coverFunctor E P X` of a deflation over `X` is the
reversed deflation. -/
private theorem coverFunctor_map_right_hom {X : C} {A A' : (Cover E P X)ᵒᵖ} (f : A ⟶ A') :
    ((coverFunctor E P X).map f).right.hom =
      ofDeflation f.unop.left.hom f.unop.prop_hom_left :=
  rfl

/-- If `P` is closed under admissible subobjects, the functor `coverFunctor E P X` is a left
adjoint. Its right adjoint sends `X ↞ M ↣ Y` to the deflation `M ↠ X`. -/
private theorem isLeftAdjoint_coverFunctor
    (hsub : ∀ {S : ShortComplex C}, E.Conflation S → P S.X₂ → P S.X₁) (X : C) :
    (coverFunctor E P X).IsLeftAdjoint := by
  refine isLeftAdjoint_iff_hasTerminal_costructuredArrow.2 fun U ↦ ?_
  obtain ⟨M, p, hp, i, hi, h⟩ := homMk_surjective (X := X) (Y := U.right.obj.obj) U.hom
  obtain ⟨Z, q, w, hS⟩ := (ConflationClass.isInflation_iff E.toConflationClass _).1 hi
  let A₀ : Cover E P X := .mk _ (A := ⟨M, hsub hS U.right.property⟩) p hp
  let T : CostructuredArrow (coverFunctor E P X) U := CostructuredArrow.mk (Y := Opposite.op A₀)
    (StructuredArrow.homMk (f := coverObj A₀) (ObjectProperty.homMk (ofInflation i hi))
      ((ofDeflation_comp_ofInflation hp hi).trans h))
  have hex (A : CostructuredArrow (coverFunctor E P X) U) : Nonempty (A ⟶ T) := by
    obtain ⟨r, hr, hrq, hk⟩ := exists_homMk_of_ofDeflation_comp_eq (X := X)
      (V := A.left.unop.left.obj) (Y := U.right.obj.obj) (hp := hp) (hi := hi)
      (hq := A.left.unop.prop) A.hom.right.hom ((StructuredArrow.w A.hom).trans h.symm)
    refine ⟨CostructuredArrow.homMk (Quiver.Hom.op
      (MorphismProperty.CostructuredArrow.homMk (ObjectProperty.homMk r) hr hrq)) ?_⟩
    ext
    rw [StructuredArrow.comp_right, ObjectProperty.FullSubcategory.comp_hom,
      coverFunctor_map_right_hom]
    exact (ofDeflation_comp_ofInflation hr hi).trans hk
  have huniq (A : CostructuredArrow (coverFunctor E P X) U) (f g : A ⟶ T) : f = g := by
    have key (f : A ⟶ T) : ofDeflation f.left.unop.left.hom f.left.unop.prop_hom_left ≫
        ofInflation i hi = A.hom.right.hom := by
      rw [← CostructuredArrow.w f, StructuredArrow.comp_right,
        ObjectProperty.FullSubcategory.comp_hom, coverFunctor_map_right_hom]
      rfl -- `T.hom` is given by `ofInflation i hi`
    ext
    exact ofDeflation_inj.1 ((cancel_mono (ofInflation i hi)).1 ((key f).trans (key g).symm))
  have (A : CostructuredArrow (coverFunctor E P X) U) : Unique (A ⟶ T) :=
    @Unique.mk' _ ⟨(hex A).some⟩ ⟨huniq A⟩
  exact (IsTerminal.ofUnique T).hasTerminal

end Under

/-- If every object has a `P`-resolution of length at most one, the comma categories under the
objects of `Q(E)` of the inclusion of the objects in `P` have contractible classifying spaces. -/
private theorem contractibleSpace_classifyingSpace_structuredArrow_ι {C : Type (max u v)}
    [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    {E : ExactStructure C} {P : ObjectProperty C} [E.IsResolving P]
    (h : ∀ X : C, ∃ r : E.FiniteResolution P X, r.length ≤ 1) (X : C) :
    ContractibleSpace (classifyingSpace (StructuredArrow (mk E X) (objProp E P).ι)) := by
  obtain ⟨K, Q, m, a, w, hQ, hS, r, hr⟩ :=
    E.exists_conflation_of_exists_finiteResolution_length_le_succ (h X)
  have := contractibleSpace_classifyingSpace_cover hS (by simpa using r.prop_syzygy hr) hQ
  have := (opHomeomorph (Cover E P X)).contractibleSpace
  have := (asSmallHomeomorph.{max u v} (Cover E P X)ᵒᵖ).symm.contractibleSpace
  have := isLeftAdjoint_coverFunctor (E := E) (P := P) (fun hS h₂ ↦
    IsPreresolving.prop_X₁_of_exists_finiteResolution_length_le_one hS h₂ (h _)) X
  -- The morphisms of `Cover E P X` lie in `Type v`, and those of `Q(E)` in `Type (max u v)`.
  let L := (AsSmall.equiv.{_, _, max u v} (C := (Cover E P X)ᵒᵖ)).inverse ⋙ coverFunctor E P X
  exact (Adjunction.ofIsLeftAdjoint L).classifyingSpaceHomotopyEquiv.symm.contractibleSpace

/-! ### The functor from `Q(E')` to the objects in the essential image -/

section Over

variable {B C : Type u} [Category.{v} B] [Preadditive B] [HasZeroObject B] [HasBinaryBiproducts B]
  [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E' : ExactStructure B} {E : ExactStructure C} {F : B ⥤ C} [F.Additive]
  (hF : E'.IsConflationExact E F)

/-- The functor induced by `F` from `Q(E')` to the full subcategory of `Q(E)` on the objects in the
essential image of `F`. -/
private noncomputable abbrev toEssImage :
    E'.QConstruction ⥤ (objProp E F.essImage).FullSubcategory :=
  (objProp E F.essImage).lift (map hF) fun Z ↦ F.obj_mem_essImage Z.obj

/-- The Q-morphism underlying the image of `f` under `toEssImage hF` is its image under `map hF`. -/
private theorem toEssImage_map_hom {Z Z' : E'.QConstruction} (f : Z ⟶ Z') :
    ((toEssImage hF).map f).hom = (map hF).map f :=
  rfl

/-- The object of the comma category over `Y` given by a Q-morphism `F W ⟶ Y`. -/
private noncomputable abbrev overMk {Y : C} {hY : F.essImage Y} {W : B}
    (u : mk E (F.obj W) ⟶ mk E Y) : CostructuredArrow (toEssImage hF) ⟨mk E Y, hY⟩ :=
  CostructuredArrow.mk (Y := mk E' W) (ObjectProperty.homMk u)

/-- The morphism of the comma category over `Y` given by a Q-morphism `W ⟶ W'` over `Y`. -/
private noncomputable abbrev overHomMk {Y : C} {hY : F.essImage Y} {W W' : B}
    {u : mk E (F.obj W) ⟶ mk E Y} {u' : mk E (F.obj W') ⟶ mk E Y} (f : mk E' W ⟶ mk E' W')
    (h : (map hF).map f ≫ u' = u) : overMk hF (hY := hY) u ⟶ overMk hF u' :=
  CostructuredArrow.homMk f (by
    ext
    rw [ObjectProperty.FullSubcategory.comp_hom, toEssImage_map_hom]
    exact h)

/-- The comma category over `Y` is a preorder, because Q-morphisms are monomorphisms. -/
private theorem isThin_costructuredArrow [F.Faithful] (d : (objProp E F.essImage).FullSubcategory) :
    Quiver.IsThin (CostructuredArrow (toEssImage hF) d) := fun A A' ↦ ⟨fun f g ↦ by
  have h := congr(($((CostructuredArrow.w f).trans (CostructuredArrow.w g).symm)).hom)
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    toEssImage_map_hom, toEssImage_map_hom] at h
  ext
  exact (map hF).map_injective ((cancel_mono A'.hom.hom).1 h)⟩

variable [F.Full] [F.Faithful]

/-- If the span `F W ↞ F M ↣ Y` factors through an inflation `j : F W' ↣ Y` by the image of a
Q-morphism `W ⟶ W'`, its inflation factors through `j` by the image of an inflation `M ↣ W'`. -/
private theorem exists_isInflation_map_comp_eq {W M W' : B} {Y : C} {p : M ⟶ W}
    (hp : E'.IsDeflation p) {i : F.obj M ⟶ Y} (hi : E.IsInflation i) {f : mk E' W ⟶ mk E' W'}
    {j : F.obj W' ⟶ Y} (hj : E.IsInflation j)
    (h : (map hF).map f ≫ ofInflation j hj = homMk (F.map p) (hF.map_isDeflation hp) i hi) :
    ∃ (k : M ⟶ W') (_ : E'.IsInflation k), F.map k ≫ j = i := by
  obtain ⟨N, q, hq, k, hk, rfl⟩ := homMk_surjective f
  rw [map_map_homMk] at h
  obtain ⟨e, -, h₂⟩ := homMk_eq_homMk_iff.1 ((homMk_comp_ofInflation _ _ hj).symm.trans h)
  exact ⟨F.preimage e.inv ≫ k, E'.isInflation_comp _ _
    (E'.isInflation_of_isIso (F.preimageIso e).inv) hk, by simp [← h₂]⟩

/-- If the essential image of `F` is closed under admissible subobjects, the comma categories over
its objects have contractible classifying spaces. -/
private theorem contractibleSpace_classifyingSpace_costructuredArrow_toEssImage
    (hF' : E'.ReflectsConflations E F)
    (hsub : ∀ {S : ShortComplex C}, E.Conflation S → F.essImage S.X₂ → F.essImage S.X₁)
    {Y : C} (hY : F.essImage Y) :
    ContractibleSpace (classifyingSpace (CostructuredArrow (toEssImage hF) ⟨mk E Y, hY⟩)) := by
  have := isThin_costructuredArrow hF ⟨mk E Y, hY⟩
  choose M p hp i hi h using fun A : CostructuredArrow (toEssImage hF) ⟨mk E Y, hY⟩ ↦
    exists_homMk_map_eq hF hF' hsub (X := A.left.obj) hY A.hom.hom
  have h0 : E.IsInflation (0 : F.obj 0 ⟶ Y) :=
    comp_zero (f := F.mapZeroObject.hom) ▸ E.isInflation_comp F.mapZeroObject.hom 0
      (E.isInflation_of_isIso _) (E.isInflation_zero Y)
  have hdefl {W M : B} {p : M ⟶ W} (hp : E'.IsDeflation p) {i : F.obj M ⟶ Y}
      (hi : E.IsInflation i) : (map hF).map (ofDeflation p hp) ≫ ofInflation i hi =
        homMk (F.map p) (hF.map_isDeflation hp) i hi :=
    (congrArg (· ≫ ofInflation i hi) (map_map_ofDeflation hF p hp)).trans
      (ofDeflation_comp_ofInflation _ hi)
  have hinfl {W W' : B} {k : W ⟶ W'} (hk : E'.IsInflation k) {j : F.obj W' ⟶ Y}
      (hj : E.IsInflation j) {i : F.obj W ⟶ Y} {hi : E.IsInflation i} (h : F.map k ≫ j = i) :
      (map hF).map (ofInflation k hk) ≫ ofInflation j hj = ofInflation i hi :=
    (congrArg (· ≫ ofInflation j hj) (map_map_ofInflation hF k hk)).trans
      ((ofInflation_comp _ hj).symm.trans (ofInflation_inj.2 h))
  refine contractibleSpace_classifyingSpace_of_isThin_of_conicalContraction
    (fun A ↦ overMk hF (ofInflation (i A) (hi A))) (overMk hF (W := 0) (ofInflation 0 h0))
    (fun A ↦ ⟨overHomMk hF (ofDeflation (p A) (hp A)) ((hdefl (hp A) (hi A)).trans (h A))⟩)
    (fun A ↦ ⟨overHomMk hF (ofInflation 0 (E'.isInflation_zero _)) (hinfl _ (hi A) (by simp))⟩)
    fun {A A'} f ↦ ?_
  have hf : (map hF).map (f.left ≫ ofDeflation (p A') (hp A')) ≫ ofInflation (i A') (hi A') =
      homMk (F.map (p A)) (hF.map_isDeflation (hp A)) (i A) (hi A) :=
    (congrArg (· ≫ ofInflation (i A') (hi A')) ((map hF).map_comp _ _)).trans <|
      (Category.assoc _ _ _).trans <|
        (congrArg ((map hF).map f.left ≫ ·) ((hdefl (hp A') (hi A')).trans (h A'))).trans <|
          congr(($(CostructuredArrow.w f)).hom).trans (h A).symm
  obtain ⟨k, hk, hkj⟩ := exists_isInflation_map_comp_eq hF (hp A) (hi A) (hi A') hf
  exact ⟨overHomMk hF (ofInflation k hk) (hinfl hk (hi A') hkj)⟩

end Over

/-! ### Resolutions of length one, and the general case -/

section Comparison

variable {B C : Type (max u v)} [Category.{v} B] [Preadditive B] [HasZeroObject B]
  [HasBinaryBiproducts B] [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] {E' : ExactStructure B} {E : ExactStructure C}

section Map

variable {F : B ⥤ C} [F.Additive] [F.Full] [F.Faithful] [E.IsResolving F.essImage]
  (hF : E'.IsConflationExact E F) (hF' : E'.ReflectsConflations E F)
  (h : ∀ X : C, ∃ r : E.FiniteResolution F.essImage X, r.length ≤ 1)

include hF' h

/-- **Comparison for resolutions of length one**, for nerves. Let `F` be a fully faithful functor
from an exact category `E'` to an exact category `E` that preserves and reflects conflations and
whose essential image is resolving. If every object of `E` has a resolution of length at most one by
objects in the essential image, then `Q(E') ⥤ Q(E)` induces a weak equivalence of nerves. -/
private theorem weakEquivalence_nerveMap_map_of_length_le_one :
    WeakEquivalence (nerveMap (map hF)) := by
  have hsub {S : ShortComplex C} (hS : E.Conflation S) (h₂ : F.essImage S.X₂) :
      F.essImage S.X₁ :=
    IsPreresolving.prop_X₁_of_exists_finiteResolution_length_le_one hS h₂ (h _)
  have := weakEquivalence_nerveMap_of_contractibleSpace_costructuredArrow
    (F := toEssImage.{v, max u v} hF) fun Y ↦
      contractibleSpace_classifyingSpace_costructuredArrow_toEssImage.{v, max u v}
        hF hF' hsub Y.property
  have := weakEquivalence_nerveMap_of_contractibleSpace_structuredArrow
    (F := (objProp E F.essImage).ι) fun X ↦
      contractibleSpace_classifyingSpace_structuredArrow_ι h X.obj
  rw [← ObjectProperty.lift_comp_ι (objProp E F.essImage) (map hF)
    fun Z ↦ F.obj_mem_essImage Z.obj, nerveMap_comp]
  infer_instance

end Map

section Stage

variable (E) (P : ObjectProperty C) [E.IsPreresolving P]

/-- The exact structure on the objects of `P`-dimension at most `n`. -/
private noncomputable abbrev stage (n : ℕ) :
    ExactStructure (E.admitsFiniteResolutionOfLengthLE P n).FullSubcategory :=
  E.fullSubcategory _ (IsPreresolving.isExtensionClosed_admitsFiniteResolutionOfLengthLE E P n)

/-- The inclusion of the objects of `P`-dimension at most `m` in those of `P`-dimension at most `n`
is conflation-exact. -/
private theorem isConflationExact_stage {m n : ℕ} (h : m ≤ n) :
    (stage E P m).IsConflationExact (stage E P n)
      (ObjectProperty.ιOfLE (E.monotone_admitsFiniteResolutionOfLengthLE P h)) :=
  E.isConflationExact_ιOfLE _ _ _

/-- The inclusion of the objects of `P`-dimension at most `n` in those of `P`-dimension at most
`n + 1` induces a weak equivalence of nerves of Q-constructions. -/
private theorem weakEquivalence_nerveMap_map_stage_succ (n : ℕ) :
    WeakEquivalence (nerveMap (map (isConflationExact_stage E P n.le_succ))) := by
  have : P.IsClosedUnderIsomorphisms := ObjectProperty.isClosedUnderIsomorphisms_of_containsZero P
  have hess : (ObjectProperty.ιOfLE
      (E.monotone_admitsFiniteResolutionOfLengthLE P n.le_succ)).essImage =
        (E.admitsFiniteResolutionOfLengthLE P n).inverseImage
          (E.admitsFiniteResolutionOfLengthLE P (n + 1)).ι :=
    ObjectProperty.essImage_ιOfLE_eq_inverseImage _
  have : (stage E P (n + 1)).IsResolving (ObjectProperty.ιOfLE
      (E.monotone_admitsFiniteResolutionOfLengthLE P n.le_succ)).essImage :=
    hess ▸ IsPreresolving.isResolving_admitsFiniteResolutionOfLengthLE E P n
  exact weakEquivalence_nerveMap_map_of_length_le_one.{v, u} _
    (E.reflectsConflations_ιOfLE _ _ _)
    (hess ▸
      IsPreresolving.exists_finiteResolution_admitsFiniteResolutionOfLengthLE_length_le_one E P n)

/-- The inclusion of the objects of `P`-dimension at most `m` in those of `P`-dimension at most `n`
induces a weak equivalence of nerves of Q-constructions. -/
private theorem weakEquivalence_nerveMap_map_stage {m n : ℕ} (h : m ≤ n) :
    WeakEquivalence (nerveMap (map (isConflationExact_stage E P h))) := by
  induction n, h using Nat.le_induction with
  | base =>
    -- The inclusion of a full subcategory in itself is the identity functor by definition.
    simp only [map_id, nerveMap_id]
    infer_instance
  | succ n h ih =>
    have := weakEquivalence_nerveMap_map_stage_succ E P n
    rw [← map_ιOfLE_comp_map_ιOfLE _
      (IsPreresolving.isExtensionClosed_admitsFiniteResolutionOfLengthLE E P n) _
      (E.monotone_admitsFiniteResolutionOfLengthLE P h)
      (E.monotone_admitsFiniteResolutionOfLengthLE P n.le_succ), nerveMap_comp]
    infer_instance

end Stage

section Resolution

variable {F : B ⥤ C} [F.Additive] [F.Full] [F.Faithful] [E.IsResolving F.essImage]
  (hF : E'.IsConflationExact E F) (hF' : E'.ReflectsConflations E F)

include hF'

/-- **The Resolution theorem** (Quillen), for nerves. Let `F` be a fully faithful functor from an
exact category `E'` to an exact category `E` that preserves and reflects conflations and whose
essential image is resolving. Then `Q(E') ⥤ Q(E)` induces a weak equivalence of nerves. -/
theorem weakEquivalence_nerveMap_map_of_isResolving : WeakEquivalence (nerveMap (map hF)) := by
  -- `F` factors through the objects of dimension zero, which are those in its essential image.
  let P := E.admitsFiniteResolutionOfLengthLE F.essImage 0
  let G : B ⥤ P.FullSubcategory := P.lift F fun X ↦
    E.le_admitsFiniteResolutionOfLengthLE _ 0 _ (F.obj_mem_essImage X)
  -- `(S.map G).map P.ι` is `S.map F` by definition.
  have hG : E'.IsConflationExact (stage E F.essImage 0) G :=
    ⟨fun hS ↦ (E.fullSubcategory_conflation_iff _ _).2 (hF.map_conflation hS)⟩
  have hG' : E'.ReflectsConflations (stage E F.essImage 0) G :=
    ⟨fun hS ↦ hF'.reflects_conflation ((E.fullSubcategory_conflation_iff _ _).1 hS)⟩
  have hess : G.essImage = ⊤ := eq_top_iff.2 fun Y _ ↦ (P.essImage_lift F _).ge Y <|
    (E.admitsFiniteResolutionOfLengthLE_zero F.essImage).le _ Y.property
  have : (stage E F.essImage 0).IsResolving G.essImage := hess ▸ inferInstance
  have h₁ := weakEquivalence_nerveMap_map_of_length_le_one.{v, u} hG hG' fun X ↦
    ⟨.base (hess ▸ trivial), by simp⟩
  have h₂ := weakEquivalence_nerveMap_map_ι_of_weakEquivalence_nerveMap_map_ιOfLE
    (IsPreresolving.isExtensionClosed_admitsFiniteResolutionOfLengthLE E F.essImage)
    (E.monotone_admitsFiniteResolutionOfLengthLE _)
    (fun X ↦ E.exists_admitsFiniteResolutionOfLengthLE _ (IsResolving.finiteResolution X)) 0
    fun _ h ↦ weakEquivalence_nerveMap_map_stage E F.essImage h
  rw [map_eq_map_comp_map hG (P.lift_comp_ι F _) (E.isConflationExact_ι _) hF, nerveMap_comp]
  infer_instance

/-- **The Resolution theorem** (Quillen). Let `F` be a fully faithful functor from an exact category
`E'` to an exact category `E` that preserves and reflects conflations and whose essential image is
resolving. Then `F` induces a homotopy equivalence `BQ(E') ≃ BQ(E)`. -/
noncomputable def mapHomotopyEquivOfIsResolving :
    ContinuousMap.HomotopyEquiv (classifyingSpace E'.QConstruction)
      (classifyingSpace E.QConstruction) :=
  have := weakEquivalence_nerveMap_map_of_isResolving.{v, u} hF hF'
  toTopHomotopyEquivOfWeakEquivalence (nerveMap (map hF))

/-- The underlying map of `mapHomotopyEquivOfIsResolving` is the map `BQ(E') → BQ(E)` induced by
`F`. -/
@[simp]
theorem mapHomotopyEquivOfIsResolving_toFun :
    (mapHomotopyEquivOfIsResolving.{v, u} hF hF').toFun = (map hF).classifyingSpaceMap.hom :=
  have := weakEquivalence_nerveMap_map_of_isResolving.{v, u} hF hF'
  toTopHomotopyEquivOfWeakEquivalence_toFun (nerveMap (map hF))

end Resolution

section Subcategory

variable (E) (P : ObjectProperty C)

/-- **The Resolution theorem for a resolving subcategory** (Quillen). If `P` is resolving, then the
inclusion of the full exact subcategory on `P` induces a homotopy equivalence `BQ(P) ≃ BQ(E)`. -/
noncomputable def resolvingSubcategoryHomotopyEquiv [E.IsResolving P] :
    ContinuousMap.HomotopyEquiv (classifyingSpace (E.resolvingSubcategory P).QConstruction)
      (classifyingSpace E.QConstruction) :=
  mapHomotopyEquivOfIsResolving.{v, u} (IsResolving.isConflationExact_ι E P)
    (IsResolving.reflectsConflations_ι E P)

/-- The underlying map of `resolvingSubcategoryHomotopyEquiv` is induced by the inclusion. -/
@[simp]
theorem resolvingSubcategoryHomotopyEquiv_toFun [E.IsResolving P] :
    (resolvingSubcategoryHomotopyEquiv.{v, u} E P).toFun =
      (map (IsResolving.isConflationExact_ι E P)).classifyingSpaceMap.hom :=
  mapHomotopyEquivOfIsResolving_toFun.{v, u} _ _

variable [E.IsPreresolving P]

/-- **The Resolution theorem for a preresolving subcategory** (Quillen). If `P` is preresolving,
then the inclusion of the full exact subcategory on `P` in the one on the objects with finite
`P`-resolutions induces a homotopy equivalence of classifying spaces of Q-constructions. -/
noncomputable def admitsFiniteResolutionHomotopyEquiv :
    ContinuousMap.HomotopyEquiv
      (classifyingSpace (E.fullSubcategory P IsPreresolving.isExtensionClosed).QConstruction)
      (classifyingSpace (E.fullSubcategory (E.admitsFiniteResolution P)
        (IsPreresolving.isExtensionClosed_admitsFiniteResolution E P)).QConstruction) :=
  have := IsPreresolving.isResolving_essImage_ιOfLE E P
    (IsPreresolving.isExtensionClosed_admitsFiniteResolution E P) rfl
    (E.le_admitsFiniteResolution P)
  mapHomotopyEquivOfIsResolving.{v, u}
    (E.isConflationExact_ιOfLE _ _ (E.le_admitsFiniteResolution P))
    (E.reflectsConflations_ιOfLE _ _ _)

/-- The underlying map of `admitsFiniteResolutionHomotopyEquiv` is induced by the inclusion. -/
@[simp]
theorem admitsFiniteResolutionHomotopyEquiv_toFun :
    (admitsFiniteResolutionHomotopyEquiv.{v, u} E P).toFun =
      (map (E.isConflationExact_ιOfLE IsPreresolving.isExtensionClosed
        (IsPreresolving.isExtensionClosed_admitsFiniteResolution E P)
        (E.le_admitsFiniteResolution P))).classifyingSpaceMap.hom :=
  have := IsPreresolving.isResolving_essImage_ιOfLE E P
    (IsPreresolving.isExtensionClosed_admitsFiniteResolution E P) rfl
    (E.le_admitsFiniteResolution P)
  mapHomotopyEquivOfIsResolving_toFun.{v, u} _ (E.reflectsConflations_ιOfLE _ _ _)

end Subcategory

end Comparison

end TauCeti.ExactStructure.QConstruction
