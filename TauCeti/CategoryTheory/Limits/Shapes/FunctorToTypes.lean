/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Products, coproducts, and canonical covers of type-valued functors

Complements to `Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes`:

* **Binary products**: the forward map of
  `FunctorToTypes.binaryProductIso F G : F ⨯ G ≅ FunctorToTypes.prod F G` evaluated at a point has
  the two categorical projections of the point as components
  (`CategoryTheory.FunctorToTypes.binaryProductIso_hom_app_fst`,
  `CategoryTheory.FunctorToTypes.binaryProductIso_hom_app_snd`), the counterparts of Mathlib's
  `binaryProductIso_inv_comp_fst_apply` and `binaryProductIso_inv_comp_snd_apply`. The functor
  `F ⨯ G` acts on pairs componentwise (`CategoryTheory.FunctorToTypes.map_prodMk`). A
  commutative square formed by the first projection of `FunctorToTypes.prod F G` and a map `a` is a
  pullback if for all `x` and `y` with the same image there is exactly one `g` with `a (x, g) = y`
  (`CategoryTheory.FunctorToTypes.isPullback_prod_fst_of_existsUnique`).
* **Indexed products**: the functor of tuples of values `CategoryTheory.FunctorToTypes.pi`,
  with its projections `CategoryTheory.FunctorToTypes.pi.π`. It is the product of the functors
  (`CategoryTheory.FunctorToTypes.isLimitFanPi`): families of morphisms give morphisms
  `CategoryTheory.FunctorToTypes.pi.lift` to it, which are determined by their projections
  (`CategoryTheory.FunctorToTypes.pi.hom_ext`). There are also the entrywise maps
  `CategoryTheory.FunctorToTypes.piMap` and the reindexing
  `CategoryTheory.FunctorToTypes.piReindex` along maps of index types.
* **Indexed coproducts**: the pointwise disjoint union (sigma) functor
  `CategoryTheory.FunctorToTypes.sigma`, its canonical inclusions
  `CategoryTheory.FunctorToTypes.sigma.ι`, and
  `CategoryTheory.FunctorToTypes.isColimitCofanSigma`, showing that it is the categorical
  coproduct in `C ⥤ Type w`.
* **Canonical cover by corepresentables**: `CategoryTheory.FunctorToTypes.elementsCover`, the
  epimorphism `CategoryTheory.FunctorToTypes.elementsCoverMap`, and its pullback along
  `v : E' ⟶ φ ⋙ E`: the fibres `CategoryTheory.Functor.fiberOver` (with section API under
  `fiberOver.*`, projection `fiberOverProj`, and pullback invariance `fiberOverIsoOfIsPullback`)
  and the fibre cover `CategoryTheory.Functor.fiberCover` / `fiberCoverMap` /
  `fiberCoverComparison`.

## References

* https://github.com/TauCetiProject/TauCeti/pull/50061 (weiwensangsang): adapted from private
  helpers there.
-/

public section

open CategoryTheory Limits

universe w w' v u

namespace CategoryTheory.FunctorToTypes

variable {C : Type u} [Category.{v} C] (F G : C ⥤ Type w)

/-- The first component of `binaryProductIso` at a point is its first categorical projection. -/
lemma binaryProductIso_hom_app_fst (c : C) (p : (F ⨯ G).obj c) :
    ((binaryProductIso F G).hom.app c p).fst = (Limits.prod.fst : F ⨯ G ⟶ F).app c p := by
  -- `FunctorToTypes.prod.fst_app` exposes `TypeCat.ofHom`, so `TypeCat.hom_ofHom`/`Fun.coe_mk`
  -- are required (`simpa` without `only` simplifies `binaryProductIso_hom_comp_fst` to `True`).
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, prod.fst_app,
    TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] using
    ConcreteCategory.congr_hom (congr_app (binaryProductIso_hom_comp_fst F G) c) p

/-- The second component of `binaryProductIso` at a point is its second categorical projection. -/
lemma binaryProductIso_hom_app_snd (c : C) (p : (F ⨯ G).obj c) :
    ((binaryProductIso F G).hom.app c p).snd = (Limits.prod.snd : F ⨯ G ⟶ G).app c p := by
  -- Same `TypeCat.ofHom` unfolding as `binaryProductIso_hom_app_fst`.
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, prod.snd_app,
    TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] using
    ConcreteCategory.congr_hom (congr_app (binaryProductIso_hom_comp_snd F G) c) p

variable {F G} in
/-- The functor `F ⨯ G` acts on a pair `prodMk x y` componentwise. -/
@[simp]
lemma map_prodMk {a b : C} (f : a ⟶ b) (x : F.obj a) (y : G.obj a) :
    (F ⨯ G).map f (prodMk x y) = prodMk (F.map f x) (G.map f y) := by
  refine prod_ext' _ _ _ _ _ ?_ ?_
  · rw [NatTrans.naturality_apply, prodMk_fst, prodMk_fst]
  · rw [NatTrans.naturality_apply, prodMk_snd, prodMk_snd]

variable {F G} in
/-- Let `a : prod F G ⟶ F'`, `p : F ⟶ E` and `q : F' ⟶ E` form a commutative square with the first
projection. It is a pullback if for all `x` and `y` with the same image in `E` there is a unique `g`
with `a (x, g) = y`. For an action `a` of `G` on `F = F'` over `E`, the condition says that `G` acts
simply transitively on the fibres of `F` over `E`. -/
lemma isPullback_prod_fst_of_existsUnique {F' E : C ⥤ Type w} {a : prod F G ⟶ F'} {p : F ⟶ E}
    {q : F' ⟶ E} (w : prod.fst ≫ p = a ≫ q)
    (h : ∀ (c : C) (x : F.obj c) (y : F'.obj c), p.app c x = q.app c y →
      ∃! g : G.obj c, a.app c ((x, g) : F.obj c × G.obj c) = y) :
    IsPullback prod.fst a p q := by
  have hw (c : C) (z : (prod F G).obj c) : p.app c z.fst = q.app c (a.app c z) := by
    simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, prod.fst_app,
      TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] using
      ConcreteCategory.congr_hom (NatTrans.congr_app w c) z
  refine IsPullback.of_forall_isPullback_app fun c ↦ (Types.isPullback_iff _ _ _ _).mpr
    ⟨NatTrans.congr_app w c, ?_, fun x y hxy ↦ ?_⟩
  · rintro ⟨x, g⟩ ⟨x', g'⟩ ⟨h₁, h₂⟩
    obtain rfl : x = x' := by simpa using h₁
    rw [(h c x _ (hw c (x, g'))).unique h₂ rfl]
  · obtain ⟨g, hg, -⟩ := h c x y hxy
    exact ⟨(x, g), by simp, hg⟩

/-- The functor `A ↦ ∀ i, (F i).obj A` of tuples of values of a family `F : I → C ⥤ Type w`. -/
-- Exposed so that later lemmas see the objects `∀ i, (F i).obj A` and the entrywise maps.
@[expose, simps]
def pi {I : Type w'} (F : I → C ⥤ Type w) : C ⥤ Type (max w w') where
  obj A := ∀ i, (F i).obj A
  map g := ↾fun x i => (F i).map g (x i)

/-- The functor of tuples acts entrywise. -/
lemma pi_map_apply {I : Type w'} (F : I → C ⥤ Type w) {A B : C} (g : A ⟶ B)
    (x : (pi F).obj A) (i : I) : (pi F).map g x i = (F i).map g (x i) :=
  (rfl)

/-- The projection of the functor of tuples to the entry `i`. The values of the `F i` lie in a
universe containing `I`, so that they lie in the same universe as the tuples. -/
@[expose, simps]
def pi.π {I : Type w'} (F : I → C ⥤ Type (max w w')) (i : I) : pi F ⟶ F i where
  app _ := ↾fun x ↦ x i

/-- The first projection of a product of two functors, evaluated at a pair. -/
lemma prod.fst_app_apply {F G : C ⥤ Type w} {A : C} (x : (prod F G).obj A) :
    prod.fst.app A x = x.1 :=
  (rfl)

/-- The second projection of a product of two functors, evaluated at a pair. -/
lemma prod.snd_app_apply {F G : C ⥤ Type w} {A : C} (x : (prod F G).obj A) :
    prod.snd.app A x = x.2 :=
  (rfl)

/-- The morphism to a product given by a pair of morphisms, evaluated at an element. -/
lemma prod.lift_app_apply {F F₁ F₂ : C ⥤ Type w} (τ₁ : F ⟶ F₁) (τ₂ : F ⟶ F₂) {A : C}
    (x : F.obj A) : (prod.lift τ₁ τ₂).app A x = (τ₁.app A x, τ₂.app A x) :=
  (rfl)

/-- The projection to the entry `i`, evaluated at a tuple. -/
lemma pi.π_app_apply {I : Type w'} (F : I → C ⥤ Type (max w w')) (i : I) {A : C}
    (x : (pi F).obj A) : (pi.π F i).app A x = x i :=
  (rfl)

/-- The morphism to the functor of tuples given by a family of morphisms `G ⟶ F i`. -/
def pi.lift {I : Type w'} {F : I → C ⥤ Type (max w w')} {G : C ⥤ Type (max w w')}
    (τ : ∀ i, G ⟶ F i) : G ⟶ pi F where
  app _ := ↾fun x i ↦ (τ i).app _ x
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    exact fun x ↦ funext fun i ↦ NatTrans.naturality_apply (τ i) f x

/-- The morphism given by a family of morphisms, evaluated at an entry. -/
@[simp]
lemma pi.lift_app_apply {I : Type w'} {F : I → C ⥤ Type (max w w')} {G : C ⥤ Type (max w w')}
    (τ : ∀ i, G ⟶ F i) {A : C} (x : G.obj A) (i : I) :
    (pi.lift τ).app A x i = (τ i).app A x :=
  (rfl)

@[reassoc (attr := simp)]
lemma pi.lift_π {I : Type w'} {F : I → C ⥤ Type (max w w')} {G : C ⥤ Type (max w w')}
    (τ : ∀ i, G ⟶ F i) (i : I) : pi.lift τ ≫ pi.π F i = τ i := (rfl)

/-- Two morphisms to the functor of tuples agree if their composites with every projection agree. -/
@[ext]
lemma pi.hom_ext {I : Type w'} {F : I → C ⥤ Type (max w w')} {G : C ⥤ Type (max w w')}
    {f g : G ⟶ pi F} (h : ∀ i, f ≫ pi.π F i = g ≫ pi.π F i) : f = g :=
  NatTrans.ext (funext fun A ↦ ConcreteCategory.hom_ext _ _ fun x ↦ funext fun i ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (h i) A) x)

/-- `pi F` with the projections `pi.π F` is a product in `C ⥤ Type (max w w')`. -/
def isLimitFanPi {I : Type w'} (F : I → C ⥤ Type (max w w')) :
    IsLimit (Fan.mk (pi F) (pi.π F)) :=
  Fan.IsLimit.mk _ (fun s ↦ pi.lift s.proj) (fun s i ↦ pi.lift_π s.proj i) fun s _ h ↦
    pi.hom_ext fun i ↦ (h i).trans (pi.lift_π s.proj i).symm

/-- The entrywise map of tuples given by a family of morphisms of functors. -/
def piMap {I : Type w'} {F G : I → C ⥤ Type w} (α : ∀ i, F i ⟶ G i) : pi F ⟶ pi G where
  app _ := ↾fun x i ↦ (α i).app _ (x i)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    exact fun x ↦ funext fun i ↦ NatTrans.naturality_apply (α i) f (x i)

/-- The entrywise map, evaluated at an entry. -/
@[simp]
lemma piMap_app_apply {I : Type w'} {F G : I → C ⥤ Type w} (α : ∀ i, F i ⟶ G i) {A : C}
    (x : (pi F).obj A) (i : I) : (piMap α).app A x i = (α i).app A (x i) :=
  (rfl)

@[simp] lemma piMap_id {I : Type w'} (F : I → C ⥤ Type w) : piMap (fun i ↦ 𝟙 (F i)) = 𝟙 _ := (rfl)

@[reassoc (attr := simp)]
lemma piMap_comp {I : Type w'} {F G H : I → C ⥤ Type w} (α : ∀ i, F i ⟶ G i)
    (β : ∀ i, G i ⟶ H i) : piMap α ≫ piMap β = piMap fun i ↦ α i ≫ β i := (rfl)

@[reassoc (attr := simp)]
lemma piMap_π {I : Type w'} {F G : I → C ⥤ Type (max w w')} (α : ∀ i, F i ⟶ G i) (i : I) :
    piMap α ≫ pi.π G i = pi.π F i ≫ α i := (rfl)

/-- A family of isomorphisms gives an isomorphism of the functors of tuples. -/
instance {I : Type w'} {F G : I → C ⥤ Type w} (α : ∀ i, F i ⟶ G i) [∀ i, IsIso (α i)] :
    IsIso (piMap α) :=
  ⟨piMap fun i ↦ inv (α i), by simp, by simp⟩

/-- The inverse of an entrywise isomorphism is the entrywise map of the inverses. -/
@[simp]
lemma inv_piMap {I : Type w'} {F G : I → C ⥤ Type w} (α : ∀ i, F i ⟶ G i) [∀ i, IsIso (α i)] :
    inv (piMap α) = piMap fun i ↦ inv (α i) :=
  IsIso.inv_eq_of_hom_inv_id (by simp)

/-- Reindexing of tuples along a map `ζ : I → J`: it sends `(y_j)_{j ∈ J}` to `(y_{ζ i})_{i ∈ I}`.
The universes of `I` and `J` agree so that both functors have the same target. -/
@[expose, simps]
def piReindex {I J : Type w'} (F : J → C ⥤ Type w) (ζ : I → J) :
    pi F ⟶ pi fun i ↦ F (ζ i) where
  app _ := ↾fun y i ↦ y (ζ i)

/-- The reindexed tuple, evaluated at an entry. -/
lemma piReindex_app_apply {I J : Type w'} (F : J → C ⥤ Type w) (ζ : I → J) {A : C}
    (y : (pi F).obj A) (i : I) : (piReindex F ζ).app A y i = y (ζ i) :=
  (rfl)

@[reassoc (attr := simp)]
lemma piReindex_π {I J : Type w'} (F : J → C ⥤ Type (max w w')) (ζ : I → J) (i : I) :
    piReindex F ζ ≫ pi.π (fun i ↦ F (ζ i)) i = pi.π F (ζ i) := (rfl)

@[simp] lemma piReindex_id {I : Type w'} (F : I → C ⥤ Type w) : piReindex F id = 𝟙 _ := (rfl)

@[reassoc (attr := simp)]
lemma piReindex_comp {I J K : Type w'} (F : K → C ⥤ Type w) (ξ : I → J) (ζ : J → K) :
    piReindex F ζ ≫ piReindex (fun j ↦ F (ζ j)) ξ = piReindex F (ζ ∘ ξ) := (rfl)

/-- The pointwise disjoint union (sigma) functor `B ↦ Σ j, (X j).obj B` of a family
`X : J → C ⥤ Type w`. -/
@[expose] def sigma {J : Type w} (X : J → C ⥤ Type w) : C ⥤ Type w where
  obj B := Σ j : J, (X j).obj B
  map g := TypeCat.ofHom fun p ↦ ⟨p.fst, (X p.fst).map g p.snd⟩

/-- Objects of `sigma X` are dependent pairs `Σ j, (X j).obj B`. -/
lemma sigma_obj {J : Type w} (X : J → C ⥤ Type w) (B : C) :
    (sigma X).obj B = Σ j : J, (X j).obj B :=
  rfl

/-- Applying `(sigma X).map g` maps the second component via `(X j).map g`. -/
@[simp]
lemma sigma_map_apply {J : Type w} (X : J → C ⥤ Type w) {B₁ B₂ : C} (g : B₁ ⟶ B₂)
    (j : J) (x : (X j).obj B₁) :
    (sigma X).map g ⟨j, x⟩ = ⟨j, (X j).map g x⟩ :=
  rfl

/-- The `j`-th canonical inclusion `X j ⟶ sigma X`. -/
def sigma.ι {J : Type w} (X : J → C ⥤ Type w) (j : J) :
    X j ⟶ sigma X where
  app _ := TypeCat.ofHom fun x ↦ ⟨j, x⟩

/-- Evaluating `sigma.ι X j` at `x` yields `⟨j, x⟩`. -/
@[simp]
lemma sigma.ι_app {J : Type w} (X : J → C ⥤ Type w) (j : J) (B : C) (x : (X j).obj B) :
    (sigma.ι X j).app B x = ⟨j, x⟩ :=
  (rfl)

/-- `sigma X` with the inclusions `sigma.ι X` is a coproduct in `C ⥤ Type w`. -/
noncomputable def isColimitCofanSigma {J : Type w} (X : J → C ⥤ Type w) :
    IsColimit (Cofan.mk (sigma X) (sigma.ι X)) := by
  refine evaluationJointlyReflectsColimits _ fun B ↦
    (isColimitMapCoconeCofanMkEquiv ((evaluation C _).obj B) _ _).symm ?_
  refine ((Cofan.isColimit_cofanTypes_iff _).mp ?_).some
  exact CofanTypes.isColimit_sigma fun j ↦ (X j).obj B

/-- The canonical cover of `E : C ⥤ Type (max u v w)` by the corepresentable functors of all its
elements, as `FunctorToTypes.sigma`. -/
abbrev elementsCover (E : C ⥤ Type (max u v w)) : C ⥤ Type (max u v w) :=
  sigma fun x : E.Elements ↦ uliftCoyoneda.{max u w}.obj (Opposite.op x.obj)

/-- The canonical pointwise-surjective map `elementsCover E ⟶ E` sending `(x, f)` to `E.map f x`. -/
def elementsCoverMap (E : C ⥤ Type (max u v w)) : elementsCover E ⟶ E where
  app _ := TypeCat.ofHom fun p ↦ E.map p.snd.down p.fst.val
  naturality _ _ g := by ext p; exact E.map_comp_apply p.snd.down g p.fst.val

/-- Evaluating `elementsCoverMap E` on `⟨x, f⟩` applies `E.map f.down` to `x.val`. -/
@[simp]
lemma elementsCoverMap_app (E : C ⥤ Type (max u v w)) (B : C) (p : (elementsCover E).obj B) :
    (elementsCoverMap E).app B p = E.map p.snd.down p.fst.val :=
  (rfl)

/-- The canonical cover map `elementsCoverMap E` is surjective at every object `B`. -/
lemma elementsCoverMap_surjective (E : C ⥤ Type (max u v w)) (B : C) :
    Function.Surjective ((elementsCoverMap E).app B) := fun e ↦
  ⟨⟨Functor.elementsMk E B e, ⟨𝟙 B⟩⟩,
    (elementsCoverMap_app E B ⟨Functor.elementsMk E B e, ⟨𝟙 B⟩⟩).trans (E.map_id_apply B e)⟩

/-- The canonical cover map `elementsCoverMap E : elementsCover E ⟶ E` is an epimorphism. -/
instance epi_elementsCoverMap (E : C ⥤ Type (max u v w)) : Epi (elementsCoverMap E) :=
  have (B : C) : Epi ((elementsCoverMap E).app B) :=
    (epi_iff_surjective _).mpr (elementsCoverMap_surjective E B)
  NatTrans.epi_of_epi_app _

end CategoryTheory.FunctorToTypes

namespace CategoryTheory.Functor

universe v' u'

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']

/-- The fibre of `u : Y' ⟶ φ ⋙ Y` over a point `y : Y.obj A`, as a functor
`C' ⥤ Type (max u v w)` whose sections over `D` are pairs `(z, f)` with `z : Y'.obj D`,
`f : A ⟶ φ.obj D`, and `u.app D z = Y.map f y`. -/
def fiberOver (φ : C' ⥤ C) {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    (u : Y' ⟶ φ ⋙ Y) {A : C} (y : Y.obj A) : C' ⥤ Type (max u v w) where
  obj D := { p : Y'.obj D × ULift.{max u w} (A ⟶ φ.obj D) // u.app D p.fst = Y.map p.snd.down y }
  map g := TypeCat.ofHom fun p ↦ ⟨(Y'.map g p.val.fst, ⟨p.val.snd.down ≫ φ.map g⟩), by
    rw [NatTrans.naturality_apply u g p.val.fst, p.property, Functor.comp_map,
      Functor.map_comp_apply]⟩

namespace fiberOver

/-- Construct a section of `fiberOver φ u y` over `D` from `z : Y'.obj D`, `f : A ⟶ φ.obj D`,
and `h : u.app D z = Y.map f y`. -/
noncomputable def mk {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'}
    (z : Y'.obj D) (f : A ⟶ φ.obj D) (h : u.app D z = Y.map f y) :
    (fiberOver φ u y).obj D :=
  ⟨(z, ⟨f⟩), h⟩

/-- The underlying point of `Y'.obj D` of a section of `fiberOver φ u y`. -/
noncomputable def pt {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'} (p : (fiberOver φ u y).obj D) : Y'.obj D :=
  p.val.fst

/-- The underlying morphism `A ⟶ φ.obj D` of a section of `fiberOver φ u y`. -/
noncomputable def hom {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'} (p : (fiberOver φ u y).obj D) :
    A ⟶ φ.obj D :=
  p.val.snd.down

/-- Applying `u.app D` to `fiberOver.pt p` equals `Y.map (fiberOver.hom p) y`. -/
lemma app_pt {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'} (p : (fiberOver φ u y).obj D) :
    u.app D (pt p) = Y.map (hom p) y :=
  p.property

/-- Extensionality for sections of `fiberOver φ u y`. -/
@[ext]
lemma ext {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'} {p q : (fiberOver φ u y).obj D}
    (hpt : pt p = pt q) (hhom : hom p = hom q) :
    p = q :=
  Subtype.ext (Prod.ext hpt (congrArg ULift.up hhom))

/-- `fiberOver.pt` of `fiberOver.mk z f h` is `z`. -/
@[simp]
lemma pt_mk {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'}
    (z : Y'.obj D) (f : A ⟶ φ.obj D) (h : u.app D z = Y.map f y) :
    pt (mk (φ := φ) (u := u) (y := y) z f h) = z :=
  (rfl)

/-- `fiberOver.hom` of `fiberOver.mk z f h` is `f`. -/
@[simp]
lemma hom_mk {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'}
    (z : Y'.obj D) (f : A ⟶ φ.obj D) (h : u.app D z = Y.map f y) :
    hom (mk (φ := φ) (u := u) (y := y) z f h) = f :=
  (rfl)

/-- Applying `(fiberOver φ u y).map g` maps the `Y'`-point via `Y'.map g`. -/
@[simp]
lemma pt_map {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D₁ D₂ : C'} (g : D₁ ⟶ D₂)
    (p : (fiberOver φ u y).obj D₁) :
    pt ((fiberOver φ u y).map g p) = Y'.map g (pt p) :=
  (rfl)

/-- Applying `(fiberOver φ u y).map g` postcomposes the morphism with `φ.map g`. -/
@[simp]
lemma hom_map {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D₁ D₂ : C'} (g : D₁ ⟶ D₂)
    (p : (fiberOver φ u y).obj D₁) :
    hom ((fiberOver φ u y).map g p) = hom p ≫ φ.map g :=
  (rfl)

end fiberOver

/-- The projection `fiberOver φ u y ⟶ φ ⋙ uliftCoyoneda.obj (op A)` forgetting the point of `Y'`. -/
noncomputable def fiberOverProj (φ : C' ⥤ C) {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    (u : Y' ⟶ φ ⋙ Y) {A : C} (y : Y.obj A) :
    fiberOver φ u y ⟶ φ ⋙ uliftCoyoneda.{max u w}.obj (Opposite.op A) where
  app _ := TypeCat.ofHom fun p ↦ ULift.up (fiberOver.hom p)

/-- Evaluating `fiberOverProj φ u y` on `p` gives `ULift.up (fiberOver.hom p)`. -/
lemma fiberOverProj_app_apply (φ : C' ⥤ C) {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    (u : Y' ⟶ φ ⋙ Y) {A : C} (y : Y.obj A) (D : C') (p : (fiberOver φ u y).obj D) :
    (fiberOverProj φ u y).app D p = ULift.up (fiberOver.hom p) :=
  (rfl)

/-- If `v : E' ⟶ φ ⋙ E` is the pullback of `u : Y' ⟶ φ ⋙ Y` along `t : E ⟶ Y`, then the fibre
of `v` over `x : E.obj A` is isomorphic to the fibre of `u` over `t.app A x`, compatibly with the
projections to `φ ⋙ uliftCoyoneda.obj (op A)`. -/
noncomputable def fiberOverIsoOfIsPullback (φ : C' ⥤ C) {Y E : C ⥤ Type (max u v w)}
    {Y' E' : C' ⥤ Type (max u v w)} {u : Y' ⟶ φ ⋙ Y} {t : E ⟶ Y} {v : E' ⟶ φ ⋙ E} {p' : E' ⟶ Y'}
    (hpb : IsPullback v p' (φ.whiskerLeft t) u) {A : C} (x : E.obj A) :
    fiberOver φ v x ≅ fiberOver φ u (t.app A x) :=
  NatIso.ofComponents (fun D ↦
    let toFun (q : (fiberOver φ v x).obj D) : (fiberOver φ u (t.app A x)).obj D :=
      fiberOver.mk (p'.app D (fiberOver.pt q)) (fiberOver.hom q) <| by
        have h1 : u.app D (p'.app D (fiberOver.pt q)) =
            t.app (φ.obj D) (v.app D (fiberOver.pt q)) :=
          (ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w D)
            (fiberOver.pt q : E'.obj D)).symm
        rw [h1, fiberOver.app_pt q, NatTrans.naturality_apply]
    let lift (q : (fiberOver φ u (t.app A x)).obj D) :=
      Types.exists_of_isPullback (hpb.app D) (E.map (fiberOver.hom q) x) (fiberOver.pt q)
        ((NatTrans.naturality_apply t (fiberOver.hom q) x).trans (fiberOver.app_pt q).symm)
    Equiv.toIso
      { toFun := toFun
        invFun := fun (q : (fiberOver φ u (t.app A x)).obj D) ↦
          fiberOver.mk (lift q).choose (fiberOver.hom q) (lift q).choose_spec.left
        left_inv := fun (q : (fiberOver φ v x).obj D) ↦ by
          dsimp only
          have hex := (lift (toFun q)).choose_spec
          exact fiberOver.ext
            (Types.ext_of_isPullback (hpb.app D) (hex.left.trans (fiberOver.app_pt q).symm)
              hex.right) rfl
        right_inv := fun (q : (fiberOver φ u (t.app A x)).obj D) ↦
          fiberOver.ext (lift q).choose_spec.right rfl })
    fun {D₁ D₂} g ↦ ConcreteCategory.hom_ext _ _ fun q ↦ by
      refine fiberOver.ext ?_ rfl
      exact ConcreteCategory.congr_hom (p'.naturality g) (fiberOver.pt (u := v) q)

/-- The `Y'`-point of `(fiberOverIsoOfIsPullback φ hpb x).hom.app D q` is
`p'.app D (fiberOver.pt q)`. -/
@[simp]
lemma fiberOverIsoOfIsPullback_hom_app_pt (φ : C' ⥤ C) {Y E : C ⥤ Type (max u v w)}
    {Y' E' : C' ⥤ Type (max u v w)} {u : Y' ⟶ φ ⋙ Y} {t : E ⟶ Y} {v : E' ⟶ φ ⋙ E} {p' : E' ⟶ Y'}
    (hpb : IsPullback v p' (φ.whiskerLeft t) u) {A : C} (x : E.obj A) (D : C')
    (q : (fiberOver φ v x).obj D) :
    fiberOver.pt ((fiberOverIsoOfIsPullback φ hpb x).hom.app D q) = p'.app D (fiberOver.pt q) :=
  (rfl)

/-- The morphism component of `(fiberOverIsoOfIsPullback φ hpb x).hom.app D q` is
`fiberOver.hom q`. -/
@[simp]
lemma fiberOverIsoOfIsPullback_hom_app_hom (φ : C' ⥤ C) {Y E : C ⥤ Type (max u v w)}
    {Y' E' : C' ⥤ Type (max u v w)} {u : Y' ⟶ φ ⋙ Y} {t : E ⟶ Y} {v : E' ⟶ φ ⋙ E} {p' : E' ⟶ Y'}
    (hpb : IsPullback v p' (φ.whiskerLeft t) u) {A : C} (x : E.obj A) (D : C')
    (q : (fiberOver φ v x).obj D) :
    fiberOver.hom ((fiberOverIsoOfIsPullback φ hpb x).hom.app D q) = fiberOver.hom q :=
  (rfl)

/-- The isomorphism `fiberOverIsoOfIsPullback` commutes with the fibre projections. -/
@[reassoc (attr := simp)]
lemma fiberOverIsoOfIsPullback_hom_comp_fiberOverProj (φ : C' ⥤ C)
    {Y E : C ⥤ Type (max u v w)} {Y' E' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {t : E ⟶ Y} {v : E' ⟶ φ ⋙ E} {p' : E' ⟶ Y'}
    (hpb : IsPullback v p' (φ.whiskerLeft t) u) {A : C} (x : E.obj A) :
    (fiberOverIsoOfIsPullback φ hpb x).hom ≫ fiberOverProj φ u (t.app A x) =
      fiberOverProj φ v x :=
  NatTrans.ext <| funext fun D ↦ ConcreteCategory.hom_ext _ _ fun q ↦ by
    simp only [NatTrans.comp_app, types_comp_apply]
    rw [fiberOverProj_app_apply, fiberOverProj_app_apply, fiberOverIsoOfIsPullback_hom_app_hom]

/-- The cover of `E'` by the fibres of `v : E' ⟶ φ ⋙ E` over all elements of `E`. -/
abbrev fiberCover (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)}
    (v : E' ⟶ φ ⋙ E) : C' ⥤ Type (max u v w) :=
  FunctorToTypes.sigma fun x : E.Elements ↦ fiberOver φ v x.val

/-- The projection `fiberCover φ v ⟶ E'` forgetting the element of `E` and the morphism. -/
noncomputable def fiberCoverMap (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)}
    (v : E' ⟶ φ ⋙ E) : fiberCover φ v ⟶ E' where
  app _ := TypeCat.ofHom fun p ↦ fiberOver.pt p.snd

/-- Evaluating `fiberCoverMap φ v` on `p` yields `fiberOver.pt p.snd`. -/
@[simp]
lemma fiberCoverMap_app (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)}
    (v : E' ⟶ φ ⋙ E) (D : C') (p : (fiberCover φ v).obj D) :
    (fiberCoverMap φ v).app D p = fiberOver.pt p.snd :=
  (rfl)

/-- The fibre cover map `fiberCoverMap φ v` is surjective at every object `D`. -/
lemma fiberCoverMap_surjective (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)}
    (v : E' ⟶ φ ⋙ E) (D : C') : Function.Surjective ((fiberCoverMap φ v).app D) := fun e' ↦
  ⟨⟨Functor.elementsMk E (φ.obj D) (v.app D e'), fiberOver.mk e' (𝟙 (φ.obj D)) (by simp)⟩, rfl⟩

/-- The fibre cover map `fiberCoverMap φ v : fiberCover φ v ⟶ E'` is an epimorphism. -/
instance epi_fiberCoverMap (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)}
    (v : E' ⟶ φ ⋙ E) : Epi (fiberCoverMap φ v) :=
  have (D : C') : Epi ((fiberCoverMap φ v).app D) :=
    (epi_iff_surjective _).mpr (fiberCoverMap_surjective φ v D)
  NatTrans.epi_of_epi_app _

/-- The comparison map `fiberCover φ v ⟶ φ ⋙ FunctorToTypes.elementsCover E` acting by
`fiberOverProj` on each summand. -/
noncomputable def fiberCoverComparison (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)}
    {E' : C' ⥤ Type (max u v w)} (v : E' ⟶ φ ⋙ E) :
    fiberCover φ v ⟶ φ ⋙ FunctorToTypes.elementsCover E where
  app _ := TypeCat.ofHom fun p ↦ ⟨p.fst, ULift.up (fiberOver.hom p.snd)⟩

/-- Evaluating `fiberCoverComparison φ v` on `p` yields `⟨p.fst, ⟨fiberOver.hom p.snd⟩⟩`. -/
lemma fiberCoverComparison_app (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)}
    {E' : C' ⥤ Type (max u v w)} (v : E' ⟶ φ ⋙ E) (D : C') (p : (fiberCover φ v).obj D) :
    (fiberCoverComparison φ v).app D p = ⟨p.fst, ULift.up (fiberOver.hom p.snd)⟩ :=
  (rfl)

/-- On each summand `x : E.Elements`, `fiberCoverComparison φ v` restricts to
`fiberOverProj φ v x.val`. -/
@[reassoc (attr := simp)]
lemma sigma_ι_comp_fiberCoverComparison (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)}
    {E' : C' ⥤ Type (max u v w)} (v : E' ⟶ φ ⋙ E) (x : E.Elements) :
    FunctorToTypes.sigma.ι (fun y : E.Elements ↦ fiberOver φ v y.val) x ≫
        fiberCoverComparison φ v =
      fiberOverProj φ v x.val ≫
        φ.whiskerLeft (FunctorToTypes.sigma.ι
          (fun y : E.Elements ↦ uliftCoyoneda.{max u w}.obj (Opposite.op y.obj)) x) :=
  NatTrans.ext <| funext fun D ↦ ConcreteCategory.hom_ext _ _ fun q ↦ by
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, types_comp_apply,
      types_comp_apply, fiberCoverComparison_app, FunctorToTypes.sigma.ι_app,
      fiberOverProj_app_apply, FunctorToTypes.sigma.ι_app]

/-- The fibre cover `fiberCover φ v` is the pullback of `v : E' ⟶ φ ⋙ E` along
`FunctorToTypes.elementsCoverMap E`. -/
lemma isPullback_fiberCover (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)}
    (v : E' ⟶ φ ⋙ E) :
    IsPullback (fiberCoverComparison φ v) (fiberCoverMap φ v)
      (φ.whiskerLeft (FunctorToTypes.elementsCoverMap E)) v := by
  refine IsPullback.of_forall_isPullback_app fun D ↦ (Types.isPullback_iff _ _ _ _).mpr ?_
  refine ⟨ConcreteCategory.hom_ext _ _ fun p ↦ by
      rw [types_comp_apply, types_comp_apply, Functor.whiskerLeft_app,
        FunctorToTypes.elementsCoverMap_app, fiberCoverComparison_app, fiberCoverMap_app]
      exact (fiberOver.app_pt p.snd).symm,
    fun ⟨x₁, q₁⟩ ⟨x₂, q₂⟩ ⟨h₁, h₂⟩ ↦ ?_,
    fun l e' hle' ↦ ⟨⟨l.fst, fiberOver.mk e' l.snd.down
      (hle'.symm.trans (FunctorToTypes.elementsCoverMap_app E (φ.obj D) l))⟩, rfl, rfl⟩⟩
  have hfst : x₁ = x₂ := congrArg Sigma.fst h₁
  subst hfst
  have hhom : fiberOver.hom q₁ = fiberOver.hom q₂ :=
    congrArg ULift.down (eq_of_heq (Sigma.mk.inj_iff.mp h₁).right)
  exact congrArg (Sigma.mk x₁) (fiberOver.ext h₂ hhom)

end CategoryTheory.Functor

