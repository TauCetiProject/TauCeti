/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Geometric orbit images of scheme actions

For a group object `G` acting on `X` in schemes over `S`, a section `x` gives an
orbit morphism `G ⟶ X`. Its geometric orbit is the image of the underlying scheme
map, including nonclosed points. Define its closure and boundary in the same
underlying topological space. Under any base change `f : S' ⟶ S`, the orbit of the
pulled-back section is the preimage of the original orbit (`orbit_pullback`), and
when `f` is universally open the same holds for the orbit closure and boundary
(`orbitClosure_pullback`, `orbitBoundary_pullback`).

For the two-sided action `g • y = f₁ g * y * (f₂ g)⁻¹` of `G` on a group scheme through two
homomorphisms, the orbit of `a` is the image of `g ↦ (f₁ g)⁻¹ * a * f₂ g` (`orbit_twoSided`).

Translation by any section of `G` preserves all
three sets, and moving the base section by the action gives the same orbit
(`orbit_smul`) and the same orbit closure (`orbitClosure_smul`).
The translation homeomorphisms assemble into an action of the sections of `G`
on the underlying space of `X`, under which the orbit is invariant. For the action of `G` on
itself by multiplication it is the action by left translations
(`translationMulAction_regular_smul`).
Equivariant morphisms carry orbit images onto orbit images. Lifts of ambient
translations through a monomorphism give automorphisms with the same group laws
and preserve the induced base morphism.

Over a field, two geometric orbits of rational points that meet are equal
(`orbit_eq_orbit_of_nonempty_inter`).

The orbit morphism is locally of finite type when `G` is (`locallyOfFiniteType_orbitMap`). The
other statements need no finite-type, smoothness, reducedness or connectedness assumption.
These statements supply the invariant sets on which local closedness and
orbit-dimension arguments can be made with additional geometric hypotheses.
If every point of `G` lies on one of a family of sections, as for a constant group
scheme, the orbit of `x` is the union of the translates of `x` by these sections
(`orbit_eq_iUnion`); if `G` has only one point, the orbit is the image of `x`
(`orbit_eq_range_of_subsingleton`). No subscheme structure on the orbit, and no other
comparison with rational-point orbits, is asserted here.

The morphism identities come from `TauCeti.orbitMap` and
`TauCeti.translation`, using Mathlib's native internal actions.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj

namespace TauCeti.SchemeAction

universe u

variable {S : Scheme.{u}} (G : Over S) {X Y : Over S}

section Monoid

variable [MonObj G] [ModObj G X] [ModObj G Y]

/-- The full topological image of the orbit morphism of a section. -/
def orbit (x : 𝟙_ (Over S) ⟶ X) : Set X.left :=
  Set.range (orbitMap G x).left

/-- A scheme point lies in the orbit precisely when it lifts along the orbit morphism. -/
@[simp]
theorem mem_orbit (x : 𝟙_ (Over S) ⟶ X) (p : X.left) :
    p ∈ orbit G x ↔ ∃ g : G.left, (orbitMap G x).left g = p := Iff.rfl

/-- The geometric orbit is the full range of the orbit morphism. -/
theorem orbit_def (x : 𝟙_ (Over S) ⟶ X) :
    orbit G x = Set.range (orbitMap G x).left := (rfl)

/-- The orbit morphism is locally of finite type when the acting monoid is. -/
instance locallyOfFiniteType_orbitMap [LocallyOfFiniteType G.hom] (x : 𝟙_ (Over S) ⟶ X) :
    LocallyOfFiniteType (orbitMap G x).left :=
  have : LocallyOfFiniteType (G.left ↘ S) := ‹LocallyOfFiniteType G.hom›
  (orbitMap G x).left.locallyOfFiniteType_of_isOver S

/-- The orbit morphism sends a section `g` of `G` to the translate `g • x`, as a morphism of
underlying schemes. -/
@[reassoc (attr := simp)]
theorem left_comp_orbitMap_left (x : 𝟙_ (Over S) ⟶ X) (g : 𝟙_ (Over S) ⟶ G) :
    g.left ≫ (orbitMap G x).left = (g • x).left := by
  simpa only [toUnit_unit, Category.id_comp, Over.comp_left] using
    congrArg (fun f ↦ f.left) (comp_orbitMap G g x)

/-- The points underlying a translate of a section `x` by a section of `G` lie in the geometric
orbit of `x`. -/
theorem smul_left_apply_mem_orbit (x : 𝟙_ (Over S) ⟶ X) (g : 𝟙_ (Over S) ⟶ G)
    (a : (𝟙_ (Over S)).left) :
    (g • x).left a ∈ orbit G x :=
  (mem_orbit G x _).mpr ⟨g.left a, by rw [← Scheme.Hom.comp_apply, left_comp_orbitMap_left]⟩

/-- Every point underlying a section lies in its own geometric orbit. -/
theorem left_apply_mem_orbit (x : 𝟙_ (Over S) ⟶ X) (a : (𝟙_ (Over S)).left) :
    x.left a ∈ orbit G x := by
  simpa using smul_left_apply_mem_orbit G x 1 a

/-- If every point of the acting monoid scheme lies on one of the sections `s i`, for instance if it
is a constant group scheme, then the geometric orbit of `x` is the union of the translates
`s i • x`. -/
theorem orbit_eq_iUnion {I : Type*} (s : I → (𝟙_ (Over S) ⟶ G))
    (hs : ∀ g : G.left, ∃ (i : I) (a : S), (s i).left a = g) (x : 𝟙_ (Over S) ⟶ X) :
    orbit G x = ⋃ i, Set.range (s i • x).left := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun i ↦ Set.range_subset_iff.mpr fun a ↦
    smul_left_apply_mem_orbit G x (s i) a)
  rintro _ ⟨g, rfl⟩
  obtain ⟨i, a, rfl⟩ := hs g
  exact Set.mem_iUnion.mpr
    ⟨i, a, by rw [← left_comp_orbitMap_left]; exact Scheme.Hom.comp_apply _ _ _⟩

/-- If the acting monoid scheme has only one point, for instance if it is an infinitesimal group
scheme over a field, then the orbit of every section is its image, although the section need not be
fixed. -/
theorem orbit_eq_range_of_subsingleton [Subsingleton G.left] (x : 𝟙_ (Over S) ⟶ X) :
    orbit G x = Set.range x.left := by
  rw [orbit_eq_iUnion G (fun _ : Unit ↦ 1) (fun g ↦ ⟨(), G.hom g, Subsingleton.elim _ _⟩) x,
    Set.iUnion_const, one_smul]

/-- The closure of the full geometric orbit image. -/
def orbitClosure (x : 𝟙_ (Over S) ⟶ X) : Set X.left := closure (orbit G x)

/-- The boundary of the orbit inside its closure. -/
def orbitBoundary (x : 𝟙_ (Over S) ⟶ X) : Set X.left := orbitClosure G x \ orbit G x

/-- Membership in the orbit closure is membership in the closure of the orbit image. -/
theorem orbitClosure_def (x : 𝟙_ (Over S) ⟶ X) :
    orbitClosure G x = closure (orbit G x) := (rfl)

/-- The orbit boundary is the orbit closure with the orbit removed. -/
theorem orbitBoundary_def (x : 𝟙_ (Over S) ⟶ X) :
    orbitBoundary G x = orbitClosure G x \ orbit G x := (rfl)

/-- Boundary membership consists of closure membership and failure of orbit membership. -/
@[simp]
theorem mem_orbitBoundary (x : 𝟙_ (Over S) ⟶ X) (p : X.left) :
    p ∈ orbitBoundary G x ↔ p ∈ orbitClosure G x ∧ p ∉ orbit G x := Iff.rfl

/-- The geometric orbit is contained in its closure. -/
theorem orbit_subset_orbitClosure (x : 𝟙_ (Over S) ⟶ X) :
    orbit G x ⊆ orbitClosure G x := subset_closure

/-- The orbit boundary is contained in the orbit closure. -/
theorem orbitBoundary_subset_orbitClosure (x : 𝟙_ (Over S) ⟶ X) :
    orbitBoundary G x ⊆ orbitClosure G x := Set.sdiff_subset

/-- The orbit closure is closed. -/
theorem isClosed_orbitClosure (x : 𝟙_ (Over S) ⟶ X) :
    IsClosed (orbitClosure G x) := isClosed_closure

/-- The geometric orbit is closed exactly when its boundary is empty. -/
theorem isClosed_orbit_iff_orbitBoundary_eq_empty (x : 𝟙_ (Over S) ⟶ X) :
    IsClosed (orbit G x) ↔ orbitBoundary G x = ∅ := by
  rw [orbitBoundary_def, orbitClosure_def, Set.sdiff_eq_empty, closure_subset_iff_isClosed]

/-- Equivariant morphisms carry geometric orbit images onto the corresponding orbit images. -/
theorem image_orbit (x : 𝟙_ (Over S) ⟶ X) (f : X ⟶ Y) [IsModHom G f] :
    f.left '' orbit G x = orbit G (x ≫ f) := by
  have h := congrArg (fun k : G ⟶ Y ↦ k.left) (orbitMap_comp G x f)
  simpa only [orbit, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp,
    Set.range_comp] using congrArg (fun k : G.left ⟶ Y.left ↦ Set.range k) h

/-- Under an equivariant morphism whose underlying map is a closed embedding, for example an
equivariant closed immersion, an orbit is closed exactly when its image orbit is closed. -/
theorem isClosed_orbit_comp_iff (x : 𝟙_ (Over S) ⟶ X) (f : X ⟶ Y) [IsModHom G f]
    (hf : Topology.IsClosedEmbedding f.left) :
    IsClosed (orbit G (x ≫ f)) ↔ IsClosed (orbit G x) := by
  rw [← image_orbit, hf.isClosed_iff_image_isClosed]

/-- Base change along any morphism of base schemes takes the geometric orbit of a section to the
preimage of the original orbit under the first projection. -/
@[simp]
theorem orbit_pullback {S' : Scheme.{u}} (f : S' ⟶ S) (x : 𝟙_ (Over S) ⟶ X) :
    letI := (Over.pullback f).modObjObj G X
    orbit ((Over.pullback f).obj G)
      (Functor.LaxMonoidal.ε (Over.pullback f) ≫ (Over.pullback f).map x) =
      pullback.fst X.hom f ⁻¹' orbit G x := by
  let := (Over.pullback f).modObjObj G X
  rw [orbit_def, orbit_def, ← (Over.pullback f).map_orbitMap G X x]
  exact Scheme.Pullback.range_fst_of_isPullback
    (Over.isPullback_pullback_map_left f (orbitMap G x))

/-- Base change along a universally open morphism commutes with taking orbit closures. -/
@[simp]
theorem orbitClosure_pullback {S' : Scheme.{u}} (f : S' ⟶ S) [UniversallyOpen f]
    (x : 𝟙_ (Over S) ⟶ X) :
    letI := (Over.pullback f).modObjObj G X
    orbitClosure ((Over.pullback f).obj G)
      (Functor.LaxMonoidal.ε (Over.pullback f) ≫ (Over.pullback f).map x) =
      pullback.fst X.hom f ⁻¹' orbitClosure G x := by
  let := (Over.pullback f).modObjObj G X
  rw [orbitClosure_def, orbitClosure_def, orbit_pullback,
    ← (pullback.fst X.hom f).isOpenMap.preimage_closure_eq_closure_preimage
      (pullback.fst X.hom f).continuous]

/-- Base change along a universally open morphism commutes with taking orbit boundaries. -/
@[simp]
theorem orbitBoundary_pullback {S' : Scheme.{u}} (f : S' ⟶ S) [UniversallyOpen f]
    (x : 𝟙_ (Over S) ⟶ X) :
    letI := (Over.pullback f).modObjObj G X
    orbitBoundary ((Over.pullback f).obj G)
      (Functor.LaxMonoidal.ε (Over.pullback f) ≫ (Over.pullback f).map x) =
      pullback.fst X.hom f ⁻¹' orbitBoundary G x := by
  let := (Over.pullback f).modObjObj G X
  rw [orbitBoundary_def, orbitBoundary_def, Set.preimage_sdiff,
    orbitClosure_pullback, orbit_pullback]

end Monoid

/-- The orbit of a section `a` under the two-sided action `g • y = f₁ g * y * (f₂ g)⁻¹` through two
homomorphisms `f₁ f₂ : K ⟶ H` of group schemes is the image of `g ↦ (f₁ g)⁻¹ * a * f₂ g`. -/
theorem orbit_twoSided {K H : Over S} [GrpObj K] [GrpObj H] (f₁ f₂ : K ⟶ H) [IsMonHom f₁]
    [IsMonHom f₂] (a : 𝟙_ (Over S) ⟶ H) :
    letI := ModObj.twoSided f₁ f₂
    orbit K a = Set.range (f₁⁻¹ * (toUnit K ≫ a) * f₂).left := by
  let := ModObj.twoSided f₁ f₂
  have hι (f : K ⟶ H) [IsMonHom f] : ι[K] ≫ f = f⁻¹ := by rw [GrpObj.inv_hom, Hom.inv_def]
  have h : ι[K] ≫ orbitMap K a = f₁⁻¹ * (toUnit K ≫ a) * f₂ := by
    rw [comp_orbitMap, ModObj.smul_twoSided, hι, hι, inv_inv]
  rw [orbit_def]
  exact (range_eq_range_of_surjective _ _ ι[K].left (congrArg (fun f ↦ f.left) h)).symm

variable [GrpObj G] [ModObj G X]

/-- The underlying orbit morphism intertwines ambient translation with left translation. -/
@[reassoc]
theorem orbitMap_left_translation (g : 𝟙_ (Over S) ⟶ G) (x : 𝟙_ (Over S) ⟶ X) :
    (orbitMap G x).left ≫ (translation X g).hom.left =
      (leftTranslation g).hom.left ≫ (orbitMap G x).left :=
  (congrArg Over.Hom.left (leftTranslation_hom_orbitMap g x)).symm

/-- Translation by a group section preserves the full orbit image. -/
@[simp]
theorem image_translation_orbit (g : 𝟙_ (Over S) ⟶ G) (x : 𝟙_ (Over S) ⟶ X) :
    (translation X g).hom.left '' orbit G x = orbit G x := by
  have h := congrArg (fun f : G ⟶ X ↦ f.left)
    (leftTranslation_hom_orbitMap g x)
  have hs : Function.Surjective (leftTranslation g).hom.left :=
    (Scheme.homeoOfIso ((Over.forget S).mapIso (leftTranslation g))).surjective
  simpa only [orbit, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp,
    Set.range_comp, hs.range_eq, Set.image_univ] using
      (congrArg (fun f : G.left ⟶ X.left ↦ Set.range f) h).symm

/-- Translation preserves the closure, including any nonclosed scheme points. -/
@[simp]
theorem image_translation_orbitClosure
    (g : 𝟙_ (Over S) ⟶ G) (x : 𝟙_ (Over S) ⟶ X) :
    (translation X g).hom.left '' orbitClosure G x = orbitClosure G x := by
  let e := Scheme.homeoOfIso ((Over.forget S).mapIso (translation X g))
  exact (e.image_closure (orbit G x)).trans
    (congrArg closure (image_translation_orbit G g x))

/-- Translation preserves the orbit boundary as a set of all scheme points. -/
@[simp]
theorem image_translation_orbitBoundary
    (g : 𝟙_ (Over S) ⟶ G) (x : 𝟙_ (Over S) ⟶ X) :
    (translation X g).hom.left '' orbitBoundary G x = orbitBoundary G x := by
  let e := Scheme.homeoOfIso ((Over.forget S).mapIso (translation X g))
  have hi : Function.Injective (translation X g).hom.left := e.injective
  rw [orbitBoundary, Set.image_sdiff hi,
    image_translation_orbitClosure, image_translation_orbit]

/-- Moving the base section by a group section leaves its geometric orbit unchanged. -/
@[simp]
theorem orbit_smul (g : 𝟙_ (Over S) ⟶ G) (x : 𝟙_ (Over S) ⟶ X) :
    orbit G (g • x) = orbit G x := by
  have h := congrArg (fun f : G ⟶ X ↦ f.left) (orbitMap_smul g x)
  have hs : Function.Surjective (GrpObj.mulRight g).hom.left :=
    (Scheme.homeoOfIso ((Over.forget S).mapIso (GrpObj.mulRight g))).surjective
  simpa only [orbit, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp,
    Set.range_comp, hs.range_eq, Set.image_univ] using
      congrArg (fun f : G.left ⟶ X.left ↦ Set.range f) h

/-- Moving the base section by a group section leaves its orbit closure unchanged. -/
@[simp]
theorem orbitClosure_smul (g : 𝟙_ (Over S) ⟶ G) (x : 𝟙_ (Over S) ⟶ X) :
    orbitClosure G (g • x) = orbitClosure G x := by
  rw [orbitClosure_def, orbit_smul, orbitClosure_def]

section Translation

variable (X)

/-- The global points of a group scheme act on the underlying space of a scheme it acts on, each
acting through its translation automorphism. Install it locally to select this action. -/
@[instance_reducible]
def translationMulAction : MulAction (𝟙_ (Over S) ⟶ G) X.left where
  smul g p := (translation X g).hom.left p
  one_smul p := by simp [HSMul.hSMul]
  mul_smul g h p := by
    simp only [HSMul.hSMul, SMul.smul, translation_mul, Iso.trans_hom, Over.comp_left,
      Scheme.Hom.comp_apply]

variable {G X}

/-- A global point acts through its translation automorphism. -/
theorem translationMulAction_smul (g : 𝟙_ (Over S) ⟶ G) (p : X.left) :
    letI := translationMulAction G X
    g • p = (translation X g).hom.left p :=
  (rfl)

/-- For the action of `G` on itself by multiplication, a global point `g` acts on the underlying
space through the left translation by `g`. -/
theorem translationMulAction_regular_smul (g : 𝟙_ (Over S) ⟶ G) (p : G.left) :
    letI := ModObj.regular G
    letI := translationMulAction G G
    g • p = (MonObj.mulLeft g).left p := by
  let := ModObj.regular G
  let := translationMulAction G G
  have h : (translation G g).hom = MonObj.mulLeft g := by
    rw [← Category.id_comp (translation G g).hom, comp_translation_hom,
      ← Category.id_comp (MonObj.mulLeft g), MonObj.comp_mulLeft, ModObj.regular_smul_eq_mul]
  rw [translationMulAction_smul, h]

/-- On the point underlying a section, the translation action is the action on sections. -/
theorem translationMulAction_smul_apply (g : 𝟙_ (Over S) ⟶ G) (y : 𝟙_ (Over S) ⟶ X)
    (a : (𝟙_ (Over S)).left) :
    letI := translationMulAction G X
    g • y.left a = (g • y).left a := by
  rw [translationMulAction_smul, ← Scheme.Hom.comp_apply, ← Over.comp_left, comp_translation_hom,
    toUnit_unit, Category.id_comp]

/-- Every global point acts by a homeomorphism. -/
theorem continuousConstSMul_translationMulAction :
    letI := translationMulAction G X
    ContinuousConstSMul (𝟙_ (Over S) ⟶ G) X.left :=
  letI := translationMulAction G X
  ⟨fun g ↦ (translation X g).hom.left.continuous⟩

/-- Translation by a global point preserves the orbit, so the orbit is invariant under the
translation action. -/
theorem preimage_smul_orbit (g : 𝟙_ (Over S) ⟶ G) (x : 𝟙_ (Over S) ⟶ X) :
    letI := translationMulAction G X
    (fun p : X.left ↦ g • p) ⁻¹' orbit G x = orbit G x := by
  let := translationMulAction G X
  rw [Set.preimage_smul, ← Set.image_smul]
  exact image_translation_orbit G g⁻¹ x

end Translation

section LiftTranslation

variable {G} {Y : Scheme.{u}} (i : Y ⟶ X.left) [Mono i]
  (t : (𝟙_ (Over S) ⟶ G) → (Y ⟶ Y))
  (ht : ∀ g, t g ≫ i = i ≫ (translation X g).hom.left)

/-- Lifts of all ambient translations through a monomorphism are automorphisms.
The inverse is the lift of translation by the inverse group section. -/
def liftTranslation (g : 𝟙_ (Over S) ⟶ G) : Y ≅ Y where
  hom := t g
  inv := t g⁻¹
  hom_inv_id := by
    apply (cancel_mono i).mp
    simp only [Category.assoc, ht, reassoc_of% ht, translation_inv, Iso.symm_hom,
      ← Over.comp_left, Iso.hom_inv_id, Over.id_left, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono i).mp
    simp only [Category.assoc, ht, reassoc_of% ht, translation_inv, Iso.symm_hom,
      ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.comp_id, Category.id_comp]

-- Keep the chosen lift opaque to simp, so the equivariance lemmas below give its normal forms.
/-- The automorphism uses the prescribed lift as its forward morphism. -/
theorem liftTranslation_hom (g : 𝟙_ (Over S) ⟶ G) :
    (liftTranslation i t ht g).hom = t g := (rfl)

/-- The inverse automorphism uses the lift of the inverse group section. -/
theorem liftTranslation_inv (g : 𝟙_ (Over S) ⟶ G) :
    (liftTranslation i t ht g).inv = t g⁻¹ := (rfl)

/-- The lifted translation intertwines the monomorphism with ambient translation. -/
@[reassoc (attr := simp)]
theorem liftTranslation_hom_ι (g : 𝟙_ (Over S) ⟶ G) :
    (liftTranslation i t ht g).hom ≫ i = i ≫ (translation X g).hom.left := ht g

/-- Translation by the identity lifts to the identity. -/
@[simp]
theorem liftTranslation_one : liftTranslation i t ht 1 = Iso.refl _ := by
  apply Iso.ext
  apply (cancel_mono i).mp
  simp only [liftTranslation_hom_ι, translation_one, Iso.refl_hom, Over.id_left,
    Category.comp_id, Category.id_comp]

/-- Lifted translations compose in action order. -/
@[simp]
theorem liftTranslation_mul (g h : 𝟙_ (Over S) ⟶ G) :
    liftTranslation i t ht (g * h) =
      liftTranslation i t ht h ≪≫ liftTranslation i t ht g := by
  apply Iso.ext
  apply (cancel_mono i).mp
  simp only [Iso.trans_hom, Category.assoc, liftTranslation_hom_ι,
    liftTranslation_hom_ι_assoc, translation_mul, Over.comp_left]

/-- Inverse group sections lift to inverse automorphisms. -/
@[simp]
theorem liftTranslation_inv_eq_symm (g : 𝟙_ (Over S) ⟶ G) :
    liftTranslation i t ht g⁻¹ = (liftTranslation i t ht g).symm := by
  apply Iso.ext
  rfl

/-- The inverse lifted translation also intertwines the monomorphism. -/
@[reassoc (attr := simp)]
theorem liftTranslation_inv_ι (g : 𝟙_ (Over S) ⟶ G) :
    (liftTranslation i t ht g).inv ≫ i = i ≫ (translation X g).inv.left := by
  rw [Iso.inv_comp_eq, liftTranslation_hom_ι_assoc,
    ← Over.comp_left, Iso.hom_inv_id, Over.id_left, Category.comp_id]

/-- Lifted translations preserve the structure morphism induced by the monomorphism. -/
@[reassoc]
theorem liftTranslation_hom_toBase (g : 𝟙_ (Over S) ⟶ G) :
    (liftTranslation i t ht g).hom ≫ i ≫ X.hom = i ≫ X.hom := by
  rw [liftTranslation_hom_ι_assoc, Over.w]

/-- Inverse lifted translations preserve the induced structure morphism. -/
@[reassoc]
theorem liftTranslation_inv_toBase (g : 𝟙_ (Over S) ⟶ G) :
    (liftTranslation i t ht g).inv ≫ i ≫ X.hom = i ≫ X.hom := by
  rw [Iso.inv_comp_eq, liftTranslation_hom_toBase]

/-- Any factorization of the orbit morphism through the monomorphism is equivariant
for the lifted translations. -/
@[reassoc]
theorem comp_liftTranslation_hom (x : 𝟙_ (Over S) ⟶ X) (p : G.left ⟶ Y)
    (hp : p ≫ i = (orbitMap G x).left) (g : 𝟙_ (Over S) ⟶ G) :
    p ≫ (liftTranslation i t ht g).hom = (leftTranslation g).hom.left ≫ p := by
  apply (cancel_mono i).mp
  rw [Category.assoc, liftTranslation_hom_ι, ← Category.assoc, hp,
    orbitMap_left_translation, Category.assoc, hp]

end LiftTranslation

end TauCeti.SchemeAction

namespace TauCeti.SchemeAction

universe u

variable {k : Type u} [Field k] (G : Over (Spec (.of k))) {X : Over (Spec (.of k))}
  [GrpObj G] [ModObj G X]

private theorem orbit_subset_orbit_of_smul_eq_smul {T : Over (Spec (.of k))} [Nonempty T.left]
    (g₁ g₂ : T ⟶ G) (x y : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (h : g₁ • (toUnit T ≫ x) = g₂ • (toUnit T ≫ y)) : orbit G y ⊆ orbit G x := by
  have hy : toUnit T ≫ y = (g₂⁻¹ * g₁) • (toUnit T ≫ x) := by rw [mul_smul, h, inv_smul_smul]
  have key : (fst G T * snd G T ≫ (g₂⁻¹ * g₁)) ≫ orbitMap G x = fst G T ≫ orbitMap G y := by
    have hcomp : (snd G T ≫ (g₂⁻¹ * g₁)) • (snd G T ≫ toUnit T ≫ x) =
        snd G T ≫ ((g₂⁻¹ * g₁) • (toUnit T ≫ x)) := by
      simp only [Hom.smul_def, ← Category.assoc, comp_lift]
    rw [comp_orbitMap, comp_orbitMap, mul_smul, ← comp_toUnit (snd G T), Category.assoc, hcomp,
      ← hy, Category.assoc]
  have : Surjective T.hom := ⟨fun _ ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have : Surjective (fst G T).left := by
    rw [Over.fst_left]
    infer_instance
  rw [orbit_def, orbit_def]
  rintro _ ⟨b, rfl⟩
  obtain ⟨c, rfl⟩ := (fst G T).left.surjective b
  refine ⟨(fst G T * snd G T ≫ (g₂⁻¹ * g₁)).left c, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Over.comp_left, ← Over.comp_left, key]

/-- Over a field, the geometric orbits of two rational points are equal as soon as they meet. -/
theorem orbit_eq_orbit_of_nonempty_inter (x y : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (h : (orbit G x ∩ orbit G y).Nonempty) : orbit G x = orbit G y := by
  obtain ⟨z, hzx, hzy⟩ := h
  obtain ⟨a, ha⟩ := (mem_orbit G x z).1 hzx
  obtain ⟨b, hb⟩ := (mem_orbit G y z).1 hzy
  -- A point of the fibre product of the two orbit morphisms gives a field `K` and two `K`-points
  -- of `G` that move `x` and `y` to the same `K`-point of `X`.
  obtain ⟨t, -⟩ := Scheme.Pullback.exists_preimage_pullback a b (ha.trans hb.symm)
  let P := pullback (orbitMap G x).left (orbitMap G y).left
  let j : Spec (P.residueField t) ⟶ P := P.fromSpecResidueField t
  let T : Over (Spec (.of k)) := Over.mk (j ≫ pullback.fst _ _ ≫ G.hom)
  let g₁ : T ⟶ G := Over.homMk (j ≫ pullback.fst _ _) (Category.assoc _ _ _)
  let g₂ : T ⟶ G := Over.homMk (j ≫ pullback.snd _ _) (by
    simp only [T, Over.mk_hom, Category.assoc]
    rw [← congrArg (pullback.snd _ _ ≫ ·) (Over.w (orbitMap G y)),
      ← pullback.condition_assoc, Over.w (orbitMap G x)])
  have hg : g₁ ≫ orbitMap G x = g₂ ≫ orbitMap G y := by
    apply Over.OverMorphism.ext
    simp only [g₁, g₂, Over.comp_left, Over.homMk_left, Category.assoc, pullback.condition]
  rw [comp_orbitMap, comp_orbitMap] at hg
  have : Nonempty T.left := by
    simp only [T, Over.mk_left]
    infer_instance
  exact Set.Subset.antisymm (orbit_subset_orbit_of_smul_eq_smul G g₂ g₁ y x hg.symm)
    (orbit_subset_orbit_of_smul_eq_smul G g₁ g₂ x y hg)

end TauCeti.SchemeAction
