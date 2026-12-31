/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.AlgebraicGeometry.Limits
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.Comma.Over.Pullback
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
public import TauCeti.AlgebraicGeometry.Scheme.RegularUnits
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi

/-!
# Base change of a section of a scheme morphism

A morphism `φ : T' ⟶ T` over `S` induces `φ × id_X : T' ×_S X ⟶ T ×_S X` (`baseChangeMap`).
The base change of `T ×_S X` along `φ` is `T' ×_S X` (`pullbackFstBaseChangeIso`), and for `S` over
`B` the scheme `T ×_S (S ×_B X)` is the product of `X` and `T` over `B`
(`isPullback_fiberProduct_fst`).
A `T`-point `x : T ⟶ X` of `X` over `S` has a graph `T ⟶ T ×_S X`, a section of the
projection `T ×_S X ⟶ T` (`graphSection`). Graphs commute with base change along morphisms
`T' ⟶ T` over `S`, and form pullback squares with the induced morphisms
`T' ×_S X ⟶ T ×_S X` (`isPullback_graphSection`); in particular disjoint graphs stay disjoint
(`disjoint_range_graphSection_of_comp_eq`). A section `x₀` of `f` induces a section
`baseChangeSection` on each base change `T ×_S X`: the graph of the `T`-point `T ⟶ S ⟶ X`
(`basePoint`), so its projection formulas and naturality in `T` follow from those of graphs.
A morphism over `S` carries the base point of a section to that of its image
(`basePoint_comp_homMk`).
Swapping the factors of a paired map yields the graph of its first component followed by base
change along its second component (`lift_left_comp_pullbackSymmetry_hom`).
Postcomposing a point with a monomorphism over the base also makes its graph a pullback
of the resulting graph (`isPullback_graphSection_comp_of_mono`).
A morphism over `S` carrying one section to another carries their base-changed sections to each
other (`baseChangeSection_comp_whiskerLeft_left`).
For a base change `X' = S' ×_S X` along `g : S' ⟶ S`, points of `X'` over `S'` correspond to
points of `X` over `S` on the same test scheme (`baseChangePointEquiv`). The forward map
`baseChangePointToBase` commutes with precomposition, and corresponding graphs agree under
the iterated pullback isomorphism (`graphSection_comp_pullbackRightPullbackFstIso_hom`).
The base-changed sections of `x₀` and of
its base change `x₀'` agree under `T ×_S X ≅ T ×_{S'} X'`
(`baseChangeSection_comp_pullbackRightPullbackFstIso_inv`). A point `t : P ⟶ T` induces
`fiberToBaseChange : P ×_S X ⟶ T ×_S X`, the inclusion of a fibre when `P` is the spectrum of a
field, compatibly with morphisms of test schemes and with the iterated pullback isomorphism.

Over an open `U` of `S`, a section `σ` of `g : Z ⟶ S` restricts functions on `g⁻¹ U` to `U`,
giving the natural transformation
`Scheme.Hom.sectionRestriction`, its induced map on units `Scheme.Hom.unitsSectionRestriction`,
and a
`Γ(S, U)`-algebra map `σ^* : Γ(Z, g⁻¹ U) → Γ(S, U)` (`sectionAlgHom`). More generally, a
morphism `f : X ⟶ Y` over `S` induces a `Γ(S, ⊤)`-algebra homomorphism
`Γ(Y, ⊤) →ₐ[Γ(S, ⊤)] Γ(X, ⊤)` (`Scheme.Hom.appTopAlgHom`).
-/

public section

open CategoryTheory Limits

namespace TauCeti
namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} {f : X ⟶ S} {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)

section BaseChangeMap

variable (f) {T T' T'' : Over S}

/-- The morphism `φ × id_X : T' ×_S X ⟶ T ×_S X` induced by a morphism `φ : T' ⟶ T` over `S`. It is
the value on `φ` of the functor `Over.pullback f` (`baseChangeMap_def`), named so that
simplification does not expand it into a `pullback.lift` inside functors that depend on it. -/
-- Exposed so that data stated for `Over.pullback f`, such as `Over.chosenPullback`, applies to it.
@[expose]
def baseChangeMap (φ : T' ⟶ T) : pullback T'.hom f ⟶ pullback T.hom f :=
  ((Over.pullback f).map φ).left

/-- The morphism `φ × id_X` is the value on `φ` of the base change functor `T ↦ T ×_S X`. -/
theorem baseChangeMap_def (φ : T' ⟶ T) : baseChangeMap f φ = ((Over.pullback f).map φ).left :=
  (rfl)

/-- On the first factor, `φ × id_X` is `φ`. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_fst (φ : T' ⟶ T) :
    baseChangeMap f φ ≫ pullback.fst T.hom f = pullback.fst T'.hom f ≫ φ.left := by
  simp [baseChangeMap]

/-- On the second factor, `φ × id_X` is the identity. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_snd (φ : T' ⟶ T) :
    baseChangeMap f φ ≫ pullback.snd T.hom f = pullback.snd T'.hom f := by
  simp [baseChangeMap]

@[simp]
theorem baseChangeMap_id (T : Over S) : baseChangeMap f (𝟙 T) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp

@[reassoc]
theorem baseChangeMap_comp (ψ : T'' ⟶ T') (φ : T' ⟶ T) :
    baseChangeMap f (ψ ≫ φ) = baseChangeMap f ψ ≫ baseChangeMap f φ := by
  apply pullback.hom_ext <;> simp

/-- The map `φ × id_X` is the base change of `φ` along the projection `T ×_S X ⟶ T`. -/
theorem isPullback_baseChangeMap (φ : T' ⟶ T) :
    IsPullback (baseChangeMap f φ) (pullback.fst T'.hom f) (pullback.fst T.hom f) φ.left := by
  rw [baseChangeMap_def]
  exact Over.isPullback_pullback_map_left f φ

/-- Base change in stages: the base change of `T ×_S X` along `φ : T' ⟶ T` is `T' ×_S X`. -/
def pullbackFstBaseChangeIso (φ : T' ⟶ T) :
    pullback φ.left (pullback.fst T.hom f) ≅ pullback T'.hom f :=
  (IsPullback.of_hasPullback φ.left (pullback.fst T.hom f)).isoIsPullback _ _
    (isPullback_baseChangeMap f φ).flip

/-- For `T` over `S`, the scheme `T ×_S (S ×_B X)` is the product of `X` and `T` over `B`. -/
theorem isPullback_fiberProduct_fst {B : Scheme.{u}} (h : X ⟶ B) (g : S ⟶ B) (T : Over S) :
    IsPullback (pullback.snd T.hom (pullback.fst g h) ≫ pullback.snd g h)
      (pullback.fst T.hom (pullback.fst g h)) h (T.hom ≫ g) :=
  (IsPullback.of_hasPullback T.hom (pullback.fst g h)).flip.paste_horiz
    (IsPullback.of_hasPullback g h).flip

/-- Under `pullbackFstBaseChangeIso`, the map `φ × id_X` is the projection to `T ×_S X`. -/
@[reassoc (attr := simp)]
theorem pullbackFstBaseChangeIso_hom_comp_baseChangeMap (φ : T' ⟶ T) :
    (pullbackFstBaseChangeIso f φ).hom ≫ baseChangeMap f φ =
      pullback.snd φ.left (pullback.fst T.hom f) :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

/-- `pullbackFstBaseChangeIso` is compatible with the projections to `T'`. -/
@[reassoc (attr := simp)]
theorem pullbackFstBaseChangeIso_hom_fst (φ : T' ⟶ T) :
    (pullbackFstBaseChangeIso f φ).hom ≫ pullback.fst T'.hom f =
      pullback.fst φ.left (pullback.fst T.hom f) :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

/-- Under the inverse of `pullbackFstBaseChangeIso`, the projection to `T ×_S X` is the map
`φ × id_X`. -/
@[reassoc (attr := simp)]
theorem pullbackFstBaseChangeIso_inv_snd (φ : T' ⟶ T) :
    (pullbackFstBaseChangeIso f φ).inv ≫ pullback.snd φ.left (pullback.fst T.hom f) =
      baseChangeMap f φ :=
  IsPullback.isoIsPullback_inv_snd _ _ _ _

/-- The inverse of `pullbackFstBaseChangeIso` is compatible with the projections to `T'`. -/
@[reassoc (attr := simp)]
theorem pullbackFstBaseChangeIso_inv_fst (φ : T' ⟶ T) :
    (pullbackFstBaseChangeIso f φ).inv ≫ pullback.fst φ.left (pullback.fst T.hom f) =
      pullback.fst T'.hom f :=
  IsPullback.isoIsPullback_inv_fst _ _ _ _

open MonoidalCategory in
/-- For `X = R.left`, the morphism `φ × id_X` is the right whiskering of `φ` with `R` in
`Over S`. -/
theorem baseChangeMap_eq_whiskerRight_left (R : Over S) (φ : T' ⟶ T) :
    baseChangeMap R.hom φ = (φ ▷ R).left :=
  (baseChangeMap_def R.hom φ).trans (Over.pullback_map_left_eq_whiskerRight_left R φ)

/-- Swapping the factors after base change in the first factor is base change in the second
factor after swapping. -/
@[reassoc]
theorem baseChangeMap_comp_pullbackSymmetry_hom {A B : Over S} (R : Over S) (f : A ⟶ B) :
    baseChangeMap R.hom f ≫ (pullbackSymmetry B.hom R.hom).hom =
      (pullbackSymmetry A.hom R.hom).hom ≫ Over.pullbackLeftMap R.hom f := by
  apply pullback.hom_ext <;> simp

/-- Swapping the factors after base change in the second factor is base change in the first
factor after swapping. -/
@[reassoc]
theorem pullbackLeftMap_comp_pullbackSymmetry_hom {R P : Over S} (G : Over S) (d : R ⟶ P) :
    Over.pullbackLeftMap G.hom d ≫ (pullbackSymmetry G.hom P.hom).hom =
      (pullbackSymmetry G.hom R.hom).hom ≫ baseChangeMap G.hom d := by
  apply pullback.hom_ext <;> simp

end BaseChangeMap

/-- The **graph** `T ⟶ T ×_S X` of a `T`-point `x : T ⟶ X` of `X` over `S`: the section of the
projection `T ×_S X ⟶ T` whose second component is `x`. -/
def graphSection {T : Over S} (x : T ⟶ Over.mk f) : T.left ⟶ pullback T.hom f :=
  pullback.lift (𝟙 T.left) x.left (by simpa using (Over.w x).symm)

/-- The graph of a `T`-point is a section of the projection `T ×_S X ⟶ T`. -/
@[reassoc (attr := simp)]
lemma graphSection_fst {T : Over S} (x : T ⟶ Over.mk f) :
    graphSection x ≫ pullback.fst T.hom f = 𝟙 T.left :=
  pullback.lift_fst _ _ _

/-- The second component of the graph of a `T`-point `x` is `x` itself. -/
@[reassoc (attr := simp)]
lemma graphSection_snd {T : Over S} (x : T ⟶ Over.mk f) :
    graphSection x ≫ pullback.snd T.hom f = x.left :=
  pullback.lift_snd _ _ _

/-- Every section of the first projection of a base change is the graph of a point over
the base. -/
theorem exists_graphSection_eq_of_comp_fst_eq_id {T : Over S}
    (s : T.left ⟶ pullback T.hom f) (hs : s ≫ pullback.fst T.hom f = 𝟙 T.left) :
    ∃ x : T ⟶ Over.mk f, graphSection x = s := by
  refine ⟨Over.homMk (s ≫ pullback.snd T.hom f)
    (by simp [← pullback.condition, reassoc_of% hs]), ?_⟩
  apply pullback.hom_ext <;> simp [hs]

/-- A graph followed by a change of parameter records the parameter map and the original point
as the two components of the resulting morphism to the fibre product. -/
@[reassoc]
lemma graphSection_comp_baseChangeMap_eq_lift {T T' : Over S}
    (x : T ⟶ Over.mk f) (φ : T ⟶ T') :
    graphSection x ≫ baseChangeMap f φ =
      (CartesianMonoidalCategory.lift φ x).left := by
  apply pullback.hom_ext <;> simp [graphSection, Over.lift_left]

/-- Swapping the factors of a pair of points over `S` gives the graph of the first point
followed by change of parameter along the second point. -/
lemma lift_left_comp_pullbackSymmetry_hom {T A B : Over S} (x : T ⟶ A) (a : T ⟶ B) :
    (CartesianMonoidalCategory.lift x a).left ≫ (pullbackSymmetry A.hom B.hom).hom =
      graphSection (show T ⟶ Over.mk A.hom from x) ≫ baseChangeMap A.hom a := by
  rw [graphSection_comp_baseChangeMap_eq_lift]
  simpa only [Over.comp_left, Over.braiding_hom_left] using
    congrArg Over.Hom.left (CartesianMonoidalCategory.lift_braiding_hom x a)

/-- A graph followed by change of parameter is the morphism with the prescribed parameter
and point projections. -/
lemma graphSection_comp_baseChangeMap_eq_of_fst_snd {T T' : Over S}
    (x : T ⟶ Over.mk f) (φ : T ⟶ T') (a : T.left ⟶ pullback T'.hom f)
    (hfst : a ≫ pullback.fst T'.hom f = φ.left)
    (hsnd : a ≫ pullback.snd T'.hom f = x.left) :
    graphSection x ≫ baseChangeMap f φ = a := by
  rw [graphSection_comp_baseChangeMap_eq_lift, Over.lift_left]
  apply pullback.hom_ext <;> simp [hfst, hsnd]

/-- Graphs commute with base change: the graph of `φ ≫ x` followed by `φ × id_X` is `φ` followed by
the graph of `x`. -/
@[reassoc]
lemma graphSection_comp_baseChangeMap {T' T : Over S} (φ : T' ⟶ T) (x : T ⟶ Over.mk f) :
    graphSection (φ ≫ x) ≫ baseChangeMap f φ = φ.left ≫ graphSection x := by
  apply pullback.hom_ext <;> simp

/-- The graph of a `T`-point `x` and the graph of its base change `φ ≫ x` along `φ : T' ⟶ T` form
a pullback square with `φ × id_X`. -/
lemma isPullback_graphSection {T' T : Over S} (φ : T' ⟶ T) (x : T ⟶ Over.mk f) :
    IsPullback (graphSection (φ ≫ x)) φ.left (baseChangeMap f φ) (graphSection x) :=
  (isPullback_baseChangeMap f φ).of_sections (graphSection_fst x)
    (graphSection_fst (φ ≫ x)) (graphSection_comp_baseChangeMap φ x)

/-- If the graphs of two `T`-points `x` and `y` are disjoint, so are those of their base changes
`x' = φ ≫ x` and `y' = φ ≫ y` along a morphism `φ : T' ⟶ T`. -/
theorem disjoint_range_graphSection_of_comp_eq {T' T : Over S} (φ : T' ⟶ T)
    {x y : T ⟶ Over.mk f} {x' y' : T' ⟶ Over.mk f} (hx : φ ≫ x = x') (hy : φ ≫ y = y')
    (h : Disjoint (Set.range (graphSection x)) (Set.range (graphSection y))) :
    Disjoint (Set.range (graphSection x')) (Set.range (graphSection y')) := by
  subst hx hy
  have key (z : T ⟶ Over.mk f) :
      Set.range (graphSection (φ ≫ z)) ⊆ baseChangeMap f φ ⁻¹' Set.range (graphSection z) := by
    rintro _ ⟨t, rfl⟩
    exact ⟨φ.left t, by
      rw [← Scheme.Hom.comp_apply, ← graphSection_comp_baseChangeMap, Scheme.Hom.comp_apply]⟩
  exact (h.preimage _).mono (key x) (key y)

/-- The graph of a point into a subscheme given by a monomorphism is the pullback of
its graph in the ambient scheme along the induced map of fibre products. -/
theorem isPullback_graphSection_comp_of_mono {T : Over S} {Y : Scheme.{u}} {g : Y ⟶ S}
    (x : T ⟶ Over.mk g) (j : Over.mk g ⟶ Over.mk f) [Mono j.left] :
    IsPullback (graphSection x) (𝟙 T.left)
      (pullback.mapSnd T.hom f g j.left (Over.w j)) (graphSection (x ≫ j)) := by
  have hgraph : graphSection x ≫ pullback.mapSnd T.hom f g j.left (Over.w j) =
      graphSection (x ≫ j) := by
    apply pullback.hom_ext (f := T.hom) (g := f)
    · rw [Category.assoc, pullback.mapSnd_fst]
      exact (graphSection_fst x).trans (graphSection_fst (x ≫ j)).symm
    · rw [Category.assoc, pullback.mapSnd_snd, ← Category.assoc]
      exact (congrArg (· ≫ j.left) (graphSection_snd x)).trans (graphSection_snd (x ≫ j)).symm
  exact IsPullback.of_vert_isIso_mono ⟨hgraph.trans (Category.id_comp _).symm⟩

/-- The `T`-point `T ⟶ S ⟶ X` of `X` over `S` given by a section `x₀` of `f`. -/
def basePoint (T : Over S) : T ⟶ Over.mk f :=
  Over.homMk (T.hom ≫ x₀) (by simp [hx₀])

/-- The underlying morphism of the base point is `T ⟶ S ⟶ X`. -/
@[simp]
lemma basePoint_left (T : Over S) : (basePoint hx₀ T).left = T.hom ≫ x₀ :=
  (rfl)

/-- The base points are compatible with morphisms over `S`. -/
@[reassoc (attr := simp)]
lemma comp_basePoint {T' T : Over S} (φ : T' ⟶ T) : φ ≫ basePoint hx₀ T = basePoint hx₀ T' := by
  ext
  simp [Over.w_assoc φ]

/-- A morphism `φ : X ⟶ Y` over `S` carries the base point of a section `x₀` of `X` to the base
point of the section `x₀ ≫ φ` of `Y`. -/
@[reassoc (attr := simp)]
lemma basePoint_comp_homMk {Y : Scheme.{u}} {g : Y ⟶ S} (φ : X ⟶ Y) (hφ : φ ≫ g = f)
    (T : Over S) :
    basePoint hx₀ T ≫ Over.homMk (V := Over.mk g) φ hφ =
      basePoint (x₀ := x₀ ≫ φ) (by rw [Category.assoc, hφ, hx₀]) T := by
  ext
  simp

variable (f x₀)

/-- The base change `x₀_T : T ⟶ T ×_S X` of a section `x₀` of `f : X ⟶ S` to a scheme `T` over
`S`: the graph of the `T`-point `T ⟶ S ⟶ X`. -/
def baseChangeSection (T : Over S) : T.left ⟶ pullback T.hom f :=
  graphSection (basePoint hx₀ T)

/-- The graph of the base point `T ⟶ S ⟶ X` is the base-changed section. -/
lemma graphSection_basePoint (T : Over S) :
    graphSection (basePoint hx₀ T) = baseChangeSection f x₀ hx₀ T :=
  (rfl)

/-- The base-changed section is a section of the projection `T ×_S X ⟶ T`. -/
@[reassoc (attr := simp)]
lemma baseChangeSection_fst (T : Over S) :
    baseChangeSection f x₀ hx₀ T ≫ pullback.fst T.hom f = 𝟙 T.left :=
  graphSection_fst _

/-- The base-changed section followed by the projection to `X` is `T ⟶ S ⟶ X`. -/
@[reassoc (attr := simp)]
lemma baseChangeSection_snd (T : Over S) :
    baseChangeSection f x₀ hx₀ T ≫ pullback.snd T.hom f = T.hom ≫ x₀ :=
  graphSection_snd _

open MonoidalCategory CartesianMonoidalCategory in
/-- The base change of a section `x` to `T` pairs the identity of `T` with the composite
`T.left ⟶ S ⟶ Y.left`, using the cartesian product in `Over S`. -/
lemma baseChangeSection_eq_lift_left {Y : Over S} (x : 𝟙_ (Over S) ⟶ Y) (T : Over S) :
    baseChangeSection Y.hom x.left (x.w.trans Over.tensorUnit_hom) T =
      (lift (𝟙 T) (toUnit T ≫ x)).left := by
  apply pullback.hom_ext <;> simp

open MonoidalCategory CartesianMonoidalCategory in
/-- Swapping a base-changed section yields the diagonal followed by base change along the
constant point determined by the section. -/
lemma baseChangeSection_comp_pullbackSymmetry_hom {A B : Over S} (b : 𝟙_ (Over S) ⟶ B) :
    baseChangeSection B.hom b.left (b.w.trans Over.tensorUnit_hom) A ≫
      (pullbackSymmetry A.hom B.hom).hom =
      graphSection (show A ⟶ Over.mk A.hom from 𝟙 A) ≫
        baseChangeMap A.hom (toUnit A ≫ b) := by
  rw [baseChangeSection_eq_lift_left]
  exact lift_left_comp_pullbackSymmetry_hom (𝟙 A) (toUnit A ≫ b)

/-- Over a scheme with at most one point, a point of a base change that projects into the image
of a section is the value of the base-changed section. -/
lemma baseChangeSection_eq_of_snd_eq {T : Scheme.{u}} [Subsingleton T] (g : T ⟶ S)
    (t : T) {y : (pullback g f : Scheme.{u})} {s : S}
    (hy : (pullback.snd g f : _ ⟶ X) y = x₀ s) :
    baseChangeSection f x₀ hx₀ (Over.mk g) t = y := by
  have : IsIso (x₀ ≫ f) := by rw [hx₀]; infer_instance
  have : Subsingleton (pullback (pullback.snd g f) x₀ : Scheme.{u}) :=
    ((pullbackLeftPullbackSndIso g f x₀).hom ≫ pullback.fst _ _).homeomorph.subsingleton
  have image_mem (z : (pullback g f : Scheme.{u}))
      (hz : (pullback.snd g f : _ ⟶ X) z ∈ Set.range x₀) :
      z ∈ Set.range (pullback.fst (pullback.snd g f) x₀ : _ ⟶ _) := by
    rw [Scheme.Pullback.range_fst]
    exact hz
  obtain ⟨y', hy'⟩ := image_mem y ⟨s, hy.symm⟩
  obtain ⟨z', hz'⟩ := image_mem (baseChangeSection f x₀ hx₀ (Over.mk g) t) ⟨g t, by
    simpa only [Over.mk_hom, Scheme.Hom.comp_apply] using
      congrArg (fun m : T ⟶ X ↦ m t) (baseChangeSection_snd f x₀ hx₀ (Over.mk g)).symm⟩
  rw [← hy', ← hz', Subsingleton.elim y' z']

/-- The base-changed sections are compatible with the morphisms `φ × id_X`. -/
@[reassoc]
lemma baseChangeSection_comp_baseChangeMap {T' T : Over S} (φ : T' ⟶ T) :
    baseChangeSection f x₀ hx₀ T' ≫ baseChangeMap f φ = φ.left ≫ baseChangeSection f x₀ hx₀ T := by
  rw [baseChangeSection, baseChangeSection, ← comp_basePoint hx₀ φ]
  exact graphSection_comp_baseChangeMap φ (basePoint hx₀ T)

/-- The base-changed section over `T'` is the pullback of the base-changed section over `T`
along a morphism `T' ⟶ T` of schemes over `S`. -/
lemma isPullback_baseChangeSection {T' T : Over S} (φ : T' ⟶ T) :
    IsPullback (baseChangeSection f x₀ hx₀ T') φ.left (baseChangeMap f φ)
      (baseChangeSection f x₀ hx₀ T) :=
  (isPullback_baseChangeMap f φ).of_sections (baseChangeSection_fst f x₀ hx₀ T)
    (baseChangeSection_fst f x₀ hx₀ T') (baseChangeSection_comp_baseChangeMap f x₀ hx₀ φ)

/-- The morphism `P ×_S X ⟶ T ×_S X` induced by a `P`-valued point `t : P ⟶ T` of a scheme `T`
over `S`. For `P = Spec Ω` it is the inclusion of the fibre of `X_T = T ×_S X` over `t`. -/
abbrev fiberToBaseChange {T : Over S} {P : Scheme.{u}} (t : P ⟶ T.left) :
    pullback (t ≫ T.hom) f ⟶ pullback T.hom f :=
  pullback.map _ _ _ _ t (𝟙 X) (𝟙 S) (by simp) (by simp)

/-- The fibre map `fiberToBaseChange f t` lies over `t` on the first factor. -/
@[reassoc]
lemma fiberToBaseChange_fst {T : Over S} {P : Scheme.{u}} (t : P ⟶ T.left) :
    fiberToBaseChange f t ≫ pullback.fst T.hom f = pullback.fst (t ≫ T.hom) f ≫ t := by
  simp [fiberToBaseChange]

/-- The fibre map `fiberToBaseChange f t` is the identity on the factor `X`. -/
@[reassoc]
lemma fiberToBaseChange_snd {T : Over S} {P : Scheme.{u}} (t : P ⟶ T.left) :
    fiberToBaseChange f t ≫ pullback.snd T.hom f = pullback.snd (t ≫ T.hom) f := by
  simp [fiberToBaseChange]

/-- The fibre map of `T` over its identity point is the identification of the fibre products
along the equal morphisms `𝟙 ≫ T.hom = T.hom`. -/
lemma fiberToBaseChange_id (T : Over S) :
    fiberToBaseChange f (𝟙 T.left) = (pullback.congrHom (Category.id_comp T.hom) rfl).hom := by
  apply pullback.hom_ext <;> simp

/-- The fibre over `t` of `X_{T'}`, mapped to `X_T` along `φ : T' ⟶ T`, is the fibre over
`t ≫ φ`, up to the identification of the fibre products along the two equal maps to `S`. -/
@[reassoc]
lemma fiberToBaseChange_comp_baseChangeMap {T' T : Over S} (φ : T' ⟶ T) {P : Scheme.{u}}
    (t : P ⟶ T'.left) :
    fiberToBaseChange f t ≫ baseChangeMap f φ =
      (pullback.congrHom (show t ≫ T'.hom = (t ≫ φ.left) ≫ T.hom by
        rw [Category.assoc, Over.w φ]) rfl).hom ≫ fiberToBaseChange f (t ≫ φ.left) := by
  apply pullback.hom_ext <;> simp [fiberToBaseChange]

open MonoidalCategory in
/-- A morphism `h : Y ⟶ Z` over `S` carrying a section `y₀` of `Y` to a section `z₀` of `Z`
carries the base-changed section `y₀_T` to `z₀_T` under the induced morphism
`T ×_S Y ⟶ T ×_S Z`. -/
@[reassoc]
lemma baseChangeSection_comp_whiskerLeft_left {Y Z : Over S} {y₀ : S ⟶ Y.left}
    {z₀ : S ⟶ Z.left} (hy₀ : y₀ ≫ Y.hom = 𝟙 S) (hz₀ : z₀ ≫ Z.hom = 𝟙 S) (h : Y ⟶ Z)
    (hyz : y₀ ≫ h.left = z₀) (T : Over S) :
    baseChangeSection Y.hom y₀ hy₀ T ≫ (T ◁ h).left = baseChangeSection Z.hom z₀ hz₀ T := by
  apply pullback.hom_ext <;> simp [hyz]

variable {S' : Scheme.{u}} (g : S' ⟶ S)

/-- A point of the base-changed scheme gives a point of the original scheme over the same
test scheme by composing with the second pullback projection. -/
def baseChangePointToBase {T : Over S'} (x : T ⟶ Over.mk (pullback.fst g f)) :
    (Over.map g).obj T ⟶ Over.mk f :=
  Over.homMk (x.left ≫ pullback.snd g f) (by
    have hx : x.left ≫ pullback.fst g f = T.hom := x.w
    simp only [Over.mk_hom, Over.map_obj_hom]
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hx])

/-- The underlying morphism to the original scheme is the point followed by the projection. -/
@[simp]
lemma baseChangePointToBase_left {T : Over S'} (x : T ⟶ Over.mk (pullback.fst g f)) :
    (baseChangePointToBase f g x).left = x.left ≫ pullback.snd g f :=
  (rfl)

/-- A point of a base change is the pullback lift of the test scheme's structure map and
the corresponding point over the original base. -/
lemma left_eq_pullback_lift_baseChangePointToBase {T : Over S'}
    (x : T ⟶ Over.mk (pullback.fst g f)) :
    x.left = pullback.lift T.hom (baseChangePointToBase f g x).left
      (baseChangePointToBase f g x).w.symm := by
  apply pullback.hom_ext
  · exact x.w.trans (pullback.lift_fst _ _ _).symm
  · simp

/-- Transporting a point to the original base commutes with precomposition in the test scheme. -/
@[reassoc (attr := simp)]
lemma comp_baseChangePointToBase {T' T : Over S'} (φ : T' ⟶ T)
    (x : T ⟶ Over.mk (pullback.fst g f)) :
    (Over.map g).map φ ≫ baseChangePointToBase f g x = baseChangePointToBase f g (φ ≫ x) := by
  apply Over.OverMorphism.ext
  simp

/-- Transporting the base-changed base point recovers the original base point. -/
@[simp]
lemma baseChangePointToBase_basePoint (T : Over S') :
    baseChangePointToBase f g
      (basePoint (baseChangeSection_fst f x₀ hx₀ (Over.mk g)) T) =
        basePoint hx₀ ((Over.map g).obj T) := by
  have h := baseChangeSection_snd f x₀ hx₀ (Over.mk g)
  simp only [Over.mk_hom] at h
  apply Over.OverMorphism.ext
  simp [h]

/-- The pullback adjunction identifies points of the base-changed scheme with points of the
original scheme on the same test scheme over the original base. -/
def baseChangePointEquiv (T : Over S') :
    (T ⟶ Over.mk (pullback.fst g f)) ≃ ((Over.map g).obj T ⟶ Over.mk f) :=
  let e : Over.mk (pullback.fst g f) ≅ (Over.pullback g).obj (Over.mk f) :=
    Over.isoMk (pullbackSymmetry g f) (pullbackSymmetry_hom_comp_snd g f)
  e.homToEquiv.trans ((Over.mapPullbackAdj g).homEquiv T (Over.mk f)).symm

/-- The forward point correspondence is the second pullback projection. -/
@[simp]
lemma baseChangePointEquiv_apply {T : Over S'} (x : T ⟶ Over.mk (pullback.fst g f)) :
    baseChangePointEquiv f g T x = baseChangePointToBase f g x := by
  apply Over.OverMorphism.ext
  simp [baseChangePointEquiv, Iso.homToEquiv, Adjunction.homEquiv_counit,
    Over.mapPullbackAdj_counit_app]

/-- The first projection of the lifted point is the test scheme's structure morphism. -/
@[reassoc (attr := simp)]
lemma baseChangePointEquiv_symm_apply_fst {T : Over S'} (x : (Over.map g).obj T ⟶ Over.mk f) :
    ((baseChangePointEquiv f g T).symm x).left ≫ pullback.fst g f = T.hom :=
  Over.w _

/-- The second projection of the lifted point is the original point. -/
@[reassoc (attr := simp)]
lemma baseChangePointEquiv_symm_apply_snd {T : Over S'} (x : (Over.map g).obj T ⟶ Over.mk f) :
    ((baseChangePointEquiv f g T).symm x).left ≫ pullback.snd g f = x.left := by
  have h := congrArg Over.Hom.left ((baseChangePointEquiv f g T).apply_symm_apply x)
  simpa only [baseChangePointEquiv_apply, baseChangePointToBase_left] using h

/-- The iterated pullback comparison sends the graph over the new base to the graph over the
original base. -/
@[reassoc]
theorem graphSection_comp_pullbackRightPullbackFstIso_hom {T : Over S'}
    (x : T ⟶ Over.mk (pullback.fst g f)) :
    graphSection x ≫ (pullbackRightPullbackFstIso g f T.hom).hom =
      graphSection (baseChangePointToBase f g x) := by
  have h₁ := graphSection_fst (baseChangePointToBase f g x)
  have h₂ := graphSection_snd (baseChangePointToBase f g x)
  simp only [Over.map_obj_hom] at h₁ h₂
  apply pullback.hom_ext
  · simpa using h₁.symm
  · simpa using h₂.symm

/-- The base-changed sections are compatible with `T ×_S X ≅ T ×_{S'} (S' ×_S X)`. -/
@[reassoc]
lemma baseChangeSection_comp_pullbackRightPullbackFstIso_inv (T : Over S') :
    baseChangeSection f x₀ hx₀ ((Over.map g).obj T) ≫ (pullbackRightPullbackFstIso g f T.hom).inv =
      𝟙 T.left ≫ baseChangeSection (pullback.fst g f) (baseChangeSection f x₀ hx₀ (Over.mk g))
        (baseChangeSection_fst f x₀ hx₀ (Over.mk g)) T := by
  -- The lemmas for the base-changed sections are stated for `T.hom`, which `simp` does not match
  -- against `((Over.map g).obj T).hom = T.hom ≫ g` and `(Over.mk g).hom = g`.
  have h₁ := baseChangeSection_fst f x₀ hx₀ ((Over.map g).obj T)
  have h₂ := baseChangeSection_snd f x₀ hx₀ ((Over.map g).obj T)
  have h₃ := baseChangeSection_fst f x₀ hx₀ (Over.mk g)
  have h₄ := baseChangeSection_snd f x₀ hx₀ (Over.mk g)
  simp only [Over.map_obj_hom, Over.mk_hom] at h₁ h₂ h₃ h₄
  apply pullback.hom_ext
  · simpa using h₁
  · apply pullback.hom_ext
    · simp [reassoc_of% h₁, h₃]
    · simp [h₂, h₄]

/-- The fibre over `t` of `X_T`, for `T` over `S'` regarded over `S`, corresponds under
`T ×_S X ≅ T ×_{S'} (S' ×_S X)` to the fibre over `t` of `(S' ×_S X)_T`. -/
@[reassoc]
lemma fiberToBaseChange_comp_pullbackRightPullbackFstIso_inv {T : Over S'} {P : Scheme.{u}}
    (t : P ⟶ T.left) :
    fiberToBaseChange f (T := (Over.map g).obj T) t ≫
        (pullbackRightPullbackFstIso g f T.hom).inv =
      (pullback.congrHom (show t ≫ ((Over.map g).obj T).hom = (t ≫ T.hom) ≫ g from
          (Category.assoc _ _ _).symm) rfl).hom ≫
        (pullbackRightPullbackFstIso g f (t ≫ T.hom)).inv ≫
          fiberToBaseChange (pullback.fst g f) t := by
  apply pullback.hom_ext
  · simp [fiberToBaseChange]
  · apply pullback.hom_ext <;> simp [fiberToBaseChange]

section UnitAxes

open MonoidalCategory MonObj

local notation "s[" A "," T "]" =>
  baseChangeSection (Over.hom A) (Over.Hom.left η[A])
    (Eq.trans (Over.w η[A]) Over.tensorUnit_hom) T
local notation "k[" A "," P "]" => s[P,A] ≫ Iso.hom (pullbackSymmetry (Over.hom A) (Over.hom P))

variable {G H : Over S}

/-- The two unit axes agree at the common unit. -/
theorem unitAxes_comm (G P : Over S) [MonObj G] [MonObj P] :
    η[G].left ≫ k[G,P] = η[P].left ≫ s[G,P] := by
  apply Limits.pullback.hom_ext
  · simp [Category.assoc, Over.w_assoc]
  · simp [Category.assoc, Over.w_assoc]

/-- Switching the unit-parameter axis gives the original unit-section axis. -/
theorem unitAxis_comp_pullbackSymmetry_hom (G P : Over S) [MonObj G] :
    k[P,G] ≫ (pullbackSymmetry G.hom P.hom).hom = 𝟙 _ ≫ s[G,P] := by
  apply Limits.pullback.hom_ext <;> simp [Category.assoc]

/-- The unit-parameter axis commutes with a map in the scheme factor. -/
theorem baseChangeSection_comp_pullbackSymmetry_hom_comp_whiskerLeft_left
    {D : Over S} [MonObj D] (f : G ⟶ H) :
    k[G,D] ≫ (D ◁ f).left = f.left ≫ k[H,D] := by
  apply Limits.pullback.hom_ext <;> simp [Category.assoc, Over.w_assoc]

/-- A unit-preserving map in the parameter factor leaves the unit-parameter axis unchanged. -/
theorem baseChangeSection_comp_pullbackSymmetry_hom_comp_baseChangeMap
    {D E : Over S} [MonObj D] [MonObj E] (d : D ⟶ E) (hd : η[D] ≫ d = η[E]) :
    k[G,D] ≫ baseChangeMap G.hom d = 𝟙 _ ≫ k[G,E] := by
  have h := congrArg Over.Hom.left hd
  rw [Over.comp_left] at h
  apply Limits.pullback.hom_ext
  · simpa only [Category.assoc, baseChangeMap_fst, pullbackSymmetry_hom_comp_fst_assoc,
      baseChangeSection_snd_assoc, baseChangeSection_snd, Category.id_comp,
      pullbackSymmetry_hom_comp_fst] using
      congrArg (G.hom ≫ ·) h
  · simp [Category.assoc]

end UnitAxes

end

section SectionAlgHom

variable {Z S : Scheme.{u}} (g : Z ⟶ S) {σ : S ⟶ Z} (hσ : σ ≫ g = 𝟙 S)

include hσ in
/-- A section `σ` of `g` pulls `g⁻¹ U` back to `U`. -/
theorem preimage_preimage_of_comp_eq_id (U : S.Opens) : σ ⁻¹ᵁ g ⁻¹ᵁ U = U := by
  rw [← Scheme.Hom.comp_preimage, hσ, Scheme.Hom.id_preimage]

/-- Restriction of the structure presheaf along a section of a scheme morphism. -/
noncomputable def _root_.AlgebraicGeometry.Scheme.Hom.sectionRestriction
    {X Y : Scheme.{u}} (i : X ⟶ Y) {g : Y ⟶ X} (hi : i ≫ g = 𝟙 X) :
    (TopologicalSpace.Opens.map g.base).op ⋙ Y.presheaf ⟶ X.presheaf :=
  let h : CommSq (𝟙 X) i (𝟙 X) g := ⟨by simpa only [Category.id_comp] using hi.symm⟩
  h.rightSheafMap.hom

/-- The component at an open is the restriction of sections along the given section. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Hom.sectionRestriction_app
    {X Y : Scheme.{u}} (i : X ⟶ Y) {g : Y ⟶ X} (hi : i ≫ g = 𝟙 X) (U : X.Opens) :
    (i.sectionRestriction hi).app (Opposite.op U) =
      i.appLE (g ⁻¹ᵁ U) U (preimage_preimage_of_comp_eq_id g hi U).ge := by
  have h : CommSq (𝟙 X) i (𝟙 X) g := ⟨by simpa only [Category.id_comp] using hi.symm⟩
  -- The two pushforwards along identities are definitionally trivial on sections.
  change h.rightSheafMap.hom.app (Opposite.op U) = _
  simpa only [Scheme.Hom.id_preimage] using h.rightSheafMap_app U

/-- Restriction of the pushed-forward sheaf of units along a section of a scheme morphism. -/
noncomputable def _root_.AlgebraicGeometry.Scheme.Hom.unitsSectionRestriction
    {X Y : Scheme.{u}} (i : X ⟶ Y) {g : Y ⟶ X} (hi : i ≫ g = 𝟙 X) :
    (TopCat.Sheaf.pushforward AddCommGrpCat g.base).obj Y.regularUnitSheaf ⟶
      X.regularUnitSheaf :=
  ⟨Functor.whiskerRight (i.sectionRestriction hi) CommRingCat.additiveUnits⟩

/-- Restriction of units applies the section's homomorphism of rings to a unit. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Hom.unitsSectionRestriction_app
    {X Y : Scheme.{u}} (i : X ⟶ Y) {g : Y ⟶ X} (hi : i ≫ g = 𝟙 X) (U : X.Opens)
    (v : Additive (Γ(Y, g ⁻¹ᵁ U))ˣ) :
    dsimp% only [TopCat.Sheaf.pushforward_obj_val, TopCat.Presheaf.pushforward_obj_obj,
      sheafCompose_obj_obj, Functor.comp_obj, Functor.op_obj, Opposite.unop_op]
      ((i.unitsSectionRestriction hi).hom.app (Opposite.op U) v) =
      Additive.ofMul (Units.map ((i.sectionRestriction hi).app (Opposite.op U)).hom.toMonoidHom
        v.toMul) := by
  apply Additive.toMul.injective
  rw [Scheme.Hom.unitsSectionRestriction, Functor.whiskerRight_app]
  exact CommRingCat.additiveUnits_map_apply _ _

/-- Pullback of global sections on the restricted schemes agrees with section restriction
on the corresponding opens. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.restrictFunctorΓ_hom_app_resLE_appTop
    {X Y : Scheme.{u}} (i : X ⟶ Y) {g : Y ⟶ X} (hi : i ≫ g = 𝟙 X) (U : X.Opens)
    (r : Γ((g ⁻¹ᵁ U).toScheme, ⊤)) :
    X.restrictFunctorΓ.hom.app (Opposite.op U)
        ((i.resLE (g ⁻¹ᵁ U) U (preimage_preimage_of_comp_eq_id g hi U).ge).appTop r) =
      (i.sectionRestriction hi).app (Opposite.op U)
        (Y.restrictFunctorΓ.hom.app (Opposite.op (g ⁻¹ᵁ U)) r) := by
  rw [Scheme.Hom.sectionRestriction_app]
  -- On an open the presheaf comparison is its top-section isomorphism.
  change U.topIso.hom ((i.resLE _ U (preimage_preimage_of_comp_eq_id g hi U).ge).appTop r) =
    i.appLE (g ⁻¹ᵁ U) U (preimage_preimage_of_comp_eq_id g hi U).ge ((g ⁻¹ᵁ U).topIso.hom r)
  have h := congrArg U.topIso.hom
    (i.resLE_appTop_topIso_inv (preimage_preimage_of_comp_eq_id g hi U).ge
      ((g ⁻¹ᵁ U).topIso.hom r))
  simpa only [Iso.hom_inv_id_apply, Iso.inv_hom_id_apply] using h

/-- The ring map `Γ(S, U) → Γ(Z, g⁻¹ U) → Γ(S, U)` of a section is the identity. -/
theorem app_comp_appLE_of_comp_eq_id (U : S.Opens) :
    g.app U ≫ σ.appLE (g ⁻¹ᵁ U) U (preimage_preimage_of_comp_eq_id g hσ U).ge = 𝟙 _ := by
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  have key : ∀ (f : S ⟶ S) (_ : f = 𝟙 S) (e : U ≤ f ⁻¹ᵁ U), f.appLE U U e = 𝟙 _ := by
    rintro _ rfl e
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
    exact S.presheaf.map_id _
  exact key _ hσ _

/-- Restricting along a section `σ` of `g` recovers a function pulled back along `g`. -/
theorem app_comp_appLE_of_comp_eq_id_apply (U : S.Opens) (b : Γ(S, U)) :
    σ.appLE (g ⁻¹ᵁ U) U (preimage_preimage_of_comp_eq_id g hσ U).ge (g.app U b) = b :=
  congr($(app_comp_appLE_of_comp_eq_id g hσ U).hom b)

/-- The `Γ(S, U)`-algebra map `σ^* : Γ(Z, g⁻¹ U) → Γ(S, U)` of a section `σ` of `g`, over an open
`U` of `S`. -/
noncomputable def sectionAlgHom (U : S.Opens) :
    letI := (g.app U).hom.toAlgebra
    Γ(Z, g ⁻¹ᵁ U) →ₐ[Γ(S, U)] Γ(S, U) :=
  letI := (g.app U).hom.toAlgebra
  { (σ.appLE (g ⁻¹ᵁ U) U (preimage_preimage_of_comp_eq_id g hσ U).ge).hom with
    commutes' a := congr($(app_comp_appLE_of_comp_eq_id g hσ U).hom a) }

/-- The algebra map `σ^*` of a section evaluates the restriction along `σ`. -/
@[simp]
theorem sectionAlgHom_apply (U : S.Opens) (b : Γ(Z, g ⁻¹ᵁ U)) :
    sectionAlgHom g hσ U b = σ.appLE (g ⁻¹ᵁ U) U (preimage_preimage_of_comp_eq_id g hσ U).ge b :=
  (rfl)

/-- On global sections, `sectionAlgHom g hσ ⊤` applies `σ.appTop`. -/
theorem sectionAlgHom_top_apply (b : Γ(Z, ⊤)) :
    sectionAlgHom g hσ ⊤ b = σ.appTop b :=
  (sectionAlgHom_apply g hσ ⊤ b).trans congr($(σ.appLE_eq_app).hom b)

/-- A morphism `f : X ⟶ Y` over `S` (`f ≫ g = h`) induces `Γ(Y, ⊤) →ₐ[Γ(S, ⊤)] Γ(X, ⊤)`. -/
noncomputable def _root_.AlgebraicGeometry.Scheme.Hom.appTopAlgHom {X Y S : Scheme.{u}}
    (f : X ⟶ Y) {g : Y ⟶ S} {h : X ⟶ S} (hfg : f ≫ g = h) :
    letI := g.appTop.hom.toAlgebra; letI := h.appTop.hom.toAlgebra
    Γ(Y, ⊤) →ₐ[Γ(S, ⊤)] Γ(X, ⊤) :=
  letI := g.appTop.hom.toAlgebra; letI := h.appTop.hom.toAlgebra
  { f.appTop.hom with
    commutes' r := congr($((Scheme.Hom.comp_appTop f g).symm.trans
      (congrArg Scheme.Hom.appTop hfg)).hom r) }

/-- Evaluating `f.appTopAlgHom hfg` applies `f.appTop`. -/
@[simp] theorem _root_.AlgebraicGeometry.Scheme.Hom.appTopAlgHom_apply {X Y S : Scheme.{u}}
    (f : X ⟶ Y) {g : Y ⟶ S} {h : X ⟶ S} (hfg : f ≫ g = h) (u : Γ(Y, ⊤)) :
    f.appTopAlgHom hfg u = f.appTop u := (rfl)

/-- The underlying function of `f.appTopAlgHom hfg` is `f.appTop`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.coe_appTopAlgHom {X Y S : Scheme.{u}}
    (f : X ⟶ Y) {g : Y ⟶ S} {h : X ⟶ S} (hfg : f ≫ g = h) : ⇑(f.appTopAlgHom hfg) = f.appTop :=
  (rfl)

/-- Coercing `f.appTopAlgHom hfg` to a ring homomorphism recovers `f.appTop.hom`. -/
@[simp, norm_cast] theorem _root_.AlgebraicGeometry.Scheme.Hom.toRingHom_appTopAlgHom
    {X Y S : Scheme.{u}} (f : X ⟶ Y) {g : Y ⟶ S} {h : X ⟶ S} (hfg : f ≫ g = h) :
    (f.appTopAlgHom hfg : Γ(Y, ⊤) →+* Γ(X, ⊤)) = f.appTop.hom := (rfl)

end SectionAlgHom

end AlgebraicGeometry
end TauCeti
