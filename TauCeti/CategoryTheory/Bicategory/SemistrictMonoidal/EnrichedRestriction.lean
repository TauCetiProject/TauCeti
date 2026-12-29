/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Functor
public import TauCeti.CategoryTheory.Enriched.Ordinary.Basic
public import TauCeti.CategoryTheory.Enriched.NaturalTransformation
public import TauCeti.CategoryTheory.Enriched.TensorProduct.Basic

/-!
# Restriction of enriched hom-categories along semistrict monoidal functors

A locally fully faithful semistrict monoidal functor pulls back enriched hom-objects,
identities and composition. The comparison with the ordinary local category is induced
by the ordinary hom equivalence and the ambient enriched ordinary category.

Horizontal composition and tensoring by a fixed object use the output transports of the
native semistrict monoidal functor. The whole-Hom associator, unitors and tensorator are
compared using the same transports. The tensorator and inverse give unit-graded natural
transformations between the two ordered enriched tensorings.

See Kelly, *Basic Concepts of Enriched Category Theory*, equations (1.17) and (1.18),
and Schommer-Pries, *The classification of two-dimensional extended topological field
theories*, Definition 2.26. For the application to foams, see Goertz, Marino, and Wedrich's
progressive-foam construction and the Foams roadmap, §§3.1 and 4.3.
-/

public section

namespace TauCeti.SemistrictMonoidalFunctor

open CategoryTheory MonoidalCategory

variable {V : Type*} [Category V] [MonoidalCategory V]
  {S B : Type*} [Bicategory S] [SemistrictMonoidal S] [Bicategory B] [SemistrictMonoidal B]
  (J : SemistrictMonoidalFunctor S B)
  (hJ : ∀ a b, (J.mapFunctor a b).FullyFaithful)

/-- Restrict the ordinary enrichment from the ambient hom-category. The Hom object is
the entire ambient enriched Hom between the images of the two 1-cells. -/
@[instance_reducible, expose]
def restrictLocal (a b : S) [EnrichedOrdinaryCategory V (J.obj a ⟶ J.obj b)] :
    EnrichedOrdinaryCategory V (a ⟶ b) where
  Hom f g := J.map f ⟶[V] J.map g
  id f := eId V (J.map f)
  comp f g h := eComp V (J.map f) (J.map g) (J.map h)
  homEquiv := (hJ a b).homEquiv.trans (eHomEquiv V)
  homEquiv_id f := by
    change eHomEquiv V ((J.mapFunctor a b).map (𝟙 f)) = eId V ((J.mapFunctor a b).obj f)
    rw [(J.mapFunctor a b).map_id, eHomEquiv_id]
  homEquiv_comp f g := by
    change eHomEquiv V ((J.mapFunctor a b).map (f ≫ g)) =
      (λ_ _).inv ≫
        (eHomEquiv V ((J.mapFunctor a b).map f) ⊗ₘ eHomEquiv V ((J.mapFunctor a b).map g)) ≫ _
    rw [(J.mapFunctor a b).map_comp, eHomEquiv_comp]
    rfl

variable {a b : S} [EnrichedOrdinaryCategory V (J.obj a ⟶ J.obj b)]

/-- The enriched local inclusion is the identity on every ambient Hom object. -/
@[reducible, expose]
def restrictLocalInclusion :
    letI := J.restrictLocal hJ a b (V := V)
    EnrichedFunctor V (a ⟶ b) (J.obj a ⟶ J.obj b) :=
  letI := J.restrictLocal hJ a b (V := V)
  { obj := (J.mapFunctor a b).obj
    map := fun f g ↦ 𝟙 ((J.mapFunctor a b).obj f ⟶[V] (J.mapFunctor a b).obj g)
    map_id := fun _ ↦ Category.comp_id _
    map_comp := fun f g h ↦ by
      let k := J.mapFunctor a b
      change eComp V (k.obj f) (k.obj g) (k.obj h) ≫ 𝟙 _ =
        (𝟙 (k.obj f ⟶[V] k.obj g) ⊗ₘ 𝟙 (k.obj g ⟶[V] k.obj h)) ≫
          eComp V (k.obj f) (k.obj g) (k.obj h)
      simp only [Category.comp_id, id_tensorHom_id, Category.id_comp] }

/-- Under the canonical comparison, the enriched local inclusion recovers the ordinary
map on 2-cells. -/
theorem restrictLocalInclusion_point {f g : a ⟶ b} (η : f ⟶ g) :
    letI := J.restrictLocal hJ a b (V := V)
    eHomEquiv V η ≫ (J.restrictLocalInclusion hJ).map f g =
      eHomEquiv V ((J.mapFunctor a b).map η) := by
  change eHomEquiv V ((J.mapFunctor a b).map η) ≫ 𝟙 _ = _
  exact Category.comp_id _

section Transport

variable {C : Type*} [Category C] [EnrichedOrdinaryCategory V C]

/-- Compare enriched hom objects by transporting the contravariant and covariant
endpoints in the ordinary category. -/
def transportEnrichedHom {f g f' g' : C} (hf : f = f') (hg : g = g') :
    (f' ⟶[V] g') ⟶ (f ⟶[V] g) :=
  ((eHomFunctor V C).map (eqToHom hf).op).app g' ≫
    ((eHomFunctor V C).obj (Opposite.op f)).map (eqToHom hg.symm)

@[simp]
theorem transportEnrichedHom_rfl (f g : C) :
    transportEnrichedHom (V := V) (rfl : f = f) (rfl : g = g) = 𝟙 _ := by
  have h : transportEnrichedHom (V := V) (rfl : f = f) (rfl : g = g) =
      𝟙 (((eHomFunctor V C).obj (Opposite.op f)).obj g) ≫ 𝟙 (f ⟶[V] g) := by
    simp [transportEnrichedHom]; rfl
  exact h.trans (Category.id_comp (𝟙 (f ⟶[V] g)))

@[reassoc]
theorem transportEnrichedHom_trans {f g f' g' f'' g'' : C}
    (hf : f = f') (hg : g = g') (hf' : f' = f'') (hg' : g' = g'') :
    transportEnrichedHom (V := V) hf' hg' ≫ transportEnrichedHom (V := V) hf hg =
      transportEnrichedHom (V := V) (hf.trans hf') (hg.trans hg') := by
  subst f' g' f'' g''
  simp

theorem transportEnrichedHom_id {f f' : C} (hf : f = f') :
    eId V f' ≫ transportEnrichedHom (V := V) hf hf = eId V f := by
  subst f'
  simp

theorem transportEnrichedHom_comp {f g h f' g' h' : C}
    (hf : f = f') (hg : g = g') (hh : h = h') :
    eComp V f' g' h' ≫ transportEnrichedHom (V := V) hf hh =
      (transportEnrichedHom (V := V) hf hg ⊗ₘ transportEnrichedHom (V := V) hg hh) ≫
        eComp V f g h := by
  subst f' g' h'
  simp

theorem transportEnrichedHom_point {f g f' g' : C}
    (hf : f = f') (hg : g = g') (η : f' ⟶ g') :
    eHomEquiv V η ≫ transportEnrichedHom (V := V) hf hg =
      eHomEquiv V (eqToHom hf ≫ η ≫ eqToHom hg.symm) := by
  subst f' g'
  simp

private theorem eHomEquiv_congr {f g f' g' : C}
    (hf : f = f') (hg : g = g') {η : f ⟶ g} {θ : f' ⟶ g'} (h : η ≍ θ) :
    eHomEquiv V η ≍ eHomEquiv V θ := by
  subst f' g'
  obtain rfl := eq_of_heq h
  rfl

private theorem transportPoint_of_heq {f g f' g' : C}
    (hf : f = f') (hg : g = g') {p : 𝟙_ V ⟶ (f' ⟶[V] g')}
    {q : 𝟙_ V ⟶ (f ⟶[V] g)} (hp : p ≍ q) :
    p ≫ transportEnrichedHom (V := V) hf hg = q := by
  subst f' g'
  rw [transportEnrichedHom_rfl, Category.comp_id, eq_of_heq hp]

private theorem transportNaturality {X : V} {a₀ a₁ b₀ b₁ a₀' a₁' b₀' b₁' : C}
    {f : X ⟶ (a₀' ⟶[V] a₁')} {g : X ⟶ (b₀' ⟶[V] b₁')}
    (ha₀ : a₀ = a₀') (ha₁ : a₁ = a₁') (hb₀ : b₀ = b₀') (hb₁ : b₁ = b₁')
    {α₀ : a₀ ⟶ b₀} {α₁ : a₁ ⟶ b₁} {β₀ : a₀' ⟶ b₀'} {β₁ : a₁' ⟶ b₁'}
    (h₀ : α₀ ≍ β₀) (h₁ : α₁ ≍ β₁)
    (h : f ≫ eHomWhiskerLeft V a₀' β₁ = g ≫ eHomWhiskerRight V β₀ b₁') :
    (f ≫ transportEnrichedHom (V := V) ha₀ ha₁) ≫ eHomWhiskerLeft V a₀ α₁ =
      (g ≫ transportEnrichedHom (V := V) hb₀ hb₁) ≫ eHomWhiskerRight V α₀ b₁ := by
  subst a₀' a₁' b₀' b₁'
  obtain rfl := eq_of_heq h₀
  obtain rfl := eq_of_heq h₁
  simpa only [transportEnrichedHom_rfl, Category.comp_id] using h

variable {D : Type*} [EnrichedCategory V D]

/-- Transporting the output of an enriched functor preserves identities. -/
theorem transportedMap_id
    (F : EnrichedFunctor V D C) (x : D) {x' : C} (hx : x' = F.obj x) :
    eId V x ≫ (F.map x x ≫ transportEnrichedHom (V := V) hx hx) = eId V x' := by
  rw [← Category.assoc, F.map_id, transportEnrichedHom_id]

/-- Transporting the output of an enriched functor preserves composition. -/
theorem transportedMap_comp
    (F : EnrichedFunctor V D C) (x y z : D) {x' y' z' : C}
    (hx : x' = F.obj x) (hy : y' = F.obj y) (hz : z' = F.obj z) :
    eComp V x y z ≫ (F.map x z ≫ transportEnrichedHom (V := V) hx hz) =
      ((F.map x y ≫ transportEnrichedHom (V := V) hx hy) ⊗ₘ
        (F.map y z ≫ transportEnrichedHom (V := V) hy hz)) ≫ eComp V x' y' z' := by
  rw [← Category.assoc, F.map_comp, Category.assoc, transportEnrichedHom_comp,
    ← Category.assoc, tensorHom_comp_tensorHom]

end Transport

section Horizontal

variable [BraidedCategory V]
  [∀ a b : B, EnrichedOrdinaryCategory V (a ⟶ b)] {a b c : S}

private def restrictBinary {d e f : S} (obj : ((a ⟶ b) × (c ⟶ d)) → (e ⟶ f))
    (F : EnrichedFunctor V ((J.obj a ⟶ J.obj b) × (J.obj c ⟶ J.obj d))
      (J.obj e ⟶ J.obj f))
    (h : ∀ x, J.map (obj x) = F.obj (J.map x.1, J.map x.2)) :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ c d (V := V)
    letI := J.restrictLocal hJ e f (V := V)
    EnrichedFunctor V ((a ⟶ b) × (c ⟶ d)) (e ⟶ f) :=
  letI := J.restrictLocal hJ a b (V := V)
  letI := J.restrictLocal hJ c d (V := V)
  letI := J.restrictLocal hJ e f (V := V)
  let pair (x : (a ⟶ b) × (c ⟶ d)) := (J.map x.1, J.map x.2)
  { obj := obj
    map := fun x y ↦ F.map (pair x) (pair y) ≫ transportEnrichedHom (h x) (h y)
    map_id := fun x ↦ transportedMap_id F (pair x) (h x)
    map_comp := fun x y z ↦ transportedMap_comp F (pair x) (pair y) (pair z) (h x) (h y) (h z) }

private theorem restrictBinary_naturality {d e f : S}
    (obj₀ obj₁ : ((a ⟶ b) × (c ⟶ d)) → (e ⟶ f))
    (F G : EnrichedFunctor V ((J.obj a ⟶ J.obj b) × (J.obj c ⟶ J.obj d))
      (J.obj e ⟶ J.obj f))
    (h₀ : ∀ x, J.map (obj₀ x) = F.obj (J.map x.1, J.map x.2))
    (h₁ : ∀ x, J.map (obj₁ x) = G.obj (J.map x.1, J.map x.2))
    (α : ∀ x, obj₀ x ⟶ obj₁ x) (β : ∀ u, F.obj u ⟶ G.obj u)
    (hβ : ∀ x, J.map₂ (α x) ≍ β (J.map x.1, J.map x.2))
    (hNat : ∀ u v, F.map u v ≫ eHomWhiskerLeft V (F.obj u) (β v) =
      G.map u v ≫ eHomWhiskerRight V (β u) (G.obj v))
    (x y : (a ⟶ b) × (c ⟶ d)) :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ c d (V := V)
    letI := J.restrictLocal hJ e f (V := V)
    (restrictBinary J hJ obj₀ F h₀).map x y ≫ eHomWhiskerLeft V (obj₀ x) (α y) =
      (restrictBinary J hJ obj₁ G h₁).map x y ≫ eHomWhiskerRight V (α x) (obj₁ y) := by
  dsimp only [restrictBinary]
  exact transportNaturality (h₀ x) (h₀ y) (h₁ x) (h₁ y) (hβ x) (hβ y)
    (hNat (J.map x.1, J.map x.2) (J.map y.1, J.map y.2))

private noncomputable def restrictBinaryTransformation {d e f : S}
    (obj₀ obj₁ : ((a ⟶ b) × (c ⟶ d)) → (e ⟶ f))
    (F G : EnrichedFunctor V ((J.obj a ⟶ J.obj b) × (J.obj c ⟶ J.obj d))
      (J.obj e ⟶ J.obj f))
    (h₀ : ∀ x, J.map (obj₀ x) = F.obj (J.map x.1, J.map x.2))
    (h₁ : ∀ x, J.map (obj₁ x) = G.obj (J.map x.1, J.map x.2))
    (α : ∀ x, obj₀ x ⟶ obj₁ x) (β : ∀ u, F.obj u ⟶ G.obj u)
    (hβ : ∀ x, J.map₂ (α x) ≍ β (J.map x.1, J.map x.2))
    (hNat : ∀ u v, F.map u v ≫ eHomWhiskerLeft V (F.obj u) (β v) =
      G.map u v ≫ eHomWhiskerRight V (β u) (G.obj v)) :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ c d (V := V)
    letI := J.restrictLocal hJ e f (V := V)
    UnitGradedNatTrans (restrictBinary J hJ obj₀ F h₀) (restrictBinary J hJ obj₁ G h₁) := by
  letI := J.restrictLocal hJ a b (V := V)
  letI := J.restrictLocal hJ c d (V := V)
  letI := J.restrictLocal hJ e f (V := V)
  let F' := restrictBinary J hJ obj₀ F h₀
  let G' := restrictBinary J hJ obj₁ G h₁
  let point x : 𝟙_ V ⟶ (F'.obj x ⟶[V] G'.obj x) := eHomEquiv V (α x)
  change UnitGradedNatTrans F' G'
  refine ⟨point, fun x y ↦ (unitGradedNaturality_iff F' G' x y (point x) (point y)).mpr ?_⟩
  change F'.map x y ≫ eHomWhiskerLeft V (obj₀ x) (α y) =
    G'.map x y ≫ eHomWhiskerRight V (α x) (obj₁ y)
  exact restrictBinary_naturality J hJ obj₀ obj₁ F G h₀ h₁ α β hβ hNat x y

/-- Restrict enriched horizontal composition. The output is transported from the image
of the two ambient 1-cells to the image of their source composite. -/
@[reducible, expose]
def restrictHorizontal
    (F : EnrichedFunctor V ((J.obj a ⟶ J.obj b) × (J.obj b ⟶ J.obj c))
      (J.obj a ⟶ J.obj c))
    (hF : ∀ x, F.obj x = x.1 ≫ x.2) :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ b c (V := V)
    letI := J.restrictLocal hJ a c (V := V)
    EnrichedFunctor V ((a ⟶ b) × (b ⟶ c)) (a ⟶ c) :=
  letI := J.restrictLocal hJ a b (V := V)
  letI := J.restrictLocal hJ b c (V := V)
  letI := J.restrictLocal hJ a c (V := V)
  let pair (x : (a ⟶ b) × (b ⟶ c)) := (J.map x.1, J.map x.2)
  let h (x : (a ⟶ b) × (b ⟶ c)) : J.map (x.1 ≫ x.2) = F.obj (pair x) :=
    (J.map_comp x.1 x.2).trans (hF (pair x)).symm
  { obj := fun x ↦ x.1 ≫ x.2
    map := fun x y ↦ F.map (pair x) (pair y) ≫ transportEnrichedHom (h x) (h y)
    map_id := fun x ↦ transportedMap_id F (pair x) (h x)
    map_comp := fun x y z ↦ transportedMap_comp F (pair x) (pair y) (pair z) (h x) (h y) (h z) }

open Bicategory in
/-- A compatible ambient horizontal map gives the native horizontal composite on tensor-unit
points after restriction. -/
theorem restrictHorizontal_point
    (F : EnrichedFunctor V ((J.obj a ⟶ J.obj b) × (J.obj b ⟶ J.obj c))
      (J.obj a ⟶ J.obj c))
    (hF : ∀ x, F.obj x = x.1 ≫ x.2)
    {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g')
    (hPoint : (MonoidalCategory.leftUnitor (𝟙_ V)).inv ≫
      (eHomEquiv V (J.map₂ η) ⊗ₘ eHomEquiv V (J.map₂ θ)) ≫
        F.map (J.map f, J.map g) (J.map f', J.map g') ≍
          eHomEquiv V (J.map₂ η ▷ J.map g ≫ J.map f' ◁ J.map₂ θ)) :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ b c (V := V)
    letI := J.restrictLocal hJ a c (V := V)
    let G := J.restrictHorizontal hJ F hF
    (MonoidalCategory.leftUnitor (𝟙_ V)).inv ≫
      (eHomEquiv V η ⊗ₘ eHomEquiv V θ) ≫ G.map (f, g) (f', g') ≍
        eHomEquiv V (η ▷ g ≫ f' ◁ θ) := by
  have hComp : J.map₂ (η ▷ g ≫ f' ◁ θ) ≍
      J.map₂ η ▷ J.map g ≫ J.map f' ◁ J.map₂ θ := by
    rw [J.map₂_comp]
    exact heq_comp (J.map_comp f g) (J.map_comp f' g) (J.map_comp f' g')
      (J.toStrictPseudofunctor.map₂_whisker_right_heq η g)
      (J.toStrictPseudofunctor.map₂_whisker_left_heq f' θ)
  have hPoints := eHomEquiv_congr (V := V) (J.map_comp f g) (J.map_comp f' g') hComp
  have hEq := transportPoint_of_heq (V := V)
    ((J.map_comp f g).trans (hF (J.map f, J.map g)).symm)
    ((J.map_comp f' g').trans (hF (J.map f', J.map g')).symm)
    (hPoint.trans hPoints.symm)
  dsimp only [restrictHorizontal]
  simp only [Category.assoc] at hEq
  exact heq_of_eq hEq

open Bicategory in
/-- Restricting horizontal composition at an identity in the first variable recovers native
left whiskering on tensor-unit points. -/
theorem restrictHorizontal_leftWhisker_point
    (F : EnrichedFunctor V ((J.obj a ⟶ J.obj b) × (J.obj b ⟶ J.obj c))
      (J.obj a ⟶ J.obj c))
    (hF : ∀ x, F.obj x = x.1 ≫ x.2)
    (f : a ⟶ b) {g g' : b ⟶ c} (θ : g ⟶ g')
    (hPoint : (MonoidalCategory.leftUnitor (𝟙_ V)).inv ≫
      (eId V (J.map f) ⊗ₘ eHomEquiv V (J.map₂ θ)) ≫
        F.map (J.map f, J.map g) (J.map f, J.map g') ≍
          eHomEquiv V (J.map f ◁ J.map₂ θ)) :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ b c (V := V)
    letI := J.restrictLocal hJ a c (V := V)
    let G := J.restrictHorizontal hJ F hF
    (MonoidalCategory.leftUnitor (𝟙_ V)).inv ≫
      (eId V f ⊗ₘ eHomEquiv V θ) ≫ G.map (f, g) (f, g') ≍ eHomEquiv V (f ◁ θ) := by
  have h := J.restrictHorizontal_point hJ F hF (𝟙 f) θ
  simp only [J.map₂_id, eHomEquiv_id, Bicategory.id_whiskerRight, Category.id_comp] at h
  exact h hPoint

open Bicategory in
/-- Restricting horizontal composition at an identity in the second variable recovers native
right whiskering on tensor-unit points. -/
theorem restrictHorizontal_rightWhisker_point
    (F : EnrichedFunctor V ((J.obj a ⟶ J.obj b) × (J.obj b ⟶ J.obj c))
      (J.obj a ⟶ J.obj c))
    (hF : ∀ x, F.obj x = x.1 ≫ x.2)
    {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c)
    (hPoint : (MonoidalCategory.leftUnitor (𝟙_ V)).inv ≫
      (eHomEquiv V (J.map₂ η) ⊗ₘ eId V (J.map g)) ≫
        F.map (J.map f, J.map g) (J.map f', J.map g) ≍
          eHomEquiv V (J.map₂ η ▷ J.map g)) :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ b c (V := V)
    letI := J.restrictLocal hJ a c (V := V)
    let G := J.restrictHorizontal hJ F hF
    (MonoidalCategory.leftUnitor (𝟙_ V)).inv ≫
      (eHomEquiv V η ⊗ₘ eId V g) ≫ G.map (f, g) (f', g) ≍ eHomEquiv V (η ▷ g) := by
  have h := J.restrictHorizontal_point hJ F hF η (𝟙 g)
  simp only [J.map₂_id, eHomEquiv_id, Bicategory.whiskerLeft_id, Category.comp_id] at h
  exact h hPoint

/-- The whole-Hom map of an ambient horizontal functor after putting its output
on the native composite 1-cells. -/
def horizontalMap {a b c : B}
    (F : EnrichedFunctor V ((a ⟶ b) × (b ⟶ c)) (a ⟶ c))
    (hF : ∀ x, F.obj x = x.1 ≫ x.2)
    (f g : a ⟶ b) (h k : b ⟶ c) :
    ((f ⟶[V] g) ⊗ (h ⟶[V] k)) ⟶ ((f ≫ h) ⟶[V] (g ≫ k)) :=
  F.map (f, h) (g, k) ≫ transportEnrichedHom (hF (f, h)).symm (hF (g, k)).symm

private theorem restrictHorizontal_map {a b c : S}
    (F : EnrichedFunctor V ((J.obj a ⟶ J.obj b) × (J.obj b ⟶ J.obj c))
      (J.obj a ⟶ J.obj c))
    (hF : ∀ x, F.obj x = x.1 ≫ x.2)
    (f g : a ⟶ b) (h k : b ⟶ c) :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ b c (V := V)
    letI := J.restrictLocal hJ a c (V := V)
    (J.restrictHorizontal hJ F hF).map (f, h) (g, k) =
      horizontalMap F hF (J.map f) (J.map g) (J.map h) (J.map k) ≫
        transportEnrichedHom (J.map_comp f h) (J.map_comp g k) := by
  let x := (J.map f, J.map h)
  let y := (J.map g, J.map k)
  change F.map x y ≫ transportEnrichedHom
      ((J.map_comp f h).trans (hF x).symm) ((J.map_comp g k).trans (hF y).symm) =
    (F.map x y ≫ transportEnrichedHom (hF x).symm (hF y).symm) ≫
      transportEnrichedHom (J.map_comp f h) (J.map_comp g k)
  simp only [Category.assoc, transportEnrichedHom_trans]

/-- The left unitor comparison on the whole local Hom is inherited from the ambient one.
The copy of the identity 1-cell is identified using the native strictness equation. -/
theorem restrictHorizontal_leftUnitor
    (F : EnrichedFunctor V ((J.obj a ⟶ J.obj a) × (J.obj a ⟶ J.obj b))
      (J.obj a ⟶ J.obj b))
    (hF : ∀ x, F.obj x = x.1 ≫ x.2)
    (hUnit : ∀ u v : J.obj a ⟶ J.obj b,
      let i := 𝟙 (J.obj a)
      let h := u ⟶[V] v
      ((MonoidalCategory.leftUnitor h).inv ≫ (eId V i ⊗ₘ 𝟙 h) ≫ F.map (i, u) (i, v) ≫
        transportEnrichedHom (hF (i, u)).symm (hF (i, v)).symm) ≫
          eHomWhiskerLeft V (i ≫ u) (Bicategory.leftUnitor v).hom =
        eHomWhiskerRight V (Bicategory.leftUnitor u).hom v)
    (f g : a ⟶ b) :
    letI := J.restrictLocal hJ a a (V := V)
    letI := J.restrictLocal hJ a b (V := V)
    let i := 𝟙 a
    let h := f ⟶[V] g
    ((MonoidalCategory.leftUnitor h).inv ≫ (eId V i ⊗ₘ 𝟙 h) ≫
      (J.restrictHorizontal hJ F hF).map (i, f) (i, g)) ≫
        eHomWhiskerLeft V (i ≫ f) (Bicategory.leftUnitor g).hom =
      eHomWhiskerRight V (Bicategory.leftUnitor f).hom g := by
  let i := 𝟙 (J.obj a)
  let u := J.map f
  let v := J.map g
  let p : J.map (𝟙 a) = i := J.toStrictPseudofunctor.map_id a
  let pf : J.map (𝟙 a ≫ f) = i ≫ u :=
    (J.map_comp (𝟙 a) f).trans (congrArg (· ≫ u) p)
  let pg : J.map (𝟙 a ≫ g) = i ≫ v :=
    (J.map_comp (𝟙 a) g).trans (congrArg (· ≫ v) p)
  let h := u ⟶[V] v
  let m := ((MonoidalCategory.leftUnitor h).inv ≫ (eId V i ⊗ₘ 𝟙 h) ≫ F.map (i, u) (i, v) ≫
      transportEnrichedHom (hF (i, u)).symm (hF (i, v)).symm)
  have hu := transportNaturality (V := V) (f := m) (g := 𝟙 h) pf pg rfl rfl
    (J.toStrictPseudofunctor.map₂_leftUnitor_hom_heq f)
    (J.toStrictPseudofunctor.map₂_leftUnitor_hom_heq g)
    (by simpa only [Category.id_comp] using hUnit u v)
  simp only [transportEnrichedHom_rfl, Category.comp_id, Category.id_comp] at hu
  have normal (j : J.obj a ⟶ J.obj a) (p : j = i)
      {x y : J.obj a ⟶ J.obj b} (px : x = j ≫ u)
      (py : y = j ≫ v) :
      (MonoidalCategory.leftUnitor h).inv ≫ (eId V j ⊗ₘ 𝟙 h) ≫
          horizontalMap F hF j j u v ≫ transportEnrichedHom px py =
        m ≫ transportEnrichedHom (px.trans (congrArg (· ≫ u) p))
          (py.trans (congrArg (· ≫ v) p)) := by
    subst j
    simp only [m, horizontalMap, Category.assoc]
  have mn := normal (J.map (𝟙 a)) p
    (J.map_comp (𝟙 a) f)
    (J.map_comp (𝟙 a) g)
  let j := J.map (𝟙 a)
  change ((MonoidalCategory.leftUnitor h).inv ≫ (eId V j ⊗ₘ 𝟙 h) ≫
      F.map (j, u) (j, v) ≫ transportEnrichedHom
        ((J.map_comp (𝟙 a) f).trans (hF (j, u)).symm)
        ((J.map_comp (𝟙 a) g).trans (hF (j, v)).symm)) ≫
      eHomWhiskerLeft V (J.map (𝟙 a ≫ f)) (J.map₂ (Bicategory.leftUnitor g).hom) =
    eHomWhiskerRight V (J.map₂ (Bicategory.leftUnitor f).hom) v
  have hCompare := congrArg
    (· ≫ eHomWhiskerLeft V (J.map (𝟙 a ≫ f)) (J.map₂ (Bicategory.leftUnitor g).hom)) mn
  exact (by simpa only [horizontalMap, Category.assoc, transportEnrichedHom_trans] using hCompare :
    _ = m ≫ transportEnrichedHom pf pg ≫
      eHomWhiskerLeft V (J.map (𝟙 a ≫ f)) (J.map₂ (Bicategory.leftUnitor g).hom)).trans
    (by simpa only [Category.assoc] using hu)

/-- The right unitor comparison on the whole local Hom is inherited from the ambient one. -/
theorem restrictHorizontal_rightUnitor
    (F : EnrichedFunctor V ((J.obj a ⟶ J.obj b) × (J.obj b ⟶ J.obj b))
      (J.obj a ⟶ J.obj b))
    (hF : ∀ x, F.obj x = x.1 ≫ x.2)
    (hUnit : ∀ u v : J.obj a ⟶ J.obj b,
      let i := 𝟙 (J.obj b)
      let h := u ⟶[V] v
      ((MonoidalCategory.rightUnitor h).inv ≫ (𝟙 h ⊗ₘ eId V i) ≫ F.map (u, i) (v, i) ≫
        transportEnrichedHom (hF (u, i)).symm (hF (v, i)).symm) ≫
          eHomWhiskerLeft V (u ≫ i) (Bicategory.rightUnitor v).hom =
        eHomWhiskerRight V (Bicategory.rightUnitor u).hom v)
    (f g : a ⟶ b) :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ b b (V := V)
    let i := 𝟙 b
    let h := f ⟶[V] g
    ((MonoidalCategory.rightUnitor h).inv ≫ (𝟙 h ⊗ₘ eId V i) ≫
      (J.restrictHorizontal hJ F hF).map (f, i) (g, i)) ≫
        eHomWhiskerLeft V (f ≫ i) (Bicategory.rightUnitor g).hom =
      eHomWhiskerRight V (Bicategory.rightUnitor f).hom g := by
  let i := 𝟙 (J.obj b)
  let u := J.map f
  let v := J.map g
  let p : J.map (𝟙 b) = i := J.toStrictPseudofunctor.map_id b
  let pf : J.map (f ≫ 𝟙 b) = u ≫ i :=
    (J.map_comp f (𝟙 b)).trans (congrArg (u ≫ ·) p)
  let pg : J.map (g ≫ 𝟙 b) = v ≫ i :=
    (J.map_comp g (𝟙 b)).trans (congrArg (v ≫ ·) p)
  let h := u ⟶[V] v
  let m := ((MonoidalCategory.rightUnitor h).inv ≫ (𝟙 h ⊗ₘ eId V i) ≫ F.map (u, i) (v, i) ≫
      transportEnrichedHom (hF (u, i)).symm (hF (v, i)).symm)
  have hu := transportNaturality (V := V) (f := m) (g := 𝟙 h) pf pg rfl rfl
    (J.toStrictPseudofunctor.map₂_rightUnitor_hom_heq f)
    (J.toStrictPseudofunctor.map₂_rightUnitor_hom_heq g)
    (by simpa only [Category.id_comp] using hUnit u v)
  simp only [transportEnrichedHom_rfl, Category.comp_id, Category.id_comp] at hu
  have normal (j : J.obj b ⟶ J.obj b) (p : j = i)
      {x y : J.obj a ⟶ J.obj b} (px : x = u ≫ j)
      (py : y = v ≫ j) :
      (MonoidalCategory.rightUnitor h).inv ≫ (𝟙 h ⊗ₘ eId V j) ≫
          horizontalMap F hF u v j j ≫ transportEnrichedHom px py =
        m ≫ transportEnrichedHom (px.trans (congrArg (u ≫ ·) p))
          (py.trans (congrArg (v ≫ ·) p)) := by
    subst j
    simp only [m, horizontalMap, Category.assoc]
  have mn := normal (J.map (𝟙 b)) p
    (J.map_comp f (𝟙 b))
    (J.map_comp g (𝟙 b))
  let j := J.map (𝟙 b)
  change ((MonoidalCategory.rightUnitor h).inv ≫ (𝟙 h ⊗ₘ eId V j) ≫
      F.map (u, j) (v, j) ≫ transportEnrichedHom
        ((J.map_comp f (𝟙 b)).trans (hF (u, j)).symm)
        ((J.map_comp g (𝟙 b)).trans (hF (v, j)).symm)) ≫
      eHomWhiskerLeft V (J.map (f ≫ 𝟙 b)) (J.map₂ (Bicategory.rightUnitor g).hom) =
    eHomWhiskerRight V (J.map₂ (Bicategory.rightUnitor f).hom) v
  have hCompare := congrArg
    (· ≫ eHomWhiskerLeft V (J.map (f ≫ 𝟙 b)) (J.map₂ (Bicategory.rightUnitor g).hom)) mn
  exact (by simpa only [horizontalMap, Category.assoc, transportEnrichedHom_trans] using hCompare :
    _ = m ≫ transportEnrichedHom pf pg ≫
      eHomWhiskerLeft V (J.map (f ≫ 𝟙 b)) (J.map₂ (Bicategory.rightUnitor g).hom)).trans
    (by simpa only [Category.assoc] using hu)

omit [SemistrictMonoidal B] in
private theorem horizontalMap_postcompose_left {a b c : B}
    (F : EnrichedFunctor V ((a ⟶ b) × (b ⟶ c)) (a ⟶ c))
    (hF : ∀ x, F.obj x = x.1 ≫ x.2)
    {f g f' g' : a ⟶ b} (h k : b ⟶ c) {X : V}
    (m : X ⟶ (f' ⟶[V] g')) (pf : f = f') (pg : g = g') :
    ((m ≫ transportEnrichedHom pf pg) ⊗ₘ 𝟙 (h ⟶[V] k)) ≫
        horizontalMap F hF f g h k =
      (m ⊗ₘ 𝟙 (h ⟶[V] k)) ≫ horizontalMap F hF f' g' h k ≫
        transportEnrichedHom (congrArg (· ≫ h) pf) (congrArg (· ≫ k) pg) := by
  subst f' g'
  simp only [transportEnrichedHom_rfl, Category.comp_id]

omit [SemistrictMonoidal B] in
private theorem horizontalMap_postcompose_right {a b c : B}
    (F : EnrichedFunctor V ((a ⟶ b) × (b ⟶ c)) (a ⟶ c))
    (hF : ∀ x, F.obj x = x.1 ≫ x.2)
    (f g : a ⟶ b) {h k h' k' : b ⟶ c} {X : V}
    (m : X ⟶ (h' ⟶[V] k')) (ph : h = h') (pk : k = k') :
    (𝟙 (f ⟶[V] g) ⊗ₘ (m ≫ transportEnrichedHom ph pk)) ≫
        horizontalMap F hF f g h k =
      (𝟙 (f ⟶[V] g) ⊗ₘ m) ≫ horizontalMap F hF f g h' k' ≫
        transportEnrichedHom (congrArg (f ≫ ·) ph) (congrArg (g ≫ ·) pk) := by
  subst h' k'
  simp only [transportEnrichedHom_rfl, Category.comp_id]

open Bicategory in
/-- Restriction preserves the ambient horizontal associator square on the tensor product
of the three full enriched Hom objects. -/
theorem restrictHorizontal_associator {a b c d : S}
    (F₀₁₂ : EnrichedFunctor V ((J.obj a ⟶ J.obj b) × (J.obj b ⟶ J.obj c))
      (J.obj a ⟶ J.obj c))
    (F₀₂₃ : EnrichedFunctor V ((J.obj a ⟶ J.obj c) × (J.obj c ⟶ J.obj d))
      (J.obj a ⟶ J.obj d))
    (F₁₂₃ : EnrichedFunctor V ((J.obj b ⟶ J.obj c) × (J.obj c ⟶ J.obj d))
      (J.obj b ⟶ J.obj d))
    (F₀₁₃ : EnrichedFunctor V ((J.obj a ⟶ J.obj b) × (J.obj b ⟶ J.obj d))
      (J.obj a ⟶ J.obj d))
    (p₀₁₂ : ∀ x, F₀₁₂.obj x = x.1 ≫ x.2) (p₀₂₃ : ∀ x, F₀₂₃.obj x = x.1 ≫ x.2)
    (p₁₂₃ : ∀ x, F₁₂₃.obj x = x.1 ≫ x.2) (p₀₁₃ : ∀ x, F₀₁₃.obj x = x.1 ≫ x.2)
    (hAssoc : ∀ (f f' : J.obj a ⟶ J.obj b) (g g' : J.obj b ⟶ J.obj c)
        (h h' : J.obj c ⟶ J.obj d),
      ((horizontalMap F₀₁₂ p₀₁₂ f f' g g' ⊗ₘ 𝟙 (h ⟶[V] h')) ≫
        horizontalMap F₀₂₃ p₀₂₃ (f ≫ g) (f' ≫ g') h h') ≫
          eHomWhiskerLeft V ((f ≫ g) ≫ h) (Bicategory.associator f' g' h').hom =
      ((MonoidalCategory.associator (f ⟶[V] f') (g ⟶[V] g') (h ⟶[V] h')).hom ≫
        (𝟙 (f ⟶[V] f') ⊗ₘ horizontalMap F₁₂₃ p₁₂₃ g g' h h') ≫
          horizontalMap F₀₁₃ p₀₁₃ f f' (g ≫ h) (g' ≫ h')) ≫
            eHomWhiskerRight V (Bicategory.associator f g h).hom (f' ≫ g' ≫ h'))
    (f f' : a ⟶ b) (g g' : b ⟶ c) (h h' : c ⟶ d) :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ a c (V := V)
    letI := J.restrictLocal hJ a d (V := V)
    letI := J.restrictLocal hJ b c (V := V)
    letI := J.restrictLocal hJ b d (V := V)
    letI := J.restrictLocal hJ c d (V := V)
    (((J.restrictHorizontal hJ F₀₁₂ p₀₁₂).map (f, g) (f', g') ⊗ₘ 𝟙 (h ⟶[V] h')) ≫
      (J.restrictHorizontal hJ F₀₂₃ p₀₂₃).map (f ≫ g, h) (f' ≫ g', h')) ≫
        eHomWhiskerLeft V ((f ≫ g) ≫ h) (Bicategory.associator f' g' h').hom =
    ((MonoidalCategory.associator (f ⟶[V] f') (g ⟶[V] g') (h ⟶[V] h')).hom ≫
      (𝟙 (f ⟶[V] f') ⊗ₘ (J.restrictHorizontal hJ F₁₂₃ p₁₂₃).map (g, h) (g', h')) ≫
        (J.restrictHorizontal hJ F₀₁₃ p₀₁₃).map (f, g ≫ h) (f', g' ≫ h')) ≫
          eHomWhiskerRight V (Bicategory.associator f g h).hom (f' ≫ g' ≫ h') := by
  let left (u : a ⟶ b) (v : b ⟶ c) (w : c ⟶ d) :
      J.map ((u ≫ v) ≫ w) = (J.map u ≫ J.map v) ≫ J.map w :=
    (J.map_comp (u ≫ v) w).trans (congrArg (· ≫ J.map w) (J.map_comp u v))
  let right (u : a ⟶ b) (v : b ⟶ c) (w : c ⟶ d) :
      J.map (u ≫ v ≫ w) = J.map u ≫ J.map v ≫ J.map w :=
    (J.map_comp u (v ≫ w)).trans (congrArg (J.map u ≫ ·) (J.map_comp v w))
  have hc := transportNaturality (V := V) (left f g h) (left f' g' h')
    (right f g h) (right f' g' h')
    (J.toStrictPseudofunctor.map₂_associator_hom_heq f g h)
    (J.toStrictPseudofunctor.map₂_associator_hom_heq f' g' h')
    (hAssoc (J.map f) (J.map f') (J.map g) (J.map g') (J.map h) (J.map h'))
  have hl := horizontalMap_postcompose_left F₀₂₃ p₀₂₃ (J.map h) (J.map h')
    (horizontalMap F₀₁₂ p₀₁₂ (J.map f) (J.map f') (J.map g) (J.map g'))
    (J.map_comp f g) (J.map_comp f' g')
  have hr := horizontalMap_postcompose_right F₀₁₃ p₀₁₃ (J.map f) (J.map f')
    (horizontalMap F₁₂₃ p₁₂₃ (J.map g) (J.map g') (J.map h) (J.map h'))
    (J.map_comp g h) (J.map_comp g' h')
  let X := J.map f ⟶[V] J.map f'
  let Y := J.map g ⟶[V] J.map g'
  let Z := J.map h ⟶[V] J.map h'
  let α := (MonoidalCategory.associator X Y Z).hom
  have hLeft := congrArg₂ (fun m n ↦ (m ⊗ₘ 𝟙 Z) ≫ n)
    (restrictHorizontal_map J hJ F₀₁₂ p₀₁₂ f f' g g')
    (restrictHorizontal_map J hJ F₀₂₃ p₀₂₃ (f ≫ g) (f' ≫ g') h h')
  have hRight := congrArg₂ (fun m n ↦ α ≫ (𝟙 X ⊗ₘ m) ≫ n)
    (restrictHorizontal_map J hJ F₁₂₃ p₁₂₃ g g' h h')
    (restrictHorizontal_map J hJ F₀₁₃ p₀₁₃ f f' (g ≫ h) (g' ≫ h'))
  have hl' := congrArg
    (· ≫ transportEnrichedHom (J.map_comp (f ≫ g) h) (J.map_comp (f' ≫ g') h')) hl
  have hr' := congrArg
    (fun m ↦ α ≫ m ≫ transportEnrichedHom (J.map_comp f (g ≫ h)) (J.map_comp f' (g' ≫ h'))) hr
  have lm := hLeft.trans (by
    simpa only [left, Category.assoc, transportEnrichedHom_trans] using hl')
  have rm := hRight.trans (by
    simpa only [right, Category.assoc, transportEnrichedHom_trans] using hr')
  let l := eHomWhiskerLeft V (J.map ((f ≫ g) ≫ h))
    (J.map₂ (Bicategory.associator f' g' h').hom)
  let r := eHomWhiskerRight V (J.map₂ (Bicategory.associator f g h).hom)
    (J.map (f' ≫ g' ≫ h'))
  refine (congrArg (· ≫ l) lm).trans (?_ : _ = _)
  refine Eq.trans ?_ (congrArg (· ≫ r) rm).symm
  simpa only [Category.assoc] using hc

end Horizontal

section Tensoring

open SemistrictMonoidal

variable [∀ a b : B, EnrichedOrdinaryCategory V (a ⟶ b)]

private def reindexEnrichedFunctor {D : Type*} [EnrichedCategory V D] {a b a' b' : B}
    (pa : a = a') (pb : b = b') (F : EnrichedFunctor V D (a' ⟶ b')) :
    EnrichedFunctor V D (a ⟶ b) := by
  cases pa
  cases pb
  exact F

omit [SemistrictMonoidal B] in
private theorem reindexEnrichedFunctor_obj {D : Type*} [EnrichedCategory V D] {a b a' b' : B}
    (pa : a = a') (pb : b = b') (F : EnrichedFunctor V D (a' ⟶ b')) (x : D) :
    (reindexEnrichedFunctor pa pb F).obj x ≍ F.obj x := by
  cases pa
  cases pb
  rfl

private def reindexComparison {D : Type*} [EnrichedCategory V D] {a b a' b' : B}
    (pa : a = a') (pb : b = b') (F G : EnrichedFunctor V D (a' ⟶ b'))
    (β : ∀ x, F.obj x ⟶ G.obj x) :
    ∀ x, (reindexEnrichedFunctor pa pb F).obj x ⟶ (reindexEnrichedFunctor pa pb G).obj x := by
  cases pa
  cases pb
  exact β

omit [SemistrictMonoidal B] in
private theorem reindexComparison_heq {D : Type*} [EnrichedCategory V D] {a b a' b' : B}
    (pa : a = a') (pb : b = b') (F G : EnrichedFunctor V D (a' ⟶ b'))
    (β : ∀ x, F.obj x ⟶ G.obj x) (x : D) :
    reindexComparison pa pb F G β x ≍ β x := by
  cases pa
  cases pb
  rfl

omit [SemistrictMonoidal B] in
private theorem reindexNaturality {D : Type*} [EnrichedCategory V D] {a b a' b' : B}
    (pa : a = a') (pb : b = b') (F G : EnrichedFunctor V D (a' ⟶ b'))
    (β : ∀ x, F.obj x ⟶ G.obj x)
    (h : ∀ x y, F.map x y ≫ eHomWhiskerLeft V (F.obj x) (β y) =
      G.map x y ≫ eHomWhiskerRight V (β x) (G.obj y)) :
    let F' := reindexEnrichedFunctor pa pb F
    let G' := reindexEnrichedFunctor pa pb G
    let β' := reindexComparison pa pb F G β
    ∀ x y, F'.map x y ≫ eHomWhiskerLeft V (F'.obj x) (β' y) =
      G'.map x y ≫ eHomWhiskerRight V (β' x) (G'.obj y) := by
  cases pa
  cases pb
  exact h

private def restrictUnary {a b c d : S} (obj : (a ⟶ b) → (c ⟶ d))
    (F : EnrichedFunctor V (J.obj a ⟶ J.obj b) (J.obj c ⟶ J.obj d))
    (h : ∀ x, J.map (obj x) = F.obj (J.map x)) :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ c d (V := V)
    EnrichedFunctor V (a ⟶ b) (c ⟶ d) :=
  letI := J.restrictLocal hJ a b (V := V)
  letI := J.restrictLocal hJ c d (V := V)
  { obj := obj
    map := fun x y ↦ F.map (J.map x) (J.map y) ≫ transportEnrichedHom (h x) (h y)
    map_id := fun x ↦ transportedMap_id F (J.map x) (h x)
    map_comp := fun x y z ↦ transportedMap_comp F (J.map x) (J.map y) (J.map z) (h x) (h y) (h z) }

/-- Restrict left tensoring by a fixed object using the endpoints supplied by the native
semistrict monoidal functor. -/
def restrictTensorLeft (s : S) {a b : S}
    (F : EnrichedFunctor V (J.obj a ⟶ J.obj b)
      ((J.obj s ⊠ J.obj a) ⟶ (J.obj s ⊠ J.obj b)))
    (hF : ∀ x, F.obj x = tensorLeftMap (J.obj s) x) :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ (s ⊠ a) (s ⊠ b) (V := V)
    EnrichedFunctor V (a ⟶ b) ((s ⊠ a) ⟶ (s ⊠ b)) :=
  let pa := J.obj_tensorObj s a
  let pb := J.obj_tensorObj s b
  restrictUnary J hJ (tensorLeftMap s) (reindexEnrichedFunctor pa pb F) fun x ↦
    eq_of_heq ((J.map_tensorLeftMap s x).trans
      ((reindexEnrichedFunctor_obj pa pb F (J.map x)).trans (heq_of_eq (hF (J.map x)))).symm)

/-- Restrict right tensoring by a fixed object using the endpoints supplied by the native
semistrict monoidal functor. -/
def restrictTensorRight (s : S) {a b : S}
    (F : EnrichedFunctor V (J.obj a ⟶ J.obj b)
      ((J.obj a ⊠ J.obj s) ⟶ (J.obj b ⊠ J.obj s)))
    (hF : ∀ x, F.obj x = tensorRightMap x (J.obj s)) :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ (a ⊠ s) (b ⊠ s) (V := V)
    EnrichedFunctor V (a ⟶ b) ((a ⊠ s) ⟶ (b ⊠ s)) :=
  let pa := J.obj_tensorObj a s
  let pb := J.obj_tensorObj b s
  restrictUnary J hJ (fun x ↦ tensorRightMap x s) (reindexEnrichedFunctor pa pb F) fun x ↦
    eq_of_heq ((J.map_tensorRightMap x s).trans
      ((reindexEnrichedFunctor_obj pa pb F (J.map x)).trans (heq_of_eq (hF (J.map x)))).symm)

omit [SemistrictMonoidal B] in
private theorem reindexPoint_heq {D : Type*} [EnrichedCategory V D] {a b a' b' : B}
    (pa : a = a') (pb : b = b') (F : EnrichedFunctor V D (a' ⟶ b'))
    {x y : D} (p : 𝟙_ V ⟶ (x ⟶[V] y)) :
    p ≫ (reindexEnrichedFunctor pa pb F).map x y ≍ p ≫ F.map x y := by
  cases pa
  cases pb
  rfl

omit [SemistrictMonoidal B] in
private theorem localPoint_heq {a b a' b' : B} (pa : a = a') (pb : b = b')
    {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : f ≍ f') (hg : g ≍ g')
    {η : f ⟶ g} {η' : f' ⟶ g'} (hη : η ≍ η') :
    eHomEquiv V η ≍ eHomEquiv V η' := by
  cases pa
  cases pb
  cases eq_of_heq hf
  cases eq_of_heq hg
  cases eq_of_heq hη
  rfl

/-- Restricted left tensoring acts by the native left tensoring on tensor-unit points. -/
theorem restrictTensorLeft_point (s : S) {a b : S}
    (F : EnrichedFunctor V (J.obj a ⟶ J.obj b)
      ((J.obj s ⊠ J.obj a) ⟶ (J.obj s ⊠ J.obj b)))
    (hF : ∀ x, F.obj x = tensorLeftMap (J.obj s) x)
    {f g : a ⟶ b} (η : f ⟶ g)
    (hPoint : eHomEquiv V (J.map₂ η) ≫ F.map (J.map f) (J.map g) ≍
      eHomEquiv V (tensorLeftMap₂ (J.obj s) (J.map₂ η))) :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ (s ⊠ a) (s ⊠ b) (V := V)
    eHomEquiv V η ≫ (J.restrictTensorLeft hJ s F hF).map f g ≍
      eHomEquiv V (tensorLeftMap₂ s η) := by
  let pa := J.obj_tensorObj s a
  let pb := J.obj_tensorObj s b
  have hSource := localPoint_heq (V := V) pa pb (J.map_tensorLeftMap s f)
    (J.map_tensorLeftMap s g) (J.map₂_tensorLeftMap₂ s η)
  have hReindex := reindexPoint_heq pa pb F (eHomEquiv V (J.map₂ η))
  dsimp only [restrictTensorLeft, restrictUnary]
  have hObj (x : a ⟶ b) : J.map (tensorLeftMap s x) =
      (reindexEnrichedFunctor pa pb F).obj (J.map x) :=
    eq_of_heq ((J.map_tensorLeftMap s x).trans
      ((reindexEnrichedFunctor_obj pa pb F (J.map x)).trans (heq_of_eq (hF (J.map x)))).symm)
  have hEq := transportPoint_of_heq (hObj f) (hObj g)
    (hReindex.trans (hPoint.trans hSource.symm))
  simp only [Category.assoc] at hEq
  exact heq_of_eq hEq

/-- Restricted right tensoring acts by the native right tensoring on tensor-unit points. -/
theorem restrictTensorRight_point (s : S) {a b : S}
    (F : EnrichedFunctor V (J.obj a ⟶ J.obj b)
      ((J.obj a ⊠ J.obj s) ⟶ (J.obj b ⊠ J.obj s)))
    (hF : ∀ x, F.obj x = tensorRightMap x (J.obj s))
    {f g : a ⟶ b} (η : f ⟶ g)
    (hPoint : eHomEquiv V (J.map₂ η) ≫ F.map (J.map f) (J.map g) ≍
      eHomEquiv V (tensorRightMap₂ (J.map₂ η) (J.obj s))) :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ (a ⊠ s) (b ⊠ s) (V := V)
    eHomEquiv V η ≫ (J.restrictTensorRight hJ s F hF).map f g ≍
      eHomEquiv V (tensorRightMap₂ η s) := by
  let pa := J.obj_tensorObj a s
  let pb := J.obj_tensorObj b s
  have hSource := localPoint_heq (V := V) pa pb (J.map_tensorRightMap f s)
    (J.map_tensorRightMap g s) (J.map₂_tensorRightMap₂ η s)
  have hReindex := reindexPoint_heq pa pb F (eHomEquiv V (J.map₂ η))
  dsimp only [restrictTensorRight, restrictUnary]
  have hObj (x : a ⟶ b) : J.map (tensorRightMap x s) =
      (reindexEnrichedFunctor pa pb F).obj (J.map x) :=
    eq_of_heq ((J.map_tensorRightMap x s).trans
      ((reindexEnrichedFunctor_obj pa pb F (J.map x)).trans (heq_of_eq (hF (J.map x)))).symm)
  have hEq := transportPoint_of_heq (hObj f) (hObj g)
    (hReindex.trans (hPoint.trans hSource.symm))
  simp only [Category.assoc] at hEq
  exact heq_of_eq hEq

section TensorTransforms

variable [BraidedCategory V]

private noncomputable def restrictBinaryComparison {a b c d e f : S} {A B' : B}
    (p : J.obj e = A) (q : J.obj f = B')
    (obj₀ obj₁ : ((a ⟶ b) × (c ⟶ d)) → (e ⟶ f))
    (F G : EnrichedFunctor V ((J.obj a ⟶ J.obj b) × (J.obj c ⟶ J.obj d)) (A ⟶ B'))
    (h₀ : ∀ x, J.map (obj₀ x) ≍ F.obj (J.map x.1, J.map x.2))
    (h₁ : ∀ x, J.map (obj₁ x) ≍ G.obj (J.map x.1, J.map x.2))
    (α : ∀ x, obj₀ x ⟶ obj₁ x) (β : ∀ u, F.obj u ⟶ G.obj u)
    (hβ : ∀ x, J.map₂ (α x) ≍ β (J.map x.1, J.map x.2))
    (hNat : ∀ u v, F.map u v ≫ eHomWhiskerLeft V (F.obj u) (β v) =
      G.map u v ≫ eHomWhiskerRight V (β u) (G.obj v)) :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ c d (V := V)
    letI := J.restrictLocal hJ e f (V := V)
    let F' := reindexEnrichedFunctor p q F
    let G' := reindexEnrichedFunctor p q G
    UnitGradedNatTrans
      (restrictBinary J hJ obj₀ F' fun x ↦ eq_of_heq
        ((h₀ x).trans (reindexEnrichedFunctor_obj p q F (J.map x.1, J.map x.2)).symm))
      (restrictBinary J hJ obj₁ G' fun x ↦ eq_of_heq
        ((h₁ x).trans (reindexEnrichedFunctor_obj p q G (J.map x.1, J.map x.2)).symm)) :=
  restrictBinaryTransformation J hJ obj₀ obj₁
    (reindexEnrichedFunctor p q F) (reindexEnrichedFunctor p q G)
    (fun x ↦ eq_of_heq
      ((h₀ x).trans (reindexEnrichedFunctor_obj p q F (J.map x.1, J.map x.2)).symm))
    (fun x ↦ eq_of_heq
      ((h₁ x).trans (reindexEnrichedFunctor_obj p q G (J.map x.1, J.map x.2)).symm))
    α (reindexComparison p q F G β)
    (fun x ↦ (hβ x).trans (reindexComparison_heq p q F G β (J.map x.1, J.map x.2)).symm)
    (reindexNaturality p q F G β hNat)

/-- Restrict the ordered enriched tensor that applies left tensoring first. -/
def restrictTensor (a b c d : S)
    (F : EnrichedFunctor V ((J.obj a ⟶ J.obj b) × (J.obj c ⟶ J.obj d))
      ((J.obj a ⊠ J.obj c) ⟶ (J.obj b ⊠ J.obj d)))
    (hF : ∀ x, F.obj x = tensorLeftMap (J.obj a) x.2 ≫ tensorRightMap x.1 (J.obj d)) :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ c d (V := V)
    letI := J.restrictLocal hJ (a ⊠ c) (b ⊠ d) (V := V)
    EnrichedFunctor V ((a ⟶ b) × (c ⟶ d)) ((a ⊠ c) ⟶ (b ⊠ d)) :=
  let pa := J.obj_tensorObj a c
  let pb := J.obj_tensorObj b d
  restrictBinary J hJ (fun x ↦ tensorLeftMap a x.2 ≫ tensorRightMap x.1 d)
    (reindexEnrichedFunctor pa pb F) fun x ↦
      eq_of_heq ((J.map_tensorLeftMap_comp_tensorRightMap x.1 x.2).trans
        ((reindexEnrichedFunctor_obj pa pb F (J.map x.1, J.map x.2)).trans
          (heq_of_eq (hF (J.map x.1, J.map x.2)))).symm)

/-- Restrict the ordered enriched tensor that applies right tensoring first. -/
def restrictTensorReverse (a b c d : S)
    (F : EnrichedFunctor V ((J.obj a ⟶ J.obj b) × (J.obj c ⟶ J.obj d))
      ((J.obj a ⊠ J.obj c) ⟶ (J.obj b ⊠ J.obj d)))
    (hF : ∀ x, F.obj x = tensorRightMap x.1 (J.obj c) ≫ tensorLeftMap (J.obj b) x.2) :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ c d (V := V)
    letI := J.restrictLocal hJ (a ⊠ c) (b ⊠ d) (V := V)
    EnrichedFunctor V ((a ⟶ b) × (c ⟶ d)) ((a ⊠ c) ⟶ (b ⊠ d)) :=
  let pa := J.obj_tensorObj a c
  let pb := J.obj_tensorObj b d
  restrictBinary J hJ (fun x ↦ tensorRightMap x.1 c ≫ tensorLeftMap b x.2)
    (reindexEnrichedFunctor pa pb F) fun x ↦
      eq_of_heq ((J.map_tensorRightMap_comp_tensorLeftMap x.1 x.2).trans
        ((reindexEnrichedFunctor_obj pa pb F (J.map x.1, J.map x.2)).trans
          (heq_of_eq (hF (J.map x.1, J.map x.2)))).symm)

section Tensorator

variable {a b c d : S}
  (F G : EnrichedFunctor V ((J.obj a ⟶ J.obj b) × (J.obj c ⟶ J.obj d))
    ((J.obj a ⊠ J.obj c) ⟶ (J.obj b ⊠ J.obj d)))
  (hF : ∀ x, F.obj x = tensorLeftMap (J.obj a) x.2 ≫ tensorRightMap x.1 (J.obj d))
  (hG : ∀ x, G.obj x = tensorRightMap x.1 (J.obj c) ≫ tensorLeftMap (J.obj b) x.2)

/-- The native ambient tensorator between the object functions of the enriched
ordered tensor functors. -/
def ambientTensorator (x : (J.obj a ⟶ J.obj b) × (J.obj c ⟶ J.obj d)) :
    F.obj x ≅ G.obj x :=
  eqToIso (hF x) ≪≫ tensorator x.1 x.2 ≪≫ (eqToIso (hG x)).symm

/-- The forward ambient component is the native forward cell with its endpoints transported. -/
theorem ambientTensorator_hom_heq (x : (J.obj a ⟶ J.obj b) × (J.obj c ⟶ J.obj d)) :
    (J.ambientTensorator F G hF hG x).hom ≍ (tensorator x.1 x.2).hom := by
  change eqToHom (hF x) ≫ ((tensorator x.1 x.2).hom ≫ eqToHom (hG x).symm) ≍ _
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- The inverse ambient component is the native inverse cell with its endpoints transported. -/
theorem ambientTensorator_inv_heq (x : (J.obj a ⟶ J.obj b) × (J.obj c ⟶ J.obj d)) :
    (J.ambientTensorator F G hF hG x).inv ≍ (tensorator x.1 x.2).inv := by
  change (eqToHom (hG x) ≫ (tensorator x.1 x.2).inv) ≫ eqToHom (hF x).symm ≍ _
  exact (comp_eqToHom_heq _ _).trans (eqToHom_comp_heq _ _)

/-- Restrict the forward tensorator as a whole-Hom natural transformation. -/
noncomputable def restrictTensoratorHom
    (hNat : ∀ x y, F.map x y ≫ eHomWhiskerLeft V (F.obj x) (J.ambientTensorator F G hF hG y).hom =
      G.map x y ≫ eHomWhiskerRight V (J.ambientTensorator F G hF hG x).hom (G.obj y)) :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ c d (V := V)
    letI := J.restrictLocal hJ (a ⊠ c) (b ⊠ d) (V := V)
    UnitGradedNatTrans (J.restrictTensor hJ a b c d F hF)
      (J.restrictTensorReverse hJ a b c d G hG) :=
  restrictBinaryComparison J hJ (J.obj_tensorObj a c) (J.obj_tensorObj b d)
    (fun x ↦ tensorLeftMap a x.2 ≫ tensorRightMap x.1 d)
    (fun x ↦ tensorRightMap x.1 c ≫ tensorLeftMap b x.2) F G
    (fun x ↦ (J.map_tensorLeftMap_comp_tensorRightMap x.1 x.2).trans
      (heq_of_eq (hF (J.map x.1, J.map x.2)).symm))
    (fun x ↦ (J.map_tensorRightMap_comp_tensorLeftMap x.1 x.2).trans
      (heq_of_eq (hG (J.map x.1, J.map x.2)).symm))
    (fun x ↦ (tensorator x.1 x.2).hom) (fun x ↦ (J.ambientTensorator F G hF hG x).hom)
    (fun x ↦ (J.map₂_tensorator_hom x.1 x.2).trans
      (ambientTensorator_hom_heq J F G hF hG (J.map x.1, J.map x.2)).symm) hNat

/-- Restrict the inverse tensorator as a whole-Hom natural transformation. -/
noncomputable def restrictTensoratorInv
    (hNat : ∀ x y, G.map x y ≫ eHomWhiskerLeft V (G.obj x) (J.ambientTensorator F G hF hG y).inv =
      F.map x y ≫ eHomWhiskerRight V (J.ambientTensorator F G hF hG x).inv (F.obj y)) :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ c d (V := V)
    letI := J.restrictLocal hJ (a ⊠ c) (b ⊠ d) (V := V)
    UnitGradedNatTrans (J.restrictTensorReverse hJ a b c d G hG)
      (J.restrictTensor hJ a b c d F hF) :=
  restrictBinaryComparison J hJ (J.obj_tensorObj a c) (J.obj_tensorObj b d)
    (fun x ↦ tensorRightMap x.1 c ≫ tensorLeftMap b x.2)
    (fun x ↦ tensorLeftMap a x.2 ≫ tensorRightMap x.1 d) G F
    (fun x ↦ (J.map_tensorRightMap_comp_tensorLeftMap x.1 x.2).trans
      (heq_of_eq (hG (J.map x.1, J.map x.2)).symm))
    (fun x ↦ (J.map_tensorLeftMap_comp_tensorRightMap x.1 x.2).trans
      (heq_of_eq (hF (J.map x.1, J.map x.2)).symm))
    (fun x ↦ (tensorator x.1 x.2).inv) (fun x ↦ (J.ambientTensorator F G hF hG x).inv)
    (fun x ↦ (J.map₂_tensorator_inv x.1 x.2).trans
      (ambientTensorator_inv_heq J F G hF hG (J.map x.1, J.map x.2)).symm) hNat

variable
  (hHom : ∀ x y, F.map x y ≫ eHomWhiskerLeft V (F.obj x) (J.ambientTensorator F G hF hG y).hom =
    G.map x y ≫ eHomWhiskerRight V (J.ambientTensorator F G hF hG x).hom (G.obj y))
  (hInv : ∀ x y, G.map x y ≫ eHomWhiskerLeft V (G.obj x) (J.ambientTensorator F G hF hG y).inv =
    F.map x y ≫ eHomWhiskerRight V (J.ambientTensorator F G hF hG x).inv (F.obj y))

/-- The forward restricted component is the point corresponding to the native tensorator. -/
theorem restrictTensoratorHom_app (x : (a ⟶ b) × (c ⟶ d)) :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ c d (V := V)
    letI := J.restrictLocal hJ (a ⊠ c) (b ⊠ d) (V := V)
    (J.restrictTensoratorHom hJ F G hF hG hHom).app x ≍
      eHomEquiv V (tensorator x.1 x.2).hom :=
  HEq.rfl

/-- The inverse restricted component is the point corresponding to the native inverse. -/
theorem restrictTensoratorInv_app (x : (a ⟶ b) × (c ⟶ d)) :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ c d (V := V)
    letI := J.restrictLocal hJ (a ⊠ c) (b ⊠ d) (V := V)
    (J.restrictTensoratorInv hJ F G hF hG hInv).app x ≍
      eHomEquiv V (tensorator x.1 x.2).inv :=
  HEq.rfl

/-- The restricted tensorator followed by its restricted inverse is the whole-Hom identity. -/
theorem restrictTensoratorHom_comp_inv :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ c d (V := V)
    letI := J.restrictLocal hJ (a ⊠ c) (b ⊠ d) (V := V)
    UnitGradedNatTrans.comp (J.restrictTensoratorHom hJ F G hF hG hHom)
      (J.restrictTensoratorInv hJ F G hF hG hInv) =
      UnitGradedNatTrans.id (J.restrictTensor hJ a b c d F hF) := by
  let _ := J.restrictLocal hJ a b (V := V)
  let _ := J.restrictLocal hJ c d (V := V)
  let _ := J.restrictLocal hJ (a ⊠ c) (b ⊠ d) (V := V)
  apply GradedNatTrans.ext
  funext x
  rw [UnitGradedNatTrans.comp_app, UnitGradedNatTrans.id_app]
  let i := tensorator x.1 x.2
  have hi := (eHomEquiv_comp V i.hom i.inv).symm
  rw [Iso.hom_inv_id, eHomEquiv_id, ← Category.assoc] at hi
  exact hi

/-- The restricted inverse followed by the restricted tensorator is the whole-Hom identity. -/
theorem restrictTensoratorInv_comp_hom :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ c d (V := V)
    letI := J.restrictLocal hJ (a ⊠ c) (b ⊠ d) (V := V)
    UnitGradedNatTrans.comp (J.restrictTensoratorInv hJ F G hF hG hInv)
      (J.restrictTensoratorHom hJ F G hF hG hHom) =
      UnitGradedNatTrans.id (J.restrictTensorReverse hJ a b c d G hG) := by
  let _ := J.restrictLocal hJ a b (V := V)
  let _ := J.restrictLocal hJ c d (V := V)
  let _ := J.restrictLocal hJ (a ⊠ c) (b ⊠ d) (V := V)
  apply GradedNatTrans.ext
  funext x
  rw [UnitGradedNatTrans.comp_app, UnitGradedNatTrans.id_app]
  let i := tensorator x.1 x.2
  have hi := (eHomEquiv_comp V i.inv i.hom).symm
  rw [Iso.inv_hom_id, eHomEquiv_id, ← Category.assoc] at hi
  exact hi

end Tensorator

end TensorTransforms

open Bicategory in
/-- The forward left composition prism acts by pasting its seven edges on the whole
restricted local Hom object, including the outer equality transports. -/
theorem restrictTensorator_hom_comp_left {a b e c d : S}
    (f₁ : a ⟶ b) (f₂ : b ⟶ e) (g : c ⟶ d)
    (z : (a ⊠ c) ⟶ (e ⊠ d)) :
    letI := J.restrictLocal hJ (a ⊠ c) (e ⊠ d) (V := V)
    eHomWhiskerLeft V z (tensorator (f₁ ≫ f₂) g).hom =
      eHomWhiskerLeft V z (tensorLeftMap a g ◁ eqToHom (tensorRightMap_comp f₁ f₂ d)) ≫
      eHomWhiskerLeft V z ((Bicategory.associator _ _ _).inv) ≫
      eHomWhiskerLeft V z ((tensorator f₁ g).hom ▷ tensorRightMap f₂ d) ≫
      eHomWhiskerLeft V z ((Bicategory.associator _ _ _).hom) ≫
      eHomWhiskerLeft V z (tensorRightMap f₁ c ◁ (tensorator f₂ g).hom) ≫
      eHomWhiskerLeft V z ((Bicategory.associator _ _ _).inv) ≫
      eHomWhiskerLeft V z (eqToHom (tensorRightMap_comp f₁ f₂ c).symm ▷ tensorLeftMap e g) := by
  simp only [tensorator_hom_comp_left, eHomWhiskerLeft_comp]

open Bicategory in
/-- The inverse left composition prism acts by pasting its seven edges on the whole
restricted local Hom object, including the outer equality transports. -/
theorem restrictTensorator_inv_comp_left {a b e c d : S}
    (f₁ : a ⟶ b) (f₂ : b ⟶ e) (g : c ⟶ d)
    (z : (a ⊠ c) ⟶ (e ⊠ d)) :
    letI := J.restrictLocal hJ (a ⊠ c) (e ⊠ d) (V := V)
    eHomWhiskerLeft V z (tensorator (f₁ ≫ f₂) g).inv =
      eHomWhiskerLeft V z (eqToHom (tensorRightMap_comp f₁ f₂ c) ▷ tensorLeftMap e g) ≫
      eHomWhiskerLeft V z ((Bicategory.associator _ _ _).hom) ≫
      eHomWhiskerLeft V z (tensorRightMap f₁ c ◁ (tensorator f₂ g).inv) ≫
      eHomWhiskerLeft V z ((Bicategory.associator _ _ _).inv) ≫
      eHomWhiskerLeft V z ((tensorator f₁ g).inv ▷ tensorRightMap f₂ d) ≫
      eHomWhiskerLeft V z ((Bicategory.associator _ _ _).hom) ≫
      eHomWhiskerLeft V z (tensorLeftMap a g ◁ eqToHom (tensorRightMap_comp f₁ f₂ d).symm) := by
  simp only [tensorator_inv_comp_left, eHomWhiskerLeft_comp]

open Bicategory in
/-- The forward right composition prism acts by pasting its seven edges on the whole
restricted local Hom object, including the outer equality transports. -/
theorem restrictTensorator_hom_comp_right {a b c d e : S}
    (f : a ⟶ b) (g₁ : c ⟶ d) (g₂ : d ⟶ e)
    (z : (a ⊠ c) ⟶ (b ⊠ e)) :
    letI := J.restrictLocal hJ (a ⊠ c) (b ⊠ e) (V := V)
    eHomWhiskerLeft V z (tensorator f (g₁ ≫ g₂)).hom =
      eHomWhiskerLeft V z (eqToHom (tensorLeftMap_comp a g₁ g₂) ▷ tensorRightMap f e) ≫
      eHomWhiskerLeft V z ((Bicategory.associator _ _ _).hom) ≫
      eHomWhiskerLeft V z (tensorLeftMap a g₁ ◁ (tensorator f g₂).hom) ≫
      eHomWhiskerLeft V z ((Bicategory.associator _ _ _).inv) ≫
      eHomWhiskerLeft V z ((tensorator f g₁).hom ▷ tensorLeftMap b g₂) ≫
      eHomWhiskerLeft V z ((Bicategory.associator _ _ _).hom) ≫
      eHomWhiskerLeft V z (tensorRightMap f c ◁ eqToHom (tensorLeftMap_comp b g₁ g₂).symm) := by
  simp only [tensorator_hom_comp_right, eHomWhiskerLeft_comp]

open Bicategory in
/-- The inverse right composition prism acts by pasting its seven edges on the whole
restricted local Hom object, including the outer equality transports. -/
theorem restrictTensorator_inv_comp_right {a b c d e : S}
    (f : a ⟶ b) (g₁ : c ⟶ d) (g₂ : d ⟶ e)
    (z : (a ⊠ c) ⟶ (b ⊠ e)) :
    letI := J.restrictLocal hJ (a ⊠ c) (b ⊠ e) (V := V)
    eHomWhiskerLeft V z (tensorator f (g₁ ≫ g₂)).inv =
      eHomWhiskerLeft V z (tensorRightMap f c ◁ eqToHom (tensorLeftMap_comp b g₁ g₂)) ≫
      eHomWhiskerLeft V z ((Bicategory.associator _ _ _).inv) ≫
      eHomWhiskerLeft V z ((tensorator f g₁).inv ▷ tensorLeftMap b g₂) ≫
      eHomWhiskerLeft V z ((Bicategory.associator _ _ _).hom) ≫
      eHomWhiskerLeft V z (tensorLeftMap a g₁ ◁ (tensorator f g₂).inv) ≫
      eHomWhiskerLeft V z ((Bicategory.associator _ _ _).inv) ≫
      eHomWhiskerLeft V z (eqToHom (tensorLeftMap_comp a g₁ g₂).symm ▷ tensorRightMap f e) := by
  simp only [tensorator_inv_comp_right, eHomWhiskerLeft_comp]

/-- Whiskering at an equality of 1-cells is the corresponding transport on the whole
enriched Hom. -/
theorem eHomWhiskerLeft_eqToHom {C : Type*} [Category C] [EnrichedOrdinaryCategory V C]
    (z : C) {f g : C} (h : f = g) :
    eHomWhiskerLeft V z (eqToHom h) =
      transportEnrichedHom (V := V) (rfl : z = z) h.symm := by
  subst g
  simp only [eqToHom_refl, eHomWhiskerLeft_id, transportEnrichedHom_rfl]

open Bicategory in
/-- With an identity in the left variable, the forward tensorator acts on the whole
restricted Hom by boundary transport. -/
theorem restrictTensorator_hom_id_left (a : S) {c d : S} (g : c ⟶ d) (z : (a ⊠ c) ⟶ (a ⊠ d)) :
    letI := J.restrictLocal hJ (a ⊠ c) (a ⊠ d) (V := V)
    eHomWhiskerLeft V z (tensorator (𝟙 a) g).hom =
      transportEnrichedHom (V := V) (rfl : z = z) (by
        rw [tensorRightMap_id, tensorRightMap_id, Strict.comp_id, Strict.id_comp]) := by
  let _ := J.restrictLocal hJ (a ⊠ c) (a ⊠ d) (V := V)
  rw [tensorator_hom_id_left, eHomWhiskerLeft_eqToHom]

open Bicategory in
/-- With an identity in the left variable, the inverse tensorator acts on the whole
restricted Hom by boundary transport. -/
theorem restrictTensorator_inv_id_left (a : S) {c d : S} (g : c ⟶ d) (z : (a ⊠ c) ⟶ (a ⊠ d)) :
    letI := J.restrictLocal hJ (a ⊠ c) (a ⊠ d) (V := V)
    eHomWhiskerLeft V z (tensorator (𝟙 a) g).inv =
      transportEnrichedHom (V := V) (rfl : z = z) (by
        rw [tensorRightMap_id, tensorRightMap_id, Strict.comp_id, Strict.id_comp]) := by
  let _ := J.restrictLocal hJ (a ⊠ c) (a ⊠ d) (V := V)
  rw [tensorator_inv_id_left, eHomWhiskerLeft_eqToHom]

open Bicategory in
/-- With an identity in the right variable, the forward tensorator acts on the whole
restricted Hom by boundary transport. -/
theorem restrictTensorator_hom_id_right {a b : S} (f : a ⟶ b) (c : S) (z : (a ⊠ c) ⟶ (b ⊠ c)) :
    letI := J.restrictLocal hJ (a ⊠ c) (b ⊠ c) (V := V)
    eHomWhiskerLeft V z (tensorator f (𝟙 c)).hom =
      transportEnrichedHom (V := V) (rfl : z = z) (by
        rw [tensorLeftMap_id, tensorLeftMap_id, Strict.comp_id, Strict.id_comp]) := by
  let _ := J.restrictLocal hJ (a ⊠ c) (b ⊠ c) (V := V)
  rw [tensorator_hom_id_right, eHomWhiskerLeft_eqToHom]

open Bicategory in
/-- With an identity in the right variable, the inverse tensorator acts on the whole
restricted Hom by boundary transport. -/
theorem restrictTensorator_inv_id_right {a b : S} (f : a ⟶ b) (c : S) (z : (a ⊠ c) ⟶ (b ⊠ c)) :
    letI := J.restrictLocal hJ (a ⊠ c) (b ⊠ c) (V := V)
    eHomWhiskerLeft V z (tensorator f (𝟙 c)).inv =
      transportEnrichedHom (V := V) (rfl : z = z) (by
        rw [tensorLeftMap_id, tensorLeftMap_id, Strict.comp_id, Strict.id_comp]) := by
  let _ := J.restrictLocal hJ (a ⊠ c) (b ⊠ c) (V := V)
  rw [tensorator_inv_id_right, eHomWhiskerLeft_eqToHom]

private theorem restrictWhiskerLeft_congr
    {a b a' b' : S} (pa : a = a') (pb : b = b')
    {z f g : a ⟶ b} {z' f' g' : a' ⟶ b'} (hz : z ≍ z')
    (hf : f ≍ f') (hg : g ≍ g') {η : f ⟶ g} {η' : f' ⟶ g'} (hη : η ≍ η') :
    letI := J.restrictLocal hJ a b (V := V)
    letI := J.restrictLocal hJ a' b' (V := V)
    eHomWhiskerLeft V z η ≍ eHomWhiskerLeft V z' η' := by
  cases pa
  cases pb
  cases eq_of_heq hz
  cases eq_of_heq hf
  cases eq_of_heq hg
  cases eq_of_heq hη
  rfl

/-- Left tensoring preserves the forward tensorator action on the whole restricted Hom,
across the strict associativity equalities of the object tensor product. -/
theorem restrictTensorator_hom_tensorLeftMap
    (w : S) {a b c d : S} (f : a ⟶ b) (g : c ⟶ d)
    (z : ((w ⊠ a) ⊠ c) ⟶ ((w ⊠ b) ⊠ d))
    (z' : (w ⊠ (a ⊠ c)) ⟶ (w ⊠ (b ⊠ d))) (hz : z ≍ z') :
    letI := J.restrictLocal hJ ((w ⊠ a) ⊠ c) ((w ⊠ b) ⊠ d) (V := V)
    letI := J.restrictLocal hJ (w ⊠ (a ⊠ c)) (w ⊠ (b ⊠ d)) (V := V)
    eHomWhiskerLeft V z ((tensorator (tensorLeftMap w f) g).hom) ≍
      eHomWhiskerLeft V z' (tensorLeftMap₂ w (tensorator f g).hom) :=
  restrictWhiskerLeft_congr J hJ (tensorObj_assoc w a c) (tensorObj_assoc w b d) hz
    (by
      rw [tensorLeftMap_comp]
      exact heq_comp (tensorObj_assoc w a c) (tensorObj_assoc w a d)
        (tensorObj_assoc w b d) (tensorLeftMap_tensorObj w a g)
        (tensorLeftMap_tensorRightMap w f d).symm)
    (by
      rw [tensorLeftMap_comp]
      exact heq_comp (tensorObj_assoc w a c) (tensorObj_assoc w b c)
        (tensorObj_assoc w b d) (tensorLeftMap_tensorRightMap w f c).symm
        (tensorLeftMap_tensorObj w b g)) (tensorator_hom_tensorLeftMap w f g)

/-- Moving a fixed object between the variables preserves the forward tensorator action
on the whole restricted Hom,
across the strict associativity equalities of the object tensor product. -/
theorem restrictTensorator_hom_tensorRightMap_left
    {a b : S} (f : a ⟶ b) (w : S) {c d : S} (g : c ⟶ d)
    (z : ((a ⊠ w) ⊠ c) ⟶ ((b ⊠ w) ⊠ d))
    (z' : (a ⊠ (w ⊠ c)) ⟶ (b ⊠ (w ⊠ d))) (hz : z ≍ z') :
    letI := J.restrictLocal hJ ((a ⊠ w) ⊠ c) ((b ⊠ w) ⊠ d) (V := V)
    letI := J.restrictLocal hJ (a ⊠ (w ⊠ c)) (b ⊠ (w ⊠ d)) (V := V)
    eHomWhiskerLeft V z ((tensorator (tensorRightMap f w) g).hom) ≍
      eHomWhiskerLeft V z' ((tensorator f (tensorLeftMap w g)).hom) :=
  restrictWhiskerLeft_congr J hJ (tensorObj_assoc a w c) (tensorObj_assoc b w d) hz
    (heq_comp (tensorObj_assoc a w c) (tensorObj_assoc a w d)
      (tensorObj_assoc b w d) (tensorLeftMap_tensorObj a w g)
      (tensorRightMap_tensorObj f w d).symm)
    (heq_comp (tensorObj_assoc a w c) (tensorObj_assoc b w c)
      (tensorObj_assoc b w d) (tensorRightMap_tensorObj f w c).symm
      (tensorLeftMap_tensorObj b w g)) (tensorator_hom_tensorRightMap_left f w g)

/-- Right tensoring preserves the forward tensorator action on the whole restricted Hom,
across the strict associativity equalities of the object tensor product. -/
theorem restrictTensorator_hom_tensorRightMap_right
    {a b c d : S} (f : a ⟶ b) (g : c ⟶ d) (w : S)
    (z : (a ⊠ (c ⊠ w)) ⟶ (b ⊠ (d ⊠ w)))
    (z' : ((a ⊠ c) ⊠ w) ⟶ ((b ⊠ d) ⊠ w)) (hz : z ≍ z') :
    letI := J.restrictLocal hJ (a ⊠ (c ⊠ w)) (b ⊠ (d ⊠ w)) (V := V)
    letI := J.restrictLocal hJ ((a ⊠ c) ⊠ w) ((b ⊠ d) ⊠ w) (V := V)
    eHomWhiskerLeft V z ((tensorator f (tensorRightMap g w)).hom) ≍
      eHomWhiskerLeft V z' (tensorRightMap₂ (tensorator f g).hom w) :=
  restrictWhiskerLeft_congr J hJ (tensorObj_assoc a c w).symm (tensorObj_assoc b d w).symm hz
    (by
      rw [tensorRightMap_comp]
      exact heq_comp (tensorObj_assoc a c w).symm (tensorObj_assoc a d w).symm
        (tensorObj_assoc b d w).symm (tensorLeftMap_tensorRightMap a g w)
        (tensorRightMap_tensorObj f d w))
    (by
      rw [tensorRightMap_comp]
      exact heq_comp (tensorObj_assoc a c w).symm (tensorObj_assoc b c w).symm
        (tensorObj_assoc b d w).symm (tensorRightMap_tensorObj f c w)
        (tensorLeftMap_tensorRightMap b g w)) (tensorator_hom_tensorRightMap_right f g w)

/-- Left tensoring preserves the inverse tensorator action on the whole restricted Hom,
across the strict associativity equalities of the object tensor product. -/
theorem restrictTensorator_inv_tensorLeftMap
    (w : S) {a b c d : S} (f : a ⟶ b) (g : c ⟶ d)
    (z : ((w ⊠ a) ⊠ c) ⟶ ((w ⊠ b) ⊠ d))
    (z' : (w ⊠ (a ⊠ c)) ⟶ (w ⊠ (b ⊠ d))) (hz : z ≍ z') :
    letI := J.restrictLocal hJ ((w ⊠ a) ⊠ c) ((w ⊠ b) ⊠ d) (V := V)
    letI := J.restrictLocal hJ (w ⊠ (a ⊠ c)) (w ⊠ (b ⊠ d)) (V := V)
    eHomWhiskerLeft V z ((tensorator (tensorLeftMap w f) g).inv) ≍
      eHomWhiskerLeft V z' (tensorLeftMap₂ w (tensorator f g).inv) :=
  restrictWhiskerLeft_congr J hJ (tensorObj_assoc w a c) (tensorObj_assoc w b d) hz
    (by
      rw [tensorLeftMap_comp]
      exact heq_comp (tensorObj_assoc w a c) (tensorObj_assoc w b c)
        (tensorObj_assoc w b d) (tensorLeftMap_tensorRightMap w f c).symm
        (tensorLeftMap_tensorObj w b g))
    (by
      rw [tensorLeftMap_comp]
      exact heq_comp (tensorObj_assoc w a c) (tensorObj_assoc w a d)
        (tensorObj_assoc w b d) (tensorLeftMap_tensorObj w a g)
        (tensorLeftMap_tensorRightMap w f d).symm) (tensorator_inv_tensorLeftMap w f g)

/-- Moving a fixed object between the variables preserves the inverse tensorator action
on the whole restricted Hom,
across the strict associativity equalities of the object tensor product. -/
theorem restrictTensorator_inv_tensorRightMap_left
    {a b : S} (f : a ⟶ b) (w : S) {c d : S} (g : c ⟶ d)
    (z : ((a ⊠ w) ⊠ c) ⟶ ((b ⊠ w) ⊠ d))
    (z' : (a ⊠ (w ⊠ c)) ⟶ (b ⊠ (w ⊠ d))) (hz : z ≍ z') :
    letI := J.restrictLocal hJ ((a ⊠ w) ⊠ c) ((b ⊠ w) ⊠ d) (V := V)
    letI := J.restrictLocal hJ (a ⊠ (w ⊠ c)) (b ⊠ (w ⊠ d)) (V := V)
    eHomWhiskerLeft V z ((tensorator (tensorRightMap f w) g).inv) ≍
      eHomWhiskerLeft V z' ((tensorator f (tensorLeftMap w g)).inv) :=
  restrictWhiskerLeft_congr J hJ (tensorObj_assoc a w c) (tensorObj_assoc b w d) hz
    (heq_comp (tensorObj_assoc a w c) (tensorObj_assoc b w c)
      (tensorObj_assoc b w d) (tensorRightMap_tensorObj f w c).symm
      (tensorLeftMap_tensorObj b w g))
    (heq_comp (tensorObj_assoc a w c) (tensorObj_assoc a w d)
      (tensorObj_assoc b w d) (tensorLeftMap_tensorObj a w g)
      (tensorRightMap_tensorObj f w d).symm) (tensorator_inv_tensorRightMap_left f w g)

/-- Right tensoring preserves the inverse tensorator action on the whole restricted Hom,
across the strict associativity equalities of the object tensor product. -/
theorem restrictTensorator_inv_tensorRightMap_right
    {a b c d : S} (f : a ⟶ b) (g : c ⟶ d) (w : S)
    (z : (a ⊠ (c ⊠ w)) ⟶ (b ⊠ (d ⊠ w)))
    (z' : ((a ⊠ c) ⊠ w) ⟶ ((b ⊠ d) ⊠ w)) (hz : z ≍ z') :
    letI := J.restrictLocal hJ (a ⊠ (c ⊠ w)) (b ⊠ (d ⊠ w)) (V := V)
    letI := J.restrictLocal hJ ((a ⊠ c) ⊠ w) ((b ⊠ d) ⊠ w) (V := V)
    eHomWhiskerLeft V z ((tensorator f (tensorRightMap g w)).inv) ≍
      eHomWhiskerLeft V z' (tensorRightMap₂ (tensorator f g).inv w) :=
  restrictWhiskerLeft_congr J hJ (tensorObj_assoc a c w).symm (tensorObj_assoc b d w).symm hz
    (by
      rw [tensorRightMap_comp]
      exact heq_comp (tensorObj_assoc a c w).symm (tensorObj_assoc b c w).symm
        (tensorObj_assoc b d w).symm (tensorRightMap_tensorObj f c w)
        (tensorLeftMap_tensorRightMap b g w))
    (by
      rw [tensorRightMap_comp]
      exact heq_comp (tensorObj_assoc a c w).symm (tensorObj_assoc a d w).symm
        (tensorObj_assoc b d w).symm (tensorLeftMap_tensorRightMap a g w)
        (tensorRightMap_tensorObj f d w)) (tensorator_inv_tensorRightMap_right f g w)

end Tensoring

section Functoriality

/-- The identity inclusion retains the same local enriched Hom, identity, composition,
and comparison at the tensor unit. -/
theorem restrictLocal_id
    (h : ∀ a b : S, ((SemistrictMonoidalFunctor.id S).mapFunctor a b).FullyFaithful)
    (a b : S) [E : EnrichedOrdinaryCategory V (a ⟶ b)] :
    letI : EnrichedOrdinaryCategory V ((SemistrictMonoidalFunctor.id S).obj a ⟶
        (SemistrictMonoidalFunctor.id S).obj b) := by exact E
    (SemistrictMonoidalFunctor.id S).restrictLocal h a b (V := V) ≍ E := by
  apply heq_of_eq
  cases E
  unfold restrictLocal
  congr 1
  funext f g
  apply Equiv.ext
  intro η
  rfl

variable {T : Type*} [Bicategory T] [SemistrictMonoidal T]

/-- Successive local restrictions and restriction along the composite give the same
ordinary enrichment, with the same comparison on tensor-unit points. -/
theorem restrictLocal_comp
    (K : SemistrictMonoidalFunctor B T) (hK : ∀ a b, (K.mapFunctor a b).FullyFaithful)
    (hJK : ∀ a b, ((J.comp K).mapFunctor a b).FullyFaithful)
    (a b : S) [E : EnrichedOrdinaryCategory V (K.obj (J.obj a) ⟶ K.obj (J.obj b))] :
    letI : EnrichedOrdinaryCategory V ((J.comp K).obj a ⟶ (J.comp K).obj b) := by exact E
    (J.comp K).restrictLocal hJK a b (V := V) ≍
      letI := K.restrictLocal hK (J.obj a) (J.obj b) (V := V)
      J.restrictLocal hJ a b (V := V) := by
  apply heq_of_eq
  unfold restrictLocal
  congr 1
  funext f g
  apply Equiv.ext
  intro η
  rfl

/-- Transport in a restricted hom-category agrees, on its whole Hom object,
with transport along the images of the two 1-cell equalities. -/
theorem restrictLocal_transportEnrichedHom {a b : S}
    [EnrichedOrdinaryCategory V (J.obj a ⟶ J.obj b)]
    {f g f' g' : a ⟶ b} (p : f = f') (q : g = g') :
    letI := J.restrictLocal hJ a b (V := V)
    transportEnrichedHom (V := V) p q =
      transportEnrichedHom (V := V) (congrArg J.map p) (congrArg J.map q) := by
  subst f' g'
  simp only [transportEnrichedHom_rfl]
  rfl

/-- A whole Hom map restricted twice equals the map transported along the composite
endpoint equalities. This applies to each horizontal, unary or ordered tensor map,
after the output hom-category has been reindexed. -/
theorem restrictLocal_transport_comp {a b : S}
    [EnrichedOrdinaryCategory V (J.obj a ⟶ J.obj b)]
    {f g f' g' : a ⟶ b} {F G : J.obj a ⟶ J.obj b}
    (p : f = f') (q : g = g') (p' : J.map f' = F) (q' : J.map g' = G)
    {X : V} (m : X ⟶ (F ⟶[V] G)) :
    letI := J.restrictLocal hJ a b (V := V)
    (m ≫ transportEnrichedHom p' q') ≫
      transportEnrichedHom (V := V) (C := a ⟶ b) p q =
      m ≫ transportEnrichedHom (V := V) ((congrArg J.map p).trans p')
        ((congrArg J.map q).trans q') := by
  let _ := J.restrictLocal hJ a b (V := V)
  have hT := J.restrictLocal_transportEnrichedHom hJ (V := V) p q
  rw [hT, Category.assoc, transportEnrichedHom_trans]

/-- The horizontal Hom map of an identity restriction is the ambient horizontal map
with its output placed on the specified composite 1-cells. -/
theorem restrictHorizontal_id [BraidedCategory V]
    (h : ∀ a b : S, ((SemistrictMonoidalFunctor.id S).mapFunctor a b).FullyFaithful)
    [E : ∀ a b : S, EnrichedOrdinaryCategory V (a ⟶ b)]
    {a b c : S} (F : EnrichedFunctor V ((a ⟶ b) × (b ⟶ c)) (a ⟶ c))
    (hF : ∀ x, F.obj x = x.1 ≫ x.2) (f f' : a ⟶ b) (g g' : b ⟶ c) :
    letI : ∀ a b : S, EnrichedOrdinaryCategory V
        ((SemistrictMonoidalFunctor.id S).obj a ⟶ (SemistrictMonoidalFunctor.id S).obj b) := by
      exact E
    ((SemistrictMonoidalFunctor.id S).restrictHorizontal h F hF).map (f, g) (f', g') =
      horizontalMap F hF f f' g g' := by
  rfl

/-- The horizontal Hom map restricted along a composite is the successive restriction
of that map along the two inclusions. -/
theorem restrictHorizontal_comp [BraidedCategory V]
    (K : SemistrictMonoidalFunctor B T) (hK : ∀ a b, (K.mapFunctor a b).FullyFaithful)
    (hJK : ∀ a b, ((J.comp K).mapFunctor a b).FullyFaithful)
    [E : ∀ a b : T, EnrichedOrdinaryCategory V (a ⟶ b)] {a b c : S}
    (F : EnrichedFunctor V ((K.obj (J.obj a) ⟶ K.obj (J.obj b)) ×
      (K.obj (J.obj b) ⟶ K.obj (J.obj c))) (K.obj (J.obj a) ⟶ K.obj (J.obj c)))
    (hF : ∀ x, F.obj x = x.1 ≫ x.2)
    (f f' : a ⟶ b) (g g' : b ⟶ c) :
    letI : ∀ a b : S, EnrichedOrdinaryCategory V ((J.comp K).obj a ⟶ (J.comp K).obj b) := by
      exact fun a b ↦ E (K.obj (J.obj a)) (K.obj (J.obj b))
    letI := fun a b : B ↦ K.restrictLocal hK a b (V := V)
    letI := (J.comp K).restrictLocal hJK a b (V := V)
    letI := (J.comp K).restrictLocal hJK b c (V := V)
    letI := (J.comp K).restrictLocal hJK a c (V := V)
    ((J.comp K).restrictHorizontal hJK F hF).map (f, g) (f', g') =
      (J.restrictHorizontal hJ (K.restrictHorizontal hK F hF) (fun _ ↦ rfl)).map
        (f, g) (f', g') := by
  let x := (K.map (J.map f), K.map (J.map g))
  let y := (K.map (J.map f'), K.map (J.map g'))
  let p := J.map_comp f g
  let q := J.map_comp f' g'
  let pl := ((J.comp K).map_comp f g).trans (hF x).symm
  let ql := ((J.comp K).map_comp f' g').trans (hF y).symm
  let pr := (K.map_comp (J.map f) (J.map g)).trans (hF x).symm
  let qr := (K.map_comp (J.map f') (J.map g')).trans (hF y).symm
  let _ := K.restrictLocal hK (J.obj a) (J.obj c) (V := V)
  change F.map x y ≫ transportEnrichedHom pl ql =
    (F.map x y ≫ transportEnrichedHom pr qr) ≫
      transportEnrichedHom (V := V) (C := J.obj a ⟶ J.obj c) p q
  exact (K.restrictLocal_transport_comp hK p q pr qr (F.map x y)).symm

end Functoriality

end TauCeti.SemistrictMonoidalFunctor
