/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Instances
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Families equipped with a path between two specified values

For maps `f g : A ⟶ X` consider the space of points of `A` equipped with a path
from their image under `f` to their image under `g`. A map from a simplicial set
`P` into this space consists of a map `P ⟶ A` and a homotopy between its two
composites. This construction records compatibility up to homotopy in diagrams
where the two maps themselves depend on the parameter.

* `pathEqualizer` pulls back the endpoint map of the path object of `X`.
* `pathEqualizer.homEquiv` identifies maps into it with families of homotopies.
* `pathEqualizer.map` acts on commuting maps of pairs.
* `pathEqualizer.fibration_parameter` makes the projection to `A` a Kan fibration
  when `X` is Kan. In this case the pullback models the homotopy equalizer.
-/

public section

open CategoryTheory BraidedCategory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Limits
  HomotopicalAlgebra Simplicial

universe u

namespace SSet

open modelCategoryQuillen

variable {A X P : SSet.{u}} (f g : A ⟶ X)

/-- The two prescribed endpoints, as a family of boundary diagrams. -/
noncomputable def pathEndpoints : A ⟶ (ihom (∂Δ[1] : SSet.{u})).obj X :=
  curry ((β_ _ _).hom ≫ uncurry (boundary.descOne ((ihomObj₀Equiv _ _).symm f)
    ((ihomObj₀Equiv _ _).symm g)))

lemma pathEndpoints_face (i : Fin 2) :
    boundary.ι i ▷ A ≫ uncurry (pathEndpoints f g) = snd _ _ ≫ ![g, f] i := by
  rw [pathEndpoints, uncurry_curry, braiding_naturality_left_assoc, ← uncurry_natural_left,
    boundary.ι_descOne]
  fin_cases i <;> simp [const_ihomObj₀Equiv_symm]

/-- Points with a path from their first image to their second image. -/
noncomputable def pathEqualizer : SSet.{u} :=
  pullback (pathEndpoints f g) ((pre ∂Δ[1].ι).app X)

namespace pathEqualizer

/-- Project to the parameter determining the two endpoints. -/
noncomputable def parameter : pathEqualizer f g ⟶ A :=
  pullback.fst (pathEndpoints f g) ((pre ∂Δ[1].ι).app X)

/-- Project to the path. -/
noncomputable def path : pathEqualizer f g ⟶ (ihom Δ[1]).obj X :=
  pullback.snd (pathEndpoints f g) ((pre ∂Δ[1].ι).app X)

instance fibration_parameter [KanComplex X] : Fibration (parameter f g) := by
  have : (fibrations SSet.{u}).IsStableUnderBaseChange := by
    rw [modelCategoryQuillen.fibrations_eq]
    infer_instance
  exact inferInstanceAs (Fibration (pullback.fst (pathEndpoints f g)
    ((pre ∂Δ[1].ι).app X)))

instance kanComplex [KanComplex A] [KanComplex X] : KanComplex (pathEqualizer f g) :=
  isFibrant_of_fibration (parameter f g)

lemma condition :
    parameter f g ≫ pathEndpoints f g = path f g ≫ (pre ∂Δ[1].ι).app X :=
  pullback.condition

/-- The pullback condition expresses the two endpoint equations. -/
lemma condition_iff (a : P ⟶ A) (h : P ⟶ (ihom Δ[1]).obj X) :
    a ≫ pathEndpoints f g = h ≫ (pre ∂Δ[1].ι).app X ↔
      ∀ i : Fin 2, stdSimplex.δ i ▷ P ≫ uncurry h = snd _ _ ≫ a ≫ ![g, f] i := by
  have hf (i : Fin 2) :
      boundary.ι i ▷ P ≫ uncurry (a ≫ pathEndpoints f g) = snd _ _ ≫ a ≫ ![g, f] i := by
    rw [uncurry_natural_left, ← whisker_exchange_assoc, pathEndpoints_face, whiskerLeft_snd_assoc]
  have hh (i : Fin 2) :
      boundary.ι i ▷ P ≫ uncurry (h ≫ (pre ∂Δ[1].ι).app X) =
        stdSimplex.δ i ▷ P ≫ uncurry h := by
    rw [uncurry_pre_app, ← comp_whiskerRight_assoc, boundary.ι_ι]
  constructor
  · intro e i
    rw [← hh, ← e, hf]
  · intro e
    apply uncurry_injective
    apply boundary.hom_ext_whiskerRight
    intro i
    rw [hf, hh, e]

/-- A map into the path equalizer is determined by the parameter and path. -/
@[ext]
lemma hom_ext {a b : P ⟶ pathEqualizer f g}
    (h : a ≫ parameter f g = b ≫ parameter f g)
    (k : a ≫ path f g = b ≫ path f g) : a = b :=
  pullback.hom_ext h k

/-- A family of parameters with an explicit simplicial homotopy. -/
structure Family (P : SSet.{u}) where
  /-- The varying parameter. -/
  value : P ⟶ A
  /-- A homotopy from `value ≫ f` at vertex zero to `value ≫ g` at vertex one. -/
  homotopy : SSet.Homotopy (value ≫ f) (value ≫ g)

@[ext]
lemma Family.ext {a b : Family f g P} (hv : a.value = b.value)
    (hh : a.homotopy.h = b.homotopy.h) : a = b := by
  obtain ⟨a, h⟩ := a
  obtain ⟨b, k⟩ := b
  dsimp only at hv hh
  subst b
  rw [show h = k from RelativeMorphism.Homotopy.ext hh]

private noncomputable def toFamily (a : P ⟶ pathEqualizer f g) : Family f g P where
  value := a ≫ parameter f g
  homotopy := by
    have e := (condition_iff f g (a ≫ parameter f g) (a ≫ path f g)).1
      (by rw [Category.assoc, condition, Category.assoc])
    refine Homotopy.mk' ((β_ _ _).hom ≫ uncurry (a ≫ path f g)) ?_ ?_
    · rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one,
        Category.assoc, braiding_naturality_right_assoc, e]
      simp
    · rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero,
        Category.assoc, braiding_naturality_right_assoc, e]
      simp

private noncomputable def lift (a : Family f g P) : P ⟶ pathEqualizer f g :=
  pullback.lift a.value (curry ((β_ _ _).hom ≫ a.homotopy.h))
    ((condition_iff f g _ _).2 (by
      intro i
      rw [uncurry_curry, braiding_naturality_left_assoc]
      fin_cases i <;> simp [whiskerLeft_stdSimplex_δ_zero, whiskerLeft_stdSimplex_δ_one]))

@[reassoc (attr := simp)]
private lemma lift_parameter (a : Family f g P) :
    lift f g a ≫ parameter f g = a.value :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private lemma lift_path (a : Family f g P) :
    lift f g a ≫ path f g = curry ((β_ _ _).hom ≫ a.homotopy.h) :=
  pullback.lift_snd _ _ _

/-- Maps `P ⟶ pathEqualizer f g` correspond to a map `a : P ⟶ A` together with
a simplicial homotopy from `a ≫ f` to `a ≫ g`. -/
noncomputable def homEquiv (P : SSet.{u}) :
    (P ⟶ pathEqualizer f g) ≃ Family f g P where
  toFun := toFamily f g
  invFun := lift f g
  left_inv a := by
    apply hom_ext
    · rw [lift_parameter]
      simp [toFamily]
    · rw [lift_path]
      simp [toFamily]
  right_inv a := by
    apply Family.ext
    · simp [toFamily]
    · simp [toFamily]

@[simp]
lemma homEquiv_apply_value (a : P ⟶ pathEqualizer f g) :
    (homEquiv f g P a).value = a ≫ parameter f g := by
  simp [homEquiv, toFamily]

@[simp]
lemma homEquiv_apply_homotopy (a : P ⟶ pathEqualizer f g) :
    (homEquiv f g P a).homotopy.h = (β_ _ _).hom ≫ uncurry (a ≫ path f g) := by
  simp [homEquiv, toFamily]

@[reassoc (attr := simp)]
lemma homEquiv_symm_parameter (a : Family f g P) :
    (homEquiv f g P).symm a ≫ parameter f g = a.value :=
  lift_parameter f g a

@[reassoc (attr := simp)]
lemma homEquiv_symm_path (a : Family f g P) :
    (homEquiv f g P).symm a ≫ path f g = curry ((β_ _ _).hom ≫ a.homotopy.h) :=
  lift_path f g a

/-- Pulling a homotopy back restricts it in its parameter direction. -/
lemma homEquiv_comp_homotopy {P' : SSet.{u}} (i : P' ⟶ P) (a : P ⟶ pathEqualizer f g) :
    (homEquiv f g P' (i ≫ a)).homotopy.h = i ▷ Δ[1] ≫ (homEquiv f g P a).homotopy.h := by
  rw [homEquiv_apply_homotopy, homEquiv_apply_homotopy, Category.assoc, uncurry_natural_left,
    braiding_naturality_left_assoc]

variable {f g} {B Y : SSet.{u}} {f' g' : B ⟶ Y}
  (u : A ⟶ B) (v : X ⟶ Y)

/-- Send paths forward along a commuting map between pairs of morphisms. -/
noncomputable def map (hf : f ≫ v = u ≫ f') (hg : g ≫ v = u ≫ g') :
    pathEqualizer f g ⟶ pathEqualizer f' g' :=
  (homEquiv f' g' _).symm
    ⟨parameter f g ≫ u, Homotopy.mk' (((homEquiv f g _) (𝟙 _)).homotopy.h ≫ v)
      (by rw [Homotopy.h₀_assoc, homEquiv_apply_value, Category.id_comp,
        Category.assoc, hf, Category.assoc])
      (by rw [Homotopy.h₁_assoc, homEquiv_apply_value, Category.id_comp,
        Category.assoc, hg, Category.assoc])⟩

variable (hf : f ≫ v = u ≫ f') (hg : g ≫ v = u ≫ g')

@[reassoc (attr := simp)]
lemma map_parameter :
    map u v hf hg ≫ parameter f' g' = parameter f g ≫ u := by
  rw [map, homEquiv_symm_parameter]

@[reassoc (attr := simp)]
lemma map_path :
    map u v hf hg ≫ path f' g' = path f g ≫ (ihom Δ[1]).map v := by
  apply uncurry_injective
  rw [map, homEquiv_symm_path, uncurry_curry, uncurry_natural_right]
  simp

@[simp]
lemma map_id (f g : A ⟶ X) :
    map (f := f) (g := g) (f' := f) (g' := g) (𝟙 A) (𝟙 X) (by simp) (by simp) = 𝟙 _ := by
  apply hom_ext <;> simp

@[reassoc]
lemma map_comp {C Z : SSet.{u}} {f'' g'' : C ⟶ Z} (u' : B ⟶ C) (v' : Y ⟶ Z)
    (hf' : f' ≫ v' = u' ≫ f'') (hg' : g' ≫ v' = u' ≫ g'') :
    map u v hf hg ≫ map u' v' hf' hg' =
      map (f := f) (g := g) (f' := f'') (g' := g'') (u ≫ u') (v ≫ v')
        (by rw [← Category.assoc, hf, Category.assoc, hf', Category.assoc])
        (by rw [← Category.assoc, hg, Category.assoc, hg', Category.assoc]) := by
  apply hom_ext <;> simp

/-- The homotopy in a family is pushed forward by postcomposition. -/
lemma homEquiv_map_homotopy (a : P ⟶ pathEqualizer f g) :
    (homEquiv f' g' P (a ≫ map u v hf hg)).homotopy.h =
      (homEquiv f g P a).homotopy.h ≫ v := by
  rw [homEquiv_apply_homotopy, homEquiv_apply_homotopy, Category.assoc, map_path,
    ← Category.assoc a, uncurry_natural_right, Category.assoc]

end pathEqualizer

end SSet
