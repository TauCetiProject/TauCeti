/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Instances
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Factorization

/-!
# Families equipped with a path between two specified values

For maps `f g : A ⟶ X` consider the space of points of `A` equipped with a path
from their image under `f` to their image under `g`. A map from a simplicial set
`P` into this space consists of a map `P ⟶ A` and a homotopy between its two
composites. This construction records compatibility up to homotopy in diagrams
where the two maps themselves depend on the parameter.

For Kan complexes the paths are invertible up to homotopy. For general quasicategories
the interval `Δ[1]` represents arbitrary arrows, so the same simplicial construction
gives a lax equalizer.

* `homotopyEqualizer` pulls back the endpoint map of the path object of `X`.
* `homotopyEqualizer.homEquiv` identifies maps into it with families of homotopies.
* `homotopyEqualizer.homEquiv_comp` and `homotopyEqualizer.homEquiv_map` express naturality
  under reparametrization and commuting maps of pairs.
* `homotopyEqualizer.fibration_parameter` makes the projection to `A` a Kan fibration
  when `X` is Kan.
-/

public section

open CategoryTheory BraidedCategory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Limits
  HomotopicalAlgebra Simplicial

universe u

namespace SSet

open modelCategoryQuillen

variable {A X P : SSet.{u}} (f g : A ⟶ X)

/-- The map `A ⟶ (ihom ∂Δ[1]).obj X` whose boundary diagram at `a` takes
vertex `0` to `f a` and vertex `1` to `g a`. -/
noncomputable def pathEndpoints : A ⟶ (ihom (∂Δ[1] : SSet.{u})).obj X :=
  curry ((β_ _ _).hom ≫ uncurry (boundary.descOne ((ihomObj₀Equiv _ _).symm f)
    ((ihomObj₀Equiv _ _).symm g)))

/-- The inclusion `boundary.ι i` picks the vertex opposite `i`, so the zeroth
face evaluates to `g` and the first face to `f`. -/
lemma pathEndpoints_face (i : Fin 2) :
    boundary.ι i ▷ A ≫ uncurry (pathEndpoints f g) = snd _ _ ≫ ![g, f] i := by
  rw [pathEndpoints, uncurry_curry, braiding_naturality_left_assoc, ← uncurry_natural_left,
    boundary.ι_descOne]
  fin_cases i <;> simp [const_ihomObj₀Equiv_symm]

/-- On a vertex the endpoint diagram selects its images under the two functors, in order. -/
lemma pathEndpoints_app_obj₀ (a : A _⦋0⦌) :
    (pathEndpoints f g).app _ a =
      (ihomObj₀Equiv _ X).symm (boundary.descOne (f.app _ a) (g.app _ a)) := by
  apply yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_comp, yonedaEquiv_symm_zero, yonedaEquiv_symm_ihomObj₀Equiv_symm,
    eq_curry_iff, uncurry_natural_left]
  apply boundary.hom_ext_whiskerRight
  intro i
  rw [← whisker_exchange_assoc, pathEndpoints_face, whiskerRight_fst_assoc, boundary.ι_descOne]
  fin_cases i <;> simp

/-- Points with a path from their first image to their second image. -/
noncomputable def homotopyEqualizer : SSet.{u} :=
  pullback (pathEndpoints f g) ((pre ∂Δ[1].ι).app X)

namespace homotopyEqualizer

/-- Project to the parameter determining the two endpoints. -/
noncomputable def parameter : homotopyEqualizer f g ⟶ A :=
  pullback.fst (pathEndpoints f g) ((pre ∂Δ[1].ι).app X)

/-- Project to the path. -/
noncomputable def path : homotopyEqualizer f g ⟶ (ihom Δ[1]).obj X :=
  pullback.snd (pathEndpoints f g) ((pre ∂Δ[1].ι).app X)

/-- For Kan `X`, the projection to the parameter is a Kan fibration by base change
of the restriction fibration `(pre ∂Δ[1].ι).app X`. -/
instance fibration_parameter [KanComplex X] : Fibration (parameter f g) :=
  inferInstanceAs (Fibration (pullback.fst (pathEndpoints f g) ((pre ∂Δ[1].ι).app X)))

instance kanComplex [KanComplex A] [KanComplex X] : KanComplex (homotopyEqualizer f g) :=
  isFibrant_of_fibration (parameter f g)

@[reassoc]
lemma condition :
    parameter f g ≫ pathEndpoints f g = path f g ≫ (pre ∂Δ[1].ι).app X :=
  pullback.condition

/-- The path and parameter exhibit the homotopy equalizer as the pullback of restriction
to the two endpoints. -/
theorem isPullback : IsPullback (path f g) (parameter f g) ((pre ∂Δ[1].ι).app X)
    (pathEndpoints f g) :=
  (IsPullback.of_hasPullback (pathEndpoints f g) ((pre ∂Δ[1].ι).app X)).flip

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

/-- A map into the homotopy equalizer is determined by the parameter and path. -/
@[ext]
lemma hom_ext {a b : P ⟶ homotopyEqualizer f g}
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

section

variable {f g} {P' : SSet.{u}}

/-- Restrict a family along a map of parameter spaces. -/
noncomputable def Family.precomp (a : Family f g P) (i : P' ⟶ P) : Family f g P' where
  value := i ≫ a.value
  homotopy := Homotopy.mk' (a.homotopy.precomp i).h
    (by rw [Homotopy.h₀, Category.assoc]) (by rw [Homotopy.h₁, Category.assoc])

@[simp]
lemma Family.precomp_value (a : Family f g P) (i : P' ⟶ P) :
    (a.precomp i).value = i ≫ a.value :=
  (rfl)

@[simp]
lemma Family.precomp_homotopy_h (a : Family f g P) (i : P' ⟶ P) :
    (a.precomp i).homotopy.h = i ▷ Δ[1] ≫ a.homotopy.h := by
  simp only [precomp, Homotopy.mk'_h, Homotopy.precomp_h]

end

private lemma toFamily_face (a : P ⟶ homotopyEqualizer f g) (i : Fin 2) :
    stdSimplex.δ i ▷ P ≫ uncurry (a ≫ path f g) =
      snd _ _ ≫ (a ≫ parameter f g) ≫ ![g, f] i :=
  (condition_iff f g (a ≫ parameter f g) (a ≫ path f g)).1
    (by simp only [Category.assoc, condition]) i

private noncomputable def toFamily (a : P ⟶ homotopyEqualizer f g) : Family f g P where
  value := a ≫ parameter f g
  homotopy := Homotopy.mk' ((β_ _ _).hom ≫ uncurry (a ≫ path f g))
    (by rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one,
          Category.assoc, braiding_naturality_right_assoc, toFamily_face]
        simp)
    (by rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero,
          Category.assoc, braiding_naturality_right_assoc, toFamily_face]
        simp)

@[simp]
private lemma toFamily_value (a : P ⟶ homotopyEqualizer f g) :
    (toFamily f g a).value = a ≫ parameter f g :=
  (rfl)

@[simp]
private lemma toFamily_homotopy_h (a : P ⟶ homotopyEqualizer f g) :
    (toFamily f g a).homotopy.h = (β_ _ _).hom ≫ uncurry (a ≫ path f g) := by
  simp only [toFamily, Homotopy.mk'_h]

private noncomputable def lift (a : Family f g P) : P ⟶ homotopyEqualizer f g :=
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

/-- Maps `P ⟶ homotopyEqualizer f g` correspond to a map `a : P ⟶ A` together with
a simplicial homotopy from `a ≫ f` to `a ≫ g`. -/
noncomputable def homEquiv (P : SSet.{u}) :
    (P ⟶ homotopyEqualizer f g) ≃ Family f g P where
  toFun := toFamily f g
  invFun := lift f g
  left_inv a := by
    apply hom_ext <;> simp
  right_inv a := by
    apply Family.ext <;> simp

@[simp]
lemma homEquiv_apply_value (a : P ⟶ homotopyEqualizer f g) :
    (homEquiv f g P a).value = a ≫ parameter f g :=
  toFamily_value f g a

@[simp]
lemma homEquiv_apply_homotopy_h (a : P ⟶ homotopyEqualizer f g) :
    (homEquiv f g P a).homotopy.h = (β_ _ _).hom ≫ uncurry (a ≫ path f g) :=
  toFamily_homotopy_h f g a

@[reassoc (attr := simp)]
lemma homEquiv_symm_parameter (a : Family f g P) :
    (homEquiv f g P).symm a ≫ parameter f g = a.value :=
  lift_parameter f g a

@[reassoc (attr := simp)]
lemma homEquiv_symm_path (a : Family f g P) :
    (homEquiv f g P).symm a ≫ path f g = curry ((β_ _ _).hom ≫ a.homotopy.h) :=
  lift_path f g a

/-- Precomposing a map into the homotopy equalizer restricts the entire family. -/
lemma homEquiv_comp {P' : SSet.{u}} (i : P' ⟶ P) (a : P ⟶ homotopyEqualizer f g) :
    homEquiv f g P' (i ≫ a) = (homEquiv f g P a).precomp i := by
  apply Family.ext
  · simp
  · rw [Family.precomp_homotopy_h, homEquiv_apply_homotopy_h, homEquiv_apply_homotopy_h,
      Category.assoc, uncurry_natural_left, braiding_naturality_left_assoc]

/-- Pulling a homotopy back restricts it in its parameter direction. -/
lemma homEquiv_comp_homotopy_h {P' : SSet.{u}} (i : P' ⟶ P) (a : P ⟶ homotopyEqualizer f g) :
    (homEquiv f g P' (i ≫ a)).homotopy.h = i ▷ Δ[1] ≫ (homEquiv f g P a).homotopy.h := by
  rw [homEquiv_comp, Family.precomp_homotopy_h]

variable {f g} {B Y : SSet.{u}} {f' g' : B ⟶ Y}
  (u : A ⟶ B) (v : X ⟶ Y)

/-- A commuting map of pairs sends the parameter along `u` and the homotopy along `v`. -/
noncomputable def Family.map (a : Family f g P) (u : A ⟶ B) (v : X ⟶ Y)
    (hf : f ≫ v = u ≫ f') (hg : g ≫ v = u ≫ g') : Family f' g' P where
  value := a.value ≫ u
  homotopy := Homotopy.mk' (a.homotopy.postcomp v).h
    (by rw [Homotopy.h₀, Category.assoc, hf, Category.assoc])
    (by rw [Homotopy.h₁, Category.assoc, hg, Category.assoc])

variable (hf : f ≫ v = u ≫ f') (hg : g ≫ v = u ≫ g')

@[simp]
lemma Family.map_value (a : Family f g P) :
    (a.map u v hf hg).value = a.value ≫ u :=
  (rfl)

@[simp]
lemma Family.map_homotopy_h (a : Family f g P) :
    (a.map u v hf hg).homotopy.h = a.homotopy.h ≫ v := by
  simp only [map, Homotopy.mk'_h, Homotopy.postcomp_h]

/-- Send paths forward along a commuting map between pairs of morphisms. -/
noncomputable def map : homotopyEqualizer f g ⟶ homotopyEqualizer f' g' :=
  (homEquiv f' g' _).symm (((homEquiv f g _) (𝟙 _)).map u v hf hg)

@[reassoc (attr := simp)]
lemma map_parameter :
    map u v hf hg ≫ parameter f' g' = parameter f g ≫ u := by
  simp [map]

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

/-- The map on homotopy equalizers classifies the pushforward of the entire family. -/
lemma homEquiv_map (a : P ⟶ homotopyEqualizer f g) :
    homEquiv f' g' P (a ≫ map u v hf hg) = (homEquiv f g P a).map u v hf hg := by
  apply Family.ext
  · simp
  · rw [Family.map_homotopy_h, homEquiv_apply_homotopy_h, homEquiv_apply_homotopy_h,
      Category.assoc, map_path, ← Category.assoc a, uncurry_natural_right, Category.assoc]

/-- The homotopy in a family is pushed forward by postcomposition. -/
lemma homEquiv_map_homotopy_h (a : P ⟶ homotopyEqualizer f g) :
    (homEquiv f' g' P (a ≫ map u v hf hg)).homotopy.h =
      (homEquiv f g P a).homotopy.h ≫ v := by
  rw [homEquiv_map, Family.map_homotopy_h]

end homotopyEqualizer

end SSet
