/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex
public import TauCeti.CategoryTheory.Monoidal.Closed.Cartesian
public import TauCeti.CategoryTheory.Monoidal.Closed.Curry
public import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import TauCeti.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Simplices of internal homs and functors over a base

The `n`-simplices of the internal hom `K ⟶[SSet] X` of simplicial sets are the maps
`K ⊗ Δ[n] ⟶ X` (`SSet.ihomObjEquiv`), and its vertices are the maps `K ⟶ X`
(`SSet.ihomObj₀Equiv`); in particular `Fun(Δ[0], X) ≅ X` (`SSet.sHomObj₀Iso`). When `X` is a
quasicategory, `K ⟶[SSet] X` is the quasicategory `Fun(K, X)` of functors from `K` to `X`.

For a map `p : E ⟶ B` and a map `f : K ⟶ B`, the simplicial set `SSet.ihomOver p f` of functors
from `K` to `E` over `f` (written `Fun_B(K, E)`, or `Map_B(K, E)` by Lurie) is the fiber of
postcomposition with `p`, `K ⟶[SSet] E ⟶ K ⟶[SSet] B`, over the vertex `f`. Its `n`-simplices
are the maps `K ⊗ Δ[n] ⟶ E` lying over `f`, that is, whose composite with `p` is the projection
to `K` followed by `f`. Transformations between such functors thus lie over the identity of `f`.
For `K = B` and `f = 𝟙 B` this is the simplicial set `SSet.coherentSections p` of sections of
`p`, whose vertices are the sections of `p` in the ordinary sense.

When `p` is an inner fibration, `Fun_B(K, E)` is a quasicategory, and when `p` is a Kan fibration
it is a Kan complex. For `p = 𝟙 B` there is exactly one functor over `f`, and for the projection
`B ⊗ C ⟶ B` of a product the functors over `f` are the functors `K ⟶ C`.

## Main definitions

* `SSet.ihomObjEquiv`: the `n`-simplices of `K ⟶[SSet] X` are the maps `K ⊗ Δ[n] ⟶ X`.
* `SSet.ihomObj₀Equiv`: the vertices of `K ⟶[SSet] X` are the maps `K ⟶ X`.
* `SSet.sHom_eq_ihom`: the mapping simplicial set `sHom A B` of `SSet` is the internal hom
  `(ihom A).obj B`.
* `SSet.sHomObj₀Iso`: the function complex `Fun(Δ[0], X)` out of the point is isomorphic to `X`.
* `SSet.ihomOver p f`: the simplicial set `Fun_B(K, E)` of functors over `f`.
* `SSet.coherentSections p`: the simplicial set of sections of `p`.

## Main results

* `SSet.ihomObjPiEquiv`: the simplices of `Fun(K, ∏ᵢ G i)` are the families of simplices of the
  `Fun(K, G i)`.
* `SSet.ihomObj₀Equiv_ihomCurry_app`: the internal currying isomorphism
  `Fun(K ⊗ C, E) ≅ Fun(C, Fun(K, E))` acts on vertices by currying.
* `SSet.ihomOver.homEquiv`: maps `Z ⟶ Fun_B(K, E)` are the maps `K ⊗ Z ⟶ E` over `f`, and
  restriction `SSet.ihomOver.pre` along a map `L ⟶ K` restricts them (`homEquiv_comp_pre_coe`).
* `SSet.ihomOver.isPullback_pre`: restriction `SSet.ihomOver.pre` along `i : L ⟶ K` is a base
  change of the pullback-hom map of `i` and `p`, through `SSet.ihomOver.toPullbackObjObj`; hence
  it is an inner fibration when `i` is a monomorphism and `p` an inner fibration
  (`SSet.ihomOver.innerFibration_pre`).
* `SSet.ihomOver.objEquiv`: the `n`-simplices of `Fun_B(K, E)` are the maps `K ⊗ Δ[n] ⟶ E`
  over `f`.
* `SSet.ihomOver.obj₀Equiv`: the vertices of `Fun_B(K, E)` are the maps `K ⟶ E` over `f`.
* `SSet.coherentSections.map_map_edge_obj₀Equiv`: a section of `p` carries each edge of the base
  to an edge over it.
* `SSet.ihomOver.quasicategory`, `SSet.ihomOver.kanComplex`: `Fun_B(K, E)` is a quasicategory
  when `p` is an inner fibration, and a Kan complex when `p` is a Kan fibration.
* `SSet.ihomOver.isTerminalId`: over the identity of `B`, `Fun_B(K, B)` is terminal.
* `SSet.ihomOver.fstIso`: for the projection `B ⊗ C ⟶ B`, `Fun_B(K, B ⊗ C) ≅ Fun(K, C)`.

## References

* J. Lurie, *Higher Topos Theory*, Warning 1.2.2.2, Notation 1.2.7.2 and Corollary 3.3.3.2.

The quasicategory and Kan complex statements are deduced from the Mathlib results that
postcomposition `(ihom K).map p` with an inner (resp. Kan) fibration `p` is an inner (resp. Kan)
fibration, proved by Jack McKoen and Joël Riou in
`Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct` and
`Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct`.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Limits
  HomotopicalAlgebra Opposite SimplicialCategory Simplicial

namespace SSet

/-- The vertex classified by a composite global element is the image of the classified vertex. -/
@[simp]
lemma unitHomEquiv_comp {K L : SSet.{u}} (φ : 𝟙_ SSet ⟶ K) (ψ : K ⟶ L) :
    unitHomEquiv _ (φ ≫ ψ) = ψ.app _ (unitHomEquiv _ φ) :=
  (rfl)

section ihom

variable (K : SSet.{u}) {X Y Z : SSet.{u}}

/-- The `n`-simplices of the internal hom `K ⟶[SSet] X` are the maps `K ⊗ Δ[n] ⟶ X`: a simplex is
the uncurried form of the corresponding map `Δ[n] ⟶ (K ⟶[SSet] X)`. -/
def ihomObjEquiv (X : SSet.{u}) {n : ℕ} : ((ihom K).obj X) _⦋n⦌ ≃ (K ⊗ Δ[n] ⟶ X) :=
  yonedaEquiv.symm.trans ((ihom.adjunction K).homEquiv _ _).symm

lemma ihomObjEquiv_apply {n : ℕ} (x : ((ihom K).obj X) _⦋n⦌) :
    ihomObjEquiv K X x = uncurry (yonedaEquiv.symm x) :=
  (rfl)

lemma ihomObjEquiv_symm_apply {n : ℕ} (g : K ⊗ Δ[n] ⟶ X) :
    (ihomObjEquiv K X).symm g = yonedaEquiv (curry g) :=
  (rfl)

/-- Simplicial operators act on the simplices of `K ⟶[SSet] X` by precomposition. -/
@[simp]
lemma ihomObjEquiv_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : ((ihom K).obj X) _⦋n⦌) :
    ihomObjEquiv K X (((ihom K).obj X).map f.op x) =
      K ◁ stdSimplex.map f ≫ ihomObjEquiv K X x := by
  rw [ihomObjEquiv_apply, ihomObjEquiv_apply, ← yonedaEquiv_symm_naturality_left,
    uncurry_natural_left]

/-- Postcomposition with `g : X ⟶ Y` acts on the simplices of the internal homs by
postcomposition. -/
@[simp]
lemma ihomObjEquiv_ihom_map_app {n : ℕ} (g : X ⟶ Y) (x : ((ihom K).obj X) _⦋n⦌) :
    ihomObjEquiv K Y (((ihom K).map g).app _ x) = ihomObjEquiv K X x ≫ g := by
  rw [ihomObjEquiv_apply, ihomObjEquiv_apply, ← yonedaEquiv_symm_comp, uncurry_natural_right]

section Pi

variable {ι : Type*} {G : ι → SSet.{u}} [HasProduct G] {n : ℕ}

variable (G) in
/-- The simplices of the functor simplicial set `Fun(K, ∏ᵢ G i)` are the families of simplices of
the `Fun(K, G i)`. -/
noncomputable def ihomObjPiEquiv :
    ((ihom K).obj (∏ᶜ G)) _⦋n⦌ ≃ ∀ i, ((ihom K).obj (G i)) _⦋n⦌ where
  toFun s i := ((ihom K).map (Pi.π G i)).app _ s
  invFun s := (ihomObjEquiv K _).symm (Pi.lift fun i ↦ ihomObjEquiv K _ (s i))
  left_inv s := (ihomObjEquiv K _).injective (Pi.hom_ext _ _ fun i ↦ by simp)
  right_inv s := funext fun i ↦ (ihomObjEquiv K _).injective (by simp)

/-- The components of a simplex of `Fun(K, ∏ᵢ G i)` are its images under the projections. -/
@[simp]
lemma ihomObjPiEquiv_apply (s : ((ihom K).obj (∏ᶜ G)) _⦋n⦌) (i : ι) :
    ihomObjPiEquiv K G s i = ((ihom K).map (Pi.π G i)).app _ s :=
  (rfl)

/-- The simplex of `Fun(K, ∏ᵢ G i)` given by a family of simplices has that family as images under
the projections. -/
@[simp]
lemma ihom_map_π_app_ihomObjPiEquiv_symm (s : ∀ i, ((ihom K).obj (G i)) _⦋n⦌) (i : ι) :
    ((ihom K).map (Pi.π G i)).app _ ((ihomObjPiEquiv K G).symm s) = s i := by
  rw [← ihomObjPiEquiv_apply, Equiv.apply_symm_apply]

/-- Simplices of `Fun(K, ∏ᵢ G i)` agree when their images under the projections do. -/
lemma ihom_pi_ext {s t : ((ihom K).obj (∏ᶜ G)) _⦋n⦌}
    (h : ∀ i, ((ihom K).map (Pi.π G i)).app _ s = ((ihom K).map (Pi.π G i)).app _ t) : s = t :=
  (ihomObjPiEquiv K G).injective (funext h)

end Pi

/-- The vertices of the internal hom `K ⟶[SSet] X` are the maps `K ⟶ X`. -/
def ihomObj₀Equiv (X : SSet.{u}) : ((ihom K).obj X) _⦋0⦌ ≃ (K ⟶ X) :=
  (ihomObjEquiv K X).trans (fstStdSimplexZeroIso K).homFromEquiv

/-- The vertex of `K ⟶[SSet] X` given by a map `g : K ⟶ X` corresponds to the map
`K ⊗ Δ[0] ⟶ X` that projects to `K` and then applies `g`. -/
@[simp]
lemma ihomObjEquiv_ihomObj₀Equiv_symm (g : K ⟶ X) :
    ihomObjEquiv K X ((ihomObj₀Equiv K X).symm g) = fst K Δ[0] ≫ g := by
  simp [ihomObj₀Equiv]

/-- A vertex `x` of `K ⟶[SSet] X`, viewed as a map `K ⊗ Δ[0] ⟶ X`, factors through the projection
to `K` by the map `K ⟶ X` it corresponds to. -/
@[reassoc (attr := simp)]
lemma fst_comp_ihomObj₀Equiv (x : ((ihom K).obj X) _⦋0⦌) :
    fst K Δ[0] ≫ ihomObj₀Equiv K X x = ihomObjEquiv K X x := by
  rw [← ihomObjEquiv_ihomObj₀Equiv_symm, Equiv.symm_apply_apply]

/-- Postcomposition with `g : X ⟶ Y` acts on the vertices of the internal homs by
postcomposition. -/
@[simp]
lemma ihomObj₀Equiv_ihom_map_app (g : X ⟶ Y) (x : ((ihom K).obj X) _⦋0⦌) :
    ihomObj₀Equiv K Y (((ihom K).map g).app _ x) = ihomObj₀Equiv K X x ≫ g := by
  rw [← cancel_epi (fst K Δ[0]), fst_comp_ihomObj₀Equiv, fst_comp_ihomObj₀Equiv_assoc,
    ihomObjEquiv_ihom_map_app]

/-- The constant map at the vertex given by `g : K ⟶ X` is the curried form of the projection to
`K` followed by `g`. -/
lemma const_ihomObj₀Equiv_symm (g : K ⟶ X) :
    (const ((ihomObj₀Equiv K X).symm g) : Z ⟶ ((ihom K).obj X)) = curry (fst K Z ≫ g) := by
  rw [← comp_const (stdSimplex.isTerminalObj₀.from Z), ← yonedaEquiv_symm_zero, eq_curry_iff,
    uncurry_natural_left, ← ihomObjEquiv_apply, ihomObjEquiv_ihomObj₀Equiv_symm,
    whiskerLeft_fst_assoc]

end ihom

section MappingSpace

variable {X Z : SSet.{u}}

/-- The map corresponding to a vertex of `Fun(X, Z)` evaluates at that vertex. -/
lemma ihomObj₀Equiv_apply (v : ((ihom X).obj Z) _⦋0⦌) :
    ihomObj₀Equiv X Z v = lift (𝟙 X) (const v) ≫ (ihom.ev X).app Z := by
  obtain ⟨f, rfl⟩ := (ihomObj₀Equiv X Z).symm.surjective v
  rw [Equiv.apply_symm_apply, const_ihomObj₀Equiv_symm,
    ← Category.id_comp (curry (fst X X ≫ f)), lift_curry_ihom_ev_app, lift_fst_assoc,
    Category.id_comp]

/-- The map `𝟙_ SSet ⟶ K` given by a vertex `x` of `K` is the constant map at `x`. This holds by
definition: both send every simplex to the corresponding degeneracy of `x`. -/
lemma unitHomEquiv_symm_apply {K : SSet.{u}} (x : K _⦋0⦌) : (unitHomEquiv K).symm x = const x :=
  rfl

/-- The map corresponding to the vertex of `Fun(X, Z)` given by `φ : 𝟙_ SSet ⟶ Fun(X, Z)` is the
uncurried form `MonoidalClosed.uncurry' φ` of `φ`. -/
lemma ihomObj₀Equiv_unitHomEquiv (φ : 𝟙_ SSet ⟶ (ihom X).obj Z) :
    ihomObj₀Equiv X Z (unitHomEquiv _ φ) = MonoidalClosed.uncurry' φ := by
  have h : toUnit X ≫ φ = const (unitHomEquiv _ φ) := by
    rw [← comp_const (toUnit X), ← unitHomEquiv_symm_apply, Equiv.symm_apply_apply]
  have hρ : lift (𝟙 X) (toUnit X) = (ρ_ X).inv := by ext <;> simp
  rw [ihomObj₀Equiv_apply, ← h, MonoidalClosed.uncurry', uncurry_eq, ← lift_whiskerLeft, hρ,
    Category.assoc]

/-- The vertex of `Fun(X, Z)` corresponding to a map `g : X ⟶ Z` is the vertex given by the global
element `MonoidalClosed.curry' g`. -/
lemma ihomObj₀Equiv_symm_eq_unitHomEquiv (g : X ⟶ Z) :
    (ihomObj₀Equiv X Z).symm g = unitHomEquiv _ (curry' g) :=
  (Equiv.symm_apply_eq _).2 (by rw [ihomObj₀Equiv_unitHomEquiv, uncurry'_curry'])

/-- The map corresponding to the image of a vertex `y` under `b : Y ⟶ Fun(X, Z)` is the
restriction of the uncurried form of `b` to `X ⊗ {y}`. -/
lemma ihomObj₀Equiv_app {Y : SSet.{u}} (b : Y ⟶ (ihom X).obj Z) (y : Y _⦋0⦌) :
    ihomObj₀Equiv X Z (b.app _ y) = lift (𝟙 X) (const y) ≫ uncurry b := by
  rw [ihomObj₀Equiv_apply, uncurry_eq, lift_whiskerLeft_assoc, const_comp]

/-- Evaluating a family of maps at two vertices agrees with evaluating its
uncurried map at the corresponding pair of vertices. -/
@[simp]
lemma ihomObj₀Equiv_app_vertex {Y : SSet.{u}} (b : Y ⟶ (ihom X).obj Z)
    (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (ihomObj₀Equiv X Z (b.app _ y)).app _ x = (uncurry b).app _ (x, y) := by
  rw [ihomObj₀Equiv_app, NatTrans.comp_app, ConcreteCategory.comp_apply]
  -- The cartesian pairing evaluates componentwise on vertices.
  change (uncurry b).app _ (x, (const y : X ⟶ Y).app _ x) = _
  simp

/-- The internal currying isomorphism `Fun(K ⊗ C, E) ≅ Fun(C, Fun(K, E))` sends the vertex given by
a map `g : K ⊗ C ⟶ E` to the vertex given by its curried form. -/
lemma ihomObj₀Equiv_ihomCurry_app (K : SSet.{u}) {C E : SSet.{u}}
    (v : ((ihom (K ⊗ C)).obj E) _⦋0⦌) :
    ihomObj₀Equiv C ((ihom K).obj E) ((ihomCurry K C E).app _ v) =
      curry (ihomObj₀Equiv (K ⊗ C) E v) := by
  obtain ⟨g, rfl⟩ := (ihomObj₀Equiv _ E).symm.surjective v
  -- Write both vertices as points `𝟙_ SSet ⟶ _` and compare the maps they correspond to.
  rw [Equiv.apply_symm_apply, ihomObj₀Equiv_symm_eq_unitHomEquiv, ← unitHomEquiv_comp,
    ihomObj₀Equiv_unitHomEquiv]
  apply uncurry_injective
  -- Uncurrying twice after `ihomCurryIso` undoes the associator, leaving the goal
  -- `K ◁ (ρ_ C).inv ≫ (α_ K C (𝟙_ SSet)).inv ≫ uncurry (curry' g) = g`.
  rw [uncurry_curry, uncurry', uncurry_natural_left, ← ihomCurryIso_hom,
    uncurry_uncurry_comp_ihomCurryIso_hom]
  simp [curry']

/-- The vertex of `Fun(X, Z)` corresponding to a map `f : X ⟶ Z` is adjoint to
`X ⊗ Δ[0] ⟶ X ⟶ Z`. -/
lemma yonedaEquiv_symm_ihomObj₀Equiv_symm (f : X ⟶ Z) :
    yonedaEquiv.symm ((ihomObj₀Equiv X Z).symm f) = curry (fst X Δ[0] ≫ f) := by
  rw [← ihomObjEquiv_ihomObj₀Equiv_symm, ihomObjEquiv_apply, curry_uncurry]

/-- Precomposition `Fun(Y, Z) ⟶ Fun(X, Z)` with `f : X ⟶ Y` acts on vertices by precomposition. -/
@[simp]
lemma pre_app_app_ihomObj₀Equiv_symm {Y : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((pre f).app Z).app _ ((ihomObj₀Equiv Y Z).symm g) = (ihomObj₀Equiv X Z).symm (f ≫ g) := by
  apply yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_comp, yonedaEquiv_symm_ihomObj₀Equiv_symm,
    yonedaEquiv_symm_ihomObj₀Equiv_symm, curry_pre_app, whiskerRight_fst_assoc]

/-- Internal precomposition `Fun(X, Y) ⟶ Fun(Fun(Y, Z), Fun(X, Z))`, adjoint to the braided
composition, sends the vertex corresponding to `f : X ⟶ Y` to the vertex corresponding to the
precomposition map `(pre f).app Z`. -/
lemma curry_braiding_comp_app_ihomObj₀Equiv_symm {Y : SSet.{u}} (f : X ⟶ Y) :
    (curry ((β_ _ _).hom ≫ MonoidalClosed.comp X Y Z)).app _ ((ihomObj₀Equiv X Y).symm f) =
      (ihomObj₀Equiv _ _).symm ((pre f).app Z) := by
  rw [ihomObj₀Equiv_symm_eq_unitHomEquiv, ihomObj₀Equiv_symm_eq_unitHomEquiv, ← unitHomEquiv_comp,
    curry'_comp_curry_braiding_comp]

/-- Internal precomposition evaluated at any vertex is precomposition by its corresponding
map of simplicial sets. -/
lemma curry_braiding_comp_app {Y : SSet.{u}} (v : ((ihom X).obj Y) _⦋0⦌) :
    (curry ((β_ _ _).hom ≫ MonoidalClosed.comp X Y Z)).app _ v =
      (ihomObj₀Equiv _ _).symm ((pre (ihomObj₀Equiv X Y v)).app Z) := by
  rw [← (ihomObj₀Equiv X Y).symm_apply_apply v,
    curry_braiding_comp_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply]

/-- Internal postcomposition `Fun(Y, Z) ⟶ Fun(Fun(X, Y), Fun(X, Z))` sends the vertex corresponding
to `f : Y ⟶ Z` to the vertex corresponding to the postcomposition map `(ihom X).map f`. -/
lemma curry_comp_app_ihomObj₀Equiv_symm {Y : SSet.{u}} (f : Y ⟶ Z) :
    (curry (MonoidalClosed.comp X Y Z)).app _ ((ihomObj₀Equiv Y Z).symm f) =
      (ihomObj₀Equiv _ _).symm ((ihom X).map f) := by
  rw [ihomObj₀Equiv_symm_eq_unitHomEquiv, ihomObj₀Equiv_symm_eq_unitHomEquiv, ← unitHomEquiv_comp,
    curry'_comp_curry_comp]

/-- Restricting the homotopy defined by a `1`-simplex `s` of `Fun(X, Z)` to an end of the cylinder
gives the map corresponding to the matching face of `s`. -/
lemma whiskerLeft_δ_uncurry_yonedaEquiv_symm (s : ((ihom X).obj Z) _⦋1⦌) (i : Fin 2) :
    X ◁ stdSimplex.δ i ≫ uncurry (yonedaEquiv.symm s) =
      fst X Δ[0] ≫ ihomObj₀Equiv X Z (((ihom X).obj Z).δ i s) := by
  rw [← uncurry_natural_left, stdSimplex.δ_comp_yonedaEquiv_symm,
    ← (ihomObj₀Equiv X Z).symm_apply_apply (((ihom X).obj Z).δ i s),
    yonedaEquiv_symm_ihomObj₀Equiv_symm, uncurry_curry, Equiv.apply_symm_apply]

/-- A face of the `1`-simplex of `Fun(X, Z)` defined by a map `h : X ⊗ Δ[1] ⟶ Z` is adjoint to
the restriction of `h` along the matching face of `Δ[1]`. -/
lemma yonedaEquiv_symm_δ_yonedaEquiv_curry (h : X ⊗ Δ[1] ⟶ Z) (i : Fin 2) :
    yonedaEquiv.symm (((ihom X).obj Z).δ i (yonedaEquiv (curry h))) =
      curry (X ◁ stdSimplex.δ i ≫ h) := by
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, curry_natural_left]

/-- Restricting a constant family of maps to a face gives the constant family over that face. -/
lemma δ_yonedaEquiv_curry_snd_comp_yonedaEquiv_symm (K : SSet.{u}) {n : ℕ}
    (t : Z _⦋n + 1⦌) (i : Fin (n + 2)) :
    ((ihom K).obj Z).δ i (yonedaEquiv (curry (snd K Δ[n + 1] ≫ yonedaEquiv.symm t))) =
      yonedaEquiv (curry (snd K Δ[n] ≫ yonedaEquiv.symm (Z.δ i t))) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← curry_natural_left, whiskerLeft_snd_assoc,
    stdSimplex.δ_comp_yonedaEquiv_symm]

/-- The mapping simplicial set `sHom A B` of `SSet` is the internal hom `(ihom A).obj B`. -/
lemma sHom_eq_ihom (A B : SSet.{u}) : sHom A B = (ihom A).obj B :=
  (rfl)

/-- The function complex `Fun(Δ[0], X)` out of the point is isomorphic to `X`, obtained by
transporting `Δ[0] ≅ 𝟙_ SSet` along `MonoidalClosed.internalHom` into `MonoidalClosed.unitIsoSelf`.
Its forward direction evaluates at the unique simplex of `Δ[0]` (`sHomObj₀Iso_hom_app`) and its
inverse curries the second projection (`sHomObj₀Iso_inv_app_app`). -/
def sHomObj₀Iso (X : SSet.{u}) : sHom (Δ[0] : SSet.{u}) X ≅ X :=
  (internalHom.mapIso
    (stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit).op.symm).app X ≪≫
    unitIsoSelf X

/-- Evaluating the inverse of `sHomObj₀Iso` on an `m`-simplex `x` of `X` acts along `φ : m ⟶ k` by
`X.map φ x`, ignoring the `Δ[0]` factor. -/
@[simp]
lemma sHomObj₀Iso_inv_app_app (X : SSet.{u}) {m k : SimplexCategoryᵒᵖ} (x : X.obj m) (φ : m ⟶ k)
    (u₀ : (Δ[0] : SSet.{u}).obj k) :
    ((sHomObj₀Iso X).inv.app m x).app k φ u₀ = X.map φ x := by
  have hinv : (sHomObj₀Iso X).inv = curry (snd (Δ[0] : SSet.{u}) X) := by
    -- Unfolding the composite isomorphism `sHomObj₀Iso` gives `(unitIsoSelf X).inv` followed by
    -- precomposition `(pre u.hom).app X` along `u : Δ[0] ≅ 𝟙_ SSet` (`rw [Iso.trans_inv]` cannot
    -- match directly because `sHom`, `internalHom.obj`, and `ihom` only agree at default
    -- transparency).
    have h₁ : (unitIsoSelf X).inv ≫
        (pre (stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit).hom).app X =
        curry (snd (Δ[0] : SSet.{u}) X) := by
      apply uncurry_injective
      rw [uncurry_pre_app, uncurry_curry, uncurry_eq]
      have hunit : 𝟙_ SSet.{u} ◁ (unitIsoSelf X).inv ≫ (ihom.ev (𝟙_ SSet.{u})).app X =
          (λ_ X).hom :=
        (conjugateEquiv_counit (Adjunction.id (C := SSet.{u}))
          (ihom.adjunction (𝟙_ SSet.{u})) (leftUnitorNatIso SSet.{u}).hom X).trans
          (Category.comp_id _)
      rw [hunit, leftUnitor_hom, whiskerRight_snd]
    exact h₁
  rw [hinv]
  -- In `SSet`, `curry` (`FunctorToTypes.adj`) evaluates `snd Δ[0] X` on `(u₀, X.map φ x)`.
  rfl

/-- Evaluating `sHomObj₀Iso` on an `m`-simplex of `Fun(Δ[0], X)` evaluates it at the identity of
`m` and the unique `m`-simplex of `Δ[0]`. -/
@[simp]
lemma sHomObj₀Iso_hom_app (X : SSet.{u}) (m : SimplexCategoryᵒᵖ)
    (s : (sHom (Δ[0] : SSet.{u}) X).obj m) :
    (sHomObj₀Iso X).hom.app m s = s.app m (𝟙 m) (stdSimplex.const 0 0 m) := by
  obtain ⟨x, rfl⟩ := ((sHomObj₀Iso X).app m).toEquiv.symm.surjective s
  simp [sHomObj₀Iso_inv_app_app]

/-- On vertices, `sHomObj₀Iso` evaluates a map `Δ[0] ⟶ X` at the unique vertex of `Δ[0]`. -/
lemma sHomObj₀Iso_hom_app_zero (X : SSet.{u}) (v : (sHom (Δ[0] : SSet.{u}) X) _⦋0⦌) :
    (sHomObj₀Iso X).hom.app (op ⦋0⦌) v = yonedaEquiv ((homEquiv' Δ[0] X).symm v) := by
  obtain ⟨f, rfl⟩ := (homEquiv' (Δ[0] : SSet.{u}) X).surjective v
  rw [Equiv.symm_apply_apply]
  exact (sHomObj₀Iso_hom_app X (op ⦋0⦌) (homEquiv' Δ[0] X f)).trans
    (congrArg (f.app (op ⦋0⦌)) (stdSimplex.objEquiv.injective (by ext; simp)))

/-- On vertices, the inverse of `sHomObj₀Iso` sends a vertex `x` of `X` to the map `Δ[0] ⟶ X`
picking out `x`. -/
lemma sHomObj₀Iso_inv_app_zero (X : SSet.{u}) (x : X _⦋0⦌) :
    (sHomObj₀Iso X).inv.app (op ⦋0⦌) x = homEquiv' Δ[0] X (yonedaEquiv.symm x) := by
  apply ((sHomObj₀Iso X).app (op ⦋0⦌)).toEquiv.injective
  simp only [Iso.toEquiv_fun, Iso.app_hom, Iso.inv_hom_id_app_apply, sHomObj₀Iso_hom_app_zero,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- The function complex `Fun(Δ[0], X)` out of the point is connected when `X` is connected. -/
instance (X : SSet.{u}) [X.IsConnected] : (sHom (Δ[0] : SSet.{u}) X).IsConnected := by
  rw [isConnected_iff_nonempty_unique]
  exact ⟨(Equiv.uniqueCongr (π₀Functor.mapIso (sHomObj₀Iso X)).toEquiv).invFun
    ((isConnected_iff_nonempty_unique X).1 inferInstance).some⟩

end MappingSpace

section ihomOver

open modelCategoryQuillen

variable {K E B : SSet.{u}} (p : E ⟶ B) (f : K ⟶ B)

/-- The simplicial set `Fun_B(K, E)` of functors from `K` to `E` over `f : K ⟶ B`, for a map
`p : E ⟶ B`: the fiber over the vertex `f` of the postcomposition map
`(K ⟶[SSet] E) ⟶ (K ⟶[SSet] B)` with `p`. Its `n`-simplices are the maps `K ⊗ Δ[n] ⟶ E` whose
composite with `p` is the projection to `K` followed by `f` (`SSet.ihomOver.objEquiv`). -/
def ihomOver : ((ihom K).obj E).Subcomplex :=
  fiber ((ihom K).map p) ((ihomObj₀Equiv K B).symm f)

/-- The relative mapping object is the fibre of postcomposition over the given diagram. -/
lemma ihomOver_eq_fiber :
    ihomOver p f = fiber ((ihom K).map p) ((ihomObj₀Equiv K B).symm f) :=
  (rfl)

/-- The simplicial set of sections of `p : E ⟶ B`: the functors from `B` to `E` over the identity
of `B`. Its vertices are the sections of `p`, and its `n`-simplices are the maps
`B ⊗ Δ[n] ⟶ E` over the projection to `B`. -/
abbrev coherentSections : ((ihom B).obj E).Subcomplex :=
  ihomOver p (𝟙 B)

variable {p f}

/-- A map `g : Z ⟶ (K ⟶[SSet] E)` lands in `Fun_B(K, E)` exactly when its uncurried form
`K ⊗ Z ⟶ E` lies over `f`. -/
lemma range_le_ihomOver_iff {Z : SSet.{u}} (g : Z ⟶ (ihom K).obj E) :
    Subcomplex.range g ≤ ihomOver p f ↔ uncurry g ≫ p = fst K Z ≫ f := by
  rw [ihomOver, range_le_fiber_iff, const_ihomObj₀Equiv_symm, eq_curry_iff, uncurry_natural_right]

/-- An `n`-simplex of `K ⟶[SSet] E` lies in `Fun_B(K, E)` exactly when the corresponding map
`K ⊗ Δ[n] ⟶ E` lies over `f`. -/
@[simp]
lemma mem_ihomOver_iff {n : ℕ} (σ : ((ihom K).obj E) _⦋n⦌) :
    σ ∈ (ihomOver p f).obj _ ↔ ihomObjEquiv K E σ ≫ p = fst K Δ[n] ≫ f := by
  have := range_le_ihomOver_iff (p := p) (f := f) (yonedaEquiv.symm σ)
  rwa [Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply, Subcomplex.ofSimplex_le_iff,
    ← ihomObjEquiv_apply] at this

/-- A vertex of `K ⟶[SSet] E` lies in `Fun_B(K, E)` exactly when the corresponding map `K ⟶ E`
lies over `f`. -/
lemma mem_ihomOver_obj₀_iff (σ : ((ihom K).obj E) _⦋0⦌) :
    σ ∈ (ihomOver p f).obj _ ↔ ihomObj₀Equiv K E σ ≫ p = f := by
  rw [mem_ihomOver_iff, ← fst_comp_ihomObj₀Equiv, Category.assoc, cancel_epi]

namespace ihomOver

/-- **The universal property of `Fun_B(K, E)`**: maps `Z ⟶ Fun_B(K, E)` are the maps
`K ⊗ Z ⟶ E` over `f`, through uncurrying. -/
def homEquiv {Z : SSet.{u}} :
    (Z ⟶ ihomOver p f) ≃ {g : K ⊗ Z ⟶ E // g ≫ p = fst K Z ≫ f} where
  toFun φ := ⟨uncurry (φ ≫ (ihomOver p f).ι), (range_le_ihomOver_iff _).1
    (by rintro _ _ ⟨z, rfl⟩; exact (φ.app _ z).property)⟩
  invFun g := Subcomplex.lift (curry g.val)
    ((range_le_ihomOver_iff _).2 (by rw [uncurry_curry]; exact g.property))
  left_inv φ := (cancel_mono (ihomOver p f).ι).1 (by simp)
  right_inv g := Subtype.ext (by simp)

lemma homEquiv_apply_coe {Z : SSet.{u}} (φ : Z ⟶ ihomOver p f) :
    (homEquiv φ).val = uncurry (φ ≫ (ihomOver p f).ι) :=
  (rfl)

@[reassoc (attr := simp)]
lemma homEquiv_symm_apply_ι {Z : SSet.{u}} (g : {g : K ⊗ Z ⟶ E // g ≫ p = fst K Z ≫ f}) :
    homEquiv.symm g ≫ (ihomOver p f).ι = curry g.val :=
  (rfl)

/-- The universal property is natural in the source. -/
@[simp]
lemma homEquiv_comp_coe {Z Z' : SSet.{u}} (h : Z' ⟶ Z) (φ : Z ⟶ ihomOver p f) :
    (homEquiv (h ≫ φ)).val = K ◁ h ≫ (homEquiv φ).val := by
  rw [homEquiv_apply_coe, homEquiv_apply_coe, Category.assoc, uncurry_natural_left]

/-- Restriction `Fun_B(K, E) ⟶ Fun_B(L, E)` of functors over `f` along a map `i : L ⟶ K`, to
functors over `i ≫ f`. -/
noncomputable def pre {L : SSet.{u}} (i : L ⟶ K) :
    (ihomOver p f : SSet) ⟶ ihomOver p (i ≫ f) :=
  Subcomplex.lift ((ihomOver p f).ι ≫ (MonoidalClosed.pre i).app E) (by
    rw [range_le_ihomOver_iff, uncurry_pre_app, Category.assoc,
      (range_le_ihomOver_iff (p := p) (f := f) (ihomOver p f).ι).1 (by simp),
      whiskerRight_fst_assoc])

@[reassoc (attr := simp)]
lemma pre_ι {L : SSet.{u}} (i : L ⟶ K) :
    pre i ≫ (ihomOver p (i ≫ f)).ι = (ihomOver p f).ι ≫ (MonoidalClosed.pre i).app E :=
  (rfl)

/-- Under the universal property, restriction along `i : L ⟶ K` restricts a map `K ⊗ Z ⟶ E`
along `i ▷ Z`. -/
lemma homEquiv_comp_pre_coe {Z L : SSet.{u}} (φ : Z ⟶ ihomOver p f) (i : L ⟶ K) :
    (homEquiv (φ ≫ pre i)).val = i ▷ Z ≫ (homEquiv φ).val := by
  rw [homEquiv_apply_coe, homEquiv_apply_coe, Category.assoc, pre_ι, ← Category.assoc,
    uncurry_pre_app]

/-- The map from `Fun_B(L, E)` over `i ≫ f` to the pullback `sq.pt` of `Fun(L, E)` and
`Fun(K, B)` over `Fun(L, B)` pairing the inclusion into `Fun(L, E)` with the constant map at the
vertex `f` of `Fun(K, B)`. -/
noncomputable def toPullbackObjObj {L : SSet.{u}} {i : L ⟶ K}
    (sq : MonoidalClosed.internalHom.PullbackObjObj i p) :
    (ihomOver p (i ≫ f) : SSet) ⟶ sq.pt :=
  sq.isPullback.lift (ihomOver p (i ≫ f)).ι (const ((ihomObj₀Equiv K B).symm f)) (by
    -- The square, with the bifunctor `internalHom` presented through `ihom` and `pre`.
    have h : (ihomOver p (i ≫ f)).ι ≫ (ihom L).map p =
        const ((ihomObj₀Equiv K B).symm f) ≫ (MonoidalClosed.pre i).app B := by
      rw [const_comp, pre_app_app_ihomObj₀Equiv_symm]
      exact fiber.ι_comp _ _
    exact h)

@[reassoc (attr := simp)]
lemma toPullbackObjObj_fst {L : SSet.{u}} {i : L ⟶ K}
    (sq : MonoidalClosed.internalHom.PullbackObjObj i p) :
    toPullbackObjObj (f := f) sq ≫ sq.fst = (ihomOver p (i ≫ f)).ι :=
  sq.isPullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma toPullbackObjObj_snd {L : SSet.{u}} {i : L ⟶ K}
    (sq : MonoidalClosed.internalHom.PullbackObjObj i p) :
    toPullbackObjObj (f := f) sq ≫ sq.snd = const ((ihomObj₀Equiv K B).symm f) :=
  sq.isPullback.lift_snd _ _ _

/-- Restriction `pre i : Fun_B(K, E) ⟶ Fun_B(L, E)` is the base change of the pullback-hom map
`Fun(K, E) ⟶ Fun(L, E) ×_{Fun(L, B)} Fun(K, B)` of `i` and `p` along `toPullbackObjObj`. -/
lemma isPullback_pre {L : SSet.{u}} {i : L ⟶ K}
    (sq : MonoidalClosed.internalHom.PullbackObjObj i p) :
    IsPullback (ihomOver p f).ι (pre i) sq.π (toPullbackObjObj sq) := by
  -- Present the projection `sq.π` of the bifunctor `internalHom` through `ihom`, so that its
  -- composites with `sq.fst` and `sq.snd` match the maps `pre` and `fiber` are stated with.
  let π : (ihom K).obj E ⟶ sq.pt := sq.π
  have hπ₁ : π ≫ sq.fst = (MonoidalClosed.pre i).app E := sq.π_fst
  have hπ₂ : π ≫ sq.snd = (ihom K).map p := sq.π_snd
  change IsPullback _ _ π _
  refine IsPullback.mk' ?_ (fun _ _ _ h _ ↦ (cancel_mono _).1 h) fun T g a h ↦ ?_
  · apply sq.hom_ext
    · rw [Category.assoc, hπ₁, Category.assoc, toPullbackObjObj_fst]
      exact (pre_ι i).symm
    · rw [Category.assoc, hπ₂, Category.assoc, toPullbackObjObj_snd]
      exact (fiber.ι_comp _ _).trans (comp_const _ _).symm
  · have hg : g ≫ (ihom K).map p = const ((ihomObj₀Equiv K B).symm f) := by
      have hh := congrArg (· ≫ sq.snd) h
      rw [Category.assoc, hπ₂, Category.assoc, toPullbackObjObj_snd] at hh
      exact hh.trans (comp_const _ _)
    refine ⟨Subcomplex.lift g (by rwa [ihomOver, range_le_fiber_iff]), Subcomplex.lift_ι _ _, ?_⟩
    rw [← cancel_mono (ihomOver p (i ≫ f)).ι, Category.assoc, pre_ι, Subcomplex.lift_ι_assoc]
    have hh := congrArg (· ≫ sq.fst) h
    rwa [Category.assoc, hπ₁, Category.assoc, toPullbackObjObj_fst] at hh

open MorphismProperty in
/-- If every pushout-product of `i` with a monomorphism has the left lifting property
against `p`, then restriction `pre i` over any diagram `f : K ⟶ B` has the right lifting
property against all monomorphisms. -/
lemma rlp_pre_of_pushoutObjObjι {L : SSet.{u}} {i : L ⟶ K}
    (h : ∀ ⦃A B : SSet.{u}⦄ {j : A ⟶ B} [Mono j]
      (t : (curriedTensor SSet).PushoutObjObj i j), HasLiftingProperty t.ι p) :
    (monomorphisms SSet.{u}).rlp (pre (p := p) (f := f) i) := by
  let sq := Functor.PullbackObjObj.ofHasPullback internalHom i p
  refine (monomorphisms SSet.{u}).rlp.of_isPullback (isPullback_pre sq) ?_
  intro A B j (_ : Mono j)
  let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  exact (internalHomAdjunction₂.hasLiftingProperty_iff t sq).mp (h t)

/-- Restricting relative functors along a monomorphism is an inner fibration when the
map to the base is an inner fibration. -/
instance innerFibration_pre {L : SSet.{u}} (i : L ⟶ K) [Mono i] [InnerFibration p] :
    InnerFibration (pre (p := p) (f := f) i) :=
  ⟨innerFibrations.of_isPullback (isPullback_pre (.ofHasPullback internalHom i p))
    (innerFibration_pullbackObjObjπ _).mem⟩

/-- **The relative simplex description of `Fun_B(K, E)`**: its `n`-simplices are the maps
`K ⊗ Δ[n] ⟶ E` over `f`, that is, whose composite with `p` is the projection to `K` followed
by `f`. -/
def objEquiv {n : ℕ} :
    (ihomOver p f : SSet) _⦋n⦌ ≃ {g : K ⊗ Δ[n] ⟶ E // g ≫ p = fst K Δ[n] ≫ f} :=
  (ihomObjEquiv K E).subtypeEquiv mem_ihomOver_iff

@[simp]
lemma objEquiv_apply_coe {n : ℕ} (σ : (ihomOver p f : SSet) _⦋n⦌) :
    dsimp% (objEquiv σ).val = ihomObjEquiv K E σ.val :=
  (rfl)

/-- The vertices of `Fun_B(K, E)` are the maps `K ⟶ E` over `f`. -/
def obj₀Equiv : (ihomOver p f : SSet) _⦋0⦌ ≃ {g : K ⟶ E // g ≫ p = f} :=
  (ihomObj₀Equiv K E).subtypeEquiv mem_ihomOver_obj₀_iff

@[simp]
lemma obj₀Equiv_apply_coe (σ : (ihomOver p f : SSet) _⦋0⦌) :
    dsimp% (obj₀Equiv σ).val = ihomObj₀Equiv K E σ.val :=
  (rfl)

/-- Forgetting the equation over the base in the vertex represented by a relative map
recovers its vertex in the ordinary internal hom. -/
@[simp]
lemma obj₀Equiv_symm_apply_coe (g : {g : K ⟶ E // g ≫ p = f}) :
    dsimp% (obj₀Equiv.symm g).val = (ihomObj₀Equiv K E).symm g.val :=
  (rfl)

/-- A constant family of relative functors is the projection followed by its fixed functor. -/
@[simp]
lemma homEquiv_const_coe {Z : SSet.{u}} (g : {g : K ⟶ E // g ≫ p = f}) :
    dsimp% (homEquiv (const (obj₀Equiv.symm g) : Z ⟶ ihomOver p f)).val = fst K Z ≫ g.val := by
  rw [homEquiv_apply_coe, const_comp]
  have h : (ihomOver p f).ι.app _ (obj₀Equiv.symm g) = (ihomObj₀Equiv K E).symm g.val :=
    obj₀Equiv_symm_apply_coe g
  rw [h, const_ihomObj₀Equiv_symm, uncurry_curry]

/-- The functor over `f` corresponding to the image of a vertex `z` under
`φ : Z ⟶ Fun_B(K, E)` is the restriction of the uncurried form of `φ` to `K ⊗ {z}`. -/
lemma obj₀Equiv_app_coe {Z : SSet.{u}} (φ : Z ⟶ ihomOver p f) (z : Z _⦋0⦌) :
    (obj₀Equiv (φ.app _ z)).val = lift (𝟙 _) (const z) ≫ (homEquiv φ).val := by
  rw [obj₀Equiv_apply_coe, homEquiv_apply_coe, ← ihomObj₀Equiv_app, NatTrans.comp_app_apply]
  -- The inclusion `(ihomOver p f).ι` sends a simplex to its underlying simplex, by definition.
  rfl

/-- Restriction along `i : L ⟶ K` acts on vertices of `Fun_B(K, E)` by precomposition with `i`. -/
lemma obj₀Equiv_pre_app_coe {L : SSet.{u}} (i : L ⟶ K) (v : (ihomOver p f : SSet) _⦋0⦌) :
    (obj₀Equiv ((pre i).app _ v)).val = i ≫ (obj₀Equiv v).val := by
  obtain ⟨g, hg⟩ := (ihomObj₀Equiv K E).symm.surjective v.val
  -- The underlying vertex of `(pre i).app _ v` is the image of `v` under the inclusion
  -- `(ihomOver p (i ≫ f)).ι`, which sends a simplex to its underlying simplex by definition.
  have h : ((pre i).app _ v).val = ((MonoidalClosed.pre i).app E).app _ v.val :=
    congrArg (fun φ ↦ φ.app _ v) (pre_ι (p := p) i)
  rw [obj₀Equiv_apply_coe, obj₀Equiv_apply_coe, h, ← hg, pre_app_app_ihomObj₀Equiv_symm,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- If restriction along `i` is surjective on vertices over every diagram `f : K ⟶ B`,
then `i` has the left lifting property against `p`. -/
lemma hasLiftingProperty_of_surjective_pre {L : SSet.{u}} {i : L ⟶ K}
    (h : ∀ f : K ⟶ B, Function.Surjective ((pre (p := p) (f := f) i).app (op ⦋0⦌))) :
    HasLiftingProperty i p where
  sq_hasLift {a b} sq := by
    obtain ⟨x, hx⟩ := h b (obj₀Equiv.symm ⟨a, sq.w⟩)
    refine ⟨⟨{ l := (obj₀Equiv x).val, fac_left := ?_, fac_right := (obj₀Equiv x).property }⟩⟩
    rw [← obj₀Equiv_pre_app_coe, hx, Equiv.apply_symm_apply]

/-- Restricting a relative simplex to a parameter vertex precomposes its corresponding map
with the inclusion of that vertex, identifying `K ⊗ Δ[0]` with `K`. This formula rewrites
the restriction without unfolding the relative simplex or vertex equivalence. -/
lemma obj₀Equiv_map {n : ℕ} (i : ⦋0⦌ ⟶ ⦋n⦌) (σ : (ihomOver p f : SSet) _⦋n⦌) :
    (obj₀Equiv ((ihomOver p f : SSet).map i.op σ)).val =
      (fstStdSimplexZeroIso K).inv ≫ (K ◁ stdSimplex.map i) ≫ (objEquiv σ).val := by
  rw [← cancel_epi (fstStdSimplexZeroIso K).hom, Iso.hom_inv_id_assoc,
    obj₀Equiv_apply_coe, objEquiv_apply_coe, fstStdSimplexZeroIso_hom, fst_comp_ihomObj₀Equiv]
  exact ihomObjEquiv_map _ _ _

/-- The functors over the base form a quasicategory when `p` is an inner fibration. -/
instance quasicategory [InnerFibration p] : Quasicategory (ihomOver p f) :=
  fiber.quasicategory _ _

/-- The functors over the base form a Kan complex when `p` is a Kan fibration. -/
instance kanComplex [Fibration p] : KanComplex (ihomOver p f) :=
  fiber.kanComplex _ _

variable (f) in
/-- There is exactly one functor over `f` to the base itself: `Fun_B(K, B)` is terminal. -/
def isTerminalId : IsTerminal (ihomOver (𝟙 B) f : SSet.{u}) :=
  IsTerminal.ofUniqueHom (fun Z ↦ homEquiv.symm ⟨fst K Z ≫ f, Category.comp_id _⟩)
    fun _ φ ↦ homEquiv.injective (Subtype.ext (by simpa using (homEquiv φ).property))

variable (f) in
/-- For the projection `B ⊗ C ⟶ B` of a product, the functors from `K` to `B ⊗ C` over `f` are
the functors from `K` to `C`: `Fun_B(K, B ⊗ C) ≅ Fun(K, C)`, through the second projection. -/
def fstIso (C : SSet.{u}) : (ihomOver (fst B C) f : SSet) ≅ (ihom K).obj C where
  hom := (ihomOver (fst B C) f).ι ≫ (ihom K).map (snd B C)
  inv := homEquiv.symm ⟨lift (fst K _ ≫ f) ((ihom.ev K).app C), lift_fst _ _⟩
  hom_inv_id := homEquiv.injective <| Subtype.ext <| by
    have h := (homEquiv (𝟙 (ihomOver (fst B C) f : SSet))).property
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [h, homEquiv_comp_coe, Equiv.apply_symm_apply, Category.assoc, lift_fst,
        whiskerLeft_fst_assoc]
    · rw [homEquiv_comp_coe, Equiv.apply_symm_apply, Category.assoc, lift_snd, homEquiv_apply_coe,
        Category.id_comp, ← uncurry_natural_right, uncurry_eq]
  inv_hom_id := by
    rw [homEquiv_symm_apply_ι_assoc, ← curry_natural_right, lift_snd,
      ← uncurry_id_eq_ev, curry_uncurry]

/-- The comparison `Fun_B(K, B ⊗ C) ⟶ Fun(K, C)` is the inclusion into `K ⟶[SSet] (B ⊗ C)`
followed by postcomposition with the second projection. -/
@[simp]
lemma fstIso_hom (C : SSet.{u}) :
    (fstIso f C).hom = (ihomOver (fst B C) f).ι ≫ (ihom K).map (snd B C) :=
  (rfl)

/-- The comparison `Fun(K, C) ⟶ Fun_B(K, B ⊗ C)` corresponds to the map `K ⊗ Fun(K, C) ⟶ B ⊗ C`
whose components are the projection to `K` followed by `f`, and the evaluation map. -/
@[simp]
lemma homEquiv_fstIso_inv_coe (C : SSet.{u}) :
    (homEquiv (fstIso f C).inv).val = lift (fst K _ ≫ f) ((ihom.ev K).app C) := by
  simp [fstIso]

/-- The comparison `Fun(K, C) ⟶ Fun_B(K, B ⊗ C)`, followed by the inclusion into
`K ⟶[SSet] (B ⊗ C)`, is the curried form of the map with components the projection to `K`
followed by `f`, and the evaluation map. -/
@[reassoc (attr := simp)]
lemma fstIso_inv_ι (C : SSet.{u}) :
    (fstIso f C).inv ≫ (ihomOver (fst B C) f).ι = curry (lift (fst K _ ≫ f) ((ihom.ev K).app C)) :=
  (rfl)

end ihomOver

end ihomOver

/-- A section of `p` carries an edge `e` of `B` to an edge lying over `e`. -/
lemma coherentSections.map_map_edge_obj₀Equiv {E B : SSet.{u}} {p : E ⟶ B}
    (s : (coherentSections p : SSet) _⦋0⦌) {x y : B _⦋0⦌} (e : Edge x y) :
    ((e.map (ihomOver.obj₀Equiv s).val).map p).edge = e.edge :=
  (e.map_map_edge_of_comp_eq (ihomOver.obj₀Equiv s).property).trans (Edge.map_edge _ _)

end SSet
