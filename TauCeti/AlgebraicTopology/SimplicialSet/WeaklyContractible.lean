/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.AlgebraicTopology.SimplicialSet.Discrete
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Groupoid
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.SingleObj
public import TauCeti.AlgebraicTopology.SimplicialSet.PiZero
public import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex
public import TauCeti.CategoryTheory.Monoidal.Closed.Cartesian
public import TauCeti.CategoryTheory.Monoidal.Closed.Swap

/-!
# Weakly contractible simplicial sets

A simplicial set `K` is *weakly contractible* (`SSet.IsWeaklyContractible`) when, for every Kan
complex `Z`, the inclusion `SSet.constMaps K Z : Z ⟶ Fun(K, Z)` of the constant maps into the
internal hom is a simplicial homotopy equivalence. It appears in Joyal's Theorem A (HTT Theorem
4.1.3.1, Kerodon Theorem 7.2.3.1): a map `K ⟶ L` to a quasicategory is right cofinal exactly when
its fibre products with the coslices of `L` are weakly contractible.

A simplicial set with a homotopy from a constant map to its identity, such as a standard simplex
(`SSet.stdSimplex.contraction`), is weakly contractible: evaluation at the vertex is a homotopy
inverse. Conversely, a weakly contractible simplicial set is nonempty, since `Fun(K, Z)` has a
vertex when `K` is empty, while the empty simplicial set is a Kan complex without vertices. Every
map from it to a Kan complex is homotopic to a constant map, and testing this against its map to
the discrete simplicial set on its connected components shows that it is connected.

Connectedness does not suffice: the boundary `∂Δ[2]` is connected, but the map from it to the
nerve of the group `ℤ`, viewed as a category with one object, which sends the edges `0 → 1` and
`1 → 2` to `0` and the edge `0 → 2` to `1` is not homotopic to a constant map. Indeed, a homotopy
from a constant map to a map `φ` into the nerve of a group assigns to each vertex `k` an element
`w k` with `w b = φ (a → b) * w a` for every edge, forcing `φ (0 → 2) = φ (1 → 2) * φ (0 → 1)`.

Weak contractibility is equivalent to `K ⟶ Δ[0]` being a weak homotopy equivalence in the
mapping-space sense of Kerodon (`SSet.isWeaklyContractible_iff_isWeakHomotopyEquivalence` in
`TauCeti/AlgebraicTopology/SimplicialSet/WeakHomotopyEquivalence.lean`). The comparison with the
realization-based weak equivalences of
`TauCeti/AlgebraicTopology/SimplicialSet/WeakEquivalence.lean` needs the homotopy theory of the
Kan–Quillen model structure and is not proved here.

## Main declarations

* `SSet.constMaps K Z`: the constant maps `Z ⟶ Fun(K, Z)`, and `SSet.evalAt x Z`, evaluation at a
  vertex `x`, which is a retraction of it (`SSet.constMaps_evalAt`). Both are natural in the
  target (`SSet.constMaps_ihom_map`, `SSet.ihom_map_evalAt`, and on vertices
  `SSet.ihom_map_app_constMaps_app`). The lemma `SSet.curry_evalAt`
  evaluates curried maps, `SSet.evalAt_app_ihomObj₀Equiv_symm` evaluates the vertex given by a
  map, `SSet.ihomEdgeEquiv_symm_map_evalAt_edge` evaluates the edge defined by
  a homotopy, and `SSet.ihomObj₀Equiv_constMaps_app` identifies the vertices of the constant maps.
  Evaluation `Fun(K, Z) ⟶ Z` is an isomorphism when `K` is terminal
  (`SSet.isIso_evalAt_of_isTerminal`), for instance when `K = Δ[0]`.
* `SSet.preCylinder h Z`: precomposition `Fun(Y, Z) ⊗ Δ[1] ⟶ Fun(X, Z)` with a map
  `h : X ⊗ Δ[1] ⟶ Y` out of a cylinder. Both it and postcomposition with `h` preserve constant
  functors (`SSet.constMaps_whiskerRight_preCylinder`, `SSet.constMaps_whiskerRight_curry`).
* `SSet.IsWeaklyContractible`: weakly contractible simplicial sets.
* `SSet.IsWeaklyContractible.of_homotopy`: contractible simplicial sets are weakly contractible;
  in particular every standard simplex `Δ[n]` is.
* `SSet.IsWeaklyContractible.of_iso`: invariance under isomorphism.
* `SSet.IsWeaklyContractible.nonempty`: the empty simplicial set is not weakly contractible.
* `SSet.IsWeaklyContractible.exists_homotopy_const`: maps to Kan complexes are homotopic to
  constant maps.
* `SSet.IsWeaklyContractible.isConnected`: weakly contractible simplicial sets are connected.
* `SSet.isWeaklyContractible_const_iff`: the discrete simplicial set on `ι` is weakly
  contractible exactly when `ι` has a unique element.
* `SSet.not_isWeaklyContractible_boundary_two`: the connected simplicial set `∂Δ[2]` is not
  weakly contractible.

## References

* J. Lurie, *Higher Topos Theory*, Definition 4.1.1.1 and Proposition 4.1.1.3.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite

open scoped Simplicial

universe u

namespace SSet

variable (K : SSet.{u})

/-- The inclusion `Z ⟶ Fun(K, Z)` of the constant maps, adjoint to the projection
`K ⊗ Z ⟶ Z`. -/
noncomputable def constMaps (Z : SSet.{u}) : Z ⟶ (ihom K).obj Z :=
  curry (snd K Z)

variable {K} in
/-- Evaluation `Fun(K, Z) ⟶ Z` at a vertex `x` of `K`. -/
noncomputable def evalAt (x : K _⦋0⦌) (Z : SSet.{u}) : (ihom K).obj Z ⟶ Z :=
  lift (const x) (𝟙 _) ≫ (ihom.ev K).app Z

variable {K} in
/-- Evaluation at `x` evaluates `Fun(K, Z)` on the constant map at `x`. -/
lemma evalAt_eq (x : K _⦋0⦌) (Z : SSet.{u}) :
    evalAt x Z = lift (const x) (𝟙 _) ≫ (ihom.ev K).app Z :=
  (rfl)

variable {K} in
/-- Evaluation commutes with postcomposition. -/
@[reassoc]
lemma ihom_map_evalAt {X Y : SSet.{u}} (x : K _⦋0⦌) (f : X ⟶ Y) :
    (ihom K).map f ≫ evalAt x Y = evalAt x X ≫ f := by
  rw [evalAt_eq, evalAt_eq, Category.assoc, ← ihom.ev_naturality,
    lift_whiskerLeft_assoc, comp_lift_assoc]
  simp

variable {K} in
/-- Evaluating a curried map at a vertex `x` of `K` restricts it to `x` on the first factor. -/
@[reassoc (attr := simp)]
lemma curry_evalAt {Y Z : SSet.{u}} (x : K _⦋0⦌) (f : K ⊗ Y ⟶ Z) :
    curry f ≫ evalAt x Z = lift (const x) (𝟙 Y) ≫ f := by
  simpa [evalAt, comp_lift_assoc] using lift_curry_ihom_ev_app (const x) (𝟙 Y) f

variable {K} in
/-- Evaluating the curried form of `f : K ⊗ Y ⟶ Z` at a vertex `x` of `K` sends a simplex `y` of
`Y` to the image under `f` of the simplex `(x, y)` of `K ⊗ Y`, with `x` degenerated to the
dimension of `y`. -/
@[simp]
lemma evalAt_app_curry_app {Y Z : SSet.{u}} (x : K _⦋0⦌) (f : K ⊗ Y ⟶ Z) {n : SimplexCategoryᵒᵖ}
    (y : Y.obj n) :
    (evalAt x Z).app n ((curry f).app n y) =
      f.app n (((const x : Y ⟶ K).app n y, y) : (K ⊗ Y).obj n) :=
  congr_arg (fun φ ↦ φ.app n y) (curry_evalAt x f)

variable {K} in
/-- Evaluating the vertex of `Fun(K, Z)` given by a map `φ : K ⟶ Z` at a vertex `x` of `K` gives
`φ x`. -/
@[simp]
lemma evalAt_app_ihomObj₀Equiv_symm {Z : SSet.{u}} (x : K _⦋0⦌) (φ : K ⟶ Z) :
    (evalAt x Z).app _ ((ihomObj₀Equiv K Z).symm φ) = φ.app _ x := by
  rw [← yonedaEquiv.apply_symm_apply ((ihomObj₀Equiv K Z).symm φ), ← yonedaEquiv_comp,
    yonedaEquiv_symm_ihomObj₀Equiv_symm]
  simp [yonedaEquiv_const]

/-- Evaluating the edge of `Fun(K, Z)` defined by a homotopy at a vertex `x` of `K` gives the
restriction of the homotopy to `{x} × Δ[1]`. -/
lemma ihomEdgeEquiv_symm_map_evalAt_edge {Z : SSet.{u}} {f g : K ⟶ Z} (H : Homotopy f g)
    (x : K _⦋0⦌) :
    (((ihomEdgeEquiv f g).symm H).map (evalAt x Z)).edge =
      yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H.h) := by
  rw [Edge.map_edge, ihomEdgeEquiv_symm_apply_edge, ← yonedaEquiv_comp, curry_evalAt]

variable {K} in
/-- Restricting the uncurried form `K ⊗ Y ⟶ Z` of `f : Y ⟶ Fun(K, Z)` to a vertex `v` of `K` is
evaluation of `f` at `v`. -/
@[reassoc]
lemma yonedaEquiv_symm_whiskerRight_uncurry {Y Z : SSet.{u}} (v : K _⦋0⦌)
    (f : Y ⟶ (ihom K).obj Z) :
    (yonedaEquiv.symm v : Δ[0] ⟶ K) ▷ Y ≫ uncurry f = snd _ _ ≫ f ≫ evalAt v Z := by
  have h := curry_evalAt v (uncurry f)
  rw [curry_uncurry] at h
  rw [h, comp_lift_assoc]
  congr 1
  ext : 1
  · simp [yonedaEquiv_symm_zero]
  · simp

/-- The inclusion of the constant maps is natural in the target. -/
@[reassoc (attr := simp)]
lemma constMaps_ihom_map {Y Z : SSet.{u}} (f : Y ⟶ Z) :
    constMaps K Y ≫ (ihom K).map f = f ≫ constMaps K Z := by
  rw [constMaps, constMaps, ← curry_natural_right, ← curry_natural_left, whiskerLeft_snd]

/-- Postcomposition with `f` sends the constant functor at `y` to the constant functor at `f y`. -/
@[simp]
lemma ihom_map_app_constMaps_app {Y Z : SSet.{u}} (f : Y ⟶ Z) (y : Y _⦋0⦌) :
    ((ihom K).map f).app _ ((constMaps K Y).app _ y) = (constMaps K Z).app _ (f.app _ y) := by
  rw [← NatTrans.comp_app_apply, constMaps_ihom_map, NatTrans.comp_app_apply]

/-- The inclusion of the constant maps is adjoint to the projection. -/
@[simp]
lemma uncurry_constMaps (Z : SSet.{u}) : uncurry (constMaps K Z) = snd K Z := by
  rw [constMaps, uncurry_curry]

variable {K} in
/-- Exchanging the exponent and the source of a map `g : Y ⟶ Fun(K, Z)` gives the map
`K ⟶ Fun(Y, Z)` sending a vertex `x` of `K` to `g` followed by evaluation at `x`. -/
@[simp]
lemma ihomObj₀Equiv_ihomSwapEquiv_app {Y Z : SSet.{u}} (g : Y ⟶ (ihom K).obj Z) (x : K _⦋0⦌) :
    ihomObj₀Equiv Y Z ((ihomSwapEquiv K Y Z g).app _ x) = g ≫ evalAt x Z := by
  rw [ihomObj₀Equiv_app, ihomSwapEquiv_apply, uncurry_curry, lift_braiding_hom_assoc,
    ← curry_evalAt, curry_uncurry]

variable {K} in
/-- Evaluating the exchanged map `K ⟶ Fun(Y, Z)` at a vertex `y` of `Y` gives the map
`K ⟶ Z` represented by the vertex `g y` of `Fun(K, Z)`. -/
@[reassoc (attr := simp)]
lemma ihomSwapEquiv_evalAt {Y Z : SSet.{u}} (g : Y ⟶ (ihom K).obj Z) (y : Y _⦋0⦌) :
    ihomSwapEquiv K Y Z g ≫ evalAt y Z = ihomObj₀Equiv K Z (g.app _ y) := by
  rw [← ihomObj₀Equiv_ihomSwapEquiv_app, ← ihomSwapEquiv_symm, Equiv.symm_apply_apply]

/-- Evaluating a constant map at a vertex returns its value. -/
@[reassoc (attr := simp)]
lemma constMaps_evalAt (x : K _⦋0⦌) (Z : SSet.{u}) : constMaps K Z ≫ evalAt x Z = 𝟙 Z := by
  simp [constMaps]

/-- The vertex of `Fun(K, Z)` given by the constant maps at a vertex `z` of `Z` corresponds to
the constant map `K ⟶ Z` at `z`. -/
@[simp]
lemma ihomObj₀Equiv_constMaps_app {Z : SSet.{u}} (z : Z _⦋0⦌) :
    ihomObj₀Equiv K Z ((constMaps K Z).app _ z) = const z := by
  rw [ihomObj₀Equiv_apply, ← const_comp, constMaps, lift_curry_ihom_ev_app, lift_snd]

/-- Precomposition with a map `f : K ⟶ L` sends constant maps out of `L` to constant maps out
of `K`. -/
@[reassoc (attr := simp)]
lemma constMaps_pre {L : SSet.{u}} (f : K ⟶ L) (Z : SSet.{u}) :
    constMaps L Z ≫ (pre f).app Z = constMaps K Z := by
  rw [constMaps, constMaps, curry_pre_app, whiskerRight_snd]

/-- Exchanging the two exponents of the constant family `K ⟶ Fun(A, Z)` of constant maps at a
vertex `z` gives the constant family `A ⟶ Fun(K, Z)` at the constant functor at `z`. -/
@[simp]
lemma ihomSwapEquiv_curry_const (A : SSet.{u}) {Z : SSet.{u}} (z : Z _⦋0⦌) :
    ihomSwapEquiv A K Z (curry (const z)) = const ((constMaps K Z).app _ z) := by
  rw [ihomSwapEquiv_apply, uncurry_curry, comp_const, ← const_comp]
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, uncurry_constMaps, whiskerLeft_snd, comp_const]

/-- A simplicial set `K` is *weakly contractible* when, for every Kan complex `Z`, the inclusion
of the constant maps `Z ⟶ Fun(K, Z)` is a simplicial homotopy equivalence. -/
class IsWeaklyContractible : Prop where
  exists_homotopyInverse (Z : SSet.{u}) [KanComplex Z] :
    ∃ g : (ihom K).obj Z ⟶ Z, Nonempty (Homotopy (constMaps K Z ≫ g) (𝟙 Z)) ∧
      Nonempty (Homotopy (g ≫ constMaps K Z) (𝟙 _))

variable {K}

/-- Evaluating at `x` and then taking the constant map is adjoint to evaluation at `x` on the
second factor of `K ⊗ Fun(K, Z)`. -/
lemma evalAt_constMaps (x : K _⦋0⦌) (Z : SSet.{u}) :
    evalAt x Z ≫ constMaps K Z = curry (snd K _ ≫ evalAt x Z) := by
  rw [constMaps, ← curry_natural_left, whiskerLeft_snd]

/-- Evaluation `Fun(K, Z) ⟶ Z` at the vertex of a terminal simplicial set `K` is an isomorphism,
with inverse the inclusion of the constant maps. -/
lemma isIso_evalAt_of_isTerminal (hK : Limits.IsTerminal K) (x : K _⦋0⦌) (Z : SSet.{u}) :
    IsIso (evalAt x Z) := by
  have hx : lift (const x) (snd K ((ihom K).obj Z)) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (hK.hom_ext _ _) (by simp)
  refine ⟨constMaps _ Z, ?_, constMaps_evalAt _ x Z⟩
  rw [evalAt_constMaps, curry_eq_iff, uncurry_id_eq_ev, evalAt_eq]
  simp [comp_lift_assoc, comp_const, hx]

/-- Evaluation `Fun(Δ[0], Z) ⟶ Z` at the vertex of `Δ[0]` is an isomorphism. -/
instance isIso_evalAt_stdSimplex_zero (x : Δ[0] _⦋0⦌) (Z : SSet.{u}) : IsIso (evalAt x Z) :=
  isIso_evalAt_of_isTerminal stdSimplex.isTerminalObj₀ x Z

section

variable {X Y : SSet.{u}} (h : X ⊗ Δ[1] ⟶ Y) (Z : SSet.{u})

/-- The map `Fun(Y, Z) ⊗ Δ[1] ⟶ Fun(X, Z)` precomposing with a map `h : X ⊗ Δ[1] ⟶ Y` out of a
cylinder. Over each vertex of `Δ[1]` it is precomposition with the restriction of `h`
(`SSet.lift_const_preCylinder`, `SSet.ι₀_preCylinder`, `SSet.ι₁_preCylinder`). -/
noncomputable def preCylinder : (ihom Y).obj Z ⊗ Δ[1] ⟶ (ihom X).obj Z :=
  curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ h) (snd _ _ ≫ fst _ _) ≫ (ihom.ev Y).app Z)

/-- The map `X ⊗ (Fun(Y, Z) ⊗ Δ[1]) ⟶ Z` adjoint to `preCylinder h Z` evaluates a functor
`Y ⟶ Z` at the image under `h` of a point of `X` and a time. -/
lemma uncurry_preCylinder :
    uncurry (preCylinder h Z) =
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ h) (snd _ _ ≫ fst _ _) ≫ (ihom.ev Y).app Z :=
  uncurry_curry _

/-- Over a vertex `i` of `Δ[1]`, `preCylinder h Z` precomposes with the restriction of `h`
to `i`. -/
lemma lift_const_preCylinder (i : Δ[1] _⦋0⦌) :
    lift (𝟙 _) (const i) ≫ preCylinder h Z = (pre (lift (𝟙 X) (const i) ≫ h)).app Z := by
  have hi : X ◁ lift (𝟙 ((ihom Y).obj Z)) (const i) ≫ lift (fst _ _) (snd _ _ ≫ snd _ _) =
      fst _ _ ≫ lift (𝟙 X) (const i) := by
    ext : 1 <;> simp
  apply uncurry_injective
  rw [preCylinder, uncurry_natural_left, uncurry_curry, uncurry_pre, comp_lift_assoc,
    reassoc_of% hi]
  -- Both sides evaluate at the same pair: the second components are the projection to `Y ⟹ Z`.
  have hw : lift (fst _ _ ≫ lift (𝟙 X) (const i) ≫ h)
      (X ◁ lift (𝟙 ((ihom Y).obj Z)) (const i) ≫ snd _ _ ≫ fst _ _) =
        (lift (𝟙 X) (const i) ≫ h) ▷ (ihom Y).obj Z := by
    ext : 1 <;> simp
  rw [hw]

/-- At time `0`, `preCylinder h Z` precomposes with the restriction of `h` to time `0`. -/
@[reassoc (attr := simp)]
lemma ι₀_preCylinder : ι₀ ≫ preCylinder h Z = (pre (ι₀ ≫ h)).app Z := by
  rw [ι₀, lift_const_preCylinder, ← ι₀]

/-- At time `1`, `preCylinder h Z` precomposes with the restriction of `h` to time `1`. -/
@[reassoc (attr := simp)]
lemma ι₁_preCylinder : ι₁ ≫ preCylinder h Z = (pre (ι₁ ≫ h)).app Z := by
  rw [ι₁, lift_const_preCylinder, ← ι₁]

/-- At every time, `preCylinder h Z` sends a constant functor `Y ⟶ Z` to the constant functor
`X ⟶ Z` with the same value. -/
lemma constMaps_whiskerRight_preCylinder :
    constMaps Y Z ▷ Δ[1] ≫ preCylinder h Z = fst _ _ ≫ constMaps X Z := by
  have h' : X ◁ constMaps Y Z ▷ Δ[1] ≫
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ h) (snd _ _ ≫ fst _ _) =
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ h) (snd _ _ ≫ fst _ _) ≫ Y ◁ constMaps Y Z := by
    ext : 1
    · simp [comp_lift_assoc]
    · simp
  apply uncurry_injective
  rw [preCylinder, uncurry_natural_left, uncurry_natural_left, uncurry_constMaps, uncurry_curry,
    whiskerLeft_snd, reassoc_of% h', ← uncurry_eq, uncurry_constMaps, lift_snd]

variable (K) in
/-- The postcomposition map `Fun(K, X) ⊗ Δ[1] ⟶ Fun(K, Y)` with a map `h : X ⊗ Δ[1] ⟶ Y` out of a
cylinder sends constant functors to constant functors: on them it is `h` followed by the constant
maps. -/
lemma constMaps_whiskerRight_curry :
    constMaps K X ▷ Δ[1] ≫ curry ((α_ _ _ _).inv ≫ (ihom.ev K).app X ▷ Δ[1] ≫ h) =
      h ≫ constMaps K Y := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, ← uncurry_eq, uncurry_constMaps, uncurry_natural_left,
    uncurry_constMaps, whiskerLeft_snd, ← Category.assoc]
  -- Both sides precompose `h` with the projection `K ⊗ (X ⊗ Δ[1]) ⟶ X ⊗ Δ[1]`.
  have hα : (α_ K X Δ[1]).inv ≫ snd K X ▷ Δ[1] = snd K (X ⊗ Δ[1]) := by ext : 1 <;> simp
  rw [hα]

end

section

variable (h : K ⊗ Δ[1] ⟶ K) (Z : SSet.{u})

private lemma ι₀_preCylinder_of_eq_const {x : K _⦋0⦌} (h₀ : ι₀ ≫ h = const x) :
    ι₀ ≫ preCylinder h Z = evalAt x Z ≫ constMaps K Z := by
  rw [ι₀_preCylinder, h₀]
  apply uncurry_injective
  -- Precomposing with the constant map at `x` is evaluation at `x`, followed by the projection.
  have hx : const x ▷ (ihom K).obj Z = snd K _ ≫ lift (const x) (𝟙 _) := by
    ext : 1 <;> simp
  rw [uncurry_pre, evalAt_constMaps, uncurry_curry, hx, evalAt_eq, Category.assoc]

private lemma ι₁_preCylinder_of_eq_id (h₁ : ι₁ ≫ h = 𝟙 K) : ι₁ ≫ preCylinder h Z = 𝟙 _ := by
  rw [ι₁_preCylinder, h₁, pre_id, NatTrans.id_app]

end

/-- A homotopy from a constant map to the identity of `K` contracts the mapping spaces out of `K`
onto their values at the vertex. -/
noncomputable def homotopyEvalAtConstMaps {x : K _⦋0⦌} (H : Homotopy (const x) (𝟙 K))
    (Z : SSet.{u}) : Homotopy (evalAt x Z ≫ constMaps K Z) (𝟙 _) where
  h := preCylinder H.h Z
  h₀ := ι₀_preCylinder_of_eq_const H.h Z H.h₀
  h₁ := ι₁_preCylinder_of_eq_id H.h Z H.h₁
  rel := by ext _ ⟨⟨_, ⟨⟩⟩, _⟩

namespace IsWeaklyContractible

/-- A simplicial set with a homotopy from a constant map to its identity is weakly
contractible. -/
lemma of_homotopy {x : K _⦋0⦌} (H : Homotopy (const x) (𝟙 K)) : IsWeaklyContractible K where
  exists_homotopyInverse Z _ :=
    ⟨evalAt x Z, ⟨.ofEq (congrArg _ (constMaps_evalAt K x Z))⟩, ⟨homotopyEvalAtConstMaps H Z⟩⟩

instance (n : ℕ) : IsWeaklyContractible Δ[n] :=
  of_homotopy (stdSimplex.contraction n)

/-- Weak contractibility is invariant under isomorphism. -/
lemma of_iso {L : SSet.{u}} (e : K ≅ L) [IsWeaklyContractible K] : IsWeaklyContractible L where
  exists_homotopyInverse Z _ := by
    obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := exists_homotopyInverse (K := K) Z
    have hPQ : (pre e.hom).app Z ≫ (pre e.inv).app Z = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← pre_map, e.inv_hom_id, pre_id, NatTrans.id_app]
    have H := (H₂.precomp ((pre e.hom).app Z)).postcomp ((pre e.inv).app Z)
    rw [Category.assoc, Category.assoc, constMaps_pre, Category.comp_id, hPQ] at H
    exact ⟨(pre e.hom).app Z ≫ g, ⟨by rwa [constMaps_pre_assoc]⟩, ⟨H⟩⟩

variable [IsWeaklyContractible K]

/-- A weakly contractible simplicial set is nonempty: otherwise `Fun(K, ∅)` would be a point
admitting no map to the empty Kan complex. -/
lemma nonempty : K.Nonempty := by
  by_contra hK
  let E : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  have : KanComplex E := by
    rw [KanComplex.iff]
    intro n i f _
    exact ((f _ (i.succAbove_ne 0)).app _ (stdSimplex.obj₀Equiv.symm 0)).property.elim
  obtain ⟨g, -⟩ := exists_homotopyInverse (K := K) E
  exact ((curry (fst K Δ[0] ≫ (isInitialOfNotNonempty hK).to E) ≫ g).app _
    (stdSimplex.obj₀Equiv.symm 0)).property.elim

/-- Every map from a weakly contractible simplicial set to a Kan complex is homotopic to a
constant map. -/
lemma exists_homotopy_const {Z : SSet.{u}} [KanComplex Z] (f : K ⟶ Z) :
    ∃ z : Z _⦋0⦌, Nonempty (Homotopy (const z) f) := by
  obtain ⟨g, -, ⟨H⟩⟩ := exists_homotopyInverse (K := K) Z
  -- The homotopy `H` traces an edge of `Fun(K, Z)` from the constant maps at the value of `g` at
  -- the vertex `f` to that vertex, which is a homotopy from a constant map to `f`.
  let v := (ihomObj₀Equiv K Z).symm f
  refine ⟨g.app _ v, ⟨ihomEdgeEquiv _ _
    ((H.component v).ofEq ?_ rfl)⟩⟩
  rw [Equiv.eq_symm_apply, NatTrans.comp_app, types_comp_apply, ihomObj₀Equiv_constMaps_app]

/-- A weakly contractible simplicial set is connected. -/
instance isConnected : K.IsConnected where
  nonempty := nonempty
  allEq := π₀.rec fun x ↦ π₀.rec fun y ↦ by
    obtain ⟨z, ⟨H⟩⟩ := exists_homotopy_const (toπ₀ K)
    -- The homotopy induces equal maps on connected components, and the connected components of
    -- the discrete target are its vertices.
    suffices key : ∀ x : K _⦋0⦌, π₀.mk x = z from (key x).trans (key y).symm
    intro x
    have := congrArg (constπ₀Equiv _) (congrFun H.mapπ₀_eq (π₀.mk x))
    simpa [mapπ₀_mk, toπ₀_app_zero] using this.symm

end IsWeaklyContractible

/-- The discrete simplicial set on a type `ι` is weakly contractible exactly when `ι` has a unique
element: its connected components are the elements of `ι`. -/
theorem isWeaklyContractible_const_iff (ι : Type u) :
    IsWeaklyContractible ((Functor.const SimplexCategoryᵒᵖ).obj ι) ↔ Nonempty (Unique ι) := by
  rw [unique_iff_subsingleton_and_nonempty]
  refine ⟨fun _ ↦ ⟨(constπ₀Equiv ι).symm.injective.subsingleton,
    IsWeaklyContractible.nonempty (K := (Functor.const SimplexCategoryᵒᵖ).obj ι)⟩,
    fun ⟨_, ⟨i⟩⟩ ↦ IsWeaklyContractible.of_homotopy (x := i) (.ofEq ?_)⟩
  -- Every simplicial set map to a discrete simplicial set on a subsingleton is the identity.
  ext n s
  exact Subsingleton.elim (α := ι) _ _

section Boundary

/-! ### The boundary of the `2`-simplex is not weakly contractible -/

variable {G : Type u} [Group G]

/-- The element of `G` assigned to the edge from `a` to `b` of `∂Δ[2]` by the map `boundaryLoop g`:
`g` on the edge from `0` to `2`, and `1` on all other edges. -/
private def loopCocycle (g : G) (a b : Fin 3) : G := if a = 0 ∧ b = 2 then g else 1

private lemma loopCocycle_comp (g : G) {a b c : Fin 3} (hab : a ≤ b) (hbc : b ≤ c)
    (h : ¬ (a = 0 ∧ b = 1 ∧ c = 2)) :
    loopCocycle g a c = loopCocycle g b c * loopCocycle g a b := by
  unfold loopCocycle
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

/-- The map from `∂Δ[2]` to the nerve of `G`, viewed as a category with one object, sending the
edge from `0` to `2` to `g` and the other edges to `1`. A simplex of `∂Δ[2]` misses a vertex, so
it never contains all three edges at once. -/
private noncomputable def boundaryLoop (g : G) : (∂Δ[2] : SSet.{u}) ⟶ nerve (SingleObj G) where
  app n := ↾fun s ↦
    { obj _ := SingleObj.star G
      map {a b} _ := loopCocycle g (stdSimplex.asOrderHom s.val a) (stdSimplex.asOrderHom s.val b)
      map_id a := by
        rw [SingleObj.id_as_one, loopCocycle, ite_eq_right_iff]
        rintro ⟨h₀, h₂⟩
        exact absurd (h₀.symm.trans h₂) (by decide)
      map_comp {a b c} hab hbc := by
        rw [SingleObj.comp_as_mul]
        refine loopCocycle_comp g ((stdSimplex.asOrderHom s.val).monotone (leOfHom hab))
          ((stdSimplex.asOrderHom s.val).monotone (leOfHom hbc)) ?_
        rintro ⟨ha, hb, hc⟩
        apply s.property
        intro k
        fin_cases k
        exacts [⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩] }
  -- The value on a simplex only depends on its vertices, so it commutes with reindexing.
  naturality n m θ := by
    ext s
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl)
      (fun _ _ _ ↦ by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)

/-- The boundary `∂Δ[2]` is connected (`SSet.boundary.isConnected`) but not weakly contractible:
its map to the nerve of `ℤ` sending the edge from `0` to `2` to `1` and the other edges to `0` is
not homotopic to a constant map. -/
theorem not_isWeaklyContractible_boundary_two : ¬ IsWeaklyContractible (∂Δ[2] : SSet.{u}) := by
  intro hK
  let g : Multiplicative (ULift.{u} ℤ) := Multiplicative.ofAdd (ULift.up 1)
  obtain ⟨z, ⟨H⟩⟩ := hK.exists_homotopy_const (boundaryLoop g)
  -- The edge of `∂Δ[2]` from `a` to `b`.
  let e (a b : Fin 3) (hab : a ≤ b) : (∂Δ[2] : SSet.{u}) _⦋1⦌ :=
    ⟨stdSimplex.edge 2 a b hab, by simp [boundary_obj_eq_univ]⟩
  -- Over each edge, the vertical edges of `H` differ by the value of `boundaryLoop g`, since the
  -- edges of the constant map represent `1`.
  have h₀₁ := nerve.edgeElem_homotopy H (e 0 1 (by decide))
  have h₁₂ := nerve.edgeElem_homotopy H (e 1 2 (by decide))
  have h₀₂ := nerve.edgeElem_homotopy H (e 0 2 (by decide))
  simp only [nerve.edgeElem_const_app, mul_one] at h₀₁ h₁₂ h₀₂
  -- The three edges share their endpoints, and the values of `boundaryLoop g` on them are `1`,
  -- `1` and `g`, by evaluating `loopCocycle` on their vertices.
  have v₀ : (∂Δ[2] : SSet.{u}).δ 1 (e 0 1 (by decide)) =
      (∂Δ[2] : SSet.{u}).δ 1 (e 0 2 (by decide)) := by decide
  have v₁ : (∂Δ[2] : SSet.{u}).δ 0 (e 0 1 (by decide)) =
      (∂Δ[2] : SSet.{u}).δ 1 (e 1 2 (by decide)) := by decide
  have v₂ : (∂Δ[2] : SSet.{u}).δ 0 (e 1 2 (by decide)) =
      (∂Δ[2] : SSet.{u}).δ 0 (e 0 2 (by decide)) := by decide
  have c₀₁ : nerve.edgeElem ((boundaryLoop g).app _ (e 0 1 (by decide))) = 1 := rfl
  have c₁₂ : nerve.edgeElem ((boundaryLoop g).app _ (e 1 2 (by decide))) = 1 := rfl
  have c₀₂ : nerve.edgeElem ((boundaryLoop g).app _ (e 0 2 (by decide))) = g := rfl
  rw [v₀, v₁, c₀₁, one_mul] at h₀₁
  rw [v₂, c₁₂, one_mul] at h₁₂
  rw [c₀₂, h₁₂, h₀₁] at h₀₂
  exact absurd (mul_eq_right.1 h₀₂.symm) (by decide)

end Boundary

end SSet
