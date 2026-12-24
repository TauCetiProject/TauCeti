/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Swap

/-!
# Constant functors and evaluation at a vertex

For simplicial sets `K` and `Z`, the constant functors form a map `Z ⟶ Fun(K, Z)` to the internal
hom, and evaluation at a vertex of `K` is a retraction `Fun(K, Z) ⟶ Z` of it. This file sets up
both maps and their naturality, and describes how a map `X ⊗ Δ[1] ⟶ Y` out of a cylinder acts on
functor simplicial sets and on their constant functors.

## Main declarations

* `SSet.constMaps K Z`: the constant maps `Z ⟶ Fun(K, Z)`, and `SSet.evalAt x Z`, evaluation at a
  vertex `x`, which is a retraction of it (`SSet.constMaps_evalAt`). Both are natural in the
  target (`SSet.constMaps_ihom_map`, `SSet.ihom_map_evalAt`, and on vertices
  `SSet.ihom_map_app_constMaps_app`), and evaluation commutes with restriction along a map
  (`SSet.pre_app_comp_evalAt`). The lemma `SSet.curry_evalAt`
  evaluates curried maps, `SSet.evalAt_app_ihomObj₀Equiv_symm` evaluates the vertex given by a
  map, `SSet.ihomEdgeEquiv_symm_map_evalAt_edge` evaluates the edge defined by
  a homotopy, and `SSet.ihomObj₀Equiv_constMaps_app` identifies the vertices of the constant maps.
  Evaluation `Fun(K, Z) ⟶ Z` is an isomorphism when `K` is terminal
  (`SSet.isIso_evalAt_of_isTerminal`), for instance when `K = Δ[0]`.
* `SSet.preCylinder h Z`: precomposition `Fun(Y, Z) ⊗ Δ[1] ⟶ Fun(X, Z)` with a map
  `h : X ⊗ Δ[1] ⟶ Y` out of a cylinder. Both it and postcomposition with `h` preserve constant
  functors (`SSet.constMaps_whiskerRight_preCylinder`, `SSet.constMaps_whiskerRight_curry`).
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
/-- Restricting along `f : K ⟶ L` and evaluating at a vertex `x` of `K` is evaluation at `f x`. -/
@[reassoc (attr := simp)]
lemma pre_app_comp_evalAt {L : SSet.{u}} (f : K ⟶ L) (x : K _⦋0⦌) (Z : SSet.{u}) :
    (pre f).app Z ≫ evalAt x Z = evalAt (f.app _ x) Z := by
  -- Move `(pre f).app Z` past the pairing with the vertex; then `ihom.ev` turns it into `f`.
  have h : (pre f).app Z ≫ lift (const x) (𝟙 _) = lift (const x) (𝟙 _) ≫ K ◁ (pre f).app Z := by
    ext : 1 <;> simp
  rw [evalAt_eq, evalAt_eq, reassoc_of% h, id_tensor_pre_app_comp_ev]
  simp [lift_whiskerRight_assoc]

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

end SSet
