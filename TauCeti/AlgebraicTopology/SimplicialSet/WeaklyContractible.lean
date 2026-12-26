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
  vertex `x`, which is a retraction of it (`SSet.constMaps_evalAt`). Evaluation commutes with
  postcomposition (`SSet.ihom_map_evalAt`), and with restriction along a map
  (`SSet.pre_app_comp_evalAt`). The lemma `SSet.curry_evalAt`
  evaluates curried maps, `SSet.evalAt_app_ihomObj₀Equiv_symm` evaluates the vertex given by a
  map, `SSet.ihomEdgeEquiv_symm_map_evalAt_edge` evaluates the edge defined by
  a homotopy, and `SSet.ihomObj₀Equiv_constMaps_app` identifies the vertices of the constant maps.
  Evaluation `Fun(K, Z) ⟶ Z` is an isomorphism when `K` is terminal
  (`SSet.isIso_evalAt_of_isTerminal`), for instance when `K = Δ[0]`.
* `SSet.Homotopy.component_eq_ofEq_map_evalAt`: the component edge of a homotopy at a vertex is the
  evaluation at that vertex of the corresponding edge of the internal hom.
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
* `SSet.not_isWeaklyContractible_of_isPushout_boundary_one`: the simplicial circle, obtained from
  `Δ[1]` by identifying its two vertices, is not weakly contractible.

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
/-- The component is the evaluation of the internal-hom edge with its endpoints identified. -/
lemma Homotopy.component_eq_ofEq_map_evalAt {Z : SSet.{u}} {f g : K ⟶ Z} (H : Homotopy f g)
    (x : K _⦋0⦌) :
    H.component x = (((ihomEdgeEquiv f g).symm H).map (evalAt x Z)).ofEq
      (evalAt_app_ihomObj₀Equiv_symm x f) (evalAt_app_ihomObj₀Equiv_symm x g) :=
  Edge.ext ((H.component_edge x).trans (ihomEdgeEquiv_symm_map_evalAt_edge K H x).symm)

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

variable {K} in
/-- Exchanging the exponent and the source of a map `g : Y ⟶ Fun(K, Z)` gives the map
`K ⟶ Fun(Y, Z)` sending a vertex `x` of `K` to `g` followed by evaluation at `x`. -/
@[simp]
lemma ihomObj₀Equiv_ihomSwapEquiv_app {Y Z : SSet.{u}} (g : Y ⟶ (ihom K).obj Z) (x : K _⦋0⦌) :
    ihomObj₀Equiv Y Z ((ihomSwapEquiv K Y Z g).app _ x) = g ≫ evalAt x Z := by
  rw [ihomObj₀Equiv_app, ihomSwapEquiv_apply, uncurry_curry, lift_braiding_hom_assoc,
    ← curry_evalAt, curry_uncurry]

variable {K} in
/-- The isomorphism `Fun(Y, Fun(K, Z)) ≅ Fun(K, Fun(Y, Z))` sends the vertex given by a map
`g : Y ⟶ Fun(K, Z)` to the vertex given by the exchanged map `K ⟶ Fun(Y, Z)`. -/
@[simp]
lemma ihomCompIhomIso_hom_app_ihomObj₀Equiv_symm {Y Z : SSet.{u}} (g : Y ⟶ (ihom K).obj Z) :
    dsimp% (((ihomCompIhomIso K Y).hom.app Z).app _ ((ihomObj₀Equiv Y ((ihom K).obj Z)).symm g)) =
      (ihomObj₀Equiv K ((ihom Y).obj Z)).symm (ihomSwapEquiv K Y Z g) := by
  apply yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_comp, yonedaEquiv_symm_ihomObj₀Equiv_symm,
    yonedaEquiv_symm_ihomObj₀Equiv_symm, ihomCompIhomIso_hom_app, ihomSwapEquiv_apply,
    ← curry_natural_left, ← curry_natural_left, ← curry_natural_left]
  -- Naturality moves the curried map next to the evaluation at `Y`, which undoes the currying.
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    whiskerLeft_curry_ihom_ev_app, MonoidalCategory.whiskerLeft_comp_assoc, ← uncurry_eq]
  -- Both sides now braid `Y` past `K` and forget `Δ[0]`, before applying `uncurry g`.
  have h : (α_ Y K Δ[0]).inv ≫ (β_ Y K).hom ▷ Δ[0] ≫ (α_ K Y Δ[0]).hom ≫ K ◁ fst Y Δ[0] =
      Y ◁ fst K Δ[0] ≫ (β_ Y K).hom := by
    ext : 1 <;> simp
  rw [reassoc_of% h]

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

variable (h : K ⊗ Δ[1] ⟶ K) (Z : SSet.{u})

/-- The map `Fun(K, Z) ⊗ Δ[1] ⟶ Fun(K, Z)` precomposing with a map `h : K ⊗ Δ[1] ⟶ K`. -/
private noncomputable def contractingMap : (ihom K).obj Z ⊗ Δ[1] ⟶ (ihom K).obj Z :=
  curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ h) (snd _ _ ≫ fst _ _) ≫ (ihom.ev K).app Z)

/-- Over a vertex `i` of `Δ[1]`, `contractingMap h Z` precomposes with the restriction of `h`
to `i`. -/
private lemma lift_const_contractingMap (i : Δ[1] _⦋0⦌) :
    lift (𝟙 _) (const i) ≫ contractingMap h Z =
      curry (lift (fst _ _ ≫ lift (𝟙 K) (const i) ≫ h) (snd _ _) ≫ (ihom.ev K).app Z) := by
  have hi : K ◁ lift (𝟙 ((ihom K).obj Z)) (const i) ≫ lift (fst _ _) (snd _ _ ≫ snd _ _) =
      fst _ _ ≫ lift (𝟙 K) (const i) := by
    ext : 1 <;> simp
  rw [contractingMap, ← curry_natural_left]
  simp [comp_lift_assoc, reassoc_of% hi]

private lemma ι₀_contractingMap {x : K _⦋0⦌} (h₀ : ι₀ ≫ h = const x) :
    ι₀ ≫ contractingMap h Z = evalAt x Z ≫ constMaps K Z := by
  rw [ι₀, lift_const_contractingMap, ← ι₀, h₀, evalAt_constMaps, evalAt, comp_lift_assoc]
  simp

private lemma ι₁_contractingMap (h₁ : ι₁ ≫ h = 𝟙 K) : ι₁ ≫ contractingMap h Z = 𝟙 _ := by
  rw [ι₁, lift_const_contractingMap, ← ι₁, h₁]
  simp [← uncurry_id_eq_ev]

end

/-- A homotopy from a constant map to the identity of `K` contracts the mapping spaces out of `K`
onto their values at the vertex. -/
noncomputable def homotopyEvalAtConstMaps {x : K _⦋0⦌} (H : Homotopy (const x) (𝟙 K))
    (Z : SSet.{u}) : Homotopy (evalAt x Z ≫ constMaps K Z) (𝟙 _) where
  h := contractingMap H.h Z
  h₀ := ι₀_contractingMap H.h Z H.h₀
  h₁ := ι₁_contractingMap H.h Z H.h₁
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
    -- Homotopic maps to the discrete simplicial set on `π₀ K` are equal, so `toπ₀ K` is constant.
    have key (x : K _⦋0⦌) : π₀.mk x = z := by
      simp [← toπ₀_app_zero, ← H.eq_of_const]
    exact (key x).trans (key y).symm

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

/-! ### The boundary of the `2`-simplex and the circle are not weakly contractible -/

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

/-- The simplicial circle, which is the pushout `S` of `Δ[1] ⟵ ∂Δ[1] ⟶ Δ[0]`, is not weakly
contractible: its map to the nerve of `ℤ` sending its edge to `1` is not homotopic to a constant
map. -/
theorem not_isWeaklyContractible_of_isPushout_boundary_one {S : SSet.{u}} {l : Δ[1] ⟶ S}
    {r : Δ[0] ⟶ S} {t : (∂Δ[1] : SSet.{u}) ⟶ Δ[0]} (sq : IsPushout ∂Δ[1].ι t l r) :
    ¬ IsWeaklyContractible S := by
  intro _
  let G := Multiplicative (ULift.{u} ℤ)
  let g : G := Multiplicative.ofAdd (ULift.up 1)
  let N : SSet.{u} := nerve (SingleObj G)
  have hN (x y : N _⦋0⦌) : x = y := ComposableArrows.ext₀ (Subsingleton.elim _ _)
  let γ : N _⦋1⦌ := (nerve.edgeMk (C := SingleObj G) (x := SingleObj.star G)
    (y := SingleObj.star G) g).edge
  -- By definition, the edge of the nerve given by the morphism `g` represents `g`.
  have hγ : nerve.edgeElem γ = g := rfl
  -- The map from `S` sending its edge to `g`.
  let φ : S ⟶ N := sq.desc (yonedaEquiv.symm γ) (const (N.δ 0 γ))
    (boundary.hom_ext fun _ ↦ yonedaEquiv.injective (hN _ _))
  obtain ⟨z, ⟨H⟩⟩ := IsWeaklyContractible.exists_homotopy_const φ
  -- Both ends of the edge of `S` are its vertex, so a homotopy forces its value `g` to be `1`.
  have hδ (i : Fin 2) : S.δ i (yonedaEquiv l) = yonedaEquiv r := by
    have ht : boundary.ι i ≫ t = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, sq.w]
    simp [reassoc_of% ht]
  have hφ : φ.app _ (yonedaEquiv l) = γ := by
    rw [← yonedaEquiv_comp, sq.inl_desc, Equiv.apply_symm_apply]
  have h := nerve.edgeElem_homotopy H (yonedaEquiv l)
  rw [hδ, hδ, nerve.edgeElem_const_app, mul_one, hφ, hγ] at h
  exact absurd (mul_eq_right.1 h.symm) (by decide)

end Boundary

end SSet
