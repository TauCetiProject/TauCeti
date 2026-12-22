/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Over
public import TauCeti.AlgebraicTopology.SimplicialSet.Pullback
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The weighted nerve of a diagram of simplicial sets

For a functor `Φ : B ⥤ SSet` on a category `B`, the weighted nerve `SSet.weightedNerve Φ` is the
simplicial set whose `n`-simplices are the strings `b₀ ⟶ ⋯ ⟶ bₙ` of composable arrows of `B` with
maps `τ_j : Δ[j] ⟶ Φ.obj b_j` for `0 ≤ j ≤ n`, such that for `i ≤ j` the map `τ_i` followed by
`Φ.obj b_i ⟶ Φ.obj b_j` is the restriction of `τ_j` to the face of the first `i + 1` vertices. It
is a simplicial set over the nerve of `B` whose fibre over `b` is `Φ.obj b`, and a model of the
Grothendieck construction of a strict diagram: an edge from `(b, x)` to `(b', y)` is a morphism
`f : b ⟶ b'` with an edge from the image of `x` under `Φ.map f` to `y`.

By the Yoneda lemma a map `Δ[j] ⟶ Φ.obj b_j` is a `j`-simplex of `Φ.obj b_j`. The simplices are
defined with these simplices (`SSet.weightedNerve.Simplex`), on which the simplicial operators
compute, and `SSet.weightedNerve.simplexEquiv` translates to maps out of standard simplices.

For `B` with objects in `Type u` and morphisms in `Type v` the nerve of `B` is in `SSet.{max u v}`,
so the values of the diagrams are in `SSet.{max u v}` as well.

## Main definitions

* `SSet.weightedNerve Φ`: the weighted nerve, with its projection `SSet.weightedNerve.π Φ` to
  `nerve B`.
* `SSet.weightedNerve.simplexEquiv`: its simplices as strings with families of maps.
* `SSet.weightedNerve.map`: the map induced by a natural transformation of diagrams.
* `SSet.weightedNerve.baseChange`: the map induced by a functor to the indexing category.
* `SSet.weightedNerve.ι`, `SSet.weightedNerve.fiberIso`: the inclusion of `Φ.obj b`, and the
  isomorphism of the fibre over `b` with it.
* `SSet.weightedNerve.vertexEquiv`, `SSet.weightedNerve.edgeEquiv`: the vertices and the edges.
* `SSet.weightedNerve.constIso`: the weighted nerve of a constant diagram is a product.
* `SSet.overPullback p`: for `p : E ⟶ nerve B`, the diagram `b ↦ E ×_{N(B)} N(B/b)`.
* `SSet.toWeightedNerve p`: the comparison map from `E` to the weighted nerve of this diagram.

## Main results

* `SSet.weightedNerve.isPullback_baseChange`: the weighted nerve of `U ⋙ Φ` is the pullback of the
  weighted nerve of `Φ` along `nerveMap U`.
* `SSet.weightedNerve.fiberIso_hom_naturality`: the isomorphism of the fibres is natural in `Φ`.
* `SSet.weightedNerve.isIso_ι`: over a category with one object and one morphism the weighted nerve
  is the value of the diagram.
* `SSet.toWeightedNerve_π`: the comparison map is a map over `nerve B`.

## References

* J. Lurie, *Kerodon*, Definition 5.3.3.1 (tag 025X), Remark 5.3.3.7 (tag 0261), Example 5.3.3.8
  (tag 0263) and Notation 5.3.3.23 (tag 036R).
* J. Lurie, *Higher Topos Theory*, §3.2.5, where the weighted nerve is called the relative nerve.
-/

public section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

universe w v u

namespace SSet

variable {B : Type u} [Category.{v} B]

namespace weightedNerve

/-- The front face of full dimension of a simplex is the simplex. -/
private lemma map_subinterval_self (X : SSet.{w}) {n : ℕ} (h : 0 + n ≤ n) (x : X _⦋n⦌) :
    X.map (SimplexCategory.subinterval 0 n h).op x = x :=
  congr(X.map (Quiver.Hom.op $(TauCeti.SimplexCategory.subinterval_zero_eq_id h)) x).trans
    (Functor.map_id_apply _ _ _)

/-- A front face of a front face is a front face. -/
private lemma map_subinterval_map_subinterval (X : SSet.{w}) {i j n : ℕ} (h : 0 + i ≤ j)
    (h' : 0 + j ≤ n) (x : X _⦋n⦌) :
    X.map (SimplexCategory.subinterval 0 i h).op (X.map (SimplexCategory.subinterval 0 j h').op x) =
      X.map (SimplexCategory.subinterval 0 i (by omega)).op x := by
  rw [← Functor.map_comp_apply, ← op_comp,
    TauCeti.SimplexCategory.subinterval_comp_subinterval 0 i 0 0 h h' rfl]

/-- The front face at `j` of the reindexing of a simplex along `f` is the reindexing of the front
face at `f j`. -/
private lemma map_restrictFront_map_subinterval (X : SSet.{w}) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (j : Fin (m + 1)) (x : X _⦋n⦌) :
    X.map (SimplexCategory.restrictFront f j).op (X.map (SimplexCategory.subinterval 0
      (f.toOrderHom j) ((Nat.zero_add _).trans_le (f.toOrderHom j).is_le)).op x) =
      X.map (SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le)).op
        (X.map f.op x) := by
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
    SimplexCategory.restrictFront_comp_subinterval]

/-- An `n`-simplex of the weighted nerve of `Φ : B ⥤ SSet`: a string `b₀ ⟶ ⋯ ⟶ bₙ` of composable
arrows of `B` and, for each `j`, a `j`-simplex of `Φ.obj b_j`, that is a map `Δ[j] ⟶ Φ.obj b_j`. For
`i ≤ j`, the map `Φ.obj b_i ⟶ Φ.obj b_j` sends the `i`-simplex to the front face `0, …, i` of the
`j`-simplex. See `SSet.weightedNerve.simplexEquiv` for the description by maps out of standard
simplices. -/
structure Simplex (Φ : B ⥤ SSet.{max u v}) (n : ℕ) where
  /-- The underlying string of composable arrows. -/
  base : ComposableArrows B n
  /-- The `j`-simplex in the value of the diagram at the `j`-th object of the string. -/
  fib (j : Fin (n + 1)) : (Φ.obj (base.obj j)) _⦋j⦌
  /-- The arrows of the string send the simplices of the family to front faces of later ones. -/
  map_app_fib {i j : Fin (n + 1)} (h : i ≤ j) :
    (Φ.map (base.map (homOfLE h))).app _ (fib i) =
      (Φ.obj (base.obj j)).map (SimplexCategory.subinterval 0 i (by simpa using h)).op (fib j)

namespace Simplex

variable {Φ Ψ : B ⥤ SSet.{max u v}} {n : ℕ}

/-- Two simplices are equal when their strings are equal and their families agree after
transport along the resulting equalities of objects. -/
lemma ext {s t : Simplex Φ n} (h : s.base = t.base)
    (h' : ∀ j, (Φ.map (eqToHom congr(($h).obj j))).app _ (s.fib j) = t.fib j) : s = t := by
  obtain ⟨b, x, hx⟩ := s
  obtain ⟨b', y, hy⟩ := t
  obtain rfl : b = b' := h
  obtain rfl : x = y := funext fun j ↦ by simpa using h' j
  rfl

/-- Two simplices with the same string are equal when their families are. -/
private lemma mk_congr {b : ComposableArrows B n} {x y : ∀ j, (Φ.obj (b.obj j)) _⦋j⦌} {hx hy}
    (h : ∀ j, x j = y j) : (⟨b, x, hx⟩ : Simplex Φ n) = ⟨b, y, hy⟩ := by
  obtain rfl := funext h
  rfl

/-- The action of a simplicial operator `f` on a simplex of the weighted nerve: it reindexes the
string along `f`, and the new `j`-simplex is the reindexing of the old `f j`-simplex along the
restriction `⦋j⦌ ⟶ ⦋f j⦌` of `f`. -/
@[expose, simps]
def map {m : ℕ} (s : Simplex Φ n) (f : ⦋m⦌ ⟶ ⦋n⦌) : Simplex Φ m where
  base := s.base.whiskerLeft (SimplexCategory.toCat.map f).toFunctor
  fib j := (Φ.obj (s.base.obj (f.toOrderHom j))).map (SimplexCategory.restrictFront f j).op
    (s.fib (f.toOrderHom j))
  map_app_fib {i j} h := by
    have h₁ := s.map_app_fib (f.toOrderHom.monotone h)
    have h₂ := (Φ.map (s.base.map (homOfLE (f.toOrderHom.monotone h)))).naturality_apply
      (SimplexCategory.restrictFront f i).op (s.fib (f.toOrderHom i))
    let X := Φ.obj (s.base.obj (f.toOrderHom j))
    have h₃ := X.map_comp_apply (SimplexCategory.subinterval 0 (f.toOrderHom i)
        (by simpa using f.toOrderHom.monotone h)).op (SimplexCategory.restrictFront f i).op
      (s.fib (f.toOrderHom j))
    have h₄ := X.map_comp_apply (SimplexCategory.restrictFront f j).op
      (SimplexCategory.subinterval 0 i (by simpa using h)).op (s.fib (f.toOrderHom j))
    rw [← op_comp] at h₃ h₄
    rw [← SimplexCategory.subinterval_comp_restrictFront f h, h₄] at h₃
    exact h₂.trans ((congrArg _ h₁).trans h₃.symm)

lemma map_id (s : Simplex Φ n) : s.map (𝟙 ⦋n⦌) = s :=
  mk_congr fun j ↦ (congr((Φ.obj (s.base.obj j)).map
    $(congrArg Quiver.Hom.op (SimplexCategory.restrictFront_id j)) (s.fib j))).trans
      (Functor.map_id_apply _ _ _)

lemma map_comp {l m : ℕ} (f : ⦋l⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) (s : Simplex Φ n) :
    s.map (f ≫ g) = (s.map g).map f :=
  mk_congr fun j ↦ (congr((Φ.obj (s.base.obj (g.toOrderHom (f.toOrderHom j)))).map
    $(congrArg Quiver.Hom.op (SimplexCategory.restrictFront_comp f g j)) (s.fib _))).trans
      (Functor.map_comp_apply _ _ _ _)

/-- The image of a simplex of the weighted nerve under a natural transformation of diagrams. -/
@[expose, simps]
def mapDiagram (s : Simplex Φ n) (α : Φ ⟶ Ψ) : Simplex Ψ n where
  base := s.base
  fib j := (α.app _).app _ (s.fib j)
  map_app_fib {i j} h := by
    rw [← NatTrans.naturality_apply, ← s.map_app_fib h, ← NatTrans.comp_app_apply,
      ← NatTrans.comp_app_apply, α.naturality]

end Simplex

end weightedNerve

open weightedNerve

/-- The weighted nerve of a diagram `Φ : B ⥤ SSet` of simplicial sets. Its `n`-simplices are the
strings `b₀ ⟶ ⋯ ⟶ bₙ` of composable arrows of `B` with maps `Δ[j] ⟶ Φ.obj b_j` for `0 ≤ j ≤ n`,
compatible with the arrows of the string and the inclusions of the front faces; see
`SSet.weightedNerve.Simplex`. -/
-- As for `nerve`, the type of simplices must reduce, so that their components can be accessed.
@[expose]
def weightedNerve (Φ : B ⥤ SSet.{max u v}) : SSet.{max u v} where
  obj n := Simplex Φ n.unop.len
  map f := ↾fun s ↦ s.map f.unop
  map_id _ := ConcreteCategory.hom_ext _ _ Simplex.map_id
  map_comp f g := ConcreteCategory.hom_ext _ _ (Simplex.map_comp g.unop f.unop)

@[simp]
lemma weightedNerve_map_base (Φ : B ⥤ SSet.{max u v}) {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (s : (weightedNerve Φ).obj m) :
    dsimp% ((weightedNerve Φ).map f s).base = (nerve B).map f s.base := (rfl)

@[simp]
lemma weightedNerve_map_fib (Φ : B ⥤ SSet.{max u v}) {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (s : (weightedNerve Φ).obj m) (j : Fin (n.unop.len + 1)) :
    dsimp% ((weightedNerve Φ).map f s).fib j =
      (Φ.obj (s.base.obj (f.unop.toOrderHom j))).map
        (SimplexCategory.restrictFront f.unop j).op (s.fib (f.unop.toOrderHom j)) := (rfl)

namespace weightedNerve

variable {Φ Ψ Θ : B ⥤ SSet.{max u v}}

variable (Φ) in
/-- The projection of the weighted nerve to the nerve of the indexing category. -/
def π : weightedNerve Φ ⟶ nerve B where
  app _ := ↾fun s ↦ s.base

@[simp]
lemma π_app {n : SimplexCategoryᵒᵖ} (s : (weightedNerve Φ).obj n) :
    dsimp% (π Φ).app n s = s.base := (rfl)

/-- The map of weighted nerves that a natural transformation of diagrams induces. -/
-- The string must reduce, so that the simplices of the family have their stated types.
@[expose]
def map (α : Φ ⟶ Ψ) : weightedNerve Φ ⟶ weightedNerve Ψ where
  app _ := ↾fun s ↦ s.mapDiagram α
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun _ ↦ by
    exact Simplex.mk_congr fun j ↦
      (α.app _).naturality_apply (SimplexCategory.restrictFront f.unop j).op _

@[simp]
lemma map_app_base (α : Φ ⟶ Ψ) {n : SimplexCategoryᵒᵖ} (s : (weightedNerve Φ).obj n) :
    dsimp% ((map α).app n s).base = s.base := (rfl)

@[simp]
lemma map_app_fib (α : Φ ⟶ Ψ) {n : SimplexCategoryᵒᵖ} (s : (weightedNerve Φ).obj n)
    (j : Fin (n.unop.len + 1)) :
    dsimp% ((map α).app n s).fib j = (α.app (s.base.obj j)).app _ (s.fib j) := (rfl)

@[reassoc (attr := simp)]
lemma map_π (α : Φ ⟶ Ψ) : map α ≫ π Ψ = π Φ := (rfl)

@[simp]
lemma map_id : map (𝟙 Φ) = 𝟙 (weightedNerve Φ) := (rfl)

@[reassoc]
lemma map_comp (α : Φ ⟶ Ψ) (β : Ψ ⟶ Θ) : map (α ≫ β) = map α ≫ map β := (rfl)

section Hom

variable (Φ) in
/-- The `n`-simplices of the weighted nerve, as strings `b₀ ⟶ ⋯ ⟶ bₙ` with a family of maps
`τ j : Δ[j] ⟶ Φ.obj b_j` such that, for `i ≤ j`, the map `τ i` followed by
`Φ.obj b_i ⟶ Φ.obj b_j` is the restriction of `τ j` to the face of the first `i + 1` vertices. -/
-- The string must reduce, so that the maps of the family have their stated targets.
@[expose]
def simplexEquiv (n : ℕ) :
    (weightedNerve Φ) _⦋n⦌ ≃
      Σ b : ComposableArrows B n, {τ : ∀ j : Fin (n + 1), Δ[j] ⟶ Φ.obj (b.obj j) //
        ∀ ⦃i j : Fin (n + 1)⦄ (h : i ≤ j), τ i ≫ Φ.map (b.map (homOfLE h)) =
          stdSimplex.map (SimplexCategory.subinterval 0 i (by simpa using h)) ≫ τ j} where
  toFun s := ⟨s.base, fun j ↦ yonedaEquiv.symm (s.fib j), fun i j h ↦ by
    rw [yonedaEquiv_symm_comp, ← yonedaEquiv_symm_map]
    exact congrArg _ (s.map_app_fib h)⟩
  invFun p :=
    { base := p.1
      fib j := yonedaEquiv (p.2.val j)
      map_app_fib {i j} h := by
        rw [yonedaEquiv_naturality, ← p.2.property h, yonedaEquiv_comp] }
  left_inv s := by exact Simplex.mk_congr fun j ↦ yonedaEquiv.apply_symm_apply _
  right_inv p := Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun j ↦
    yonedaEquiv.symm_apply_apply _)))

@[simp]
lemma simplexEquiv_apply_fst {n : ℕ} (s : (weightedNerve Φ) _⦋n⦌) :
    (simplexEquiv Φ n s).1 = s.base := (rfl)

@[simp]
lemma simplexEquiv_apply_snd_coe {n : ℕ} (s : (weightedNerve Φ) _⦋n⦌) (j : Fin (n + 1)) :
    (simplexEquiv Φ n s).2.val j = yonedaEquiv.symm (s.fib j) := (rfl)

@[simp]
lemma simplexEquiv_symm_apply_base {n : ℕ} (p) :
    ((simplexEquiv Φ n).symm p).base = p.1 := (rfl)

@[simp]
lemma simplexEquiv_symm_apply_fib {n : ℕ} (p) (j : Fin (n + 1)) :
    ((simplexEquiv Φ n).symm p).fib j = yonedaEquiv (p.2.val j) := (rfl)

/-- A simplicial operator `f` sends the family `τ` to the family whose `j`-th member is the map
`Δ[j] ⟶ Δ[f j]` that `f` induces, followed by `τ (f j)`. -/
lemma simplexEquiv_map_snd_coe {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : (weightedNerve Φ) _⦋n⦌)
    (j : Fin (m + 1)) :
    (simplexEquiv Φ m ((weightedNerve Φ).map f.op s)).2.val j =
      stdSimplex.map (SimplexCategory.restrictFront f j) ≫
        (simplexEquiv Φ n s).2.val (f.toOrderHom j) :=
  yonedaEquiv_symm_map _ _

end Hom

section BaseChange

variable {B' : Type u} [Category.{v} B'] (U : B' ⥤ B)

variable (Φ) in
/-- The map from the weighted nerve of the restriction of a diagram along a functor `U` to the
weighted nerve of the diagram: it applies `U` to the string and keeps the family of simplices. -/
-- The string must reduce, so that the simplices of the family have their stated types.
@[expose]
def baseChange : weightedNerve (U ⋙ Φ) ⟶ weightedNerve Φ where
  app _ := ↾fun s ↦
    { base := (U.mapComposableArrows _).obj s.base
      fib := s.fib
      map_app_fib := s.map_app_fib }

@[simp]
lemma baseChange_app_base {n : SimplexCategoryᵒᵖ} (s : (weightedNerve (U ⋙ Φ)).obj n) :
    dsimp% ((baseChange Φ U).app n s).base = (U.mapComposableArrows _).obj s.base := (rfl)

@[simp]
lemma baseChange_app_fib {n : SimplexCategoryᵒᵖ} (s : (weightedNerve (U ⋙ Φ)).obj n)
    (j : Fin (n.unop.len + 1)) :
    dsimp% ((baseChange Φ U).app n s).fib j = s.fib j := (rfl)

@[reassoc]
lemma map_whiskerLeft_baseChange (α : Φ ⟶ Ψ) :
    map (Functor.whiskerLeft U α) ≫ baseChange Ψ U = baseChange Φ U ≫ map α := (rfl)

variable (Φ) in
/-- The weighted nerve of `U ⋙ Φ` is the pullback of the weighted nerve of `Φ` along the map of
nerves that `U` induces. -/
theorem isPullback_baseChange :
    IsPullback (baseChange Φ U) (π (U ⋙ Φ)) (π Φ) (nerveMap U) := by
  refine .of_forall_isPullback_app fun n ↦ (Types.isPullback_iff _ _ _ _).2 ⟨rfl, ?_, ?_⟩
  · rintro ⟨b, x, hx⟩ ⟨b', y, hy⟩ ⟨h, h'⟩
    obtain rfl : b = b' := h'
    cases h
    rfl
  · rintro ⟨b, x, hx⟩ b' h
    obtain rfl : b = (U.mapComposableArrows _).obj b' := h
    exact ⟨⟨b', x, hx⟩, rfl, rfl⟩

end BaseChange

section Fiber

variable (Φ) in
/-- The inclusion of `Φ.obj b` in the weighted nerve of `Φ`, over the vertex `b` of the nerve of
`B`: it sends a simplex to the constant string at `b` with the front faces of the simplex. -/
-- The string must reduce, so that the simplices of the family have their stated types.
@[expose]
def ι (b : B) : Φ.obj b ⟶ weightedNerve Φ where
  app n := ↾fun x ↦
    { base := (Functor.const _).obj b
      fib j := (Φ.obj b).map
        (SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le)).op x
      map_app_fib {i j} h := by
        exact .trans congr(($(Φ.map_id b)).app _ _)
          (map_subinterval_map_subinterval (Φ.obj b) _ _ x).symm }
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦
    by exact Simplex.mk_congr fun j ↦
      (map_restrictFront_map_subinterval (Φ.obj b) f.unop j x).symm

@[simp]
lemma ι_app_base (b : B) {n : SimplexCategoryᵒᵖ} (x : (Φ.obj b).obj n) :
    dsimp% ((ι Φ b).app n x).base = (Functor.const _).obj b := (rfl)

@[simp]
lemma ι_app_fib (b : B) {n : SimplexCategoryᵒᵖ} (x : (Φ.obj b).obj n) (j : Fin (n.unop.len + 1)) :
    dsimp% ((ι Φ b).app n x).fib j = (Φ.obj b).map
      (SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le)).op x := (rfl)

/-- The last simplex of the family of `ι Φ b x` is `x`. -/
lemma ι_app_fib_last (b : B) {n : ℕ} (x : (Φ.obj b) _⦋n⦌) :
    dsimp% ((ι Φ b).app (op ⦋n⦌) x).fib (Fin.last n) = x :=
  map_subinterval_self (Φ.obj b) _ x

@[reassoc (attr := simp)]
lemma ι_map (α : Φ ⟶ Ψ) (b : B) : ι Φ b ≫ map α = α.app b ≫ ι Ψ b :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Simplex.mk_congr fun _ ↦ (α.app b).naturality_apply _ x

@[reassoc (attr := simp)]
lemma ι_π (b : B) : ι Φ b ≫ π Φ = const (nerveEquiv.symm b) := (rfl)

lemma ι_app_injective (b : B) (n : SimplexCategoryᵒᵖ) : Function.Injective ((ι Φ b).app n) := by
  intro x y h
  have h₁ := congrFun (eq_of_heq (Simplex.mk.inj h).2) (Fin.last _)
  exact (ι_app_fib_last (n := n.unop.len) b x).symm.trans
    (h₁.trans (ι_app_fib_last (n := n.unop.len) b y))

/-- A simplex of the weighted nerve over the constant string at `b` comes from `Φ.obj b`. -/
lemma exists_ι_app_eq {n : SimplexCategoryᵒᵖ} (s : (weightedNerve Φ).obj n) {b : B}
    (h : s.base = (Functor.const _).obj b) : ∃ x, (ι Φ b).app n x = s := by
  obtain ⟨_, x, hx⟩ := s
  obtain rfl := h
  refine ⟨x (Fin.last _), Simplex.mk_congr fun j ↦ ?_⟩
  refine (hx (Fin.le_last j)).symm.trans ?_
  exact congr(($(Φ.map_id b)).app _ _)

private lemma isIso_lift_ι (b : B) :
    IsIso (fiber.lift (ι Φ b) (π Φ) (nerveEquiv.symm b) (ι_π b)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  have key (x : (Φ.obj b).obj n) :
      ((fiber.lift (ι Φ b) (π Φ) (nerveEquiv.symm b) (ι_π b)).app n x).val = (ι Φ b).app n x :=
    congr(($(fiber.lift_ι (ι Φ b) (π Φ) (nerveEquiv.symm b) (ι_π b))).app n x)
  refine ⟨fun x y h ↦ ι_app_injective b n ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · rw [← key, ← key, h]
  · obtain ⟨x, hx⟩ := exists_ι_app_eq s ((mem_fiber_iff _ _ _).1 hs)
    exact ⟨x, Subtype.ext ((key x).trans hx)⟩

variable (Φ) in
/-- The fibre of the weighted nerve over an object `b` is the value of the diagram at `b`. -/
noncomputable def fiberIso (b : B) :
    (fiber (π Φ) (nerveEquiv.symm b) : SSet) ≅ Φ.obj b :=
  haveI := isIso_lift_ι (Φ := Φ) b
  (asIso (fiber.lift (ι Φ b) (π Φ) (nerveEquiv.symm b) (ι_π b))).symm

@[reassoc (attr := simp)]
lemma fiberIso_inv_ι (b : B) :
    (fiberIso Φ b).inv ≫ (fiber (π Φ) (nerveEquiv.symm b)).ι = ι Φ b :=
  fiber.lift_ι _ _ _ _

@[reassoc (attr := simp)]
lemma fiberIso_hom_ι (b : B) :
    (fiberIso Φ b).hom ≫ ι Φ b = (fiber (π Φ) (nerveEquiv.symm b)).ι := by
  rw [← fiberIso_inv_ι, Iso.hom_inv_id_assoc]

/-- The identification of the fibres of the weighted nerve is natural in the diagram. -/
@[reassoc]
lemma fiberIso_hom_naturality (α : Φ ⟶ Ψ) (b : B) :
    fiber.map (map α) (map_π α) (nerveEquiv.symm b) ≫ (fiberIso Ψ b).hom =
      (fiberIso Φ b).hom ≫ α.app b := by
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq, ← cancel_mono (Subcomplex.ι _),
    Category.assoc, Category.assoc]
  exact (congrArg ((fiberIso Φ b).inv ≫ ·) (fiber.map_ι (map α) (map_π α) _)).trans
    ((fiberIso_inv_ι_assoc _ _).trans ((ι_map α b).trans
      (congrArg (α.app b ≫ ·) (fiberIso_inv_ι b).symm)))

/-- Over a category with at most one object and no nonidentity morphism, the weighted nerve of a
diagram is its value at an object. -/
instance isIso_ι [Subsingleton B] [Quiver.IsThin B] (b : B) : IsIso (ι Φ b) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  exact ⟨ι_app_injective b n, fun s ↦ exists_ι_app_eq s
    (ComposableArrows.ext (fun _ ↦ Subsingleton.elim _ _) fun _ _ ↦ Subsingleton.elim _ _)⟩

end Fiber

section VerticesAndEdges

variable (Φ) in
/-- The vertices of the weighted nerve are the pairs of an object `b` and a vertex of `Φ.obj b`. -/
def vertexEquiv : (weightedNerve Φ) _⦋0⦌ ≃ Σ b, (Φ.obj b) _⦋0⦌ where
  toFun s := ⟨s.base.obj 0, s.fib 0⟩
  invFun p := (ι Φ p.1).app _ p.2
  left_inv s := by
    obtain ⟨x, hx⟩ := exists_ι_app_eq s (b := s.base.obj 0) (ComposableArrows.ext₀ rfl)
    rw [← hx]
    exact congr((ι Φ _).app _ $(ι_app_fib_last _ x))
  right_inv p := Sigma.ext rfl (heq_of_eq (ι_app_fib_last _ _))

@[simp]
lemma vertexEquiv_apply (s : (weightedNerve Φ) _⦋0⦌) :
    vertexEquiv Φ s = ⟨s.base.obj 0, s.fib 0⟩ := (rfl)

@[simp]
lemma vertexEquiv_symm_apply (p : Σ b, (Φ.obj b) _⦋0⦌) :
    (vertexEquiv Φ).symm p = (ι Φ p.1).app _ p.2 := (rfl)

lemma vertexEquiv_ι_app (b : B) (x : (Φ.obj b) _⦋0⦌) :
    vertexEquiv Φ ((ι Φ b).app _ x) = ⟨b, x⟩ :=
  (vertexEquiv Φ).apply_symm_apply ⟨b, x⟩

/-- The source of a `1`-simplex of the weighted nerve. -/
lemma vertexEquiv_δ_one (s : (weightedNerve Φ) _⦋1⦌) :
    vertexEquiv Φ ((weightedNerve Φ).δ 1 s) = ⟨s.base.obj 0, s.fib 0⟩ :=
  Sigma.ext rfl (heq_of_eq (.trans
    congr((Φ.obj (s.base.obj 0)).map (Quiver.Hom.op
      $(Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)) (s.fib 0))
    (Functor.map_id_apply _ _ _)))

/-- The target of a `1`-simplex of the weighted nerve. -/
lemma vertexEquiv_δ_zero (s : (weightedNerve Φ) _⦋1⦌) :
    vertexEquiv Φ ((weightedNerve Φ).δ 0 s) =
      ⟨s.base.obj 1, (Φ.obj (s.base.obj 1)).δ 0 (s.fib 1)⟩ := by
  have : SimplexCategory.restrictFront (SimplexCategory.δ (0 : Fin 2)) 0 =
      SimplexCategory.δ (0 : Fin 2) := by
    ext v : 3
    fin_cases v
    exact Fin.ext (SimplexCategory.val_restrictFront_toOrderHom_apply _ _ _)
  exact Sigma.ext rfl (heq_of_eq congr((Φ.obj (s.base.obj 1)).map (Quiver.Hom.op $this) (s.fib 1)))

private lemma subinterval_zero_zero_one :
    SimplexCategory.subinterval 0 0 (Nat.zero_le 1) = SimplexCategory.δ (1 : Fin 2) := by
  ext v
  fin_cases v
  rfl

/-- The `1`-simplex in the family of a `1`-simplex of the weighted nerve starts at the image of the
vertex in the family. -/
lemma map_hom_app_fib_zero (s : (weightedNerve Φ) _⦋1⦌) :
    (Φ.map s.base.hom).app _ (s.fib 0) = (Φ.obj (s.base.obj 1)).δ 1 (s.fib 1) :=
  (s.map_app_fib (i := 0) (j := 1) (Fin.zero_le _)).trans
    congr((Φ.obj (s.base.obj 1)).map (Quiver.Hom.op $subinterval_zero_zero_one) (s.fib 1))

variable {b b' : B} {x : (Φ.obj b) _⦋0⦌} {y : (Φ.obj b') _⦋0⦌}

/-- The edge of the weighted nerve from `(b, x)` to `(b', y)` given by a morphism `f : b ⟶ b'` and
an edge of `Φ.obj b'` from the image of `x` under `Φ.map f` to `y`. -/
-- The string must reduce, so that the simplices of the family have their stated types.
@[expose]
def edgeMk (f : b ⟶ b') (e : (Φ.obj b').Edge ((Φ.map f).app _ x) y) :
    (weightedNerve Φ).Edge ((ι Φ b).app _ x) ((ι Φ b').app _ y) :=
  Edge.mk
    { base := ComposableArrows.mk₁ f
      fib j := match j with
        | ⟨0, _⟩ => x
        | ⟨1, _⟩ => e.edge
      map_app_fib {i j} h := by
        have key (c : B) {n : ℕ} (h : 0 + n ≤ n) (z : (Φ.obj c) _⦋n⦌) :
            (Φ.map (𝟙 c)).app _ z = (Φ.obj c).map (SimplexCategory.subinterval 0 n h).op z := by
          rw [map_subinterval_self, Φ.map_id, NatTrans.id_app, ConcreteCategory.id_apply]
        match i, j, h with
        | ⟨0, _⟩, ⟨0, _⟩, _ => exact key b _ x
        | ⟨0, _⟩, ⟨1, _⟩, _ =>
          refine e.src_eq.symm.trans ?_
          exact congr((Φ.obj b').map (Quiver.Hom.op $(subinterval_zero_zero_one.symm)) e.edge)
        | ⟨1, _⟩, ⟨1, _⟩, _ => exact key b' _ e.edge }
    (by
      exact (vertexEquiv Φ).injective ((vertexEquiv_δ_one _).trans (vertexEquiv_ι_app b x).symm))
    (by
      refine (vertexEquiv Φ).injective ((vertexEquiv_δ_zero _).trans ?_)
      exact (congrArg (Sigma.mk b') e.tgt_eq).trans (vertexEquiv_ι_app b' y).symm)

@[simp]
lemma edgeMk_edge_base (f : b ⟶ b') (e : (Φ.obj b').Edge ((Φ.map f).app _ x) y) :
    (edgeMk f e).edge.base = ComposableArrows.mk₁ f := (rfl)

@[simp]
lemma edgeMk_edge_fib_zero (f : b ⟶ b') (e : (Φ.obj b').Edge ((Φ.map f).app _ x) y) :
    (edgeMk f e).edge.fib 0 = x := (rfl)

@[simp]
lemma edgeMk_edge_fib_one (f : b ⟶ b') (e : (Φ.obj b').Edge ((Φ.map f).app _ x) y) :
    (edgeMk f e).edge.fib 1 = e.edge := (rfl)

private lemma edgeMk_bijective : Function.Bijective
    fun p : Σ f : b ⟶ b', (Φ.obj b').Edge ((Φ.map f).app _ x) y ↦ edgeMk p.1 p.2 := by
  constructor
  · rintro ⟨f, e⟩ ⟨g, e'⟩ h
    have h₁ := Simplex.mk.inj congr(($h).edge)
    obtain rfl : f = g := Arrow.mk_injective _ _ (ComposableArrows.mk₁_eq_mk₁_iff.1 h₁.1)
    exact Sigma.ext rfl (heq_of_eq (Edge.ext (congrFun (eq_of_heq h₁.2) 1)))
  · suffices ∀ (s : Simplex Φ 1) (p q : Σ b, (Φ.obj b) _⦋0⦌)
        (_ : p = ⟨s.base.obj 0, s.fib 0⟩)
        (_ : q = ⟨s.base.obj 1, (Φ.obj (s.base.obj 1)).δ 0 (s.fib 1)⟩),
        ∃ (f : p.1 ⟶ q.1) (e : (Φ.obj q.1).Edge ((Φ.map f).app _ p.2) q.2),
          (edgeMk f e).edge = s by
      intro e
      obtain ⟨f, e', h⟩ := this e.edge ⟨b, x⟩ ⟨b', y⟩
        (by rw [← vertexEquiv_δ_one, e.src_eq, vertexEquiv_ι_app])
        (by rw [← vertexEquiv_δ_zero, e.tgt_eq, vertexEquiv_ι_app])
      exact ⟨⟨f, e'⟩, Edge.ext h⟩
    rintro s _ _ rfl rfl
    refine ⟨s.base.hom, Edge.mk (s.fib 1) (map_hom_app_fib_zero s).symm rfl, ?_⟩
    refine Simplex.ext (ComposableArrows.mk₁_hom s.base) fun j ↦ ?_
    match j with
    | ⟨0, _⟩ => exact congr(($(Φ.map_id (s.base.obj 0))).app _ (s.fib 0))
    | ⟨1, _⟩ => exact congr(($(Φ.map_id (s.base.obj 1))).app _ (s.fib 1))

/-- The edges of the weighted nerve from `(b, x)` to `(b', y)` are the pairs of a morphism
`f : b ⟶ b'` and an edge of `Φ.obj b'` from the image of `x` under `Φ.map f` to `y`. -/
noncomputable def edgeEquiv :
    (weightedNerve Φ).Edge ((ι Φ b).app _ x) ((ι Φ b').app _ y) ≃
      Σ f : b ⟶ b', (Φ.obj b').Edge ((Φ.map f).app _ x) y :=
  (Equiv.ofBijective _ edgeMk_bijective).symm

@[simp]
lemma edgeEquiv_symm_apply (p : Σ f : b ⟶ b', (Φ.obj b').Edge ((Φ.map f).app _ x) y) :
    edgeEquiv.symm p = edgeMk p.1 p.2 := (rfl)

@[simp]
lemma edgeEquiv_edgeMk (f : b ⟶ b') (e : (Φ.obj b').Edge ((Φ.map f).app _ x) y) :
    edgeEquiv (edgeMk f e) = ⟨f, e⟩ :=
  edgeEquiv.apply_symm_apply ⟨f, e⟩

/-- Every edge is given by its morphism and its edge of the value of the diagram. -/
@[simp]
lemma edgeMk_edgeEquiv (e : (weightedNerve Φ).Edge ((ι Φ b).app _ x) ((ι Φ b').app _ y)) :
    edgeMk (edgeEquiv e).1 (edgeEquiv e).2 = e :=
  edgeEquiv.symm_apply_apply e

end VerticesAndEdges

section Const

variable (X : SSet.{max u v})

variable (B) in
/-- The map from the weighted nerve of the constant diagram at `X` to `X`: it sends a simplex to the
last simplex of its family. -/
def constProj : weightedNerve ((Functor.const B).obj X) ⟶ X where
  app n := ↾fun s ↦ s.fib (Fin.last _)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun s ↦ by
    have h₁ : s.fib (f.unop.toOrderHom (Fin.last _)) = _ := s.map_app_fib (Fin.le_last _)
    exact (congrArg _ h₁).trans ((map_restrictFront_map_subinterval X f.unop _ _).trans
      (map_subinterval_self X _ _))

@[simp]
lemma constProj_app {n : SimplexCategoryᵒᵖ} (s : (weightedNerve ((Functor.const B).obj X)).obj n) :
    dsimp% (constProj B X).app n s = s.fib (Fin.last _) := (rfl)

private lemma isIso_lift_constProj :
    IsIso (lift (constProj B X) (π ((Functor.const B).obj X))) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  constructor
  · rintro ⟨b, x, hx⟩ ⟨b', y, hy⟩ h
    obtain rfl : b = b' := congrArg Prod.snd h
    exact Simplex.mk_congr fun j ↦ (hx (Fin.le_last j)).trans
      ((congrArg _ (congrArg Prod.fst h)).trans (hy (Fin.le_last j)).symm)
  · rintro ⟨x, b⟩
    exact ⟨{ base := b
             fib j := X.map
              (SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le)).op x
             map_app_fib _ := (map_subinterval_map_subinterval X _ _ x).symm },
      Prod.ext (map_subinterval_self X _ x) rfl⟩

variable (B) in
/-- The weighted nerve of the constant diagram at `X` is the product of `X` with the nerve of the
indexing category. -/
noncomputable def constIso : weightedNerve ((Functor.const B).obj X) ≅ X ⊗ nerve B :=
  haveI := isIso_lift_constProj (B := B) X
  asIso (lift (constProj B X) (π _))

@[reassoc (attr := simp)]
lemma constIso_hom_fst : (constIso B X).hom ≫ fst X (nerve B) = constProj B X :=
  lift_fst _ _

@[reassoc (attr := simp)]
lemma constIso_hom_snd : (constIso B X).hom ≫ snd X (nerve B) = π _ :=
  lift_snd _ _

end Const

end weightedNerve

section OverPullback

variable {E : SSet.{max u v}} (p : E ⟶ nerve B)

/-- For a simplicial set `E` over the nerve of `B`, the diagram that sends an object `b` to the
pullback of `E` along the nerve of the forgetful functor `Over b ⥤ B`. A morphism `f` acts by
composition with `f` on the objects over `b`. -/
@[expose, simps obj]
noncomputable def overPullback : B ⥤ SSet.{max u v} where
  obj b := pullback p (nerve.overForget b)
  map f := pullback.map _ _ _ _ (𝟙 E) (nerveMap (Over.map f)) (𝟙 _) (by simp) (by simp)
  map_id b := by
    ext : 1 <;> simp [Over.mapId_eq]
  map_comp f g := by
    ext : 1 <;> simp [Over.mapComp_eq]

@[reassoc, simp]
lemma overPullback_map_fst {b b' : B} (f : b ⟶ b') :
    (overPullback p).map f ≫ pullback.fst p (nerve.overForget b') = pullback.fst _ _ :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

@[reassoc, simp]
lemma overPullback_map_snd {b b' : B} (f : b ⟶ b') :
    (overPullback p).map f ≫ pullback.snd p (nerve.overForget b') =
      pullback.snd _ _ ≫ nerveMap (Over.map f) :=
  pullback.lift_snd _ _ _

/-- The action of the diagram `overPullback p` on pairs of simplices. -/
private lemma overPullback_map_pullbackMk {b b' : B} (f : b ⟶ b') {n : ℕ} (x : E _⦋n⦌)
    (y : ComposableArrows (Over b) n) (h) :
    ((overPullback p).map f).app _ (pullbackMk (f := p) (g := nerve.overForget b) x y h) =
      pullbackMk (g := nerve.overForget b') x (y ⋙ Over.map f) (h.trans
        congr(($(nerveMap_overMap_comp_overForget f)).app (op ⦋n⦌) y).symm) := by
  refine pullback_app_ext ?_ ?_
  · exact congr(($(overPullback_map_fst p f)).app _ _).trans
      ((fst_app_pullbackMk _ _ _).trans (fst_app_pullbackMk _ _ _).symm)
  · refine congr(($(overPullback_map_snd p f)).app _ _).trans ?_
    exact (congrArg ((nerveMap (Over.map f)).app _) (snd_app_pullbackMk _ _ _)).trans
      (snd_app_pullbackMk _ _ _).symm

/-- Equal pairs of simplices give equal simplices of the pullback. -/
private lemma pullbackMk_congr {X Y Z : SSet.{w}} {f : X ⟶ Z} {g : Y ⟶ Z} {n : ℕ}
    {x x' : X _⦋n⦌} {y y' : Y _⦋n⦌} (hx : x = x') (hy : y = y') (h : f.app _ x = g.app _ y) :
    pullbackMk x y h = pullbackMk x' y' (hx ▸ hy ▸ h) := by
  subst hx hy
  rfl

/-- The `j`-th simplex in the family of the image of `σ` under `toWeightedNerve p`. -/
private noncomputable def toWeightedNerveFib {n : ℕ} (σ : E _⦋n⦌) (j : Fin (n + 1)) :
    (pullback p (nerve.overForget ((p.app _ σ).obj j))) _⦋j⦌ :=
  pullbackMk (E.map (SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le)).op σ)
    ((p.app _ σ).frontOver j) ((p.naturality_apply _ σ).trans
      (ComposableArrows.overForget_app_frontOver _ j).symm)

private lemma fst_app_toWeightedNerveFib {n : ℕ} (σ : E _⦋n⦌) (j : Fin (n + 1)) :
    (pullback.fst p (nerve.overForget _)).app _ (toWeightedNerveFib p σ j) =
      E.map (SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le)).op σ :=
  fst_app_pullbackMk _ _ _

private lemma snd_app_toWeightedNerveFib {n : ℕ} (σ : E _⦋n⦌) (j : Fin (n + 1)) :
    (pullback.snd p (nerve.overForget _)).app _ (toWeightedNerveFib p σ j) =
      (p.app _ σ).frontOver j :=
  snd_app_pullbackMk _ _ _

private lemma map_toWeightedNerveFib {n : ℕ} (σ : E _⦋n⦌) {i j : Fin (n + 1)} (h : i ≤ j) :
    ((overPullback p).map ((p.app _ σ).map (homOfLE h))).app _ (toWeightedNerveFib p σ i) =
      ((overPullback p).obj ((p.app _ σ).obj j)).map
        (SimplexCategory.subinterval 0 i (by simpa using h)).op (toWeightedNerveFib p σ j) := by
  refine (overPullback_map_pullbackMk p _ _ _ _).trans ?_
  refine Eq.trans ?_ (map_pullbackMk _ _ _ _).symm
  exact pullbackMk_congr (weightedNerve.map_subinterval_map_subinterval E _ _ σ).symm
    (ComposableArrows.frontOver_comp_map (p.app _ σ) h) _

private lemma toWeightedNerveFib_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : E _⦋n⦌) (j : Fin (m + 1))
    (h : p.app _ (E.map f.op σ) = (nerve B).map f.op (p.app _ σ)) :
    ((overPullback p).map (eqToHom congr(($h).obj j))).app _
        (toWeightedNerveFib p (E.map f.op σ) j) =
      ((overPullback p).obj ((p.app _ σ).obj (f.toOrderHom j))).map
        (SimplexCategory.restrictFront f j).op (toWeightedNerveFib p σ (f.toOrderHom j)) := by
  refine (overPullback_map_pullbackMk p _ _ _ _).trans ?_
  refine Eq.trans ?_ (map_pullbackMk _ _ _ _).symm
  exact pullbackMk_congr (weightedNerve.map_restrictFront_map_subinterval E f j σ).symm
    ((ComposableArrows.frontOver_comp_map_eqToHom h j).trans
      (ComposableArrows.frontOver_whiskerLeft (p.app _ σ) f j)) _

/-- The image of an `n`-simplex `σ` under `toWeightedNerve p`. -/
private noncomputable def toWeightedNerveSimplex {n : ℕ} (σ : E _⦋n⦌) :
    weightedNerve.Simplex (overPullback p) n where
  base := p.app _ σ
  fib := toWeightedNerveFib p σ
  map_app_fib := map_toWeightedNerveFib p σ

private lemma toWeightedNerveSimplex_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : E _⦋n⦌) :
    toWeightedNerveSimplex p (E.map f.op σ) = (toWeightedNerveSimplex p σ).map f := by
  have h : p.app _ (E.map f.op σ) = (nerve B).map f.op (p.app _ σ) := p.naturality_apply f.op σ
  refine weightedNerve.Simplex.ext h fun j ↦ ?_
  rw [weightedNerve.Simplex.map_fib]
  exact toWeightedNerveFib_map p f σ j h

/-- The comparison map from a simplicial set `E` over the nerve of `B` to the weighted nerve of the
diagram `b ↦ E ×_{N(B)} N(B/b)`. It sends a simplex `σ` over `b₀ ⟶ ⋯ ⟶ bₙ` to the family whose
`j`-th member is the pair of the restriction of `σ` to its first `j + 1` vertices and the string
`b₀ ⟶ ⋯ ⟶ b_j` with its maps to `b_j`. -/
noncomputable def toWeightedNerve : E ⟶ weightedNerve (overPullback p) where
  app n := ↾fun σ ↦ toWeightedNerveSimplex (n := n.unop.len) p σ
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun σ ↦ toWeightedNerveSimplex_map p f.unop σ

@[reassoc (attr := simp)]
lemma toWeightedNerve_π : toWeightedNerve p ≫ weightedNerve.π _ = p := (rfl)

@[simp]
lemma toWeightedNerve_app_base {n : SimplexCategoryᵒᵖ} (σ : E.obj n) :
    dsimp% ((toWeightedNerve p).app n σ).base = p.app n σ := (rfl)

/-- The first component of the `j`-th simplex of the image of `σ` is the restriction of `σ` to its
first `j + 1` vertices. -/
@[simp]
lemma fst_toWeightedNerve_app_fib {n : SimplexCategoryᵒᵖ} (σ : E.obj n)
    (j : Fin (n.unop.len + 1)) :
    dsimp% (pullback.fst p (nerve.overForget _)).app _ (((toWeightedNerve p).app n σ).fib j) =
      E.map (SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le)).op σ :=
  fst_app_toWeightedNerveFib (n := n.unop.len) p σ j

/-- The second component of the `j`-th simplex of the image of `σ` is the front face
`b₀ ⟶ ⋯ ⟶ b_j` of the string under `σ`, with its maps to `b_j`. -/
@[simp]
lemma snd_toWeightedNerve_app_fib {n : SimplexCategoryᵒᵖ} (σ : E.obj n)
    (j : Fin (n.unop.len + 1)) :
    dsimp% (pullback.snd p (nerve.overForget _)).app _ (((toWeightedNerve p).app n σ).fib j) =
      ((toWeightedNerve p).app n σ).base.frontOver j :=
  snd_app_toWeightedNerveFib (n := n.unop.len) p σ j

end OverPullback

end SSet
