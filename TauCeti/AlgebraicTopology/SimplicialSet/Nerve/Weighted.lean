/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Over
import TauCeti.AlgebraicTopology.SimplicialSet.FrontFace
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.OfEdge
import TauCeti.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The weighted nerve of a diagram of simplicial sets

For a functor `Φ : B ⥤ SSet` on a category `B`, the weighted nerve `Φ.weightedNerve`
(`CategoryTheory.Functor.weightedNerve`) is the simplicial set whose `n`-simplices are the strings
`b₀ ⟶ ⋯ ⟶ bₙ` of composable arrows of `B` with maps `τ_j : Δ[j] ⟶ Φ.obj b_j` for `0 ≤ j ≤ n`, such
that for `i ≤ j` the map `τ_i` followed by `Φ.obj b_i ⟶ Φ.obj b_j` is the restriction of `τ_j` to
the face of the first `i + 1` vertices. It is a simplicial set over the nerve of `B` whose fibre
over `b` is `Φ.obj b`, and a model of the Grothendieck construction of a strict diagram: an edge
from `(b, x)` to `(b', y)` is a morphism `f : b ⟶ b'` with an edge from the image of `x` under
`Φ.map f` to `y`.

By the Yoneda lemma a map `Δ[j] ⟶ Φ.obj b_j` is a `j`-simplex of `Φ.obj b_j`. The simplices are
defined with these simplices (`weightedNerve.Simplex`), on which the simplicial operators compute,
and `weightedNerve.simplexEquiv` translates to maps out of standard simplices.

For `B` with objects in `Type u` and morphisms in `Type v` the nerve of `B` is in `SSet.{max u v}`,
so the values of the diagrams are in `SSet.{max u v}` as well.

## Main definitions

The names below that start with `weightedNerve` are in the namespace `CategoryTheory.Functor`.

* `weightedNerve Φ`: the weighted nerve, with its projection `weightedNerve.π Φ` to `nerve B`.
* `weightedNerve.simplexEquiv`: its simplices as strings with families of maps.
* `weightedNerve.map`: the map induced by a natural transformation of diagrams.
* `weightedNerve.baseChange`: the map induced by a functor to the indexing category.
* `weightedNerve.ι`, `weightedNerve.fiberIso`: the inclusion of `Φ.obj b`, and the isomorphism of
  the fibre over `b` with it.
* `weightedNerve.vertexEquiv`, `weightedNerve.edgeEquiv`: the vertices and the edges.
* `weightedNerve.cylinder Φ f`: for `f : b ⟶ b'`, the homotopy `Φ.obj b ⊗ Δ[1] ⟶ weightedNerve Φ`
  over `f` from the inclusion of `Φ.obj b` to `Φ.map f` followed by the inclusion of `Φ.obj b'`.
* `weightedNerve.constIso`: the weighted nerve of a constant diagram is a product.
* `SSet.toWeightedNerve p`: for `p : E ⟶ nerve B`, the comparison map from `E` to the weighted nerve
  of the diagram `SSet.overPullback p`, which is `b ↦ E ×_{N(B)} N(B/b)`.

## Main results

* `weightedNerve.isPullback_baseChange`: the weighted nerve of `U ⋙ Φ` is the pullback of the
  weighted nerve of `Φ` along `nerveMap U`.
* `weightedNerve.baseChange_id`, `weightedNerve.baseChange_comp`: base change along the identity and
  along a composite.
* `weightedNerve.baseChange_π`, `weightedNerve.ι_baseChange`: base change is compatible with the
  projections and with the inclusions of the values of the diagram.
* `weightedNerve.fiberIso_hom_naturality`: the isomorphism of the fibres is natural in `Φ`.
* `weightedNerve.isIso_ι`: over a category with one object and one morphism the weighted nerve is
  the value of the diagram.
* `weightedNerve.ι₀_cylinder`, `weightedNerve.ι₁_cylinder`, `weightedNerve.cylinder_map`: the ends
  of the homotopy `cylinder Φ f`, and its naturality in `Φ`.
* `SSet.toWeightedNerve_π`: the comparison map is a map over `nerve B`.

## References

* J. Lurie, *Kerodon*, Definition 5.3.3.1 (tag 025X), Remark 5.3.3.7 (tag 0261), Example 5.3.3.8
  (tag 0263) and Notation 5.3.3.23 (tag 036R).
* J. Lurie, *Higher Topos Theory*, §3.2.5, where the weighted nerve is called the relative nerve.
-/

public section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet

universe v u

namespace CategoryTheory.Functor

variable {B : Type u} [Category.{v} B]

namespace weightedNerve

/-- An `n`-simplex of the weighted nerve of `Φ : B ⥤ SSet`: a string `b₀ ⟶ ⋯ ⟶ bₙ` of composable
arrows of `B` and, for each `j`, a `j`-simplex of `Φ.obj b_j`, that is a map `Δ[j] ⟶ Φ.obj b_j`. For
`i ≤ j`, the map `Φ.obj b_i ⟶ Φ.obj b_j` sends the `i`-simplex to the front face `0, …, i` of the
`j`-simplex. See `CategoryTheory.Functor.weightedNerve.simplexEquiv` for the description by maps out
of standard simplices. -/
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
  fib j := (Φ.obj (s.base.obj (f.toOrderHom j))).map (f.restrictFront j).op
    (s.fib (f.toOrderHom j))
  map_app_fib {i j} h := by
    have h₁ := s.map_app_fib (f.toOrderHom.monotone h)
    have h₂ := (Φ.map (s.base.map (homOfLE (f.toOrderHom.monotone h)))).naturality_apply
      (f.restrictFront i).op (s.fib (f.toOrderHom i))
    let X := Φ.obj (s.base.obj (f.toOrderHom j))
    have h₃ := X.map_comp_apply (SimplexCategory.subinterval 0 (f.toOrderHom i)
        (by simpa using f.toOrderHom.monotone h)).op (f.restrictFront i).op
      (s.fib (f.toOrderHom j))
    have h₄ := X.map_comp_apply (f.restrictFront j).op
      (SimplexCategory.subinterval 0 i (by simpa using h)).op (s.fib (f.toOrderHom j))
    rw [← op_comp] at h₃ h₄
    rw [← SimplexCategory.Hom.subinterval_comp_restrictFront f h, h₄] at h₃
    exact h₂.trans ((congrArg _ h₁).trans h₃.symm)

@[simp]
lemma map_id (s : Simplex Φ n) : s.map (𝟙 ⦋n⦌) = s :=
  mk_congr fun j ↦ (congr((Φ.obj (s.base.obj j)).map
    $(congrArg Quiver.Hom.op (SimplexCategory.Hom.restrictFront_id j)) (s.fib j))).trans
      (Functor.map_id_apply _ _ _)

lemma map_comp {l m : ℕ} (f : ⦋l⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) (s : Simplex Φ n) :
    s.map (f ≫ g) = (s.map g).map f :=
  mk_congr fun j ↦ (congr((Φ.obj (s.base.obj (g.toOrderHom (f.toOrderHom j)))).map
    $(congrArg Quiver.Hom.op (SimplexCategory.Hom.restrictFront_comp f g j)) (s.fib _))).trans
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
`CategoryTheory.Functor.weightedNerve.Simplex`. -/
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
        (f.unop.restrictFront j).op (s.fib (f.unop.toOrderHom j)) := (rfl)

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
      (α.app _).naturality_apply (f.unop.restrictFront j).op _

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
  toFun s := ⟨s.base, fun j ↦ SSet.yonedaEquiv.symm (s.fib j), fun i j h ↦ by
    rw [SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_map]
    exact congrArg _ (s.map_app_fib h)⟩
  invFun p :=
    { base := p.1
      fib j := SSet.yonedaEquiv (p.2.val j)
      map_app_fib {i j} h := by
        rw [SSet.yonedaEquiv_naturality, ← p.2.property h, SSet.yonedaEquiv_comp] }
  left_inv s := by exact Simplex.mk_congr fun j ↦ SSet.yonedaEquiv.apply_symm_apply _
  right_inv p := Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun j ↦
    SSet.yonedaEquiv.symm_apply_apply _)))

@[simp]
lemma simplexEquiv_apply_fst {n : ℕ} (s : (weightedNerve Φ) _⦋n⦌) :
    (simplexEquiv Φ n s).1 = s.base := (rfl)

@[simp]
lemma simplexEquiv_apply_snd_coe {n : ℕ} (s : (weightedNerve Φ) _⦋n⦌) (j : Fin (n + 1)) :
    (simplexEquiv Φ n s).2.val j = SSet.yonedaEquiv.symm (s.fib j) := (rfl)

@[simp]
lemma simplexEquiv_symm_apply_base {n : ℕ} (p) :
    ((simplexEquiv Φ n).symm p).base = p.1 := (rfl)

@[simp]
lemma simplexEquiv_symm_apply_fib {n : ℕ} (p) (j : Fin (n + 1)) :
    ((simplexEquiv Φ n).symm p).fib j = SSet.yonedaEquiv (p.2.val j) := (rfl)

/-- A simplicial operator `f` sends the family `τ` to the family whose `j`-th member is the map
`Δ[j] ⟶ Δ[f j]` that `f` induces, followed by `τ (f j)`. -/
lemma simplexEquiv_map_snd_coe {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : (weightedNerve Φ) _⦋n⦌)
    (j : Fin (m + 1)) :
    (simplexEquiv Φ m ((weightedNerve Φ).map f.op s)).2.val j =
      stdSimplex.map (f.restrictFront j) ≫
        (simplexEquiv Φ n s).2.val (f.toOrderHom j) :=
  SSet.yonedaEquiv_symm_map _ _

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

/-- Base change is a map over the map of nerves that `U` induces. -/
@[reassoc (attr := simp)]
lemma baseChange_π : baseChange Φ U ≫ π Φ = π (U ⋙ Φ) ≫ nerveMap U := (rfl)

@[reassoc]
lemma map_whiskerLeft_baseChange (α : Φ ⟶ Ψ) :
    map (Functor.whiskerLeft U α) ≫ baseChange Ψ U = baseChange Φ U ≫ map α := (rfl)

variable (Φ) in
/-- Base change along the identity functor is the map induced by the unitor `𝟭 B ⋙ Φ ≅ Φ`. -/
@[simp]
lemma baseChange_id : baseChange Φ (𝟭 B) = map Φ.leftUnitor.hom := (rfl)

variable (Φ) in
/-- Base change along `V ⋙ U` is base change along `U` after base change along `V`, up to the
associator `(V ⋙ U) ⋙ Φ ≅ V ⋙ U ⋙ Φ`. -/
@[reassoc]
lemma baseChange_comp {B'' : Type u} [Category.{v} B''] (V : B'' ⥤ B') :
    baseChange Φ (V ⋙ U) =
      map (Functor.associator V U Φ).hom ≫ baseChange (U ⋙ Φ) V ≫ baseChange Φ U := (rfl)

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
  map_subinterval_self (Φ.obj b) x

@[reassoc (attr := simp)]
lemma ι_map (α : Φ ⟶ Ψ) (b : B) : ι Φ b ≫ map α = α.app b ≫ ι Ψ b :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Simplex.mk_congr fun _ ↦ (α.app b).naturality_apply _ x

@[reassoc (attr := simp)]
lemma ι_π (b : B) : ι Φ b ≫ π Φ = SSet.const (nerveEquiv.symm b) := (rfl)

/-- Base change along `U` is the identity on the values of the diagram: it sends the inclusion of
the value of `U ⋙ Φ` at `b` to the inclusion of the value of `Φ` at `U.obj b`. -/
@[reassoc (attr := simp)]
lemma ι_baseChange {B' : Type u} [Category.{v} B'] (U : B' ⥤ B) (b : B') :
    ι (U ⋙ Φ) b ≫ baseChange Φ U = ι Φ (U.obj b) := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  have h : (U.mapComposableArrows n.unop.len).obj ((Functor.const _).obj b) =
      (Functor.const _).obj (U.obj b) := Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by simp
  exact Simplex.ext h fun j ↦ congr(($(Φ.map_id (U.obj b))).app _ _)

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
  rw [FunctorToTypes.isIso_iff_bijective]
  intro n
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
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq, ← cancel_mono (Subcomplex.ι _)]
  simp [fiber.map_ι (map α) (map_π α) (nerveEquiv.symm b)]

/-- Over a category with at most one object and no nonidentity morphism, the weighted nerve of a
diagram is its value at an object. -/
instance isIso_ι [Subsingleton B] [Quiver.IsThin B] (b : B) : IsIso (ι Φ b) := by
  rw [FunctorToTypes.isIso_iff_bijective]
  intro n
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
-- The priority is higher than that of `vertexEquiv_apply`.
@[simp high]
lemma vertexEquiv_δ_one (s : (weightedNerve Φ) _⦋1⦌) :
    vertexEquiv Φ ((weightedNerve Φ).δ 1 s) = ⟨s.base.obj 0, s.fib 0⟩ :=
  Sigma.ext rfl (heq_of_eq (.trans
    congr((Φ.obj (s.base.obj 0)).map (Quiver.Hom.op
      $(Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)) (s.fib 0))
    (Functor.map_id_apply _ _ _)))

/-- The target of a `1`-simplex of the weighted nerve. -/
-- The priority is higher than that of `vertexEquiv_apply`.
@[simp high]
lemma vertexEquiv_δ_zero (s : (weightedNerve Φ) _⦋1⦌) :
    vertexEquiv Φ ((weightedNerve Φ).δ 0 s) =
      ⟨s.base.obj 1, (Φ.obj (s.base.obj 1)).δ 0 (s.fib 1)⟩ := by
  have : (SimplexCategory.δ (0 : Fin 2)).restrictFront 0 =
      SimplexCategory.δ (0 : Fin 2) := by
    refine .trans ?_
      ((SimplexCategory.Hom.restrictFront_comp_subinterval (SimplexCategory.δ 0) 0).trans (by simp))
    exact (Category.comp_id _).symm.trans
      congr(_ ≫ $((TauCeti.SimplexCategory.subinterval_zero_eq_id (n := 1) le_rfl).symm))
  exact Sigma.ext rfl (heq_of_eq congr((Φ.obj (s.base.obj 1)).map (Quiver.Hom.op $this) (s.fib 1)))

/-- The `1`-simplex in the family of a `1`-simplex of the weighted nerve starts at the image of the
vertex in the family. -/
lemma map_hom_app_fib_zero (s : (weightedNerve Φ) _⦋1⦌) :
    (Φ.map s.base.hom).app _ (s.fib 0) = (Φ.obj (s.base.obj 1)).δ 1 (s.fib 1) :=
  (s.map_app_fib (i := 0) (j := 1) (Fin.zero_le _)).trans
    (map_subinterval_eq_δ_last _ (s.fib 1))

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
        have key (c : B) {n : ℕ} (z : (Φ.obj c) _⦋n⦌) : (Φ.map (𝟙 c)).app _ z =
            (Φ.obj c).map (SimplexCategory.subinterval 0 n (Nat.zero_add n).le).op z := by
          rw [map_subinterval_self, Φ.map_id, NatTrans.id_app, ConcreteCategory.id_apply]
        match i, j, h with
        | ⟨0, _⟩, ⟨0, _⟩, _ => exact key b x
        | ⟨0, _⟩, ⟨1, _⟩, _ =>
          exact e.src_eq.symm.trans (map_subinterval_eq_δ_last _ e.edge).symm
        | ⟨1, _⟩, ⟨1, _⟩, _ => exact key b' e.edge }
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

section Cylinder

/-- The maps of the diagram compose on simplices. -/
private lemma map_app_map_app {c d e : B} {u : c ⟶ d} {v : d ⟶ e} {w : c ⟶ e} (h : u ≫ v = w)
    {n : SimplexCategoryᵒᵖ} (x : (Φ.obj c).obj n) :
    (Φ.map v).app n ((Φ.map u).app n x) = (Φ.map w).app n x := by
  rw [← h, Φ.map_comp, NatTrans.comp_app_apply]

variable (Φ) {b b' : B} (f : b ⟶ b')

/-- For a morphism `f : b ⟶ b'`, the homotopy `Φ.obj b ⊗ Δ[1] ⟶ weightedNerve Φ` from the inclusion
of `Φ.obj b` to `Φ.map f` followed by the inclusion of `Φ.obj b'`. It sends a pair of a simplex `x`
and an operator `g : ⦋n⦌ ⟶ ⦋1⦌` to the reindexing of the arrow `f` along `g`, with the images of the
front faces of `x`. -/
-- As for the other maps to the weighted nerve, the string must reduce, so that the simplices of the
-- family have their stated types.
@[expose]
def cylinder : Φ.obj b ⊗ Δ[1] ⟶ weightedNerve Φ where
  app n := ↾fun p ↦
    { base := (ComposableArrows.mk₁ f).whiskerLeft
        (SimplexCategory.toCat.map (stdSimplex.objEquiv p.2)).toFunctor
      fib j := (Φ.map ((ComposableArrows.mk₁ f).map (homOfLE (Fin.zero_le _)))).app _
        ((Φ.obj b).map
          (SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le)).op p.1)
      map_app_fib {i j} hij := by
        refine .trans ?_ ((Φ.map _).naturality_apply _ _)
        refine .trans ?_ (congrArg _ (map_subinterval_map_subinterval (Φ.obj b) _ _ p.1).symm)
        exact map_app_map_app ((ComposableArrows.mk₁ f).map_comp (homOfLE (Fin.zero_le _))
          (homOfLE ((stdSimplex.objEquiv p.2).toOrderHom.monotone hij))).symm _ }
  naturality m n g := ConcreteCategory.hom_ext _ _ fun p ↦ by
    refine Simplex.ext rfl fun j ↦ congr(($(Φ.map_id _)).app _ _).trans ?_
    refine (congrArg _ (map_restrictFront_map_subinterval (Φ.obj b) g.unop j p.1).symm).trans ?_
    exact (Φ.map _).naturality_apply _ _

@[simp]
lemma cylinder_app_base {n : SimplexCategoryᵒᵖ} (p : (Φ.obj b ⊗ Δ[1]).obj n) :
    dsimp% ((cylinder Φ f).app n p).base = (ComposableArrows.mk₁ f).whiskerLeft
      (SimplexCategory.toCat.map (stdSimplex.objEquiv p.2)).toFunctor := (rfl)

@[simp]
lemma cylinder_app_fib {n : SimplexCategoryᵒᵖ} (p : (Φ.obj b ⊗ Δ[1]).obj n)
    (j : Fin (n.unop.len + 1)) :
    dsimp% ((cylinder Φ f).app n p).fib j =
      (Φ.map ((ComposableArrows.mk₁ f).map (homOfLE (Fin.zero_le _)))).app _
        ((Φ.obj b).map
          (SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le)).op p.1) := (rfl)

/-- The homotopy `cylinder Φ f` lies over the edge of `f`. -/
@[reassoc (attr := simp)]
lemma cylinder_π : cylinder Φ f ≫ π Φ = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge := by
  ext n p
  exact π_app _

/-- The homotopies `cylinder Φ f` are natural in the diagram. -/
@[reassoc]
lemma cylinder_map (α : Φ ⟶ Ψ) : cylinder Φ f ≫ map α = α.app b ▷ Δ[1] ≫ cylinder Ψ f := by
  ext n p
  exact Simplex.mk_congr fun j ↦ congr(($(α.naturality _)).app _ _).trans
    (congrArg _ ((α.app b).naturality_apply _ p.1))

/-- Over the vertex `0` of `Δ[1]`, the simplices of the family of `cylinder Φ f` at `(x, g)` are the
front faces of `x`. -/
private lemma map_eqToHom_cylinder_app_fib_zero {n : ℕ} (p : (Φ.obj b ⊗ Δ[1]) _⦋n⦌)
    (j : Fin (n + 1)) (hj : (stdSimplex.objEquiv p.2).toOrderHom j = 0)
    (h : (ComposableArrows.mk₁ f).obj ((stdSimplex.objEquiv p.2).toOrderHom j) = b) :
    (Φ.map (eqToHom h)).app _ (((cylinder Φ f).app _ p).fib j) = (Φ.obj b).map
      (SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le)).op p.1 := by
  have key {k : Fin 2} (hk : k = 0) (h : (ComposableArrows.mk₁ f).obj k = b) :
      (ComposableArrows.mk₁ f).map (homOfLE (Fin.zero_le k)) ≫ eqToHom h = 𝟙 b := by
    subst hk
    rw [eqToHom_refl, Category.comp_id]
    exact (ComposableArrows.mk₁ f).map_id 0
  exact (map_app_map_app (key hj h) _).trans congr(($(Φ.map_id b)).app _ _)

/-- Over the vertex `1` of `Δ[1]`, the simplices of the family of `cylinder Φ f` at `(x, g)` are the
images of the front faces of `x` under `Φ.map f`. -/
private lemma map_eqToHom_cylinder_app_fib_one {n : ℕ} (p : (Φ.obj b ⊗ Δ[1]) _⦋n⦌)
    (j : Fin (n + 1)) (hj : (stdSimplex.objEquiv p.2).toOrderHom j = 1)
    (h : (ComposableArrows.mk₁ f).obj ((stdSimplex.objEquiv p.2).toOrderHom j) = b') :
    (Φ.map (eqToHom h)).app _ (((cylinder Φ f).app _ p).fib j) = (Φ.map f).app _ ((Φ.obj b).map
      (SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le)).op p.1) := by
  have key {k : Fin 2} (hk : k = 1) (h : (ComposableArrows.mk₁ f).obj k = b') :
      (ComposableArrows.mk₁ f).map (homOfLE (Fin.zero_le k)) ≫ eqToHom h = f := by
    subst hk
    rw [eqToHom_refl, Category.comp_id]
    -- The arrow of `mk₁ f` from `0` to `1` is `f` by definition.
    rfl
  exact map_app_map_app (key hj h) _

/-- The homotopy `cylinder Φ f` starts at the inclusion of `Φ.obj b`. -/
@[reassoc (attr := simp)]
lemma ι₀_cylinder : ι₀ ≫ cylinder Φ f = ι Φ b := by
  have h : ι₀ ≫ cylinder Φ f ≫ π Φ = ι Φ b ≫ π Φ := by
    rw [cylinder_π, ι_π]
    exact (nerve.edgeMk f).ι₀_snd_yonedaEquiv_symm_edge
  ext n x
  refine Simplex.ext ((π_app _).symm.trans (congr(($h).app n x).trans (π_app _))) fun j ↦ ?_
  exact map_eqToHom_cylinder_app_fib_zero Φ f (n := n.unop.len) (ι₀.app n x) j
    (ι₀_app_snd_apply (m := n.unop.len) x j) _

/-- The homotopy `cylinder Φ f` ends at `Φ.map f`, followed by the inclusion of `Φ.obj b'`. -/
@[reassoc (attr := simp)]
lemma ι₁_cylinder : ι₁ ≫ cylinder Φ f = Φ.map f ≫ ι Φ b' := by
  have h : ι₁ ≫ cylinder Φ f ≫ π Φ = Φ.map f ≫ ι Φ b' ≫ π Φ := by
    rw [cylinder_π, ι_π]
    exact (nerve.edgeMk f).ι₁_snd_yonedaEquiv_symm_edge.trans (comp_const _ _).symm
  ext n x
  refine Simplex.ext ((π_app _).symm.trans (congr(($h).app n x).trans (π_app _))) fun j ↦ ?_
  exact (map_eqToHom_cylinder_app_fib_one Φ f (n := n.unop.len) (ι₁.app n x) j
    (ι₁_app_snd_apply (m := n.unop.len) x j) _).trans ((Φ.map f).naturality_apply _ x)

/-- On `{x} × Δ[1]` the homotopy `cylinder Φ f` is the edge given by `f` and the degenerate edge at
the image of `x`. -/
@[simp]
lemma yonedaEquiv_lift_const_cylinder (x : (Φ.obj b) _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ cylinder Φ f) =
      (edgeMk f (Edge.id ((Φ.map f).app _ x))).edge := by
  have h : (π Φ).app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ cylinder Φ f)) =
      ComposableArrows.mk₁ f := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, cylinder_π, lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply, nerve.edgeMk_edge]
  -- The value of the homotopy is that of `cylinder Φ f` at the pair `p` of the degenerate edge at
  -- `x` and the identity of `⦋1⦌`.
  let p : (Φ.obj b ⊗ Δ[1]) _⦋1⦌ := SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]))
  have hp (j : Fin 2) : (stdSimplex.objEquiv p.2).toOrderHom j = j :=
    stdSimplex.yonedaEquiv_id_apply.{max u v} 1 j
  refine Simplex.ext ((π_app _).symm.trans h) fun j ↦ ?_
  match j with
  | ⟨0, _⟩ =>
    refine (map_eqToHom_cylinder_app_fib_zero Φ f p 0 (hp 0) _).trans ?_
    refine ((Φ.obj b).map_comp_apply (⦋1⦌.const ⦋0⦌ 0).op _ x).symm.trans ?_
    rw [← op_comp, Subsingleton.elim (_ ≫ ⦋1⦌.const ⦋0⦌ 0) (𝟙 ⦋0⦌)]
    exact (Φ.obj b).map_id_apply _ x
  | ⟨1, _⟩ =>
    refine (map_eqToHom_cylinder_app_fib_one Φ f p 1 (hp 1) _).trans ?_
    refine (congrArg _ (map_subinterval_self (Φ.obj b) _)).trans ?_
    exact ((Φ.map f).naturality_apply (⦋1⦌.const ⦋0⦌ 0).op x).trans
      congr((Φ.obj b').map (Quiver.Hom.op $(Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)) _)

end Cylinder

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
      (map_subinterval_self X _))

@[simp]
lemma constProj_app {n : SimplexCategoryᵒᵖ} (s : (weightedNerve ((Functor.const B).obj X)).obj n) :
    dsimp% (constProj B X).app n s = s.fib (Fin.last _) := (rfl)

private lemma isIso_lift_constProj :
    IsIso (lift (constProj B X) (π ((Functor.const B).obj X))) := by
  rw [FunctorToTypes.isIso_iff_bijective]
  intro n
  constructor
  · rintro ⟨b, x, hx⟩ ⟨b', y, hy⟩ h
    obtain rfl : b = b' := congrArg _root_.Prod.snd h
    exact Simplex.mk_congr fun j ↦ (hx (Fin.le_last j)).trans
      ((congrArg _ (congrArg _root_.Prod.fst h)).trans (hy (Fin.le_last j)).symm)
  · rintro ⟨x, b⟩
    exact ⟨{ base := b
             fib j := X.map
              (SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le)).op x
             map_app_fib _ := (map_subinterval_map_subinterval X _ _ x).symm },
      _root_.Prod.ext (map_subinterval_self X x) rfl⟩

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

end CategoryTheory.Functor

namespace SSet

open FunctorToTypes

variable {B : Type u} [Category.{v} B] {E : SSet.{max u v}} (p : E ⟶ nerve B)

/-- The `j`-th simplex in the family of the image of `σ` under `toWeightedNerve p`. -/
private noncomputable def toWeightedNerveFib {n : ℕ} (σ : E _⦋n⦌) (j : Fin (n + 1)) :
    (pullback p (nerve.overForget ((p.app _ σ).obj j))) _⦋j⦌ :=
  pullbackMk (E.map (SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le)).op σ)
    ((p.app _ σ).frontOver j) ((p.naturality_apply _ σ).trans
      (ComposableArrows.overForget_app_frontOver _ j).symm)

private lemma map_toWeightedNerveFib {n : ℕ} (σ : E _⦋n⦌) {i j : Fin (n + 1)} (h : i ≤ j) :
    ((overPullback p).map ((p.app _ σ).map (homOfLE h))).app _ (toWeightedNerveFib p σ i) =
      ((overPullback p).obj ((p.app _ σ).obj j)).map
        (SimplexCategory.subinterval 0 i (by simpa using h)).op (toWeightedNerveFib p σ j) := by
  refine (overPullback_map_pullbackMk p _ _ _ _).trans ?_
  refine Eq.trans ?_ (map_pullbackMk _ _ _ _).symm
  exact pullbackMk_congr (map_subinterval_map_subinterval E _ _ σ).symm
    (ComposableArrows.frontOver_comp_map (p.app _ σ) h) _

private lemma toWeightedNerveFib_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : E _⦋n⦌) (j : Fin (m + 1))
    (h : p.app _ (E.map f.op σ) = (nerve B).map f.op (p.app _ σ)) :
    ((overPullback p).map (eqToHom congr(($h).obj j))).app _
        (toWeightedNerveFib p (E.map f.op σ) j) =
      ((overPullback p).obj ((p.app _ σ).obj (f.toOrderHom j))).map
        (f.restrictFront j).op (toWeightedNerveFib p σ (f.toOrderHom j)) := by
  refine (overPullback_map_pullbackMk p _ _ _ _).trans ?_
  refine Eq.trans ?_ (map_pullbackMk _ _ _ _).symm
  exact pullbackMk_congr (map_restrictFront_map_subinterval E f j σ).symm
    ((ComposableArrows.frontOver_comp_map_eqToHom h j).trans
      (ComposableArrows.frontOver_whiskerLeft (p.app _ σ) f j)) _

/-- The image of an `n`-simplex `σ` under `toWeightedNerve p`. -/
private noncomputable def toWeightedNerveSimplex {n : ℕ} (σ : E _⦋n⦌) :
    Functor.weightedNerve.Simplex (overPullback p) n where
  base := p.app _ σ
  fib := toWeightedNerveFib p σ
  map_app_fib := map_toWeightedNerveFib p σ

private lemma toWeightedNerveSimplex_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : E _⦋n⦌) :
    toWeightedNerveSimplex p (E.map f.op σ) = (toWeightedNerveSimplex p σ).map f := by
  have h : p.app _ (E.map f.op σ) = (nerve B).map f.op (p.app _ σ) := p.naturality_apply f.op σ
  refine Functor.weightedNerve.Simplex.ext h fun j ↦ ?_
  rw [Functor.weightedNerve.Simplex.map_fib]
  exact toWeightedNerveFib_map p f σ j h

/-- The comparison map from a simplicial set `E` over the nerve of `B` to the weighted nerve of the
diagram `b ↦ E ×_{N(B)} N(B/b)`. It sends a simplex `σ` over `b₀ ⟶ ⋯ ⟶ bₙ` to the family whose
`j`-th member is the pair of the restriction of `σ` to its first `j + 1` vertices and the string
`b₀ ⟶ ⋯ ⟶ b_j` with its maps to `b_j`. -/
noncomputable def toWeightedNerve : E ⟶ (overPullback p).weightedNerve where
  app n := ↾fun σ ↦ toWeightedNerveSimplex (n := n.unop.len) p σ
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun σ ↦ toWeightedNerveSimplex_map p f.unop σ

@[reassoc (attr := simp)]
lemma toWeightedNerve_π : toWeightedNerve p ≫ Functor.weightedNerve.π _ = p := (rfl)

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
  fst_app_pullbackMk _ _ _

/-- The second component of the `j`-th simplex of the image of `σ` is the front face
`b₀ ⟶ ⋯ ⟶ b_j` of the string under `σ`, with its maps to `b_j`. -/
@[simp]
lemma snd_toWeightedNerve_app_fib {n : SimplexCategoryᵒᵖ} (σ : E.obj n)
    (j : Fin (n.unop.len + 1)) :
    dsimp% (pullback.snd p (nerve.overForget _)).app _ (((toWeightedNerve p).app n σ).fib j) =
      ((toWeightedNerve p).app n σ).base.frontOver j :=
  snd_app_pullbackMk _ _ _

end SSet
