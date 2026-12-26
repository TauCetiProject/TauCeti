/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Simplices and boundary extensions in products

For any limiting fan of simplicial sets, its projections detect equality of simplices,
existence of simplices satisfying componentwise predicates, and extension of boundaries
with a prescribed vertex. We also identify the union product with the empty left
subcomplex as the product of the whole left factor with the right subcomplex, and
define the corners `SSet.boundary.cornerVertex` of the boundary of `Δ[n] × Δ[m]`. The components
of the constant map at a vertex `(x, y)` of a product are the constant maps at `x` and `y`
(`SSet.const_mk_comp_fst`, `SSet.const_mk_comp_snd`).
-/

public section

universe v u

open CategoryTheory Limits Simplicial MonoidalCategory

namespace SSet

/-- The union product with empty left subcomplex is the product of the whole left factor
with the right subcomplex. -/
@[simp]
lemma Subcomplex.unionProd_bot_left {X Y : SSet.{u}} (B : Y.Subcomplex) :
    unionProd (⊥ : X.Subcomplex) B = (⊤ : X.Subcomplex).prod B := by
  ext d x
  rw [mem_unionProd_iff, prod_obj, Set.mem_prod]
  simp

open CartesianMonoidalCategory in
/-- The first component of the constant map at a vertex `(x, y)` of a product is constant at `x`. -/
@[reassoc]
lemma const_mk_comp_fst {W X Y : SSet.{u}} (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    (const ((x, y) : (X ⊗ Y : SSet.{u}) _⦋0⦌) : W ⟶ X ⊗ Y) ≫ fst X Y = const x :=
  const_comp _ _

open CartesianMonoidalCategory in
/-- The second component of the constant map at a vertex `(x, y)` of a product is constant at
`y`. -/
@[reassoc]
lemma const_mk_comp_snd {W X Y : SSet.{u}} (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    (const ((x, y) : (X ⊗ Y : SSet.{u}) _⦋0⦌) : W ⟶ X ⊗ Y) ≫ snd X Y = const y :=
  const_comp _ _

/-- The corner `(i, j)` of `Δ[n] × Δ[m]`, as a vertex of the boundary
`Δ[n] × ∂Δ[m] ∪ ∂Δ[n] × Δ[m]`. It lies there unless `n` and `m` are both zero. -/
def boundary.cornerVertex {n m : ℕ} (hnm : n ≠ 0 ∨ m ≠ 0) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    (Subcomplex.unionProd ∂Δ[n] ∂Δ[m] : SSet.{u}) _⦋0⦌ :=
  ⟨(stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j), by
    rw [Subcomplex.mem_unionProd_iff]
    rcases hnm with hn | hm
    · exact Or.inr (by rw [boundary_obj_eq_univ 0 n (Nat.pos_of_ne_zero hn)]; trivial)
    · exact Or.inl (by rw [boundary_obj_eq_univ 0 m (Nat.pos_of_ne_zero hm)]; trivial)⟩

/-- The underlying vertex of `SSet.boundary.cornerVertex` is the given pair of vertices. -/
@[simp]
lemma boundary.cornerVertex_val {n m : ℕ} (hnm : n ≠ 0 ∨ m ≠ 0) (i : Fin (n + 1))
    (j : Fin (m + 1)) :
    (cornerVertex.{u} hnm i j).val =
      (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) :=
  (rfl)

variable {ι : Type v} {X : ι → SSet.{u}} {F : Fan X}

/-- The projections from a product jointly distinguish simplices. -/
lemma simplex_ext_of_isLimit_fan (hF : IsLimit F) {n : ℕ} {x y : F.pt _⦋n⦌}
    (h : ∀ i, (F.proj i).app _ x = (F.proj i).app _ y) : x = y := by
  apply yonedaEquiv.symm.injective
  refine Fan.IsLimit.hom_ext hF _ _ fun i ↦ yonedaEquiv.injective ?_
  simpa only [yonedaEquiv_comp, Equiv.apply_symm_apply] using h i

/-- A componentwise condition on simplices is realizable in a product if and only if
it is realizable in each factor. -/
lemma exists_simplex_iff_of_isLimit_fan (hF : IsLimit F) {n : ℕ} (P : ∀ i, X i _⦋n⦌ → Prop) :
    (∃ x : F.pt _⦋n⦌, ∀ i, P i ((F.proj i).app _ x)) ↔ ∀ i, ∃ y, P i y := by
  constructor
  · rintro ⟨x, hx⟩ i
    exact ⟨_, hx i⟩
  · intro h
    choose y hy using h
    refine ⟨yonedaEquiv (Fan.IsLimit.lift hF fun i ↦ yonedaEquiv.symm (y i)), fun i ↦ ?_⟩
    rw [← yonedaEquiv_comp, Fan.IsLimit.fac, Equiv.apply_symm_apply]
    exact hy i

/-- Every boundary sending `v` to `x` extends to a simplex if and only if, in each factor,
every boundary sending `v` to the corresponding projection of `x` extends to a simplex. -/
lemma extends_boundary_iff_of_isLimit_fan (hF : IsLimit F) (x : F.pt _⦋0⦌)
    {n : ℕ} (v : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) :
    (∀ σ₀ : (∂Δ[n + 1] : SSet) ⟶ F.pt, σ₀.app _ v = x →
      ∃ σ : Δ[n + 1] ⟶ F.pt, σ₀ = ∂Δ[n + 1].ι ≫ σ) ↔
    ∀ i, ∀ σ₀ : (∂Δ[n + 1] : SSet) ⟶ X i, σ₀.app _ v = (F.proj i).app _ x →
      ∃ σ : Δ[n + 1] ⟶ X i, σ₀ = ∂Δ[n + 1].ι ≫ σ := by
  classical
  constructor
  · intro h i σ₀ hσ₀
    let t : ∀ j, (∂Δ[n + 1] : SSet) ⟶ X j :=
      Function.update (fun j ↦ const ((F.proj j).app _ x)) i σ₀
    obtain ⟨σ, hσ⟩ := h (Fan.IsLimit.lift hF t) (by
      refine simplex_ext_of_isLimit_fan hF fun j ↦ ?_
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Fan.IsLimit.fac]
      by_cases hj : j = i
      · subst j
        simpa [t] using hσ₀
      · simp [t, Function.update_of_ne hj])
    refine ⟨σ ≫ F.proj i, ?_⟩
    rw [← Category.assoc, ← hσ, Fan.IsLimit.fac]
    simp [t]
  · intro h σ₀ hσ₀
    choose σ hσ using fun i ↦ h i (σ₀ ≫ F.proj i) (by simp [hσ₀])
    refine ⟨Fan.IsLimit.lift hF σ, Fan.IsLimit.hom_ext hF _ _ fun i ↦ ?_⟩
    rw [Category.assoc, Fan.IsLimit.fac, hσ]

end SSet
