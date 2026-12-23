/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Action.External
public import TauCeti.CategoryTheory.Action.Monoidal

/-!
# Matrix coefficients of an action on an object of a category

Let a monoid `Γ` act on an object `M` of a category `V`. Two morphisms `a : A ⟶ M` and
`b : M ⟶ B` give the matrix coefficient `γ ↦ a ≫ ρ(γ) ≫ b`, a function `Γ → (A ⟶ B)`
(`Action.coefficient`). For an equivariant morphism `g : M ⟶ N` the coefficient of
`(M, a, g ≫ b)` is the coefficient of `(N, a ≫ g, b)`
(`Action.coefficient_comp_hom_left`). If `a` is fixed by `δ`, then the coefficient does not change
when `γ` is replaced by `γ * δ`, and if `b` is fixed by `δ`, then it does not change when `γ` is
replaced by `δ * γ`.

Now let `I ⊕ I → G` act, with two elements `γ₁, γ₂ : I → G` acting through `Sum.elim γ₁ γ₂`. If
`a` is fixed by the diagonal elements `Sum.elim γ γ`, then the coefficient at `Sum.elim γ₁ γ₂`
depends only on `γ₁ * γ₂⁻¹`. The main example is the external tensor product of `P` and `Q`, whose
underlying object is that of `P ⊗ Q`: equivariant morphisms `𝟙 ⟶ P ⊗ Q` and `P ⊗ Q ⟶ 𝟙` are fixed
by the diagonal elements, though in general not by all of `I ⊕ I → G`.

## Main declarations

* `Action.coefficient`: the matrix coefficient of `a : A ⟶ M.V` and `b : M.V ⟶ B`.
* `Action.coefficient_comp_hom_left`: invariance under equivariant morphisms.
* `Action.coefficient_mul_right` and `Action.coefficient_mul_left`: invariance under elements that
  fix `a` or `b`.
* `Action.coefficient_sumElim_eq_mul_inv` and `Action.coefficient_sumElim_conj`: for two blocks of
  legs, the coefficient depends only on `γ₁ * γ₂⁻¹`, up to conjugation.
* `Action.hom_comp_externalProduct_ρ` and `Action.externalProduct_ρ_comp_hom`: equivariant
  morphisms to and from `P ⊗ Q` are fixed by the diagonal.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Definition VIII.4.2.
-/

public section

open CategoryTheory MonoidalCategory

namespace Action

variable {V : Type*} [Category V] {A B : V}

section Coefficient

variable {Γ : Type*} [Monoid Γ] (M : Action V Γ) (a : A ⟶ M.V) (b : M.V ⟶ B)

/-- The matrix coefficient `γ ↦ a ≫ ρ(γ) ≫ b` of an object `M` with an action of `Γ`, for
`a : A ⟶ M.V` and `b : M.V ⟶ B`. -/
def coefficient (γ : Γ) : A ⟶ B :=
  a ≫ (M.ρ γ).asHom ≫ b

/-- The defining formula of `Action.coefficient`. -/
theorem coefficient_def (γ : Γ) : M.coefficient a b γ = a ≫ (M.ρ γ).asHom ≫ b :=
  (rfl)

/-- The coefficient at `1` is the composite of the two morphisms. -/
@[simp]
theorem coefficient_one : M.coefficient a b 1 = a ≫ b := by
  simp [coefficient_def]

/-- The coefficients of a restricted action are the restrictions of the coefficients. -/
theorem coefficient_res {Γ' : Type*} [Monoid Γ'] (f : Γ' →* Γ) (γ : Γ') :
    ((res V f).obj M).coefficient a b γ = M.coefficient a b (f γ) :=
  (rfl)

variable {M} in
/-- An equivariant morphism `g : M ⟶ N` can be moved from one side of a coefficient to the
other. -/
theorem coefficient_comp_hom_left {N : Action V Γ} (g : M ⟶ N) (a : A ⟶ M.V) (b : N.V ⟶ B)
    (γ : Γ) : N.coefficient (a ≫ g.hom) b γ = M.coefficient a (g.hom ≫ b) γ := by
  simp only [coefficient_def, Category.assoc]
  rw [← reassoc_of% (g.comm γ)]

variable {a} in
/-- If `δ` fixes `a`, then the coefficients at `γ * δ` and at `γ` are equal. -/
theorem coefficient_mul_right {δ : Γ} (h : a ≫ (M.ρ δ).asHom = a) (γ : Γ) :
    M.coefficient a b (γ * δ) = M.coefficient a b γ := by
  simp only [coefficient_def, map_mul, End.mul_asHom, Category.assoc, reassoc_of% h]

variable {b} in
/-- If `δ` fixes `b`, then the coefficients at `δ * γ` and at `γ` are equal. -/
theorem coefficient_mul_left {δ : Γ} (h : (M.ρ δ).asHom ≫ b = b) (γ : Γ) :
    M.coefficient a b (δ * γ) = M.coefficient a b γ := by
  simp only [coefficient_def, map_mul, End.mul_asHom, Category.assoc, h]

end Coefficient

/-! ### Two blocks of legs and the diagonal -/

section Diagonal

variable {I G : Type*} [Group G] {M : Action V (I ⊕ I → G)} {a : A ⟶ M.V} {b : M.V ⟶ B}

/-- If the diagonal elements `Sum.elim γ γ` fix `a`, then the coefficient at `Sum.elim γ₁ γ₂`
depends only on `γ₁ * γ₂⁻¹`. -/
theorem coefficient_sumElim_eq_mul_inv (ha : ∀ γ, a ≫ (M.ρ (Sum.elim γ γ)).asHom = a)
    (b : M.V ⟶ B) (γ₁ γ₂ : I → G) :
    M.coefficient a b (Sum.elim γ₁ γ₂) = M.coefficient a b (Sum.elim (γ₁ * γ₂⁻¹) 1) := by
  rw [← M.coefficient_mul_right b (ha γ₂) (Sum.elim (γ₁ * γ₂⁻¹) 1), ← Sum.elim_mul_mul,
    inv_mul_cancel_right, one_mul]

/-- If the diagonal elements `Sum.elim γ γ` fix `a` and `b`, then the coefficient at
`Sum.elim γ 1` does not change when `γ` is conjugated. -/
theorem coefficient_sumElim_conj (ha : ∀ γ, a ≫ (M.ρ (Sum.elim γ γ)).asHom = a)
    (hb : ∀ γ, (M.ρ (Sum.elim γ γ)).asHom ≫ b = b) (γ δ : I → G) :
    M.coefficient a b (Sum.elim (δ * γ * δ⁻¹) 1) = M.coefficient a b (Sum.elim γ 1) := by
  rw [← coefficient_sumElim_eq_mul_inv ha, ← M.coefficient_mul_left a (hb δ) (Sum.elim γ 1),
    ← Sum.elim_mul_mul, mul_one]

end Diagonal

section External

variable [MonoidalCategory V] {I G : Type*} [Monoid G] {P Q : Action V (I → G)}

/-- An equivariant morphism `c : 𝟙 ⟶ P ⊗ Q` is fixed by the diagonal elements of `I ⊕ I → G`
acting on the external tensor product. -/
@[reassoc]
theorem hom_comp_externalProduct_ρ (c : 𝟙_ (Action V (I → G)) ⟶ P ⊗ Q) (γ : I → G) :
    c.hom ≫ ((Action.externalProduct P Q).ρ (Sum.elim γ γ)).asHom = c.hom := by
  rw [externalProduct_ρ, Sum.elim_comp_inl, Sum.elim_comp_inr, ← tensor_ρ]
  exact tensorUnit_hom_comp_ρ c γ

/-- An equivariant morphism `d : P ⊗ Q ⟶ 𝟙` is fixed by the diagonal elements of `I ⊕ I → G`
acting on the external tensor product. -/
@[reassoc]
theorem externalProduct_ρ_comp_hom (d : P ⊗ Q ⟶ 𝟙_ (Action V (I → G))) (γ : I → G) :
    ((Action.externalProduct P Q).ρ (Sum.elim γ γ)).asHom ≫ d.hom = d.hom := by
  rw [externalProduct_ρ, Sum.elim_comp_inl, Sum.elim_comp_inr, ← tensor_ρ]
  exact ρ_comp_tensorUnit_hom d γ

end External

end Action
