/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Limits
import TauCeti.CategoryTheory.Action.Rigid
import TauCeti.CategoryTheory.Monoidal.Rigid.TripleContraction
public import TauCeti.CategoryTheory.Action.External
public import TauCeti.CategoryTheory.Action.Monoidal
public import Mathlib.CategoryTheory.Monoidal.End
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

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

For an exact pairing of actions `(M, N)`, the coefficient of the external product of `M`, `N` and
`M` with the coevaluation and evaluation inserted at the endpoints gives the coefficient of `M`
at the product of the first element, the inverse of the second, and the third.

Finally let `T : C ⥤ Action V Γ` be a strong monoidal functor, so that `Γ` acts on the values of a
monoidal functor from `C` to `V`. For morphisms `a : 𝟙 ⟶ X ⊗ Y` and `b : X ⊗ Y ⟶ 𝟙` of `C`, let
`γ₁` act on `T.obj X` and `γ₂` on `T.obj Y` between the images of `a` and `b`. This gives an
endomorphism of the unit of `V`, `CategoryTheory.Functor.twoLegCoefficient`. The image of `a` is
equivariant for the simultaneous action of `Γ` on both factors only, and so this endomorphism
depends only on `γ₁ * γ₂⁻¹`, and at `γ₁ = γ₂` it is the image of `a ≫ b`. If `a ≫ b` is
multiplication by a scalar `r` and `T` is linear, then the value at `γ₁ = γ₂` is multiplication by
`r` (`CategoryTheory.Functor.twoLegCoefficient_self_eq_smul`). The case of an exact pairing `(X, Y)`
is in `TauCeti/CategoryTheory/Monoidal/Rigid/Functor/Action.lean`.

## Main declarations

* `Action.coefficient_externalProduct_sumElim_eq_mul_inv_mul`: the triple relation for an exact
  pairing of actions.
* `Action.coefficient`: the matrix coefficient of `a : A ⟶ M.V` and `b : M.V ⟶ B`.
* `Action.coefficient_comp_hom_left`: invariance under equivariant morphisms.
* `Action.coefficient_iso`: transport of both endpoints along an equivariant isomorphism.
* `Action.coefficient_mul_right` and `Action.coefficient_mul_left`: invariance under elements that
  fix `a` or `b`.
* `Action.coefficient_sumElim_eq_mul_inv` and `Action.coefficient_sumElim_conj`: for two blocks of
  legs, the coefficient depends only on `γ₁ * γ₂⁻¹`, up to conjugation.
* `Action.hom_comp_externalProduct_ρ` and `Action.externalProduct_ρ_comp_hom`: equivariant
  morphisms to and from `P ⊗ Q` are fixed by the diagonal.
* `CategoryTheory.Functor.twoLegCoefficient`: the endomorphism of the unit given by `a`, `b`, `γ₁`
  and `γ₂`.
* `CategoryTheory.Functor.twoLegCoefficient_eq_mul_inv` and
  `CategoryTheory.Functor.twoLegCoefficient_self`: dependence on `γ₁ * γ₂⁻¹`, and the value on the
  diagonal.
* `CategoryTheory.Functor.twoLegCoefficient_eq_coefficient`: `twoLegCoefficient` as a matrix
  coefficient of an external tensor product.
* `CategoryTheory.Functor.twoLegCoefficient_app_eq_smul`: for endofunctors, if the functor
  underlying `T.obj Y` is `R`-linear, then a scalar of `R` by which the actions of `γ₁` and `γ₂` on
  `T.obj X` differ at an object is a factor of the value there.
* `CategoryTheory.Functor.twoLegCoefficient_comp_tensorHom` and
  `CategoryTheory.NatTrans.twoLegCoefficient_eq`: naturality in `X`, `Y` and in `T`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Theorem VIII.4.1, Definition VIII.4.2 and Proposition IX.6.5.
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
@[simp]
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

variable {M} in
/-- Transporting both endpoints along an equivariant isomorphism preserves a coefficient. -/
@[simp]
theorem coefficient_iso {N : Action V Γ} (e : M ≅ N) (a : A ⟶ M.V) (b : M.V ⟶ B) (γ : Γ) :
    N.coefficient (a ≫ e.hom.hom) (e.inv.hom ≫ b) γ = M.coefficient a b γ := by
  rw [coefficient_comp_hom_left, hom_inv_hom_assoc]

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

section Triple

variable [MonoidalCategory V] {I G : Type*} [Group G] (M N : Action V (I → G))
  [ExactPairing M N]

/-- For an exact pairing of actions, insert the coevaluation before the input and apply the
evaluation after the output on the last two factors. The resulting coefficient of the external
product at `(x, y, z)` is the coefficient of `M` at `x * y⁻¹ * z`. -/
theorem coefficient_externalProduct_sumElim_eq_mul_inv_mul (a : A ⟶ M.V) (b : M.V ⟶ B)
    (x y z : I → G) :
    (M.externalProduct (N.externalProduct M)).coefficient
      (a ≫ (λ_ M.V).inv ≫ (η_ M N).hom ▷ M.V ≫ (α_ M.V N.V M.V).hom)
      (M.V ◁ (ε_ M N).hom ≫ (ρ_ M.V).hom ≫ b) (Sum.elim x (Sum.elim y z)) =
    M.coefficient a b (x * y⁻¹ * z) := by
  let p := (forget V (I → G)).mapExactPairing M N
  let : HasRightDual M.V := { rightDual := N.V, exact := p }
  have he : ε_ M.V M.Vᘁ = (ε_ M N).hom := by
    -- The chosen dual has pairing p, the image under the strict forgetful functor.
    exact ((forget V (I → G)).mapExactPairing_evaluation M N).trans (by simp)
  have hc : η_ M.V M.Vᘁ = (η_ M N).hom := by
    exact ((forget V (I → G)).mapExactPairing_coevaluation M N).trans (by simp)
  have hm : (N.ρ y).asHom = (M.ρ y⁻¹).asHomᘁ :=
    (ρ_eq_rightMate M N y).trans (TauCeti.rightAdjointMate_eq_rightMate (M.ρ y⁻¹).asHom).symm
  rw [coefficient_def, coefficient_def, externalProduct_ρ, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [externalProduct_ρ, Sum.elim_comp_inl, Sum.elim_comp_inr, hm]
  rw [← he, ← hc]
  rw [← M.ρ.tripleContraction_asHom_eq_asHom_mul_inv_mul x y z, Quiver.Hom.tripleContraction_def]
  -- The local right dual is N.V, so both sides use the same associator.
  simp only [Category.assoc]
  refine congrArg (fun t ↦ a ≫ (λ_ M.V).inv ≫ t) ?_
  exact Category.assoc (η_ M.V M.Vᘁ ▷ M.V) (α_ M.V M.Vᘁ M.V).hom _

end Triple

end Action

/-! ### Coefficients of a monoidal functor to actions -/

namespace CategoryTheory

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

namespace Functor

variable {C : Type*} [Category* C] [MonoidalCategory C] {V : Type*} [Category* V]
  [MonoidalCategory V]

section Monoid

variable {Γ : Type*} [Monoid Γ] (T : C ⥤ Action V Γ) [T.Monoidal] {X Y : C}

/-- For a strong monoidal functor `T : C ⥤ Action V Γ` and morphisms `a : 𝟙 ⟶ X ⊗ Y` and
`b : X ⊗ Y ⟶ 𝟙`, the endomorphism of the unit of `V` given by the image of `a`, the action of `γ₁`
on `T.obj X` and of `γ₂` on `T.obj Y`, and the image of `b`. -/
def twoLegCoefficient (a : 𝟙_ C ⟶ X ⊗ Y) (b : X ⊗ Y ⟶ 𝟙_ C) (γ₁ γ₂ : Γ) : 𝟙_ V ⟶ 𝟙_ V :=
  (ε T ≫ T.map a ≫ δ T X Y).hom ≫
    (((T.obj X).ρ γ₁).asHom ⊗ₘ ((T.obj Y).ρ γ₂).asHom) ≫ (μ T X Y ≫ T.map b ≫ η T).hom

/-- The defining formula of `CategoryTheory.Functor.twoLegCoefficient`. -/
theorem twoLegCoefficient_def (a : 𝟙_ C ⟶ X ⊗ Y) (b : X ⊗ Y ⟶ 𝟙_ C) (γ₁ γ₂ : Γ) :
    T.twoLegCoefficient a b γ₁ γ₂ = (ε T ≫ T.map a ≫ δ T X Y).hom ≫
      (((T.obj X).ρ γ₁).asHom ⊗ₘ ((T.obj Y).ρ γ₂).asHom) ≫ (μ T X Y ≫ T.map b ≫ η T).hom :=
  (rfl)

/-- If the same element acts on both factors, then `twoLegCoefficient` is the image of `a ≫ b`. -/
@[simp]
theorem twoLegCoefficient_self (a : 𝟙_ C ⟶ X ⊗ Y) (b : X ⊗ Y ⟶ 𝟙_ C) (γ : Γ) :
    T.twoLegCoefficient a b γ γ = (ε T ≫ T.map (a ≫ b) ≫ η T).hom := by
  rw [twoLegCoefficient_def, ← Action.tensor_ρ, Action.ρ_comp_tensorUnit_hom, ← Action.comp_hom]
  simp

/-- `twoLegCoefficient` does not change when `γ₁` and `γ₂` are multiplied on the right by the same
element, because the image of `a` is invariant. -/
theorem twoLegCoefficient_mul_right (a : 𝟙_ C ⟶ X ⊗ Y) (b : X ⊗ Y ⟶ 𝟙_ C) (γ₁ γ₂ δ : Γ) :
    T.twoLegCoefficient a b (γ₁ * δ) (γ₂ * δ) = T.twoLegCoefficient a b γ₁ γ₂ := by
  simp only [twoLegCoefficient_def, map_mul, End.mul_asHom, ← tensorHom_comp_tensorHom_assoc,
    ← Action.tensor_ρ (X := T.obj X) (Y := T.obj Y) (g := δ)]
  rw [Action.tensorUnit_hom_comp_ρ_assoc]

/-- `twoLegCoefficient` does not change when `γ₁` and `γ₂` are multiplied on the left by the same
element, because the image of `b` is invariant. -/
theorem twoLegCoefficient_mul_left (a : 𝟙_ C ⟶ X ⊗ Y) (b : X ⊗ Y ⟶ 𝟙_ C) (γ₁ γ₂ δ : Γ) :
    T.twoLegCoefficient a b (δ * γ₁) (δ * γ₂) = T.twoLegCoefficient a b γ₁ γ₂ := by
  simp only [twoLegCoefficient_def, map_mul, End.mul_asHom, ← tensorHom_comp_tensorHom_assoc,
    ← Action.tensor_ρ (X := T.obj X) (Y := T.obj Y) (g := δ)]
  rw [Action.ρ_comp_tensorUnit_hom]

/-- Morphisms `f : X ⟶ X'` and `g : Y ⟶ Y'` can be moved from `a` to `b`. -/
theorem twoLegCoefficient_comp_tensorHom {X' Y' : C} (a : 𝟙_ C ⟶ X ⊗ Y) (f : X ⟶ X') (g : Y ⟶ Y')
    (b : X' ⊗ Y' ⟶ 𝟙_ C) (γ₁ γ₂ : Γ) :
    T.twoLegCoefficient (a ≫ (f ⊗ₘ g)) b γ₁ γ₂ = T.twoLegCoefficient a ((f ⊗ₘ g) ≫ b) γ₁ γ₂ := by
  simp only [twoLegCoefficient_def, map_comp, Category.assoc, ← δ_natural, ← μ_natural_assoc,
    Action.comp_hom, Action.tensorHom_hom, tensorHom_comp_tensorHom_assoc, Action.Hom.comm]

/-- For `X = Y = 𝟙_ C`, both `γ₁` and `γ₂` act trivially, so `twoLegCoefficient` is the image of
`a ≫ b` for all `γ₁` and `γ₂`. -/
theorem twoLegCoefficient_tensorUnit (a : 𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C) (b : 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C) (γ₁ γ₂ : Γ) :
    T.twoLegCoefficient a b γ₁ γ₂ = (ε T ≫ T.map (a ≫ b) ≫ η T).hom := by
  have h (γ : Γ) : ((T.obj (𝟙_ C)).ρ γ).asHom = 𝟙 _ := by
    -- The unit comparison is invariant, and it is an isomorphism.
    have : IsIso (ε T).hom := inferInstanceAs (IsIso ((Action.forget V Γ).map (ε T)))
    rw [← cancel_epi (ε T).hom, Action.tensorUnit_hom_comp_ρ, Category.comp_id]
  rw [← T.twoLegCoefficient_self a b 1, twoLegCoefficient_def, twoLegCoefficient_def]
  simp only [h]

/-- If `a ≫ b` is multiplication by a scalar `r` and `T` is linear, then `twoLegCoefficient` on the
diagonal is multiplication by `r`. For example, let `X` be a finite-dimensional vector space, `a`
the coevaluation of `(X, Xᘁ)` and `b` the braiding followed by the evaluation. Then `r` is the
dimension of `X`. -/
theorem twoLegCoefficient_self_eq_smul {R : Type*} [Semiring R] [Preadditive C]
    [CategoryTheory.Linear R C] [Preadditive V] [CategoryTheory.Linear R V] [T.Linear R]
    {a : 𝟙_ C ⟶ X ⊗ Y} {b : X ⊗ Y ⟶ 𝟙_ C} {r : R} (h : a ≫ b = r • 𝟙 (𝟙_ C)) (γ : Γ) :
    T.twoLegCoefficient a b γ γ = r • 𝟙 (𝟙_ V) := by
  rw [twoLegCoefficient_self, h, T.map_smul, Linear.smul_comp, Linear.comp_smul]
  simp

end Monoid

section Endofunctor

attribute [local instance] endofunctorMonoidalCategory

variable {D : Type*} [Category* D] {Γ : Type*} [Monoid Γ] (T : C ⥤ Action (D ⥤ D) Γ) [T.Monoidal]
  {X Y : C}

/-- Let `T` have values in endofunctors, and suppose that the functor `(T.obj Y).V` is `R`-linear.
Suppose also that on an object `A` the action of `γ₁` on the functor `T.obj X` is the multiple by
`r` in `R` of the action of `γ₂`. Then on `A` the value of `twoLegCoefficient` at `(γ₁, δ)` is the
multiple by `r` of its value at `(γ₂, δ)`. -/
theorem twoLegCoefficient_app_eq_smul {R : Type*} [Semiring R] [Preadditive D]
    [CategoryTheory.Linear R D] [(T.obj Y).V.Linear R] (a : 𝟙_ C ⟶ X ⊗ Y)
    (b : X ⊗ Y ⟶ 𝟙_ C) {γ₁ γ₂ : Γ} (δ : Γ) {A : D} {r : R}
    (h : ((T.obj X).ρ γ₁).asHom.app A = r • ((T.obj X).ρ γ₂).asHom.app A) :
    (T.twoLegCoefficient a b γ₁ δ).app A = r • (T.twoLegCoefficient a b γ₂ δ).app A := by
  simp only [twoLegCoefficient_def, NatTrans.comp_app, endofunctorMonoidalCategory_tensorMap_app, h,
    Functor.map_smul, Linear.smul_comp, Linear.comp_smul]

end Endofunctor

section Group

variable {Γ : Type*} [Group Γ] (T : C ⥤ Action V Γ) [T.Monoidal] {X Y : C}
  (a : 𝟙_ C ⟶ X ⊗ Y) (b : X ⊗ Y ⟶ 𝟙_ C)

/-- `twoLegCoefficient` depends only on `γ₁ * γ₂⁻¹`: the image of `a` absorbs the simultaneous
action of `γ₂` on both factors. -/
theorem twoLegCoefficient_eq_mul_inv (γ₁ γ₂ : Γ) :
    T.twoLegCoefficient a b γ₁ γ₂ = T.twoLegCoefficient a b (γ₁ * γ₂⁻¹) 1 := by
  simpa using T.twoLegCoefficient_mul_right a b (γ₁ * γ₂⁻¹) 1 γ₂

/-- `twoLegCoefficient` does not change when `γ₁` and `γ₂` are conjugated by the same element. -/
theorem twoLegCoefficient_conj (γ₁ γ₂ δ : Γ) :
    T.twoLegCoefficient a b (δ * γ₁ * δ⁻¹) (δ * γ₂ * δ⁻¹) = T.twoLegCoefficient a b γ₁ γ₂ := by
  rw [twoLegCoefficient_mul_right, twoLegCoefficient_mul_left]

end Group

section External

variable {I G : Type*} [Monoid G] (T : C ⥤ Action V (I → G)) [T.Monoidal] {X Y : C}

/-- For an action of `I → G`, `twoLegCoefficient` is the matrix coefficient, at the element
`Sum.elim γ₁ γ₂` of `I ⊕ I → G`, of the external tensor product of `T.obj X` and `T.obj Y`. -/
theorem twoLegCoefficient_eq_coefficient (a : 𝟙_ C ⟶ X ⊗ Y) (b : X ⊗ Y ⟶ 𝟙_ C) (γ₁ γ₂ : I → G) :
    T.twoLegCoefficient a b γ₁ γ₂ =
      (Action.externalProduct (T.obj X) (T.obj Y)).coefficient (ε T ≫ T.map a ≫ δ T X Y).hom
        (μ T X Y ≫ T.map b ≫ η T).hom (Sum.elim γ₁ γ₂) := by
  have h := Action.externalProduct_ρ (T.obj X) (T.obj Y) (Sum.elim γ₁ γ₂)
  rw [Sum.elim_comp_inl, Sum.elim_comp_inr] at h
  rw [twoLegCoefficient_def, ← h]
  -- The external tensor product has the underlying object of `T.obj X ⊗ T.obj Y`.
  exact (Action.coefficient_def (Action.externalProduct (T.obj X) (T.obj Y)) _ _ _).symm

end External

end Functor

/-- `twoLegCoefficient` is natural in the functor: it is the same for two strong monoidal functors
related by a monoidal natural transformation. -/
theorem NatTrans.twoLegCoefficient_eq {C : Type*} [Category* C] [MonoidalCategory C] {V : Type*}
    [Category* V] [MonoidalCategory V] {Γ : Type*} [Monoid Γ] {T T' : C ⥤ Action V Γ} [T.Monoidal]
    [T'.Monoidal] (τ : T ⟶ T') [τ.IsMonoidal] {X Y : C} (a : 𝟙_ C ⟶ X ⊗ Y) (b : X ⊗ Y ⟶ 𝟙_ C)
    (γ₁ γ₂ : Γ) : T.twoLegCoefficient a b γ₁ γ₂ = T'.twoLegCoefficient a b γ₁ γ₂ := by
  simp only [Functor.twoLegCoefficient_def]
  rw [← NatTrans.tensorHom_app_comp_μ_map_comp_η τ b,
    ← NatTrans.ε_map_comp_δ_comp_tensorHom_app τ a]
  simp only [Action.comp_hom, Action.tensorHom_hom, Category.assoc, tensorHom_comp_tensorHom_assoc,
    Action.Hom.comm]

end CategoryTheory
