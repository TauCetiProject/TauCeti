/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Compact
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Prod
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Self

/-!
# Corners of the multiplier linking algebra

For a right Hilbert module `E` over `B`, the multiplier linking algebra is the algebra of
adjointable operators on `B ⊕ E`. The maps `coeffCorner` and `endCorner` embed `B` and `L_B(E)`
isometrically into the diagonal corners, as corner embeddings `AdjointableMap.corner` of the two
inclusions. The operator `column B E x` represents a vector in the lower left corner. The two
products with its adjoint recover the inner product and the rank-one operator, and products of
mismatched corners vanish. We work in the full adjointable algebra `L_B(B ⊕ E)`. Its compact ideal
`K_B(B ⊕ E)` gives the usual compact linking algebra with the coefficient corner first.

## References

* L. G. Brown, P. Green and M. A. Rieffel, *Stable isomorphism and strong Morita equivalence
  of C⋆-algebras*, Pacific J. Math. 71 (1977), 349–363, pp. 350–351.
  https://msp.org/pjm/1977/71-2/pjm-v71-n2-p06-s.pdf
-/

public section

open MulOpposite
open scoped WithCStarModule
open CStarModule (rightAction rightAction_apply)

namespace TauCeti.AdjointableMap

section Linking

variable (B E : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]

/-- A vector of `E` as an operator from the first to the second summand of `B ⊕ E`. -/
noncomputable def column :
    E →ₗ[ℂ] AdjointableMap Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E) C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E) where
  toFun x := (inr Bᵐᵒᵖ B E).comp ((toSpanSingleton B x).comp (inl Bᵐᵒᵖ B E).adjoint)
  map_add' x y := by
    have h : toSpanSingleton B (x + y) = toSpanSingleton B x + toSpanSingleton B y :=
      AdjointableMap.ext fun b => by
        rw [add_apply, toSpanSingleton_apply, toSpanSingleton_apply,
          toSpanSingleton_apply]
        simpa only [rightAction_apply] using (rightAction B E b).map_add x y
    rw [h, add_comp, comp_add]
  map_smul' c x := by
    have h : toSpanSingleton B (c • x) = c • toSpanSingleton B x :=
      AdjointableMap.ext fun b => by
        rw [smul_apply, toSpanSingleton_apply, toSpanSingleton_apply]
        simpa only [rightAction_apply] using (rightAction B E b).map_smul c x
    rw [h, smul_comp, comp_smul, RingHom.id_apply]

theorem column_apply (x : E) :
    column B E x = (inr Bᵐᵒᵖ B E).comp ((toSpanSingleton B x).comp (inl Bᵐᵒᵖ B E).adjoint) :=
  (rfl)

@[simp] theorem column_apply_apply (x : E) (z : C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E)) :
    column B E x z = (WithCStarModule.equiv Bᵐᵒᵖ (B × E)).symm (0, op z.1 • x) := by
  rw [column_apply, comp_apply, comp_apply, adjoint_inl_apply, toSpanSingleton_apply, inr_apply]

@[simp] theorem star_column_apply_apply (x : E) (z : C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E)) :
    star (column B E x) z =
      (WithCStarModule.equiv Bᵐᵒᵖ (B × E)).symm (unop (inner Bᵐᵒᵖ x z.2), 0) := by
  rw [star_eq_adjoint, column_apply, adjoint_comp, adjoint_comp, adjoint_adjoint, comp_apply,
    comp_apply, adjoint_inr_apply, adjoint_toSpanSingleton_apply, inl_apply]

/-- The inclusion of `B` into the first diagonal corner of the multiplier linking algebra. -/
noncomputable def coeffCorner :
    B →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E) C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E) :=
  (corner (inl Bᵐᵒᵖ B E) adjoint_inl_comp_inl).comp (mulLeftStarHom B)

theorem coeffCorner_apply (b : B) :
    coeffCorner B E b =
      (inl Bᵐᵒᵖ B E).comp ((mulLeft B b).comp (inl Bᵐᵒᵖ B E).adjoint) := by
  rw [coeffCorner, NonUnitalStarAlgHom.comp_apply, corner_apply, mulLeftStarHom_apply]

@[simp] theorem coeffCorner_apply_apply (b : B) (z : C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E)) :
    coeffCorner B E b z = (WithCStarModule.equiv Bᵐᵒᵖ (B × E)).symm (b * z.1, 0) := by
  rw [coeffCorner_apply, comp_apply, comp_apply, adjoint_inl_apply, mulLeft_apply, inl_apply]

/-- The inclusion of `L_B(E)` as the second diagonal corner of the multiplier linking algebra. -/
noncomputable def endCorner :
    AdjointableMap Bᵐᵒᵖ E E →⋆ₙₐ[ℂ]
      AdjointableMap Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E) C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E) :=
  corner (inr Bᵐᵒᵖ B E) adjoint_inr_comp_inr

theorem endCorner_apply (S : AdjointableMap Bᵐᵒᵖ E E) :
    endCorner B E S = (inr Bᵐᵒᵖ B E).comp (S.comp (inr Bᵐᵒᵖ B E).adjoint) :=
  corner_apply _ _ _

@[simp] theorem endCorner_apply_apply (S : AdjointableMap Bᵐᵒᵖ E E) (z : C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E)) :
    endCorner B E S z = (WithCStarModule.equiv Bᵐᵒᵖ (B × E)).symm (0, S z.2) := by
  rw [endCorner_apply, comp_apply, comp_apply, adjoint_inr_apply, inr_apply]

theorem coeffCorner_injective : Function.Injective (coeffCorner B E) :=
  (corner_injective (inl Bᵐᵒᵖ B E) adjoint_inl_comp_inl).comp
    (isometry_mulLeftStarHom (A := B)).injective

theorem endCorner_injective : Function.Injective (endCorner B E) :=
  corner_injective _ _

/-- The first diagonal corner embedding preserves norms. -/
@[simp] theorem norm_coeffCorner (b : B) : ‖coeffCorner B E b‖ = ‖b‖ := by
  rw [coeffCorner, NonUnitalStarAlgHom.comp_apply, norm_corner, mulLeftStarHom_apply,
    norm_mulLeft]

/-- The second diagonal corner embedding preserves norms. -/
@[simp] theorem norm_endCorner (S : AdjointableMap Bᵐᵒᵖ E E) : ‖endCorner B E S‖ = ‖S‖ := by
  rw [endCorner, norm_corner]

/-- The product of an adjoint column and a column represents the coefficient inner product. -/
@[simp] theorem star_column_mul_column (x y : E) :
    star (column B E x) * column B E y = coeffCorner B E (unop (inner Bᵐᵒᵖ x y)) := by
  have h : (toSpanSingleton B x).adjoint.comp (toSpanSingleton B y) =
      mulLeft B (unop (inner Bᵐᵒᵖ x y)) := AdjointableMap.ext fun a => by
    rw [comp_apply, adjoint_toSpanSingleton_apply, toSpanSingleton_apply,
      CStarModule.inner_smul_right, unop_mul, unop_op, mulLeft_apply]
  rw [mul_def, star_eq_adjoint, column_apply, column_apply, coeffCorner_apply, ← h, adjoint_comp,
    adjoint_comp, adjoint_adjoint]
  simp only [comp_assoc]
  rw [← comp_assoc (inr Bᵐᵒᵖ B E).adjoint (inr Bᵐᵒᵖ B E), adjoint_inr_comp_inr, id_comp]

/-- Multiplying a column by an adjoint column represents the rank-one map `θ_{x,y}`. -/
@[simp] theorem column_mul_star_column (x y : E) :
    column B E x * star (column B E y) = endCorner B E (rankOne Bᵐᵒᵖ x y) := by
  have h : (toSpanSingleton B x).comp (toSpanSingleton B y).adjoint = rankOne Bᵐᵒᵖ x y :=
    AdjointableMap.ext fun a => by
      rw [comp_apply, adjoint_toSpanSingleton_apply, toSpanSingleton_apply, op_unop,
        rankOne_apply]
  rw [mul_def, star_eq_adjoint, column_apply, column_apply, endCorner_apply, ← h,
    adjoint_comp, adjoint_comp, adjoint_adjoint]
  simp only [comp_assoc]
  rw [← comp_assoc (inl Bᵐᵒᵖ B E).adjoint (inl Bᵐᵒᵖ B E), adjoint_inl_comp_inl, id_comp]

@[simp] theorem endCorner_mul_column (S : AdjointableMap Bᵐᵒᵖ E E) (x : E) :
    endCorner B E S * column B E x = column B E (S x) :=
  AdjointableMap.ext fun z => by
    rw [mul_apply_eq_comp, endCorner_apply_apply, column_apply_apply, column_apply_apply,
      WithCStarModule.equiv_symm_snd, S.map_smul_coeff]

/-- Right multiplication of a column by a coefficient acts on its vector on the right. -/
@[simp] theorem column_mul_coeffCorner (x : E) (b : B) :
    column B E x * coeffCorner B E b = column B E (op b • x) := by
  refine AdjointableMap.ext fun z => ?_
  rw [mul_apply_eq_comp, column_apply_apply, coeffCorner_apply_apply, column_apply_apply,
    WithCStarModule.equiv_symm_fst, op_mul, (CStarModule.semigroupAction Bᵐᵒᵖ E).mul_smul]

/-- A map through the adjoint of the first inclusion times a map into the second summand is zero. -/
private theorem comp_adjoint_inl_mul_inr_comp (U : AdjointableMap Bᵐᵒᵖ B C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E))
    (V : AdjointableMap Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E) E) :
    U.comp (inl Bᵐᵒᵖ B E).adjoint * (inr Bᵐᵒᵖ B E).comp V = 0 := by
  rw [mul_def, comp_assoc, ← comp_assoc (inl Bᵐᵒᵖ B E).adjoint, adjoint_inl_comp_inr, zero_comp,
    comp_zero]

/-- A map through the adjoint of the second inclusion times a map into the first summand is
zero. -/
private theorem comp_adjoint_inr_mul_inl_comp (U : AdjointableMap Bᵐᵒᵖ E C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E))
    (V : AdjointableMap Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E) B) :
    U.comp (inr Bᵐᵒᵖ B E).adjoint * (inl Bᵐᵒᵖ B E).comp V = 0 := by
  rw [mul_def, comp_assoc, ← comp_assoc (inr Bᵐᵒᵖ B E).adjoint, adjoint_inr_comp_inl, zero_comp,
    comp_zero]

/-- Two columns multiply to zero. -/
@[simp] theorem column_mul_column (x y : E) : column B E x * column B E y = 0 := by
  rw [column_apply, column_apply, ← comp_assoc]
  exact comp_adjoint_inl_mul_inr_comp B E _ _

@[simp] theorem coeffCorner_mul_column (b : B) (x : E) :
    coeffCorner B E b * column B E x = 0 := by
  rw [coeffCorner_apply, column_apply, ← comp_assoc]
  exact comp_adjoint_inl_mul_inr_comp B E _ _

@[simp] theorem column_mul_endCorner (x : E) (S : AdjointableMap Bᵐᵒᵖ E E) :
    column B E x * endCorner B E S = 0 := by
  rw [column_apply, endCorner_apply, ← comp_assoc]
  exact comp_adjoint_inl_mul_inr_comp B E _ _

/-- The two diagonal corners are orthogonal. -/
@[simp] theorem coeffCorner_mul_endCorner (b : B) (S : AdjointableMap Bᵐᵒᵖ E E) :
    coeffCorner B E b * endCorner B E S = 0 := by
  rw [coeffCorner_apply, endCorner_apply, ← comp_assoc]
  exact comp_adjoint_inl_mul_inr_comp B E _ _

@[simp] theorem endCorner_mul_coeffCorner (S : AdjointableMap Bᵐᵒᵖ E E) (b : B) :
    endCorner B E S * coeffCorner B E b = 0 := by
  rw [endCorner_apply, coeffCorner_apply, ← comp_assoc]
  exact comp_adjoint_inr_mul_inl_comp B E _ _

/-! The products with an adjoint column are the adjoints of the products with a column. -/

@[simp] theorem star_column_mul_star_column (x y : E) :
    star (column B E x) * star (column B E y) = 0 := by
  rw [← star_mul, column_mul_column, star_zero]

@[simp] theorem star_column_mul_coeffCorner (x : E) (b : B) :
    star (column B E x) * coeffCorner B E b = 0 := by
  rw [← star_star (coeffCorner B E b), ← star_mul, ← map_star, coeffCorner_mul_column, star_zero]

@[simp] theorem coeffCorner_mul_star_column (b : B) (x : E) :
    coeffCorner B E b * star (column B E x) = star (column B E (op (star b) • x)) := by
  rw [← star_star (coeffCorner B E b), ← star_mul, ← map_star, column_mul_coeffCorner]

@[simp] theorem star_column_mul_endCorner (x : E) (S : AdjointableMap Bᵐᵒᵖ E E) :
    star (column B E x) * endCorner B E S = star (column B E (S.adjoint x)) := by
  rw [← star_star (endCorner B E S), ← star_mul, ← map_star, endCorner_mul_column,
    star_eq_adjoint S]

@[simp] theorem endCorner_mul_star_column (S : AdjointableMap Bᵐᵒᵖ E E) (x : E) :
    endCorner B E S * star (column B E x) = 0 := by
  rw [← star_star (endCorner B E S), ← star_mul, ← map_star, column_mul_endCorner, star_zero]

/-- A column has the norm of the vector it represents. -/
@[simp] theorem norm_column (x : E) : ‖column B E x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [CStarRing.norm_sq, star_column_mul_column, norm_coeffCorner, norm_unop,
    CStarModule.norm_sq_eq Bᵐᵒᵖ]

/-- The column representation separates vectors. -/
theorem column_injective : Function.Injective (column B E) :=
  (AddMonoidHomClass.isometry_of_norm (column B E) (norm_column B E)).injective

end Linking

end TauCeti.AdjointableMap
