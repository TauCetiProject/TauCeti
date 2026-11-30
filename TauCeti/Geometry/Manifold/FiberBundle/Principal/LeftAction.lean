/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Right
import TauCeti.Geometry.Manifold.Algebra.LieGroup

/-!
# Converting left principal actions on total spaces

For a left action on a total space `M` over `B` with projection `π : M → B`, the converted
right action is the `MulAction Gᵐᵒᵖ (LeftToRightAction G M)` from
`TauCeti.Algebra.Group.Action.LeftToRight`: `op g • equiv G M x = equiv G M (g⁻¹ • x)`.
The right-action law `op (g * h) • u = op h • (op g • u)` follows by rewriting with
`MulOpposite.op_mul` and `mul_smul`.

The converted action preserves the transported projection by
`LeftToRightAction.comp_equiv_symm_op_smul_of_smul`, and points over the same base point
still have a unique transporter by `LeftToRightAction.existsUnique_op_smul_eq_of_proj_eq`.
These fibrewise facts require only a projection, not a bundle atlas or smoothness.

For the converted type copy, the sign is given by
`LeftToRightAction.mfderiv_equiv_symm_rightFundamentalVectorField_of_mdifferentiableAt`
from `TauCeti.Geometry.Lie.FundamentalVectorField.Right`. If the right action is already
present on the original total space, `rightFundamentalVectorField_eq_neg_of_op_smul`
compares both fields directly, without transporting tangent vectors between spaces.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §10.2 and §10.6.
-/

public section

open Function Manifold MulOpposite
open scoped ContDiff Manifold

namespace TauCeti

namespace LeftToRightAction

variable {G M B : Type*} [Group G] [MulAction G M]

/-- The converted action satisfies the right-action law. -/
theorem op_mul_smul (g h : G) (u : LeftToRightAction G M) : op (g * h) • u = op h • (op g • u) := by
  rw [MulOpposite.op_mul, mul_smul]
/-- If the left action preserves `π`, then the converted right action preserves the
transported projection `π ∘ (equiv G M).symm`. -/
theorem comp_equiv_symm_op_smul_of_smul (π : M → B) (hπ : ∀ (g : G) (x : M), π (g • x) = π x)
    (g : G) (y : LeftToRightAction G M) :
    (π ∘ (equiv G M).symm) (op g • y) = (π ∘ (equiv G M).symm) y := by
  simpa only [comp_apply, equiv_symm_op_smul] using hπ g⁻¹ ((equiv G M).symm y)

/-- Between the transported points `equiv G M x` and `equiv G M y`, the right action
has a unique transporter exactly when the original left action does. In particular,
freeness and transitivity on each fibre are preserved together. -/
theorem existsUnique_op_smul_eq_iff (x y : M) :
    (∃! g : G, op g • equiv G M x = equiv G M y) ↔ ∃! g : G, g • x = y := by
  exact (Equiv.inv G).existsUnique_congr fun g => by
    simp only [op_smul_equiv, Equiv.apply_eq_iff_eq, Equiv.inv_apply]

/-- If every pair of points in a fibre of `π` has a unique left transporter, then every pair
in a fibre of `π ∘ (equiv G M).symm` has a unique right transporter. -/
theorem existsUnique_op_smul_eq_of_proj_eq (π : M → B)
    (hleft : ∀ ⦃x y : M⦄, π x = π y → ∃! g : G, g • x = y)
    {u v : LeftToRightAction G M}
    (h : (π ∘ (equiv G M).symm) u = (π ∘ (equiv G M).symm) v) :
    ∃! g : G, op g • u = v := by
  have hxy : ∃! g : G, g • (equiv G M).symm u = (equiv G M).symm v := hleft h
  simpa only [Equiv.apply_symm_apply] using (existsUnique_op_smul_eq_iff _ _).2 hxy

end LeftToRightAction

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] [ChartedSpace H G]
  {I : ModelWithCorners 𝕜 E H} [LieGroup I 1 G]
  {M : Type*} [TopologicalSpace M] [MulAction G M] [MulAction Gᵐᵒᵖ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] [ChartedSpace H' M]
  {I' : ModelWithCorners 𝕜 E' H'}

/-- If right translation by `g` agrees at `x` with left translation by `g⁻¹`, the right
fundamental vector at `x` is the negative of the left one. Both are evaluated in the same
tangent space. -/
theorem rightFundamentalVectorField_eq_neg_of_op_smul {x : M}
    (h : ∀ g : G, op g • x = g⁻¹ • x)
    (ξ : GroupLieAlgebra I G) :
    rightFundamentalVectorField I' ξ x = -fundamentalVectorField I' ξ x := by
  have hcoe : (Lie.invDiffeomorph I 1 G : G → G) = fun g => g⁻¹ :=
    funext Lie.invDiffeomorph_apply
  have horbit : (fun g : G => op g • x) = (fun g : G => g • x) ∘ fun g => g⁻¹ :=
    funext h
  have hcomp : mfderiv I I' ((fun g : G => g • x) ∘ fun g => g⁻¹) 1 =
      (mfderiv I I' (fun g : G => g • x) 1).comp (mfderiv I I (fun g : G => g⁻¹) 1) := by
    have hc := (Lie.invDiffeomorph I 1 G).mfderiv_comp_diffeomorph (K := I') one_ne_zero
      (fun g : G => g • x) 1
    have hone : (fun g : G => g⁻¹) 1 = 1 := inv_one
    rw [hcoe, hone] at hc
    exact hc
  rw [rightFundamentalVectorField_apply, horbit]
  have hξ : mfderiv I I' ((fun g : G => g • x) ∘ fun g => g⁻¹) 1 ξ =
      mfderiv I I' (fun g : G => g • x) 1 (mfderiv I I (fun g : G => g⁻¹) 1 ξ) :=
    DFunLike.congr_fun hcomp ξ
  refine hξ.trans ?_
  rw [GroupLieAlgebra.mfderiv_inv_one_apply, fundamentalVectorField_apply]
  exact map_neg (mfderiv I I' (fun g : G => g • x) 1) ξ

end TauCeti
