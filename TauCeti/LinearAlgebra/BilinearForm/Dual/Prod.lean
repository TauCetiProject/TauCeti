/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# Dual bases of product bases along orthogonal decompositions

Let `B` be a bilinear form on a vector space `V` and let `V = V₁ ⊕ V₂` be a decomposition into
complementary subspaces. A basis `b₁` of `V₁` and a basis `b₂` of `V₂` give the basis `(b₁, b₂)` of
`V`: Mathlib's `Basis.prod` mapped along `Submodule.prodEquivOfIsCompl`. This file computes the
`B`-dual basis (Mathlib's `LinearMap.BilinForm.dualBasis`, see also
`TauCeti.LinearAlgebra.BilinearForm.Dual.Basis`) of such a basis when the decomposition is
`B`-orthogonal, that is `B (V₁, V₂) = B (V₂, V₁) = 0`, or `V₂ ≤ V₁^⊥` and `V₁ ≤ V₂^⊥` for Mathlib's
`Submodule.orthogonalBilin`.

* If `B` is nondegenerate, `V₂` is finite-dimensional and `B (V₂, V₁) = 0` (that is `V₁ ≤ V₂^⊥`),
  then the restriction of `B` to `V₂` is nondegenerate, so it has dual bases. Mathlib's
  `nondegenerate_restrict_of_disjoint_orthogonal` asks instead for `B` reflexive.
* For a `B`-orthogonal decomposition, the `B`-dual basis of `(b₁, b₂)` is made of the dual bases of
  `b₁` and `b₂` for the restrictions of `B` to `V₁` and `V₂`.

## Main results

* `LinearMap.BilinForm.nondegenerate_restrict_of_le_orthogonalBilin`: nondegeneracy of the
  restriction to a summand.
* `LinearMap.BilinForm.dualBasis_prod_map_prodEquivOfIsCompl`: the dual basis of a basis adapted to
  a `B`-orthogonal decomposition.
-/

public section

open Module Submodule

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}
  {V₁ V₂ : Submodule K V}

/-- For a nondegenerate `B` and a decomposition `V = V₁ ⊕ V₂` with `B (V₂, V₁) = 0` (that is
`V₁ ≤ V₂^⊥`) and `V₂` finite-dimensional, the restriction of `B` to `V₂` is nondegenerate. -/
theorem nondegenerate_restrict_of_le_orthogonalBilin [FiniteDimensional K V₂]
    (hB : B.Nondegenerate) (h : IsCompl V₁ V₂) (h₂₁ : V₁ ≤ V₂.orthogonalBilin B) :
    (B.restrict V₂).Nondegenerate := by
  refine Nondegenerate.ofSeparatingLeft fun u hu ↦ ?_
  refine Subtype.ext (hB.1 u fun w ↦ ?_)
  rw [← V₁.projection_add_projection_eq_self h w, map_add,
    h₂₁ (projection_apply_mem h w) u u.property, zero_add]
  exact hu ⟨_, projection_apply_mem h.symm w⟩

/-- For a nondegenerate `B` and a `B`-orthogonal decomposition `V = V₁ ⊕ V₂`, the `B`-dual basis of
the basis `(b₁, b₂)` of `V` is `(c₁, c₂)`, made of the dual bases of `b₁` and `b₂` for the
restrictions of `B` to `V₁` and `V₂`. -/
theorem dualBasis_prod_map_prodEquivOfIsCompl {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    [DecidableEq κ] (hB : B.Nondegenerate) (h : IsCompl V₁ V₂)
    (h₁₂ : V₂ ≤ V₁.orthogonalBilin B) (h₂₁ : V₁ ≤ V₂.orthogonalBilin B)
    (hB₁ : (B.restrict V₁).Nondegenerate) (hB₂ : (B.restrict V₂).Nondegenerate)
    (b₁ : Basis ι K V₁) (b₂ : Basis κ K V₂) :
    B.dualBasis hB ((b₁.prod b₂).map (prodEquivOfIsCompl V₁ V₂ h)) =
      (((B.restrict V₁).dualBasis hB₁ b₁).prod ((B.restrict V₂).dualBasis hB₂ b₂)).map
        (prodEquivOfIsCompl V₁ V₂ h) := by
  ext i
  refine LinearMap.ker_eq_bot.mp hB.ker_eq_bot
    (((b₁.prod b₂).map (prodEquivOfIsCompl V₁ V₂ h)).ext fun j ↦ ?_)
  rw [apply_dualBasis_left]
  rcases i with i | i <;> rcases j with j | j
  · simpa using (apply_dualBasis_left hB₁ b₁ i j).symm
  · simpa using (h₁₂ (b₂ j).property _ ((B.restrict V₁).dualBasis hB₁ b₁ i).property).symm
  · simpa using (h₂₁ (b₁ j).property _ ((B.restrict V₂).dualBasis hB₂ b₂ i).property).symm
  · simpa using (apply_dualBasis_left hB₂ b₂ i j).symm

end LinearMap.BilinForm
