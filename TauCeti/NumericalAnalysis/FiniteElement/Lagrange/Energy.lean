/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem.LaplacianForm
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity

/-!
# The Dirichlet form on Lagrange finite element spaces

The Dirichlet form `a(u, v) = ∫_Ω ∇u · ∇v` of `-Δ` on `H¹₀(Ω)` (`TauCeti.dirichletFormH1L0`)
restricts to a bilinear form on the Lagrange finite element functions in `H¹₀(Ω)`. Its matrix in the
nodal basis is the stiffness matrix. The restriction is symmetric, and in positive dimension it is
positive definite, hence an inner product.

## Main definitions

* `TauCeti.SimplicialMesh.lagrangeDirichletForm`: the restricted form.

## Main results

* `TauCeti.SimplicialMesh.lagrangeDirichletForm_apply`: it is the `L²` inner product of gradients.
* `TauCeti.SimplicialMesh.isSymm_lagrangeDirichletForm` and
  `TauCeti.SimplicialMesh.lagrangeDirichletForm_self_pos`: symmetry and positive definiteness.
* `TauCeti.SimplicialMesh.eq_zero_of_forall_mem_lagrangeDirichletForm_eq_zero`: in positive
  dimension the form separates every subspace.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 5.4.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace TauCeti.SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d) (k : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))

/-- The energy bilinear form `a(u, v) = ⟪∇u, ∇v⟫` of `-Δ` on the Lagrange functions of degree `k` in
`H¹₀(Ω)`: the restriction of the Dirichlet form. In positive dimension it is an inner product. -/
def lagrangeDirichletForm : LinearMap.BilinForm ℝ (M.lagrangeSubmoduleW1p0 k Ω 2) :=
  (dirichletFormH1L0 Ω).toBilinForm.restrict (M.lagrangeSubmoduleW1p0 k Ω 2)

variable {k Ω}

/-- The energy bilinear form is the `L²` inner product of the gradients. -/
@[simp]
theorem lagrangeDirichletForm_apply (u v : M.lagrangeSubmoduleW1p0 k Ω 2) :
    M.lagrangeDirichletForm k Ω u v = ⟪W1p.gradient u.val.val, W1p.gradient v.val.val⟫_ℝ :=
  dirichletFormH1L0_apply_eq_inner u.val v.val

variable (k Ω) in
/-- The energy bilinear form is symmetric. -/
theorem isSymm_lagrangeDirichletForm : (M.lagrangeDirichletForm k Ω).IsSymm :=
  ⟨fun u v ↦ dirichletFormH1L0_comm u.val v.val⟩

/-- The energy bilinear form is positive definite in positive dimension. -/
theorem lagrangeDirichletForm_self_pos [NeZero d] {u : M.lagrangeSubmoduleW1p0 k Ω 2}
    (hu : u ≠ 0) : 0 < M.lagrangeDirichletForm k Ω u u :=
  dirichletFormH1L0_self_pos (Subtype.coe_ne_coe.2 hu)

/-- In positive dimension, the energy bilinear form separates every subspace `W`: an element of `W`
that is orthogonal to `W` is zero. -/
theorem eq_zero_of_forall_mem_lagrangeDirichletForm_eq_zero [NeZero d]
    {W : Submodule ℝ (M.lagrangeSubmoduleW1p0 k Ω 2)} {w : M.lagrangeSubmoduleW1p0 k Ω 2}
    (hw : w ∈ W) (h : ∀ v ∈ W, M.lagrangeDirichletForm k Ω w v = 0) : w = 0 :=
  by_contra fun hw0 ↦ (M.lagrangeDirichletForm_self_pos hw0).ne' (h w hw)

end TauCeti.SimplicialMesh
