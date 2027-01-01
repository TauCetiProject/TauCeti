/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FinitePresentation
import Mathlib.AlgebraicGeometry.FunctionField
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GenericFrame
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.AffineOpen

/-!
# Frames of coherent sheaves on integral schemes of dimension at most one

Let `X` be a Noetherian integral scheme of dimension at most one, for instance an integral proper
scheme of dimension at most one over a field, possibly singular, and `M` a coherent sheaf on `X`.
Then `M` is free away from finitely many points: some affine open `D` containing the generic point
and with finite complement carries a frame of `M`, a basis of `Γ(M, D)` over `Γ(X, D)` indexed by
some `Fin m` (`AlgebraicGeometry.Scheme.Modules.exists_isAffineOpen_finite_compl_basis`).

Take an affine open `U` containing the generic point with finite complement
(`AlgebraicGeometry.Scheme.exists_isAffineOpen_finite_compl_subset_closedPoints`). On some nonempty
basic open `D = X.basicOpen a` of `U` there is a frame of `M`
(`AlgebraicGeometry.Scheme.Modules.exists_basicOpen_basis_genericRank`), and `D` still has finite
complement (`AlgebraicGeometry.IsAffineOpen.finite_compl_basicOpen`).

## References

* [The Stacks Project, Section 33.44, Degrees on curves](https://stacks.math.columbia.edu/tag/0AYQ),
  proof of Lemma 0AYV.
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- **Coherent sheaves on integral curves are free away from finitely many points.** On a
Noetherian integral scheme of dimension at most one, a coherent sheaf `M` has a frame over some
affine open `D` containing the generic point and with finite complement: the sections `Γ(M, D)`
have a basis over `Γ(X, D)` indexed by some `Fin m`. -/
theorem exists_isAffineOpen_finite_compl_basis [IsIntegral X] [IsNoetherian X]
    (hX : topologicalKrullDim X ≤ 1) (M : X.Modules) [M.IsFinitePresentation] :
    ∃ (D : X.Opens) (m : ℕ), IsAffineOpen D ∧ genericPoint X ∈ D ∧ (D : Set X)ᶜ.Finite ∧
      Nonempty (Module.Basis (Fin m) Γ(X, D) Γ(M, D)) := by
  -- An affine open containing the generic point and with finite complement.
  obtain ⟨U, hU, hgen, hfin, -⟩ := X.exists_isAffineOpen_finite_compl_subset_closedPoints hX
  have hηU : genericPoint X ∈ U := hgen (by rw [genericPoints_eq_singleton]; rfl)
  have : Nonempty U := ⟨⟨_, hηU⟩⟩
  obtain ⟨a, ha, hb⟩ := M.exists_basicOpen_basis_genericRank hU hηU
  refine ⟨X.basicOpen a, _, hU.basicOpen a, ha, hU.finite_compl_basicOpen hX hfin fun _ hp h ↦
    notMem_nonZeroDivisors_of_mem_mem_minimalPrimes h hp (mem_nonZeroDivisors_of_ne_zero ?_), hb⟩
  -- The generic point is not in the basic open of zero.
  rintro rfl
  simp at ha

end AlgebraicGeometry.Scheme.Modules
