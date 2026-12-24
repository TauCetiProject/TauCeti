/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FinitePresentation
import Mathlib.AlgebraicGeometry.FunctionField
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.AffineOpen
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Frames of coherent sheaves on integral schemes of dimension at most one

Let `X` be a Noetherian integral scheme of dimension at most one, for instance an integral proper
scheme of dimension at most one over a field, possibly singular, and `M` a coherent sheaf on `X`.
Then `M` is free away from finitely many points: some affine open `D` containing the generic point
and with finite complement carries a frame of `M`, a basis of `Γ(M, D)` over `Γ(X, D)` indexed by
some `Fin m` (`AlgebraicGeometry.Scheme.Modules.exists_isAffineOpen_finite_compl_basis`).

Take an affine open `U` containing the generic point with finite complement
(`AlgebraicGeometry.Scheme.exists_isAffineOpen_finite_compl_subset_closedPoints`). The finitely
presented module `Γ(M, U)` is free over the fraction field of the domain `Γ(X, U)`, hence free after
inverting one nonzero element `a` (`TauCeti.exists_mem_basis_of_isLocalizedModule_of_basis`), and
`D` is the basic open `X.basicOpen a`, which still has finite complement
(`AlgebraicGeometry.IsAffineOpen.finite_compl_basicOpen`).

## References

* [The Stacks Project, Section 33.44, Degrees on curves](https://stacks.math.columbia.edu/tag/0AYQ),
  proof of Lemma 0AYV.
-/

public section

open CategoryTheory TopologicalSpace
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- **Coherent sheaves on integral curves are free away from finitely many points.** On a
Noetherian integral scheme of dimension at most one, a coherent sheaf `M` has a frame over some
affine open `D` containing the generic point and with finite complement: the sections `Γ(M, D)`
have a basis over `Γ(X, D)` indexed by some `Fin m`. Over an affine open `U` with finite
complement, the finitely presented module `Γ(M, U)` is free over the fraction field of the domain
`Γ(X, U)`, hence free after inverting one nonzero element `a`
(`TauCeti.exists_mem_basis_of_isLocalizedModule_of_basis`), and `D` is the basic open
`X.basicOpen a`. -/
theorem exists_isAffineOpen_finite_compl_basis [IsIntegral X] [IsNoetherian X]
    (hX : topologicalKrullDim X ≤ 1) (M : X.Modules) [M.IsFinitePresentation] :
    ∃ (D : X.Opens) (m : ℕ), IsAffineOpen D ∧ genericPoint X ∈ D ∧ (D : Set X)ᶜ.Finite ∧
      Nonempty (Module.Basis (Fin m) Γ(X, D) Γ(M, D)) := by
  -- An affine open containing the generic point and with finite complement.
  obtain ⟨U, hU, hgen, hfin, -⟩ := X.exists_isAffineOpen_finite_compl_subset_closedPoints hX
  have hηU : genericPoint X ∈ U := hgen (by rw [genericPoints_eq_singleton]; rfl)
  have : Nonempty U := ⟨⟨_, hηU⟩⟩
  have := M.finitePresentation_sections_of_isAffineOpen U hU
  let Q := FractionRing Γ(X, U)
  obtain ⟨a, ha, hb⟩ := TauCeti.exists_mem_basis_of_isLocalizedModule_of_basis
    (nonZeroDivisors Γ(X, U)) Q Γ(M, U) (Module.finBasis Q (Q ⊗[Γ(X, U)] Γ(M, U)))
  let D := X.basicOpen a
  have : IsLocalization.Away a Γ(X, D) := hU.isLocalization_basicOpen a
  have := M.isLocalizedModule_basicOpenRestrict hU a
  refine ⟨D, _, hU.basicOpen a, ?_, hU.finite_compl_basicOpen hX hfin ha,
    hb Γ(X, D) Γ(M, D) (M.basicOpenRestrict a)⟩
  -- The nonzero function `a` is a unit in the function field.
  rw [X.mem_basicOpen a _ hηU]
  exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (germ_injective_of_isIntegral X _ hηU)).mpr
    (nonZeroDivisors.ne_zero ha))

end AlgebraicGeometry.Scheme.Modules
