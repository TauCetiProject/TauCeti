/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.GenericRank
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Coherent sheaves on integral schemes are generically free

Let `X` be an integral scheme and `M` an `𝒪_X`-module of finite presentation, of generic rank `r`.
Every affine open `U` containing the generic point contains a basic open `D`, again containing the
generic point, over which `M` has a frame: the sections `Γ(M, D)` have a basis over `Γ(X, D)` of
size `r` (`AlgebraicGeometry.Scheme.Modules.exists_basicOpen_basis_genericRank`).
For a module that is only quasi-coherent, `r` is still the rank of `Γ(M, U)` over the domain
`Γ(X, U)` (`AlgebraicGeometry.Scheme.Modules.genericRank_eq_finrank_sections`).

The stalk of `M` at the generic point is a vector space of dimension `r` over the function field,
and it is the localization of the finitely presented module `Γ(M, U)` at the zero ideal of the
domain `Γ(X, U)`. A basis of it spreads out to the localization away from a single element
(`TauCeti.exists_mem_basis_of_isLocalizedModule_of_basis`).

## References

* [The Stacks Project, Tag 051S](https://stacks.math.columbia.edu/tag/051S), generic freeness, here
  for modules of finite presentation over the base ring itself.
-/

public section

open CategoryTheory TopologicalSpace
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsIntegral X]

/-- **The generic rank of a quasi-coherent module is the rank of its sections.** For a
quasi-coherent module `M` on an integral scheme `X` and an affine open `U` containing the generic
point, the generic rank of `M` is the rank of `Γ(M, U)` over the domain `Γ(X, U)`. -/
theorem genericRank_eq_finrank_sections (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) (hηU : genericPoint X ∈ U) :
    M.genericRank = Module.finrank Γ(X, U) Γ(M, U) := by
  let η : U := ⟨genericPoint X, hηU⟩
  have : Nonempty U := ⟨η⟩
  let S := (hU.primeIdealOf η).asIdeal.primeCompl
  have hS : S ≤ nonZeroDivisors Γ(X, U) := Ideal.primeCompl_le_nonZeroDivisors _
  let K := X.presheaf.stalk (η : X)
  let : Algebra Γ(X, U) K := X.presheaf.algebra_section_stalk η
  let := M.moduleSectionStalk η
  let := M.isScalarTower_sectionStalk η
  have : IsLocalization S K := hU.isLocalization_stalk η
  have : IsLocalizedModule S (M.germₗ η) := M.isLocalizedModule_germₗ η hU
  rw [genericRank_def]
  exact (IsLocalization.finrank_eq K S hS).trans (IsLocalizedModule.finrank_eq S (M.germₗ η) hS)

/-- **Coherent sheaves on integral schemes are generically free.** Let `M` be a module of finite
presentation on an integral scheme `X`, and `U` an affine open containing the generic point. Then
some basic open `D ⊆ U` contains the generic point and carries a frame of `M`: the sections
`Γ(M, D)` have a basis over `Γ(X, D)`, whose size is the generic rank of `M`. -/
theorem exists_basicOpen_basis_genericRank (M : X.Modules) [M.IsFinitePresentation]
    {U : X.Opens} (hU : IsAffineOpen U) (hηU : genericPoint X ∈ U) :
    ∃ a : Γ(X, U), genericPoint X ∈ X.basicOpen a ∧
      Nonempty (Module.Basis (Fin M.genericRank) Γ(X, X.basicOpen a) Γ(M, X.basicOpen a)) := by
  let η : U := ⟨genericPoint X, hηU⟩
  have := M.finitePresentation_sections_of_isAffineOpen U hU
  let S := (hU.primeIdealOf η).asIdeal.primeCompl
  let K := X.presheaf.stalk (η : X)
  let : Algebra Γ(X, U) K := X.presheaf.algebra_section_stalk η
  let := M.moduleSectionStalk η
  let := M.isScalarTower_sectionStalk η
  have : IsLocalization S K := hU.isLocalization_stalk η
  have : Module.Finite X.functionField (M.presheaf.stalk (genericPoint X)) :=
    M.finite_stalk (genericPoint X)
  let b : Module.Basis (Fin M.genericRank) K (K ⊗[Γ(X, U)] Γ(M, U)) :=
    ((Module.finBasis X.functionField (M.presheaf.stalk (genericPoint X))).reindex
      (finCongr M.genericRank_def.symm)).map
      (M.isBaseChange_germₗ η hU).equiv.symm
  obtain ⟨a, ha, hb⟩ := TauCeti.exists_mem_basis_of_isLocalizedModule_of_basis S K Γ(M, U) b
  have : IsLocalization.Away a Γ(X, X.basicOpen a) := hU.isLocalization_basicOpen a
  have := M.isLocalizedModule_basicOpenRestrict hU a
  exact ⟨a, (hU.mem_basicOpen_iff_notMem_primeIdealOf η a).mpr ha,
    hb Γ(X, X.basicOpen a) Γ(M, X.basicOpen a) (M.basicOpenRestrict a)⟩

end AlgebraicGeometry.Scheme.Modules
