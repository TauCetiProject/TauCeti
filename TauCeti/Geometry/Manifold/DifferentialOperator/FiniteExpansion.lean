/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ComplexModule
import TauCeti.Geometry.Manifold.VectorBundle.Section.Projective
import TauCeti.Geometry.Manifold.VectorField.DualFrame
import TauCeti.RingTheory.Derivation.DifferentialOperator.FiniteExpansion

/-!
# Differential operators on a compact manifold are determined by finitely many values

Let `M` be a compact manifold without boundary and `E`, `F` smooth complex vector bundles over `M`
of finite rank. This file shows that the differential operators `P : Γ(E) → Γ(F)` of order at most
`m`, in Grothendieck's sense for commutators with multiplication by complex-valued smooth functions
(`TauCeti.differentialOperators`), are determined by their values on finitely many sections, through
one formula: there are sections `w₁, …, w_k` of `E` and scalar-valued differential operators
`D₁, …, D_k : Γ(E) → C^∞(M, ℂ)` of order at most `m` such that

`P u = ∑ⱼ Dⱼ(u) P(wⱼ)`

for all such `P` and all `u`
(`TauCeti.exists_forall_mem_differentialOperators_section_apply_eq_sum`).
So a family of differential operators is a combination of the fixed operators `Dⱼ` with the sections
`P(wⱼ)` as coefficients, and it depends on parameters as well as these sections do.

This is the case of smooth sections of the algebraic statement
`TauCeti.exists_forall_mem_differentialOperators_apply_eq_sum`. The sections of `E` are a finite
projective module over the smooth functions (`ContMDiffSection.projective_of_compactSpace`), and
there are smooth functions `uₖ` and vector fields `Xₖ` such that every derivation
`δ : C^∞(M, ℂ) → Γ(F)` satisfies `δ g = ∑ₖ Xₖ(g) δ(uₖ)`
(`TauCeti.Manifold.exists_fin_forall_derivation_apply_eq_sum`).

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, Quatrième partie, §16.8.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §§12, 19.
-/

public section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]

/-- **Differential operators are determined by finitely many values.** Let `E` and `F` be smooth
complex vector bundles over a compact manifold `M` without boundary. There are finitely many smooth
sections `w j` of `E` and differential operators `D j : Γ(E) → C^∞(M, ℂ)` of order at most `m` such
that `P u = ∑ j, D j u • P (w j)` for every differential operator `P : Γ(E) → Γ(F)` of order at most
`m` and every smooth section `u` of `E`. The order is Grothendieck's, for commutators with
multiplication by complex-valued smooth functions. -/
theorem exists_forall_mem_differentialOperators_section_apply_eq_sum
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
    [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E I] (m : ℕ) :
    ∃ (k : ℕ)
      (D : Fin k → differentialOperators ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮I; V, E⟯
        C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ m)
      (w : Fin k → Cₛ^∞⟮I; V, E⟯),
      ∀ P ∈ differentialOperators ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮I; V, E⟯ Cₛ^∞⟮I; W, F⟯ m,
        ∀ u, P u = ∑ j, (D j).val u • P (w j) := by
  obtain ⟨_, _, _, hX⟩ := Manifold.exists_fin_forall_derivation_apply_eq_sum I M W F
  exact exists_forall_mem_differentialOperators_apply_eq_sum hX m

end TauCeti
