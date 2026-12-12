/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Realization
public import TauCeti.LinearAlgebra.End.Restrict
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
import TauCeti.LinearAlgebra.Charpoly.AlgebraAction
import TauCeti.LinearAlgebra.Charpoly.Trace

/-!
# Determinant comparison for weak sums of algebra actions

For the Rallis inner product formula the operators on several spaces are specified by their
matrix coefficients, as sums of spherical Hecke operators. A single algebra element realizes
all these sums. Trace comparison on the invariant subspaces of good forms then compares the
restricted determinants, even when the principal spaces themselves have different dimensions.

This is the operator comparison in `New.Data.det_rallisOnGood_eq` in
[`New/Spanning/Multiplicities/EqualMultiplicities.lean` of lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Multiplicities/EqualMultiplicities.lean
-/

public section

open scoped InnerProductSpace

namespace AlgHom

/-- Suppose a unital algebra acts on finitely many finite-dimensional inner product spaces
and preserves a subspace of each. If the traces of the restricted actions agree with the
reference action, then a series of algebra elements specified by its limiting matrix
coefficients acts through one element of the algebra. The resulting endomorphisms preserve
the given subspaces and their restricted determinants agree. -/
theorem exists_eq_and_det_restrict_eq_of_trace_eq_of_hasSum_inner_apply
    {𝕜 A J ι : Type*} [RCLike 𝕜] [Semiring A] [Algebra 𝕜 A] [_root_.Finite J] {E : J → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace 𝕜 (E j)]
    [∀ j, FiniteDimensional 𝕜 (E j)]
    (ρ : ∀ j, A →ₐ[𝕜] Module.End 𝕜 (E j)) (P : ∀ j, Submodule 𝕜 (E j))
    (hP : ∀ j a x, x ∈ P j → ρ j a x ∈ P j) (j₀ : J)
    (htrace : ∀ j a, LinearMap.trace 𝕜 (P j) ((ρ j).restrictEnd (P j) (hP j) a) =
      LinearMap.trace 𝕜 (P j₀) ((ρ j₀).restrictEnd (P j₀) (hP j₀) a))
    {p : ι → A} {T : ∀ j, Module.End 𝕜 (E j)}
    (hT : ∀ j x y, HasSum (fun i ↦ ⟪y, ρ j (p i) x⟫_𝕜) ⟪y, T j x⟫_𝕜) :
    ∃ a : A, (∀ j, ρ j a = T j) ∧
      ∃ hTP : ∀ j x, x ∈ P j → T j x ∈ P j,
        ∀ j, LinearMap.det ((T j).restrict (hTP j)) =
          LinearMap.det ((T j₀).restrict (hTP j₀)) := by
  let : AddCommGroup A := Module.addCommMonoidToAddCommGroup 𝕜
  let ρlin : A →ₗ[𝕜] (∀ j, E j →ₗ[𝕜] E j) := LinearMap.pi fun j ↦ (ρ j).toLinearMap
  obtain ⟨a, ha⟩ := LinearMap.exists_of_hasSum_inner_apply ρlin
    (B := fun j x y ↦ ⟪y, T j x⟫_𝕜) (p := p) (by
      intro j x y
      simpa only [ρlin, LinearMap.pi_apply, AlgHom.toLinearMap_apply] using hT j x y)
  have hact (j : J) : ρ j a = T j :=
    LinearMap.ext fun x ↦ ext_inner_left 𝕜 fun y ↦ by
      simpa only [ρlin, LinearMap.pi_apply, AlgHom.toLinearMap_apply] using ha j x y
  have hdet (j : J) : ((ρ j).restrictEnd (P j) (hP j) a).det =
      ((ρ j₀).restrictEnd (P j₀) (hP j₀) a).det :=
    LinearMap.det_eq_of_charpoly_eq (charpoly_apply_eq_of_trace_eq _ _ (htrace j) a)
  cases funext hact
  exact ⟨a, fun _ ↦ rfl, fun j ↦ hP j a, fun j ↦ by
    simpa only [restrictEnd_apply] using hdet j⟩

end AlgHom
