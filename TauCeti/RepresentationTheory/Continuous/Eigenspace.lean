/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Operator.Compact.Eigenspace

/-!
# Eigenspace subrepresentations

Let a monoid `G` act on a normed space `E` by a continuous representation `π`, and let `Γ` be a
bounded operator on `E` commuting with every `π g`. Then every eigenspace of `Γ` is invariant under
`π` (`ContRepresentation.apply_mem_eigenspace`), so `π` restricts to it
(`ContRepresentation.eigenspaceRepresentation`). The restriction is strongly continuous when `π`
is (`ContRepresentation.continuous_eigenspaceRepresentation_apply`), and unitary when `π` is
(`ContRepresentation.IsUnitary.eigenspaceRepresentation`).

If `E` is a Hilbert space and the commuting operator `T` is compact and self-adjoint, its
eigenspaces for nonzero eigenvalues are finite-dimensional, and the spectral theorem shows that
every vector `T v` is a limit of vectors lying in finite-dimensional invariant subspaces
(`ContRepresentation.exists_finiteDimensional_invariant_norm_sub_lt`).

## Main declarations

* `ContRepresentation.eigenspaceRepresentation`: the restriction of `π` to an eigenspace of an
  operator commuting with `π`.
* `ContRepresentation.exists_finiteDimensional_invariant_norm_sub_lt`: the range of a compact
  self-adjoint operator commuting with `π` is approximated by finite-dimensional invariant
  subspaces.
-/

public section

open Module Module.End

namespace ContRepresentation

variable {𝕜 G E : Type*} [NontriviallyNormedField 𝕜] [Monoid G] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] (π : ContRepresentation 𝕜 G E) {Γ : E →L[𝕜] E}

/-- **Eigenspaces of an operator commuting with a representation are invariant.** -/
theorem apply_mem_eigenspace (hΓ : ∀ g, Commute Γ (π g)) {c : 𝕜} (g : G) {x : E}
    (hx : x ∈ eigenspace (Γ : End 𝕜 E) c) : π g x ∈ eigenspace (Γ : End 𝕜 E) c :=
  mapsTo_genEigenspace_of_comm (f := (Γ : End 𝕜 E)) (g := (π g : End 𝕜 E))
    (LinearMap.ext fun y ↦ congr($((hΓ g).eq) y)) c 1 hx

/-- The restriction of a representation `π` to the `c`-eigenspace of an operator `Γ` commuting with
every `π g`. -/
def eigenspaceRepresentation (hΓ : ∀ g, Commute Γ (π g)) (c : 𝕜) :
    ContRepresentation 𝕜 G (eigenspace (Γ : End 𝕜 E) c) :=
  π.subrepresentation _ fun g _ hx ↦ π.apply_mem_eigenspace hΓ g hx

variable {π} (hΓ : ∀ g, Commute Γ (π g)) (c : 𝕜)

@[simp]
theorem coe_eigenspaceRepresentation_apply (g : G) (x : eigenspace (Γ : End 𝕜 E) c) :
    (π.eigenspaceRepresentation hΓ c g x : E) = π g x :=
  coe_subrepresentation_apply g x

/-- The restriction of a strongly continuous representation to an eigenspace is strongly
continuous. -/
theorem continuous_eigenspaceRepresentation_apply [TopologicalSpace G]
    (hπ : ∀ v, Continuous fun g ↦ π g v) (x : eigenspace (Γ : End 𝕜 E) c) :
    Continuous fun g ↦ π.eigenspaceRepresentation hΓ c g x :=
  continuous_subrepresentation_apply hπ x

/-- The restriction of a unitary representation to an eigenspace is unitary. -/
theorem IsUnitary.eigenspaceRepresentation {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {π : ContRepresentation 𝕜 G E} {Γ : E →L[𝕜] E} (hπ : π.IsUnitary)
    (hΓ : ∀ g, Commute Γ (π g)) (c : 𝕜) : (π.eigenspaceRepresentation hΓ c).IsUnitary :=
  hπ.subrepresentation _

/-- **Finite-dimensional approximation of the range of a compact intertwiner.** Let `T` be a
compact self-adjoint operator commuting with every `π g`. Then each vector `T v` is a limit of
vectors lying in finite-dimensional invariant subspaces. -/
theorem exists_finiteDimensional_invariant_norm_sub_lt {𝕜 G E : Type*} [RCLike 𝕜] [Monoid G]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (π : ContRepresentation 𝕜 G E) {T : E →L[𝕜] E} (hT : IsCompactOperator T)
    (hT' : (T : E →ₗ[𝕜] E).IsSymmetric) (hcomm : ∀ g, Commute T (π g)) (v : E) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ W : Submodule 𝕜 E, FiniteDimensional 𝕜 W ∧ (∀ g, ∀ w ∈ W, π g w ∈ W) ∧
      ∃ w ∈ W, ‖T v - w‖ < ε := by
  obtain ⟨s, b, μ, hμ⟩ := ContinuousLinearMap.exists_hilbertBasis_apply_eq_ofReal_smul hT hT'
  -- Expand `T v` in an eigenbasis and keep finitely many terms with nonzero eigenvalue.
  have hsum := (b.hasSum_repr v).mapL T
  obtain ⟨t, ht⟩ := (Metric.tendsto_nhds.1 hsum ε hε).exists
  let I := {i : t // μ i ≠ 0}
  have hfin (i : I) : FiniteDimensional 𝕜 (eigenspace (T : Module.End 𝕜 E) (μ i : 𝕜)) :=
    hT.finiteDimensional_eigenspace (RCLike.ofReal_ne_zero.2 i.property)
  refine ⟨⨆ i : I, eigenspace (T : Module.End 𝕜 E) (μ i : 𝕜), inferInstance, fun g w hw ↦ ?_,
    ∑ i ∈ t, T (b.repr v i • b i), ?_, by rwa [norm_sub_rev, ← dist_eq_norm]⟩
  · have hle : (⨆ i : I, eigenspace (T : Module.End 𝕜 E) (μ i : 𝕜)) ≤
        (⨆ i : I, eigenspace (T : Module.End 𝕜 E) (μ i : 𝕜)).comap (π g : E →ₗ[𝕜] E) :=
      iSup_le fun i x hx ↦ (le_iSup (fun i : I ↦ eigenspace (T : Module.End 𝕜 E) (μ i : 𝕜)) i)
        (π.apply_mem_eigenspace hcomm g hx)
    exact hle hw
  · refine Submodule.sum_mem _ fun i hi ↦ ?_
    rw [map_smul, hμ]
    by_cases h0 : μ i = 0
    · simp [h0]
    · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        ((le_iSup (fun i : I ↦ eigenspace (T : Module.End 𝕜 E) (μ i : 𝕜)) ⟨⟨i, hi⟩, h0⟩)
          (mem_eigenspace_iff.2 (hμ i))))

end ContRepresentation
