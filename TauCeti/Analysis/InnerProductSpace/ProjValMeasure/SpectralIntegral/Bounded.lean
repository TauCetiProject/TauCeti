/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Banach
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral

/-!
# Bounds on the original spectral-integral domain

An everywhere-defined spectral integral has a nonnegative uniform action bound.
The entire linear map is built from the original partial action, and its graph
equals the original graph before applying the closed graph theorem.

## References

* The closed graph theorem in `Mathlib.Analysis.Normed.Operator.Banach`.
-/

public noncomputable section

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An everywhere-defined spectral integral admits a nonnegative uniform bound
on its original domain, including the zero Hilbert space. -/
theorem exists_norm_spectralIntegral_le_of_domain_eq_top (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (hfull : (P.spectralIntegral f hf).domain = ⊤) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : (P.spectralIntegral f hf).domain,
      ‖P.spectralIntegral f hf x‖ ≤ M * ‖(x : H)‖ := by
  let T := P.spectralIntegral f hf
  have hx (x : H) : x ∈ T.domain := by
    rw [hfull]
    exact Submodule.mem_top
  let L : H →ₗ[ℂ] H :=
    { toFun := fun x => T ⟨x, hx x⟩
      map_add' := fun x y => by
        have hxy : (⟨x + y, hx (x + y)⟩ : T.domain) =
            (⟨x, hx x⟩ : T.domain) + ⟨y, hx y⟩ := Subtype.ext rfl
        rw [hxy]
        exact T.map_add _ _
      map_smul' := fun a x => by
        have hax : (⟨a • x, hx (a • x)⟩ : T.domain) =
            a • (⟨x, hx x⟩ : T.domain) := Subtype.ext rfl
        rw [hax]
        exact T.map_smul _ _ }
  have hgraph : L.graph = T.graph := by
    ext z
    rw [LinearMap.mem_graph_iff, LinearPMap.mem_graph_iff]
    constructor
    · intro hz
      exact ⟨⟨z.1, hx z.1⟩, rfl, hz.symm⟩
    · rintro ⟨x, hx₁, hTx⟩
      have hrep : (⟨z.1, hx z.1⟩ : T.domain) = x := Subtype.ext hx₁.symm
      calc
        z.2 = T x := hTx.symm
        _ = L z.1 := congrArg T hrep.symm
  have hclosed : IsClosed (L.graph : Set (H × H)) := by
    rw [hgraph]
    exact P.isClosed_spectralIntegral hf
  let C := ContinuousLinearMap.ofIsClosedGraph hclosed
  refine ⟨‖C‖, norm_nonneg C, ?_⟩
  intro x
  have hCx : C (x : H) = T x := congrArg T (Subtype.ext rfl)
  simpa only [hCx] using C.le_opNorm (x : H)

end TauCeti.ProjValMeasure
