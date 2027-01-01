/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.SimplexPushforward
public import TauCeti.Analysis.Distribution.TestFunction.Cone

/-!
# Compactly supported top-degree primitives

A positive-dimensional affine cycle in a simplex, mapped by a Lipschitz parametrization into a
finite-dimensional inner product space, bounds an integer-rectifiable current with compact support,
whatever the dimension of that space
(`TauCeti.Analysis.Distribution.Rectifiable.SimplexPushforward`).
When the dimension of the space is at most one more than that of the cycle, the compactly supported
primitive is unique, so it is the cone of the parametrized cycle from any vertex. Hence this cone is
a compactly supported integral current.

## References

* H. Federer, *Geometric Measure Theory*, §§4.1.15, 4.1.30.
-/

public noncomputable section

open Convexity Distribution Filter MeasureTheory Module Set TestFunction TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace TauCeti.AffineChain

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k m : ℕ} {g : EuclideanSpace ℝ (Fin m) → V} {L : ℝ≥0}

local notation "B[" p "]" => StdSimplex ℝ (Fin (p + 1))
local notation "C[" p ", " q "]" => (Fin (p + 1) → B[q]) →₀ ℤ
local notation "Cur[" p "]" => 𝓓((⊤ : Opens V), V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] ℝ

/-- The cone of a Lipschitz-parametrized affine cycle of codimension at most one, from any vertex,
is an integer-rectifiable compactly supported primitive supported in the parametrized simplex. -/
theorem cone_lipschitzPushforward_coordinateCurrent_spec
    (hV : finrank ℝ V ≤ k + 2) (c : C[k + 1, m]) (hc : boundary B[m] k c = 0)
    (hg : LipschitzOnWith L g (fullSimplex m))
    {T : Cur[k + 1]} (hT : T = lipschitzPushforward (coordinateCurrent (k + 1) m c) g)
    (p : V) :
    IsIntegerRectifiable (Distribution.cone p T) ∧ IsCompact (dsupport (Distribution.cone p T)) ∧
      dsupport (Distribution.cone p T) ⊆ g '' fullSimplex m ∧
      Distribution.cone p T ∘L extDerivCLM = T := by
  obtain ⟨Q, hQR, hQK, hQS, hQT⟩ :=
    exists_isIntegerRectifiable_primitive_lipschitzPushforward_coordinateCurrent c hc hg
  rw [← hT] at hQT
  have heq : Distribution.cone p T = Q :=
    hQT ▸ cone_comp_extDerivCLM_eq_self_of_isCompact_dsupport hV p hQK (subset_univ _)
  exact heq.symm ▸ ⟨hQR, hQK, hQS, hQT⟩

/-- The cone from any vertex of a Lipschitz image of a positive-dimensional affine cycle of
codimension at most one is a compactly supported integral current. -/
theorem isCompactlySupportedIntegralCurrent_cone_lipschitzPushforward_coordinateCurrent
    (hV : finrank ℝ V ≤ k + 2) (c : C[k + 1, m]) (hc : boundary B[m] k c = 0)
    (hg : LipschitzOnWith L g (fullSimplex m))
    {T : Cur[k + 1]} (hT : T = lipschitzPushforward (coordinateCurrent (k + 1) m c) g)
    (p : V) :
    IsCompactlySupportedIntegralCurrent (Distribution.cone p T) := by
  obtain ⟨hQR, hQK, -, hQT⟩ :=
    cone_lipschitzPushforward_coordinateCurrent_spec hV c hc hg hT p
  have hR : IsIntegerRectifiable T :=
    hT ▸ isIntegerRectifiable_lipschitzPushforward_coordinateCurrent c hg
  exact (isLocallyIntegral_succ_iff.mpr ⟨hQR, hQT.symm ▸ hR⟩).isCompactlySupportedIntegralCurrent
    hQK (subset_univ _)

end TauCeti.AffineChain
