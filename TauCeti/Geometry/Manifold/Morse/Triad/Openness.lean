/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Triad.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Vanishing

/-!
# Openness of the space of triad functions

On a compact manifold with boundary split into `V₀` and `V₁`, fix the values `0` on `V₀`
and `1` on `V₁`. Among smooth functions with those values, the triad functions form an
open set in the weak Whitney topology (`TauCeti.isOpen_setOf_isTriadFunction`). This lets
one perturb functions with the prescribed boundary values without losing the exact end fibres.

The key is a criterion purely in terms of critical values: they must all lie in `(0, 1)`.
Indeed, a function escaping `[0, 1]` would attain an extremum in the interior, and once the
range is in `[0, 1]` any extra point of either end fibre would itself be an interior extremum.
Conversely, no critical point of a triad function lies on either end. Thus one can use
openness of conditions on the zeros of the differential, without choosing a collar.
-/

public section

open Set
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  {V₀ V₁ : Set M}

/-- Prescribing `0` on `V₀` and `1` on `V₁` cuts out a closed subspace of `C^n` functions
in the weak Whitney topology. -/
theorem isClosed_setOf_triadBoundaryValues {n : ℕ∞ω} [IsManifold I n M] :
    IsClosed {f : C^n⟮I, M; 𝓘(ℝ), ℝ⟯ | (∀ x ∈ V₀, f x = 0) ∧ (∀ x ∈ V₁, f x = 1)} := by
  have heval (x : M) : Continuous (fun f : C^n⟮I, M; 𝓘(ℝ), ℝ⟯ ↦ f x) :=
    ContMDiffMap.continuous_eval_const_manifoldWeakWhitney x
  simpa only [ofPred_and, MapsTo, mem_singleton_iff] using
    ((isClosed_singleton (x := (0 : ℝ))).setOfPred_mapsTo (s := V₀) fun x _ ↦ heval x).inter
      ((isClosed_singleton (x := (1 : ℝ))).setOfPred_mapsTo (s := V₁) fun x _ ↦ heval x)

/-- **Relative openness of triad functions.** In the closed subspace of smooth functions with
fixed boundary values, the triad functions form a weak Whitney open set. -/
theorem isOpen_setOf_isTriadFunction [IsManifold I ∞ M] [LocallyCompactSpace E] [CompactSpace M]
    (hV : I.boundary M = V₀ ∪ V₁) :
    IsOpen {f : {g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ // (∀ x ∈ V₀, g x = 0) ∧ (∀ x ∈ V₁, g x = 1)} |
      IsTriadFunction I V₀ V₁ f.val} := by
  have ho := ContMDiffMap.isOpen_setOf_forall_mfderiv_eq_zero_imp
    (I := I) (J := 𝓘(ℝ)) (n := ∞) (by simp) (isCompact_univ (X := M))
    ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage continuous_snd)
  refine isOpen_induced_iff.mpr ⟨_, ho, ?_⟩
  ext f
  simp only [mem_ofPred_eq, mem_preimage, mem_univ, forall_true_left,
    isTriadFunction_iff_mapsTo_criticalPoints_Ioo hV f.val.contMDiff f.property.1 f.property.2,
    MapsTo, mem_criticalPoints_iff_mfderiv_eq_zero]

end TauCeti
