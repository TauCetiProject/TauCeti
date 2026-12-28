/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.Flow.Complete

/-!
# Cutting off a flow near a compact invariant set

Let `K` be a compact set invariant under the flow of a complete vector field `v`, and `U` an open
neighbourhood of `K`. Multiplying `v` by a function equal to `1` on `K` and supported in a compact
subset of `U` does not change the orbits in `K`, and makes the flow the identity outside `U`. So for
every time `t` the restriction of the time-`t` map to `K` extends to a diffeomorphism of the
manifold which is the identity outside `U`
(`TauCeti.exists_diffeomorph_eqOn_globalFlow`).
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [IsManifold I ∞ M] {n : ℕ∞}
  {v : (x : M) → TangentSpace I x} {K U : Set M}

/-- **Cutting off a flow outside a neighbourhood of an invariant set.** Let `K` be a compact set
invariant under the flow of a complete `C^n` vector field `v`, and `U` an open neighbourhood of `K`.
For every time `t` some `C^n` diffeomorphism is the identity outside `U` and agrees with the
time-`t` map of the flow on `K`. -/
theorem exists_diffeomorph_eqOn_globalFlow (hn : 1 ≤ n)
    (hv : ContMDiff I I.tangent n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hcomplete : IsCompleteVectorField v) (hK : IsCompact K)
    (hKi : IsInvariant (globalFlow v (hv.of_le (by exact_mod_cast hn)) hcomplete) K)
    (hU : IsOpen U) (hKU : K ⊆ U) (t : ℝ) :
    ∃ Ψ : M ≃ₘ^n⟮I, I⟯ M, (∀ x ∉ U, Ψ x = x) ∧
      EqOn Ψ (globalFlow v (hv.of_le (by exact_mod_cast hn)) hcomplete t) K := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hv₁ := hv.of_le (show (1 : ℕ∞ω) ≤ n by exact_mod_cast hn)
  -- Multiply `v` by a function equal to `1` on `K` and supported in a compact set `L ⊆ U`.
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχ₀, hχ₁, -⟩ := exists_contMDiffMap_zero_one_of_isClosed I (n := n)
    isOpen_interior.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKL)
  let w : (x : M) → TangentSpace I x := fun x ↦ χ x • v x
  have hw : ContMDiff I I.tangent n (fun x ↦ (⟨x, w x⟩ : TangentBundle I M)) :=
    χ.contMDiff.smul_section hv
  have hw₀ (x : M) (hx : x ∉ L) : w x = 0 := by
    simp only [w, hχ₀ fun h ↦ hx (interior_subset h), Pi.zero_apply, zero_smul]
  have hw₁ := hw.of_le (show (1 : ℕ∞ω) ≤ n by exact_mod_cast hn)
  have hc : IsCompleteVectorField w := isCompleteVectorField_of_isCompact_of_eq_zero_off hw₁ hL hw₀
  refine ⟨globalFlowDiffeomorph hc hn hw t, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [globalFlowDiffeomorph_apply]
    exact (forall_globalFlow_eq_self_iff hw₁ hc x).2 (hw₀ x fun h ↦ hx (hLU h)) t
  · -- The orbit of a point of `K` stays in `K`, where the two fields agree.
    have hγ : IsMIntegralCurve (fun s ↦ globalFlow v hv₁ hcomplete s x) w := fun s ↦ by
      have h : w (globalFlow v hv₁ hcomplete s x) = v (globalFlow v hv₁ hcomplete s x) := by
        simp only [w, hχ₁ (hKi s hx), Pi.one_apply, one_smul]
      rw [h]
      exact isMIntegralCurve_globalFlow hv₁ hcomplete x s
    have := globalFlow_eq_of_isMIntegralCurve hw₁ hc hγ t
    rwa [Flow.map_zero_apply, ← globalFlowDiffeomorph_apply hc hn hw] at this

end TauCeti
