/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Normed.Lp.Propagation

/-!
# Zero propagation and diagonal operators

Uniformly bounded fiberwise operators have zero propagation.
On a scalar ℓᵖ space over an extended metric space, zero propagation characterizes bounded
multiplication operators for finite exponent. The coefficient at each index is recovered
by testing the operator on the corresponding unit vector.
-/

public section

open scoped lp ENNReal

variable {X 𝕜 : Type*} [NontriviallyNormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace lp

/-- A uniformly bounded family of operators on the fibers has zero propagation. -/
@[simp]
theorem propagation_mapCLM [PseudoEMetricSpace X] {E : X → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    (T : ∀ i, E i →L[𝕜] E i) {K : ℝ} (hK : 0 ≤ K) (hTK : ∀ i, ‖T i‖ ≤ K) :
    (mapCLM p T hK hTK).propagation = 0 := by
  classical
  refine nonpos_iff_eq_zero.mp (ContinuousLinearMap.propagation_le_iff.mpr fun x y v h => ?_)
  rw [mapCLM_single]
  exact lp.single_apply_ne _ _ _ fun e => by simp [e] at h

/-- A bounded multiplication operator has zero propagation, even at infinite exponent. -/
@[simp]
theorem propagation_diagonalCLM [PseudoEMetricSpace X] (d : ℓ^∞(X, 𝕜)) :
    (diagonalCLM (p := p) d).propagation = 0 := by
  have hb (i : X) : ‖d i • ContinuousLinearMap.id 𝕜 𝕜‖ ≤ ‖d‖ := by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
    exact norm_apply_le_norm ENNReal.top_ne_zero d i
  have he : diagonalCLM (p := p) d =
      mapCLM p (fun i ↦ d i • ContinuousLinearMap.id 𝕜 𝕜) (norm_nonneg d) hb := by
    ext x i
    simp
  rw [he, propagation_mapCLM]

end lp

namespace ContinuousLinearMap

/-- At finite exponent, operators of zero propagation on scalar sequences are precisely
multiplication by unique bounded scalar families. -/
theorem propagation_eq_zero_iff_existsUnique_diagonalCLM [EMetricSpace X]
    (hp : p ≠ ⊤) (T : ℓ^p(X, 𝕜) →L[𝕜] ℓ^p(X, 𝕜)) :
    T.propagation = 0 ↔ ∃! d : ℓ^∞(X, 𝕜), T = lp.diagonalCLM d := by
  classical
  constructor
  · intro h
    have hp' : 0 < p := zero_lt_one.trans_le Fact.out
    let u : X → ℓ^p(X, 𝕜) := fun i => lp.single p i 1
    have hb : Memℓp (fun i => T (u i) i) ∞ := by
      refine memℓp_infty ⟨‖T‖, ?_⟩
      rintro _ ⟨i, rfl⟩
      refine (lp.norm_apply_le_norm hp'.ne' _ i).trans ?_
      exact T.norm_apply_lp_single_le i
    refine ⟨⟨_, hb⟩, ?_, ?_⟩
    · ext f i
      have hz := (propagation_le_iff_forall_eq_zero hp).mp h.le (f - f i • u i) i
      have he : T (f - f i • u i) i = 0 := by
        apply hz
        intro j hj
        obtain rfl := edist_eq_zero.mp (nonpos_iff_eq_zero.mp hj)
        simp [u]
      rw [lp.diagonalCLM_apply]
      simpa [sub_eq_zero, mul_comm] using he
    · intro d hd
      ext i
      simp [hd, u]
  · rintro ⟨d, rfl, -⟩
    exact d.propagation_diagonalCLM

end ContinuousLinearMap
