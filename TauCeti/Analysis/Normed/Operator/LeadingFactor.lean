/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Leading factors of linear maps out of a normed field

Let `𝕜'` be a normed field that is a normed `𝕜`-algebra. A family `z ↦ L z` of `𝕜`-linear maps
out of `𝕜'` factors near `a` through a power of `z - a` when `L z = F z ∘ (z - a) ^ k`,
multiplication by `(z - a) ^ k` followed by `F z`, with `F` continuous and nonzero at `a`. For
`𝕜 = ℝ` and `𝕜' = ℂ` this is the shape of the derivative of a pseudoholomorphic curve at a critical
point of order `k`.

Off `a`, the exponent `k` and the leading value `F a` of such a factorization are unique
(`ContinuousAt.eq_and_eq_of_eventuallyEq_comp_lsmul_sub_pow`); this is the analogue for
precomposition of `ContinuousAt.eq_and_eq_of_eventuallyEq_sub_zpow_smul`. The proof cancels
nonzero multipliers (`TauCeti.eq_comp_lsmul_of_comp_lsmul_eq`), and precomposing with a
nonzero multiplier does not change the range (`ContinuousLinearMap.range_comp_lsmul`).

## References

* C. Wendl, *Automatic transversality and orbifolds of punctured holomorphic curves in
  dimension four*, Comment. Math. Helv. 85 (2010), Section 3.3 (the order of a critical point and
  the generalized tangent bundle).
-/

public section

open ContinuousLinearMap Filter
open scoped Topology

variable {𝕜 𝕜' V : Type*} [NontriviallyNormedField 𝕜] [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

namespace ContinuousLinearMap

/-- Precomposing a linear map out of `𝕜'` with multiplication by a nonzero `c` does not change its
range. -/
theorem range_comp_lsmul (F : 𝕜' →L[𝕜] V) {c : 𝕜'} (hc : c ≠ 0) :
    LinearMap.range (F ∘L lsmul 𝕜 𝕜' c : 𝕜' →ₗ[𝕜] V) = LinearMap.range (F : 𝕜' →ₗ[𝕜] V) := by
  rw [ContinuousLinearMap.toLinearMap_comp]
  refine LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr fun w ↦ ⟨c⁻¹ * w, ?_⟩)
  simp [hc]

end ContinuousLinearMap

namespace TauCeti

/-- Cancelling a nonzero multiplier `c` from `F ∘ c = G ∘ (c * d)`, for linear maps `F` and `G`
out of `𝕜'`, leaves `F = G ∘ d`. -/
theorem eq_comp_lsmul_of_comp_lsmul_eq {F G : 𝕜' →L[𝕜] V} {c d : 𝕜'}
    (hc : c ≠ 0) (h : F ∘L lsmul 𝕜 𝕜' c = G ∘L lsmul 𝕜 𝕜' (c * d)) :
    F = G ∘L lsmul 𝕜 𝕜' d := by
  ext w
  have hw := congrArg (fun L : 𝕜' →L[𝕜] V ↦ L (c⁻¹ * w)) h
  simp only [comp_apply, lsmul_apply, smul_eq_mul, mul_inv_cancel_left₀ hc] at hw
  rw [hw, comp_apply, lsmul_apply, smul_eq_mul]
  congr 1
  field_simp

end TauCeti

/-- Two factorizations `F z ∘ (z - a) ^ m` and `G z ∘ (z - a) ^ n` off `a` of the same family of
linear maps out of `𝕜'`, with `F` and `G` continuous and nonzero at `a`, have the same exponent
and the same leading value. -/
theorem ContinuousAt.eq_and_eq_of_eventuallyEq_comp_lsmul_sub_pow {a : 𝕜'} [(𝓝[≠] a).NeBot]
    {L F G : 𝕜' → 𝕜' →L[𝕜] V} {m n : ℕ} (hF : ContinuousAt F a) (hG : ContinuousAt G a)
    (hF₀ : F a ≠ 0) (hG₀ : G a ≠ 0)
    (hLF : L =ᶠ[𝓝[≠] a] fun z ↦ F z ∘L lsmul 𝕜 𝕜' ((z - a) ^ m))
    (hLG : L =ᶠ[𝓝[≠] a] fun z ↦ G z ∘L lsmul 𝕜 𝕜' ((z - a) ^ n)) :
    m = n ∧ F a = G a := by
  wlog hmn : m ≤ n generalizing m n F G
  · obtain ⟨h₁, h₂⟩ := this hG hF hG₀ hF₀ hLG hLF (le_of_not_ge hmn)
    exact ⟨h₁.symm, h₂.symm⟩
  -- Off `a`, cancelling `(z - a) ^ m` gives `F z = G z ∘ (z - a) ^ (n - m)`.
  have hcancel : ∀ᶠ z in 𝓝[≠] a, F z = G z ∘L lsmul 𝕜 𝕜' ((z - a) ^ (n - m)) := by
    filter_upwards [hLF, hLG, self_mem_nhdsWithin] with z hzF hzG hz
    refine TauCeti.eq_comp_lsmul_of_comp_lsmul_eq (pow_ne_zero m (sub_ne_zero.mpr hz)) ?_
    rw [← pow_add, Nat.add_sub_cancel' hmn, ← hzF, hzG]
  have hlim : Tendsto (fun z ↦ G z ∘L lsmul 𝕜 𝕜' ((z - a) ^ (n - m))) (𝓝[≠] a) (𝓝 (F a)) :=
    (hF.tendsto.mono_left nhdsWithin_le_nhds).congr' hcancel
  have hcont : ContinuousAt (fun z ↦ G z ∘L lsmul 𝕜 𝕜' ((z - a) ^ (n - m))) a :=
    hG.clm_comp ((lsmul 𝕜 𝕜').continuous.continuousAt.comp
      ((continuousAt_id.sub continuousAt_const).pow _))
  have hval := tendsto_nhds_unique hlim (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  obtain rfl : m = n := by
    by_contra hne
    apply hF₀
    rw [hval, sub_self, zero_pow (by omega), map_zero, comp_zero]
  refine ⟨rfl, ?_⟩
  rw [hval, Nat.sub_self, pow_zero]
  ext
  simp
