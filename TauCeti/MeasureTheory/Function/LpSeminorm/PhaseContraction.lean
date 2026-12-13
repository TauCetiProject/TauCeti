/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Basic
public import TauCeti.Analysis.Normed.Module.BoundedCoefficients

/-!
# Phase bounds and contraction of finite random sums

For a finite family of `Lᵖ` functions, a common bound for all deterministic scalar phase
combinations also bounds combinations with coefficients in the closed scalar unit disk.
The constant is unchanged, over either real or complex scalars, for `1 ≤ p ≤ ∞`.
No independence of the functions is required.

This applies the finite phase contraction estimate
`TauCeti.norm_sum_smul_le_of_forall_norm_eq_one` in `Lᵖ`. In particular it permits suppression
of arbitrary differences in a martingale transform without changing a phase-transform bound.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.1, pp. 273–275, and §4.2, pp. 281–285.
-/

public section

open scoped ENNReal NNReal

namespace MeasureTheory

variable {Ω ι 𝕂 E : Type*} [MeasurableSpace Ω] [RCLike 𝕂]
  [NormedAddCommGroup E] [NormedSpace 𝕂 E] {μ : Measure Ω} {p : ℝ≥0∞}

/-- A common `Lᵖ` bound for all deterministic phase combinations over a finite set also
bounds every combination with coefficient norms at most `t` by `t` times that bound.
The functions may be dependent, and the bound may be infinite. -/
theorem eLpNorm_sum_const_smul_le_of_forall_norm_eq_one (hp : 1 ≤ p)
    {s : Finset ι} {f : ι → Ω → E} (hf : ∀ i ∈ s, MemLp (f i) p μ) {C : ℝ≥0∞}
    (hC : ∀ ε : ι → 𝕂, (∀ i, ‖ε i‖ = 1) → eLpNorm (∑ i ∈ s, ε i • f i) p μ ≤ C)
    {t : ℝ≥0} {a : ι → 𝕂} (ha : ∀ i ∈ s, ‖a i‖ ≤ t) :
    eLpNorm (∑ i ∈ s, a i • f i) p μ ≤ t * C := by
  classical
  by_cases ht : t = 0
  · subst t
    simp only [NNReal.coe_zero, norm_le_zero_iff] at ha
    have hz : ∑ i ∈ s, a i • f i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [ha i hi, zero_smul]
    simp [hz]
  rcases eq_or_ne C ∞ with rfl | htop
  · simp [ht]
  let : Fact (1 ≤ p) := ⟨hp⟩
  -- Extend by zero so the representative identity only needs integrability on `s`.
  let g (i : ι) : Ω → E := if i ∈ s then f i else 0
  have hg (i : ι) : MemLp (g i) p μ := by
    by_cases hi : i ∈ s <;> simp [g, hi, hf]
  let v (i : ι) : Lp E p μ := (hg i).toLp (g i)
  have heq (c : ι → 𝕂) : eLpNorm (∑ i ∈ s, c i • f i) p μ =
      ENNReal.ofReal ‖∑ i ∈ s, c i • v i‖ := by
    rw [ofReal_norm, Lp.eNorm_def]
    exact eLpNorm_congr_ae ((Lp.coeFn_finsetSum_smul_toLp hg c).trans
      (.of_forall fun x ↦ by
        simp only [Finset.sum_apply, Pi.smul_apply]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [g, hi])).symm
  have hnorm := TauCeti.norm_sum_smul_le_of_forall_norm_eq_one
    (v := v) (s := s) (S := C.toReal)
    (fun ε hε ↦ (ENNReal.ofReal_le_iff_le_toReal htop).1 (heq ε ▸ hC ε hε))
    t.coe_nonneg ha
  rw [heq]
  calc
    ENNReal.ofReal ‖∑ i ∈ s, a i • v i‖ ≤ ENNReal.ofReal ((t : ℝ) * C.toReal) :=
      ENNReal.ofReal_le_ofReal hnorm
    _ = t * C := by
      rw [ENNReal.ofReal_mul t.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_toReal htop]

end MeasureTheory
