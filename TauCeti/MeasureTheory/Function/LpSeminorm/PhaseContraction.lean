/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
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

open scoped ENNReal

namespace MeasureTheory

variable {Ω ι 𝕂 E : Type*} [MeasurableSpace Ω] [Fintype ι] [RCLike 𝕂]
  [NormedAddCommGroup E] [NormedSpace 𝕂 E] {μ : Measure Ω} {p : ℝ≥0∞}

/-- A common `Lᵖ` bound for all deterministic phase combinations of a finite family also
bounds every combination with coefficients in the closed unit disk, with the same constant.
The functions may be dependent, and the bound may be infinite. -/
theorem eLpNorm_sum_const_smul_le_of_forall_norm_eq_one (hp : 1 ≤ p)
    {f : ι → Ω → E} (hf : ∀ i, MemLp (f i) p μ) {C : ℝ≥0∞}
    (hC : ∀ ε : ι → 𝕂, (∀ i, ‖ε i‖ = 1) → eLpNorm (∑ i, ε i • f i) p μ ≤ C)
    {a : ι → 𝕂} (ha : ∀ i, ‖a i‖ ≤ 1) :
    eLpNorm (∑ i, a i • f i) p μ ≤ C := by
  classical
  let : Fact (1 ≤ p) := ⟨hp⟩
  let v (i : ι) : Lp E p μ := (hf i).toLp (f i)
  have heq (c : ι → 𝕂) : eLpNorm (∑ i, c i • f i) p μ =
      ENNReal.ofReal ‖∑ i, c i • v i‖ := by
    rw [ofReal_norm, Lp.eNorm_def]
    apply eLpNorm_congr_ae
    exact ((Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun i _ ↦
      (Lp.coeFn_smul (c i) (v i)).trans ((hf i).coeFn_toLp.const_smul (c i)))).symm
  rcases eq_or_ne C ∞ with rfl | htop
  · exact le_top
  have hnorm := TauCeti.norm_sum_smul_le_of_forall_norm_eq_one
    (v := v) (s := Finset.univ) (S := C.toReal)
    (fun ε hε ↦ (ENNReal.ofReal_le_iff_le_toReal htop).1 (heq ε ▸ hC ε hε))
    zero_le_one (a := a) (fun i _ ↦ ha i)
  rw [heq]
  exact (ENNReal.ofReal_le_iff_le_toReal htop).2 (by simpa using hnorm)

end MeasureTheory
