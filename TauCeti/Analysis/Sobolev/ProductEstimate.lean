/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.Analysis.Sobolev.GagliardoNirenberg.Basic

/-!
# The product estimate with the `W^{k,p} ∩ L^∞` norms of both factors

Let `E` be a finite-dimensional real normed space with an additive Haar measure and let
`1 ≤ p < ∞`. This file proves that for a continuous bilinear map `B` and compactly supported `C^k`
functions `u` and `v`, every derivative of order `i ≤ k` of `x ↦ B (u x) (v x)` satisfies

`‖Dⁱ (B (u, v))‖_{Lᵖ} ≤ C ‖B‖ (‖u‖_∞ + ∑_{l ≤ k} ‖Dˡ u‖_{Lᵖ}) (‖v‖_∞ + ∑_{l ≤ k} ‖Dˡ v‖_{Lᵖ})`

(`TauCeti.exists_eLpNorm_iteratedFDeriv_bilinear_le_of_le`). This is the form of the product
estimate behind the algebra property of `W^{k,p}` for `k p > n`, where the sup norms are in turn
bounded by Sobolev embeddings. It is a special case of the Moser product estimate
`TauCeti.exists_eLpNorm_iteratedFDeriv_bilinear_le` at order `i`, whose right side
`‖u‖_∞ ‖Dⁱ v‖_p + ‖Dⁱ u‖_p ‖v‖_∞` is at most twice the product above.

## Main results

* `TauCeti.exists_eLpNorm_iteratedFDeriv_bilinear_le_of_le`: the product estimate for
  `1 ≤ p < ∞` and `i ≤ k`.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Pure and Applied Mathematics 140,
  Academic Press, 2003, Theorem 4.39.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Each `Lᵖ` norm of a derivative of order at most `k` is at most
`‖u‖_∞ + ∑_{l ≤ k} ‖Dˡ u‖_{Lᵖ}`. -/
private theorem eLpNorm_iteratedFDeriv_le_eLpNorm_top_add_sum (u : E → F) (p : ℝ≥0∞) {k l : ℕ}
    (hl : l ≤ k) : eLpNorm (iteratedFDeriv ℝ l u) p μ ≤
      eLpNorm u ∞ μ + ∑ l ∈ Finset.range (k + 1), eLpNorm (iteratedFDeriv ℝ l u) p μ :=
  (Finset.single_le_sum (f := fun l ↦ eLpNorm (iteratedFDeriv ℝ l u) p μ)
    (fun _ _ ↦ zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hl))).trans le_add_self

/-- **The product estimate with the `W^{k,p} ∩ L^∞` norms.** Let `1 ≤ p < ∞` and `i ≤ k`. There is
a constant `C` such that for every continuous bilinear map `B` and all compactly supported `C^k`
functions `u` and `v`,

`‖Dⁱ (B (u, v))‖_{Lᵖ} ≤ C ‖B‖ (‖u‖_∞ + ∑_{l ≤ k} ‖Dˡ u‖_{Lᵖ}) (‖v‖_∞ + ∑_{l ≤ k} ‖Dˡ v‖_{Lᵖ})`.

This is the Moser product estimate `TauCeti.exists_eLpNorm_iteratedFDeriv_bilinear_le` at order
`i`. -/
theorem exists_eLpNorm_iteratedFDeriv_bilinear_le_of_le {p : ℝ≥0} (hp : 1 ≤ p) {k i : ℕ}
    (hik : i ≤ k) :
    ∃ C : ℝ≥0, ∀ (B : F →L[ℝ] G →L[ℝ] H) (u : E → F) (v : E → G), ContDiff ℝ k u →
      HasCompactSupport u → ContDiff ℝ k v → HasCompactSupport v →
      eLpNorm (iteratedFDeriv ℝ i (fun x ↦ B (u x) (v x))) p μ ≤
        C * ‖B‖ₑ *
          (eLpNorm u ∞ μ + ∑ l ∈ Finset.range (k + 1), eLpNorm (iteratedFDeriv ℝ l u) p μ) *
          (eLpNorm v ∞ μ + ∑ l ∈ Finset.range (k + 1), eLpNorm (iteratedFDeriv ℝ l v) p μ) := by
  obtain ⟨c, hc⟩ := exists_eLpNorm_iteratedFDeriv_bilinear_le (μ := μ) (F := F) (G := G) (H := H)
    (by exact_mod_cast hp) ENNReal.coe_ne_top i
  refine ⟨2 * c, fun B u v hu hcu hv hcv ↦ (hc B u v (hu.of_le (by exact_mod_cast hik)) hcu
    (hv.of_le (by exact_mod_cast hik)) hcv).trans ?_⟩
  have hu₀ := eLpNorm_iteratedFDeriv_le_eLpNorm_top_add_sum (μ := μ) u p hik
  have hv₀ := eLpNorm_iteratedFDeriv_le_eLpNorm_top_add_sum (μ := μ) v p hik
  calc (c : ℝ≥0∞) * ‖B‖ₑ * (eLpNorm u ∞ μ * eLpNorm (iteratedFDeriv ℝ i v) p μ +
        eLpNorm (iteratedFDeriv ℝ i u) p μ * eLpNorm v ∞ μ)
      ≤ c * ‖B‖ₑ *
          ((eLpNorm u ∞ μ + ∑ l ∈ Finset.range (k + 1), eLpNorm (iteratedFDeriv ℝ l u) p μ) *
            (eLpNorm v ∞ μ + ∑ l ∈ Finset.range (k + 1), eLpNorm (iteratedFDeriv ℝ l v) p μ) +
          (eLpNorm u ∞ μ + ∑ l ∈ Finset.range (k + 1), eLpNorm (iteratedFDeriv ℝ l u) p μ) *
            (eLpNorm v ∞ μ + ∑ l ∈ Finset.range (k + 1), eLpNorm (iteratedFDeriv ℝ l v) p μ)) := by
        gcongr
        exacts [le_self_add, le_self_add]
    _ = _ := by
        push_cast
        ring

end TauCeti
