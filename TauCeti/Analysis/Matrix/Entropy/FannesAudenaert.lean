/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Lidskii
import TauCeti.InformationTheory.ShannonEntropyContinuity

/-!
# The Fannes–Audenaert inequality

For density matrices `ρ` and `σ` on `d` levels (positive semidefinite, of trace `1`), write
`δ = ‖ρ - σ‖₁ / 2` for their trace distance, where the trace norm `‖X‖₁ = Tr |X|` is written
`RCLike.re (cfc (fun x : ℝ ↦ |x|) X).trace`. The **Fannes–Audenaert inequality** bounds the
difference of the von Neumann entropies in nats:

`|S(ρ) - S(σ)| ≤ δ log (d - 1) + h(δ)`,

with `h = Real.binEntropy` the binary entropy. For `d = 1` both sides vanish (`ρ = σ = 1` and
`Real.log 0 = 0`); for `d = 0` there is no density matrix. The bound is sharp: it is an equality at
`ρ = diag(1, 0)`, `σ = diag(1/2, 1/2)`, where `δ = 1/2` and both sides are `log 2`.

## Main results

* `Matrix.PosSemidef.abs_sub_vonNeumannEntropy_le`: the Fannes–Audenaert inequality.

## Proof

Let `p = λ↓(ρ)` and `q = λ↓(σ)` be the eigenvalues in decreasing order, and `q' = λ↑(σ)` those of
`σ` in increasing order; `p`, `q` and `q'` are probability vectors with Shannon entropies `S(ρ)`,
`S(σ)` and `S(σ)`. The two-sided trace-norm bound
(`Matrix.IsHermitian.sum_abs_eigenvalues₀_sub_le_re_trace_cfc_abs_sub`,
`Matrix.IsHermitian.re_trace_cfc_abs_sub_le_sum_abs_eigenvalues₀_sub_rev`) gives `δ₀ ≤ δ ≤ δ₁`
for the halved `ℓ¹` distances `δ₀` of `p` and `q` and `δ₁` of `p` and `q'`. Audenaert's bound for
the Shannon entropy (`TauCeti.abs_sub_shannon_le`) bounds `|S(ρ) - S(σ)|` by `g(δ₀)` and by
`g(δ₁)`, where `g(x) = x log (d - 1) + h(x)` (the `d`-ary entropy). Since `g` is concave on
`[0, 1]`, which contains `δ₀` and `δ₁`, its minimum on `[δ₀, δ₁]` is attained at an endpoint, so
`|S(ρ) - S(σ)| ≤ min (g δ₀) (g δ₁) ≤ g δ`. For `d ≥ 2`, `g` decreases
on `[1 - 1/d, 1]`, so monotonicity alone would not suffice.

## References

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, Theorem 5.26
  and Lemma 5.27, pp. 272–274.
* K. M. R. Audenaert, *A sharp continuity estimate for the von Neumann entropy*, J. Phys. A 40
  (2007), 8127–8136.
-/

public section

open Finset Real Set
open scoped ComplexOrder

namespace Matrix

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι 𝕜}

/-- **The Fannes–Audenaert inequality**, in nats: for density matrices `ρ` and `σ` on `d` levels
and their trace distance `δ = ‖ρ - σ‖₁ / 2`, `|S(ρ) - S(σ)| ≤ δ log (d - 1) + h(δ)`, with
`h` the binary entropy. For `d = 1` both sides are `0`. -/
theorem PosSemidef.abs_sub_vonNeumannEntropy_le (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) :
    |ρ.vonNeumannEntropy - σ.vonNeumannEntropy| ≤
      RCLike.re (cfc (fun x : ℝ ↦ |x|) (ρ - σ)).trace / 2 * log (Fintype.card ι - 1) +
        binEntropy (RCLike.re (cfc (fun x : ℝ ↦ |x|) (ρ - σ)).trace / 2) := by
  set p := hρ.1.eigenvalues₀
  set q := hσ.1.eigenvalues₀
  -- The decreasing eigenvalues of `ρ`, and those of `σ` in both orders, are probability vectors.
  have hp0 : ∀ i, 0 ≤ p i := hρ.eigenvalues₀_nonneg
  have hq0 : ∀ i, 0 ≤ q i := hσ.eigenvalues₀_nonneg
  have hp1 : ∑ i, p i = 1 := by rw [hρ.1.sum_eigenvalues₀_eq_re_trace, hρ1, RCLike.one_re]
  have hq1 : ∑ i, q i = 1 := by rw [hσ.1.sum_eigenvalues₀_eq_re_trace, hσ1, RCLike.one_re]
  -- Reversing the order of a sum over `Fin d`.
  have hrev (f : ℝ → ℝ) : ∑ i : Fin (Fintype.card ι), f (q i.rev) = ∑ i, f (q i) :=
    Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by rw [Fin.revPerm_apply]
  have hq1' : ∑ i : Fin (Fintype.card ι), q i.rev = 1 := (hrev id).trans hq1
  -- Audenaert's bound at `δ₀` and at `δ₁`.
  have h₀ := TauCeti.abs_sub_shannon_le hp0 hq0 hp1 hq1
  have h₁ := TauCeti.abs_sub_shannon_le hp0 (fun i ↦ hq0 i.rev) hp1 hq1'
  rw [hrev negMulLog] at h₁
  rw [Fintype.card_fin] at h₀ h₁
  rw [hρ.1.vonNeumannEntropy_eq_sum_negMulLog_eigenvalues₀,
    hσ.1.vonNeumannEntropy_eq_sum_negMulLog_eigenvalues₀]
  -- `δ₀ ≤ δ ≤ δ₁ ≤ 1`, and `g x = x log (d - 1) + h(x)` is concave on `[0, 1]`.
  have hδ₀ : (∑ i, |p i - q i|) / 2 ≤ RCLike.re (cfc (fun x : ℝ ↦ |x|) (ρ - σ)).trace / 2 := by
    gcongr
    exact hρ.1.sum_abs_eigenvalues₀_sub_le_re_trace_cfc_abs_sub hσ.1
  have hδ₁ : RCLike.re (cfc (fun x : ℝ ↦ |x|) (ρ - σ)).trace / 2 ≤ (∑ i, |p i - q i.rev|) / 2 := by
    gcongr
    exact hρ.1.re_trace_cfc_abs_sub_le_sum_abs_eigenvalues₀_sub_rev hσ.1
  have h2 : ∑ i, |p i - q i.rev| ≤ ∑ i, (p i + q i.rev) :=
    sum_le_sum fun i _ ↦ abs_sub_le_iff.2 ⟨by linarith [hq0 i.rev], by linarith [hp0 i]⟩
  rw [sum_add_distrib, hp1, hq1'] at h2
  have hg : ConcaveOn ℝ (Icc 0 1) fun x ↦ x * log (Fintype.card ι - 1) + binEntropy x :=
    ((LinearMap.mulRight ℝ _).concaveOn (convex_Icc 0 1)).add strictConcave_binEntropy.concaveOn
  exact (le_min h₀ h₁).trans
    (hg.min_le_of_mem_Icc ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩ ⟨hδ₀, hδ₁⟩)

end Matrix
