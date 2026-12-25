/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import TauCeti.Analysis.Approximation.QuasiENorm.Basic

/-!
# Complete quasi-norms

A quasi-norm `N : TauCeti.QuasiENorm 𝕜 X` is *complete* (`TauCeti.QuasiENorm.IsComplete`) when
every sequence `x` with `N (x m - x n) → 0` as `m, n → ∞` has a limit `y`, in the sense that
`N (x n - y) → 0`. Since `N` is data and may take the value `∞`, the ambient module carries no
topology determined by `N`, and completeness is stated through sequences.

The elements at which `N` is infinite play no role: `N` is complete exactly when the submodule
`N.finiteSubmodule` is sequentially complete for `N`
(`TauCeti.QuasiENorm.isComplete_iff_forall_finiteSubmodule`). Completeness is invariant under
equivalence of quasi-norms (`TauCeti.QuasiENorm.IsComplete.of_le_mul`), so by the Aoki–Rolewicz
theorem it may be tested on an equivalent `ρ`-norm `N'`, for which `N' (x - y) ^ ρ` satisfies the
triangle inequality. For the norm of a seminormed space it is the usual completeness
(`TauCeti.QuasiENorm.isComplete_ofENorm_iff`).

## Main definitions

* `TauCeti.QuasiENorm.IsComplete`: every Cauchy sequence for the quasi-norm converges.

## Main results

* `TauCeti.QuasiENorm.isComplete_iff_forall_finiteSubmodule`: completeness is completeness of the
  submodule of elements of finite quasi-norm.
* `TauCeti.QuasiENorm.IsComplete.of_le_mul`: completeness passes to equivalent quasi-norms.
* `TauCeti.QuasiENorm.isComplete_ofENorm_iff`: the norm of a seminormed space `X` is complete as a
  quasi-norm if and only if `X` is a complete space.

## References

* N. J. Kalton, N. T. Peck and J. W. Roberts, *An F-space sampler*, London Math. Soc. Lecture
  Note Ser. 89, Cambridge University Press, 1984.
-/

public section

open Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

namespace QuasiENorm

section Basic

variable {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] {N N' : QuasiENorm 𝕜 X}

/-- A quasi-norm `N` is **complete** when every sequence `x` that is Cauchy for `N`, that is
`N (x m - x n) → 0` as `m, n → ∞`, converges for `N`: there is `y` with `N (x n - y) → 0`. -/
def IsComplete (N : QuasiENorm 𝕜 X) : Prop :=
  ∀ x : ℕ → X, Tendsto (fun p : ℕ × ℕ ↦ N (x p.1 - x p.2)) atTop (𝓝 0) →
    ∃ y, Tendsto (fun n ↦ N (x n - y)) atTop (𝓝 0)

theorem isComplete_iff : N.IsComplete ↔
    ∀ x : ℕ → X, Tendsto (fun p : ℕ × ℕ ↦ N (x p.1 - x p.2)) atTop (𝓝 0) →
      ∃ y, Tendsto (fun n ↦ N (x n - y)) atTop (𝓝 0) :=
  Iff.rfl

/-- A Cauchy sequence for a complete quasi-norm converges. -/
theorem IsComplete.exists_tendsto (hN : N.IsComplete) {x : ℕ → X}
    (hx : Tendsto (fun p : ℕ × ℕ ↦ N (x p.1 - x p.2)) atTop (𝓝 0)) :
    ∃ y, Tendsto (fun n ↦ N (x n - y)) atTop (𝓝 0) :=
  hN x hx

/-- The limit, for a quasi-norm, of elements of finite quasi-norm has finite quasi-norm. -/
theorem mem_finiteSubmodule_of_tendsto {ι : Type*} {u : Filter ι} {x : ι → X} {y : X}
    (hx : ∃ᶠ i in u, x i ∈ N.finiteSubmodule) (hy : Tendsto (fun i ↦ N (x i - y)) u (𝓝 0)) :
    y ∈ N.finiteSubmodule := by
  obtain ⟨i, hi, hiy⟩ := (hx.and_eventually (hy.eventually_lt_const ENNReal.zero_lt_top)).exists
  simpa using N.finiteSubmodule.sub_mem hi (N.mem_finiteSubmodule.2 hiy)

/-- A quasi-norm is complete exactly when its submodule of elements of finite quasi-norm is: every
Cauchy sequence of elements of finite quasi-norm converges to an element of finite quasi-norm. -/
theorem isComplete_iff_forall_finiteSubmodule : N.IsComplete ↔
    ∀ x : ℕ → X, (∀ n, x n ∈ N.finiteSubmodule) →
      Tendsto (fun p : ℕ × ℕ ↦ N (x p.1 - x p.2)) atTop (𝓝 0) →
        ∃ y ∈ N.finiteSubmodule, Tendsto (fun n ↦ N (x n - y)) atTop (𝓝 0) := by
  refine ⟨fun hN x hfin hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hN x hx
    exact ⟨y, mem_finiteSubmodule_of_tendsto (.of_forall hfin) hy, hy⟩
  · -- from some index `M` on, the differences `x n - x M` have finite quasi-norm
    obtain ⟨M, hM⟩ := eventually_atTop_prod_self.1
      (hx.eventually_lt_const ENNReal.zero_lt_top)
    have hshift : Tendsto (fun p : ℕ × ℕ ↦ (p.1 + M, p.2 + M)) atTop atTop := by
      rw [← prod_atTop_atTop_eq]
      exact (tendsto_add_atTop_nat M).prodMap (tendsto_add_atTop_nat M)
    obtain ⟨y, -, hy⟩ := h (fun n ↦ x (n + M) - x M)
      (fun n ↦ N.mem_finiteSubmodule.2 (hM _ _ (Nat.le_add_left M n) le_rfl))
      (by simpa [Function.comp_def] using hx.comp hshift)
    refine ⟨y + x M, (tendsto_add_atTop_iff_nat M).1 ?_⟩
    simpa only [sub_add_eq_sub_sub_swap] using hy

/-- **Completeness is invariant under equivalence of quasi-norms**: if `N ≤ C N'` and
`N' ≤ C' N`, and `N` is complete, then so is `N'`. -/
theorem IsComplete.of_le_mul (hN : N.IsComplete) {C C' : ℝ≥0} (h : ∀ x, N x ≤ C * N' x)
    (h' : ∀ x, N' x ≤ C' * N x) : N'.IsComplete := by
  have h₀ {D : ℝ≥0} {ι : Type} {u : Filter ι} {φ ψ : ι → ℝ≥0∞} (hle : ∀ i, φ i ≤ D * ψ i)
      (hψ : Tendsto ψ u (𝓝 0)) : Tendsto φ u (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul hψ (.inr (ENNReal.coe_ne_top (r := D))))
      (fun _ ↦ zero_le) hle
  intro x hx
  obtain ⟨y, hy⟩ := hN x (h₀ (fun _ ↦ h _) hx)
  exact ⟨y, h₀ (fun _ ↦ h' _) hy⟩

end Basic

section ENorm

variable {𝕜 X : Type*} [NormedField 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]
  [NormSMulClass 𝕜 X]

/-- The norm of a seminormed space `X` is complete as a quasi-norm if and only if `X` is a complete
space. -/
theorem isComplete_ofENorm_iff : (ofENorm 𝕜 X).IsComplete ↔ CompleteSpace X := by
  have hlim {ι : Type} (u : Filter ι) (f g : ι → X) :
      Tendsto (fun i ↦ ofENorm 𝕜 X (f i - g i)) u (𝓝 0) ↔
        Tendsto (fun i ↦ dist (f i) (g i)) u (𝓝 0) := by
    simp only [ofENorm_apply, dist_eq_norm_sub]
    exact tendsto_zero_iff_eNorm_tendsto_zero.symm.trans tendsto_zero_iff_norm_tendsto_zero
  simp only [isComplete_iff, hlim, ← cauchySeq_iff_tendsto_dist_atTop_0,
    ← tendsto_iff_dist_tendsto_zero]
  exact ⟨fun h ↦ Metric.complete_of_cauchySeq_tendsto h,
    fun _ _ hx ↦ cauchySeq_tendsto_of_complete hx⟩

end ENorm

end QuasiENorm

end TauCeti
