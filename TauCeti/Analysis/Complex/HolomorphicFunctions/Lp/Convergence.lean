/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.Estimates
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Locally uniform holomorphic limits of L² Cauchy sequences

Sequences Cauchy in `L²(μ)` with holomorphic representatives are uniformly Cauchy on compact
subsets of their domain and converge locally uniformly to a holomorphic function, whenever
Lebesgue measure on each compact subset of the domain is at most a finite multiple of `μ`. The
values may lie in any complete complex normed space; the domain may have infinite measure.

## References

* J. B. Conway, *Functions of One Complex Variable II*, Chapter I.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology
open scoped ENNReal

namespace TauCeti.HolomorphicFunctions

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Opens ℂ}

variable {μ : Measure ℂ}

/-- If Lebesgue measure on each compact subset of `U` is at most a finite multiple of `μ`, a
sequence of holomorphic representatives Cauchy in `L²(μ)` is uniformly Cauchy on every compact
subset of its holomorphic domain. -/
theorem uniformCauchySeqOn_of_cauchySeq
    (hμ : ∀ K, IsCompact K → K ⊆ U → ∃ c ≠ ∞, volume.restrict K ≤ c • μ)
    {u : ℕ → Lp F 2 μ} {f : ℕ → ℂ → F} (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hu : ∀ n, u n =ᵐ[μ] f n) (hc : CauchySeq u) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    UniformCauchySeqOn f atTop K := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_mul_Lp_norm (F := F) hμ hK hKU
  refine Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hc (ε / (C + 1)) (div_pos hε (by positivity))
  refine ⟨N, fun m hm n hn x hx ↦ ?_⟩
  have hbound := hC (u m - u n) (f m - f n) ((hf m).sub (hf n))
    ((Lp.coeFn_sub _ _).trans ((hu m).sub (hu n))) x hx
  rw [Pi.sub_apply, ← dist_eq_norm, ← dist_eq_norm] at hbound
  calc
    dist (f m x) (f n x) ≤ C * dist (u m) (u n) := hbound
    _ ≤ (C + 1) * dist (u m) (u n) := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- If Lebesgue measure on each compact subset of `U` is at most a finite multiple of `μ`, a
sequence of holomorphic representatives that is Cauchy in `L²(μ)` converges locally uniformly to a
holomorphic function. No finite measure assumption is needed. -/
theorem exists_tendstoLocallyUniformlyOn_of_cauchySeq
    (hμ : ∀ K, IsCompact K → K ⊆ U → ∃ c ≠ ∞, volume.restrict K ≤ c • μ)
    {u : ℕ → Lp F 2 μ} {f : ℕ → ℂ → F} (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hu : ∀ n, u n =ᵐ[μ] f n) (hc : CauchySeq u) :
    ∃ g : ℂ → F, DifferentiableOn ℂ g U ∧ TendstoLocallyUniformlyOn f g atTop U := by
  let g := fun x ↦ limUnder atTop (fun n ↦ f n x)
  have hpoint : ∀ x ∈ U, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
    intro x hx
    exact ((uniformCauchySeqOn_of_cauchySeq hμ hf hu hc isCompact_singleton
      (singleton_subset_iff.2 hx)).cauchySeq (mem_singleton x)).tendsto_limUnder
  have hlocal : TendstoLocallyUniformlyOn f g atTop U := by
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact U.isOpen).2 fun K hKU hK ↦ ?_
    exact (uniformCauchySeqOn_of_cauchySeq hμ hf hu hc hK hKU).tendstoUniformlyOn_of_tendsto
      fun x hx ↦ hpoint x (hKU hx)
  exact ⟨g, hlocal.differentiableOn (Eventually.of_forall hf) U.isOpen, hlocal⟩

end TauCeti.HolomorphicFunctions
