/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Normed.Order.Lattice.Power.Basic
import TauCeti.Analysis.Normed.Order.PrincipalIdeal.ContinuousMap
import TauCeti.Topology.ContinuousMap.PiLp

/-!
# Representing a lattice power sum by continuous functions

Let `u ≠ 0` be the lattice `ℓᵖ` sum of a finite family `x` in a real Banach lattice `E`, with
`1 ≤ p`. The principal ideal of `u` is the image of an injective lattice homomorphism
`J : C(K, ℝ) → E` with `J 1 = u`. It contains every `xᵢ`, and the functions `fᵢ` representing them
satisfy `‖(fᵢ t)ᵢ‖ₚ = 1` at every point `t`. This reduces norm estimates for lattice power sums to
pointwise estimates for continuous functions.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Corollary 7.2.13 and Appendix F.
-/

public section

open scoped ENNReal

namespace TauCeti

universe v

variable {ι : Type*} {E : Type v} [Fintype ι] [NormedAddCommGroup E] [Lattice E]
  [IsOrderedAddMonoid E] [HasSolidNorm E] [NormedSpace ℝ E] [PosSMulMono ℝ E]
  [CompleteSpace E]

/-- **Normalized representation of a lattice power sum.** If `u ≠ 0` is the lattice `ℓᵖ` sum of
`x` in a real Banach lattice and `1 ≤ p`, there are a nonempty compact Hausdorff space `K`, an
injective lattice homomorphism `J : C(K, ℝ) → E` with `J 1 = u` and `‖J‖ = ‖u‖`, and continuous
functions `fᵢ` with `J fᵢ = xᵢ` whose pointwise `ℓᵖ` norm is identically one. -/
theorem LatticePower.exists_continuousMap_norm_toLp_eq_one {p : ℝ≥0∞} (hp : 1 ≤ p)
    {x : ι → E} {u : E} (h : LatticePower p x u) (hu : u ≠ 0) :
    ∃ (K : Type v) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : Nonempty K) (J : C(K, ℝ) →L[ℝ] E) (f : ι → C(K, ℝ)),
      Function.Injective J ∧ (∀ g, J |g| = |J g|) ∧ J 1 = u ∧ ‖J‖ = ‖u‖ ∧
        (∀ i, J (f i) = x i) ∧ ∀ t, ‖WithLp.toLp p (fun i ↦ f i t)‖ = 1 := by
  have : Fact (0 ≤ u) := ⟨h.nonneg⟩
  have : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨K, tK, cK, hK, nK, J, hJinj, hJabs, hJ1, hJnorm, hJrange⟩ :=
    exists_continuousMap_principalOrderIdeal hu
  have hx (i : ι) : x i ∈ Set.range J := by
    rw [hJrange]
    exact (mem_principalOrderIdealSubmodule u).mpr
      ⟨1, by simpa only [one_smul] using h.abs_le i⟩
  choose f hf using hx
  let g : C(K, ℝ) := ⟨fun t ↦ ‖WithLp.toLp p (fun i ↦ f i t)‖,
    by simpa only [ContinuousMap.piLp_apply] using (ContinuousMap.piLp p f).continuous.norm⟩
  have hgp := continuousMap_latticePower hp J.toLinearMap hJabs f g (fun _ ↦ rfl)
  have hgu : J g = u :=
    (by simpa only [ContinuousLinearMap.coe_coe, hf] using hgp : LatticePower p x (J g)).unique h
  have hg : g = 1 := hJinj (hgu.trans hJ1.symm)
  exact ⟨K, tK, cK, hK, nK, J, f, hJinj, hJabs, hJ1, hJnorm, hf,
    fun t ↦ congrArg (fun g : C(K, ℝ) ↦ g t) hg⟩

end TauCeti
