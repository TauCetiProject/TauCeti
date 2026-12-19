/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Shallow.Basic
public import TauCeti.Topology.ContinuousMap.CompactConvergence.Dense
public import Mathlib.Analysis.Convolution
import TauCeti.MeasureTheory.Integral.RiemannSum

/-!
# Convolutions of the activation are approximated by networks

Fix an activation `σ`. The functions approximated by networks with activation `σ` uniformly on
every compact set, `closureOnCompacts (shallowNetFunctions σ E)`, form a linear subspace
(`(shallowNetSubmodule σ E).closureOnCompacts`), contain every limit uniform on compact sets of
their members (`mem_closureOnCompacts_of_tendstoUniformlyOn`), and are invariant under dilations
and translations of the input (`compAffine_mem_closureOnCompacts_shallowNetFunctions`).

The main result is that for a continuous activation `σ` on `ℝ` and an integrable `φ` with compact
support, the convolution `(φ ⋆ σ) t = ∫ φ y * σ (t - y) dy` is approximated by univariate networks
uniformly on compact sets. Riemann sums `∑ i, c i * σ (t - ζ i)` of the convolution integral over
the support of `φ` are networks with unit weights, and they converge uniformly for `t` in a compact
set because `σ` is uniformly continuous there. With the affine invariance, every rescaling
`t ↦ (φ ⋆ σ) (a * t + θ)` is approximated as well. Smoothing `σ` in this way is the first step
of the proof that a continuous activation which is not a polynomial function gives density.

## Main results

* `TauCeti.compAffine_mem_closureOnCompacts_shallowNetFunctions`: the approximated functions are
  invariant under `x ↦ a • x + v`.
* `TauCeti.convolution_mem_closureOnCompacts_shallowNetFunctions`: `φ ⋆ σ` is approximated by
  univariate networks uniformly on compact sets.

## References

* Allan Pinkus, *Approximation theory of the MLP model in neural networks*, Acta Numerica 8
  (1999), proof of Proposition 3.7.
-/

public section

open MeasureTheory Set
open scoped RealInnerProductSpace Convolution

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {σ : ℝ → ℝ}

/-- The functions approximated by networks uniformly on compact sets are invariant under
precomposition with a dilation and translation of the input. -/
theorem compAffine_mem_closureOnCompacts_shallowNetFunctions {f : E → ℝ}
    (hf : f ∈ closureOnCompacts (shallowNetFunctions σ E)) (a : ℝ) (v : E) :
    (fun x => f (a • x + v)) ∈ closureOnCompacts (shallowNetFunctions σ E) :=
  comp_mem_closureOnCompacts (f := f) (e := fun x : E => a • x + v) (by fun_prop)
    (fun _ hg => compAffine_mem_shallowNetFunctions hg a v) hf

/-- **Smoothing stays in the closure.** For a continuous activation `σ` and an integrable `φ` with
compact support, the convolution `(φ ⋆ σ) t = ∫ φ y * σ (t - y) dy` is approximated by univariate
networks with activation `σ` uniformly on every compact set. -/
theorem convolution_mem_closureOnCompacts_shallowNetFunctions {φ : ℝ → ℝ} (hσ : Continuous σ)
    (hφ : Integrable φ) (hφc : HasCompactSupport φ) :
    φ ⋆ σ ∈ closureOnCompacts (shallowNetFunctions σ ℝ) := by
  refine mem_closureOnCompacts_iff.mpr fun K hK ε hε => ?_
  let S := tsupport φ
  have hS : IsCompact S := hφc
  let I := ∫ y in S, ‖φ y‖
  have hI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have hη : 0 < ε / (I + 1) := div_pos hε (by linarith)
  -- `σ` is uniformly continuous on the compact set of differences `t - y`, `t ∈ K`, `y ∈ S`.
  have hD : IsCompact ((fun p : ℝ × ℝ => p.1 - p.2) '' K ×ˢ S) :=
    (hK.prod hS).image continuous_sub
  obtain ⟨δ, hδ, hσδ⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hD.uniformContinuousOn_of_continuous hσ.continuousOn) _ hη
  -- One Riemann rule over `S`, with weights `c i` and tags `ζ i`, serves every `t ∈ K`.
  obtain ⟨N, ζ, c, -, -, hsum⟩ :=
    hS.totallyBounded.exists_norm_setIntegral_smul_sub_sum_le hS.isClosed.measurableSet
      hφ.integrableOn hδ
  let net : ShallowNet ℝ N := ⟨fun _ => 1, fun i => -ζ i, c, 0⟩
  refine ⟨net.eval σ, net.eval_mem_shallowNetFunctions σ, fun t ht => ?_⟩
  have hmem (y : ℝ) (hy : y ∈ S) : t - y ∈ (fun p : ℝ × ℝ => p.1 - p.2) '' K ×ˢ S :=
    ⟨(t, y), ⟨ht, hy⟩, rfl⟩
  have hconv : (φ ⋆ σ) t = ∫ y in S, φ y • σ (t - y) := by
    rw [convolution_lsmul, setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      simp [image_eq_zero_of_notMem_tsupport hy]]
  have heval : net.eval σ t = ∑ i, c i • σ (t - ζ i) := by
    simp [net, ShallowNet.eval_apply, sub_eq_add_neg]
  have herr := hsum (fun y => σ (t - y)) (ε / (I + 1))
    (by simpa [smul_eq_mul] using hφ.integrableOn.mul_continuousOn (by fun_prop) hS)
    fun y hy y' hy' hyy' => by
      rw [← dist_eq_norm]
      exact hσδ _ (hmem y hy) _ (hmem y' hy') (by rw [dist_sub_left]; exact hyy'.le)
  rw [hconv, heval, dist_eq_norm]
  refine herr.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  nlinarith

end TauCeti
