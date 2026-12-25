/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.ContinuousMap
import TauCeti.Analysis.Normed.Order.PrincipalIdeal.ContinuousMap
public import TauCeti.Analysis.Normed.Order.Lattice.Power.Coordinate
import TauCeti.MeasureTheory.Function.Lp.PiLp

/-!
# Concavity of Banach lattices with finite cotype

For a real Banach lattice of cotype `q` with constant `C` and `q < r < ∞`, the `ℓ^r` norm of
`(‖xᵢ‖)ᵢ` is at most `q^(1/q) C lorentzEmbeddingConstant q r` times the norm of the lattice
power sum `(∑ |xᵢ|^r)^(1/r)`. The latter is expressed by `TauCeti.LatticePower`.
The estimate is a bridge from random-sum cotype to lattice concavity. It permits estimates of
random lattice sums using their pointwise power sums.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Corollary 7.2.13, pp. 86–88.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti

universe v

variable {ι : Type*} {E : Type v} [Fintype ι] [NormedAddCommGroup E] [Lattice E]
  [IsOrderedAddMonoid E] [HasSolidNorm E] [NormedSpace ℝ E] [PosSMulMono ℝ E]
  [CompleteSpace E]

private theorem exists_powerSum_representation {p : ℝ≥0∞} (hp : 1 ≤ p)
    {x : ι → E} {u : E} (h : LatticePower p x u) (hu : u ≠ 0) :
    ∃ (K : Type v) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : Nonempty K) (J : C(K, ℝ) →L[ℝ] E) (f : ι → C(K, ℝ)),
      (∀ i, J (f i) = x i) ∧ ‖J‖ = ‖u‖ ∧
        ∀ t, ‖WithLp.toLp p (fun i ↦ f i t)‖ = 1 := by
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
  exact ⟨K, tK, cK, hK, nK, J, f, hf, hJnorm, fun t ↦ congrArg (fun g : C(K, ℝ) ↦ g t) hg⟩

/-- **Lattice concavity from cotype.** If the real Banach lattice `E` has cotype `q` with
constant `C` for a probability law supported in `[-1, 1]`, then for `q < r < ∞` the `ℓ^r` norm
of a finite tuple is at most `q^(1/q) C lorentzEmbeddingConstant q r` times the norm of its
lattice power sum. In particular this applies to real signs. The zero power sum and empty
families are included, and `q ≥ 1` suffices. -/
theorem LatticePower.norm_toLp_le_of_cot_le {r : ℝ} {x : ι → E} {u : E}
    (h : LatticePower (.ofReal r) x u) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {q : ℝ} {C : ℝ≥0} (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (hq : 1 ≤ q) (hqr : q < r)
    (hC : TypeCotype.cot E ν (.ofReal q) (.ofReal q) ≤ C) :
    ‖WithLp.toLp (.ofReal r) x‖ ≤ q ^ (1 / q) * C * lorentzEmbeddingConstant q r * ‖u‖ := by
  classical
  have hr : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal (hq.trans hqr.le)
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨hr⟩
  have hL := (lorentzEmbeddingConstant_pos (zero_lt_one.trans_le hq) hqr
    (hq.trans_lt hqr)).le
  suffices ‖WithLp.toLp (.ofReal r) x‖ₑ ≤
      ENNReal.ofReal (q ^ (1 / q)) * C * ENNReal.ofReal (lorentzEmbeddingConstant q r) * ‖u‖ₑ by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    simpa (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_coe_nnreal,
      ofReal_norm] using this
  by_cases hu : u = 0
  · have hx : x = 0 := by
      funext i
      have hi := h.abs_le i
      rw [hu, TauCeti.abs_le, neg_zero] at hi
      exact le_antisymm hi.2 hi.1
    simp [hx]
  obtain ⟨K, tK, cK, hK, nK, J, f, hf, hJnorm, hfnorm⟩ := exists_powerSum_representation hr h hu
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  obtain ⟨μ, hμ, -, hbound⟩ := J.exists_isProbabilityMeasure_eLpNorm_bound_of_cot_le hν hq hC
  have := hμ
  let : MeasurableSpace ι := ⊤
  let F : K → PiLp (.ofReal r) (fun _ : ι ↦ ℝ) := fun t ↦ WithLp.toLp (.ofReal r) (fun i ↦ f i t)
  have hFcoe : ⇑(ContinuousMap.piLp (.ofReal r) f) = F :=
    funext fun t ↦ ContinuousMap.piLp_apply _ f t
  have hF : eLpNorm F (.ofReal r) μ ≤ 1 := by
    simpa only [hFcoe, ENNReal.ofReal_one, measure_univ, ENNReal.one_rpow, one_mul] using
      eLpNorm_le_of_ae_bound (μ := μ) (p := .ofReal r) (C := 1)
      (ContinuousMap.piLp (.ofReal r) f).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        simpa only [ContinuousMap.piLp_apply] using (hfnorm t).le)
  have hb := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (μ := Measure.count) (.ofReal r)
    (f := fun i ↦ ‖x i‖ₑ) (g := fun i ↦ eLpNorm (f i) (.ofReal r) μ) .of_discrete
    (Filter.Eventually.of_forall fun i ↦ by simpa only [eNorm_eq_self, hf] using hbound r hqr (f i))
  rw [eLpNorm_eNorm _ .of_discrete, eLpNorm_count_eq_enorm_toLp,
    eLpNorm_count_eLpNorm_eval_piLp F] at hb
  have hJnorm' : ‖J‖ₑ = ‖u‖ₑ := by simp only [← ofReal_norm, hJnorm]
  exact hb.trans ((mul_le_mul' le_rfl hF).trans_eq (by rw [mul_one, hJnorm']; ring))

end TauCeti
