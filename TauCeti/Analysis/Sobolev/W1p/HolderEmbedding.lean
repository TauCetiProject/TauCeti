/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.Analysis.Sobolev.W1p.Morrey

import TauCeti.Analysis.Holder.Lp

/-!
# Morrey's embedding into the Hölder Banach space

This file packages the continuous representative supplied by Morrey's inequality as a bounded
linear map from `W^{1,p}(ℝⁿ)` to the global Hölder space of exponent `1 - n / p` when
`n < p < ∞`.  The supremum part of the Hölder norm is controlled by averaging on unit balls:
a Hölder representative differs from its unit-ball average by at most its Hölder constant, while
Hölder's inequality controls the average by its `Lᵖ` norm.

On an arbitrary open set `Ω`, extension by zero (`TauCeti.W1p0.extendByZeroL`) carries
`W^{1,p}_0(Ω)` into `W^{1,p}(ℝⁿ)`, so the same embedding applies to functions with zero boundary
values without any regularity of `∂Ω`. The resulting Hölder function vanishes at every point off
`Ω`, not only almost everywhere: it is the uniform limit of the test functions on `Ω` that
approximate `u`, by the supremum part of the Hölder norm, and each of them vanishes off `Ω`. So a
function of `W^{1,p}_0(Ω)`, `p > n`, attains the boundary value `0` at every frontier point of `Ω`,
including the points of a slit, and its Hölder constant on the whole space is controlled by
`‖∇u‖_{Lᵖ(Ω)}` alone. This is the zero-boundary form of Morrey's embedding, in which classical
boundary values of weak solutions of the Dirichlet problem are read off.

On an open set `Ω` with a bounded linear extension operator `T : W^{1,p}(Ω) → W^{1,p}(ℝⁿ)`, the
whole-space embedding gives a Hölder representative on `closure Ω`, through a bounded linear map
of norm at most `‖T‖` times that of the whole-space embedding. The constant of Morrey's embedding
of `W^{1,p}(Ω)` thus depends on `Ω` only through the extension constant `‖T‖`, and that of
`W^{1,p}_0(Ω)` does not depend on `Ω` at all.

## Main declarations

* `TauCeti.W1p.morreyEmbedding`: Morrey's embedding as a continuous linear map into
  `TauCeti.HolderSpace`.
* `TauCeti.W1p.norm_morreyRepresentative_le_norm_morreyEmbedding`,
  `TauCeti.W1p.memLp_top_morreyRepresentative`: the canonical continuous representative is
  bounded by the norm of its Morrey embedding, hence essentially bounded.
* `TauCeti.W1p.exists_morreyEmbeddingL_of_restrictL_comp_eq_id`: Morrey's embedding
  `W^{1,p}(Ω) →L[ℝ] C^{0,1-n/p}(closure Ω)` for an extension operator `T`, of norm at most
  `‖T‖` times that of `TauCeti.W1p.morreyEmbedding`.
* `TauCeti.W1p0.morreyEmbedding`: Morrey's embedding of `W^{1,p}_0(Ω)`, through the extension by
  zero, with `TauCeti.W1p0.value_ae_eq_morreyEmbedding` (it represents `u` on `Ω`),
  `TauCeti.W1p0.morreyEmbedding_injective` and `TauCeti.W1p0.opNorm_morreyEmbedding_le` (its norm
  is at most that of the whole-space embedding).
* `TauCeti.W1p0.morreyEmbedding_apply_of_notMem`: it vanishes at every point outside `Ω`.
* `TauCeti.W1p0.exists_holderWith_morreyEmbedding` and
  `TauCeti.W1p0.exists_norm_morreyEmbedding_apply_le`: its Hölder constant is a multiple of
  `‖∇u‖_{Lᵖ(Ω)}`, and `|u(x)| ≤ C ‖∇u‖_{Lᵖ(Ω)} |x - z| ^ (1 - n / p)` for every `z ∉ Ω`.
* `TauCeti.W1p0.tendsto_nhdsWithin_zero_of_ae_eq`: a continuous representative of `u` on `Ω ∩ U`
  tends to `0` at every point of `U` outside `Ω`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 7.17, and Theorem 7.10 for `W^{1,p}_0(Ω)`, `p > n`.
* L. C. Evans, *Partial Differential Equations*, §5.6.2, Theorem 4.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Set Module TopologicalSpace
open scoped Distributions ENNReal NNReal Gradient BoundedContinuousFunction Topology

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

private def W1p.morreyHolderSpace (hp : (finrank ℝ E : ℝ≥0) < p)
    (u : W1p mu ⊤ (p : ℝ≥0∞)) : HolderSpace (1 - finrank ℝ E / p) E ℝ := by
  have hα : 0 < 1 - finrank ℝ E / p :=
    tsub_pos_of_lt ((div_lt_one (zero_le.trans_lt hp)).2 hp)
  have hmem : MemLp (W1p.morreyRepresentative u hp) (p : ℝ≥0∞) mu := by
    have hvalue : MemLp (W1p.value u) (p : ℝ≥0∞) mu := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value u)
    exact MemLp.ae_eq (W1p.value_ae_eq_morreyRepresentative u hp) hvalue
  exact (W1p.holderWith_morreyRepresentative u hp).toHolderSpace hα
    (zero_lt_one.trans_le Fact.out).ne' hmem

private theorem W1p.morreyHolderSpace_apply (hp : (finrank ℝ E : ℝ≥0) < p)
    (u : W1p mu ⊤ (p : ℝ≥0∞)) (x : E) :
    W1p.morreyHolderSpace hp u x = W1p.morreyRepresentative u hp x := by
  rw [W1p.morreyHolderSpace]
  exact HolderWith.toHolderSpace_apply _ _ _ _ _

private def W1p.morreyEmbeddingLinearMap (hp : (finrank ℝ E : ℝ≥0) < p) :
    W1p mu ⊤ (p : ℝ≥0∞) →ₗ[ℝ] HolderSpace (1 - finrank ℝ E / p) E ℝ where
  toFun := W1p.morreyHolderSpace hp
  map_add' u v := by
    apply HolderSpace.toBoundedContinuousFunction_injective
    apply BoundedContinuousFunction.ext
    intro x
    rw [HolderSpace.toBoundedContinuousFunction_add]
    simp only [HolderSpace.toBoundedContinuousFunction_apply, W1p.morreyHolderSpace_apply,
      W1p.morreyRepresentative_add, Pi.add_apply, _root_.add_apply]
  map_smul' c u := by
    apply HolderSpace.toBoundedContinuousFunction_injective
    apply BoundedContinuousFunction.ext
    intro x
    rw [HolderSpace.toBoundedContinuousFunction_smul]
    simp only [HolderSpace.toBoundedContinuousFunction_apply, W1p.morreyHolderSpace_apply,
      W1p.morreyRepresentative_smul, Pi.smul_apply, smul_eq_mul,
      _root_.smul_apply, RingHom.id_apply]

private theorem W1p.norm_morreyHolderSpace_le_aux
    (hp : (finrank ℝ E : ℝ≥0) < p) (u : W1p mu ⊤ (p : ℝ≥0∞)) :
    ‖W1p.morreyHolderSpace hp u‖ ≤
      ((Real.toNNReal (2 ^ (finrank ℝ E + 1) /
            (finrank ℝ E * mu.real (ball 0 1)) *
            (finrank ℝ E * mu.real (ball 0 1) * (p - 1) / (p - finrank ℝ E)) ^
              (1 - 1 / (p : ℝ)) * 2 ^ (1 - finrank ℝ E / (p : ℝ))) *
                ‖W1p.gradient u‖₊) +
        mu (ball (0 : E) 1) ^ (-(((p : ℝ≥0∞).toReal)⁻¹)) *
          eLpNorm (W1p.morreyRepresentative u hp) (p : ℝ≥0∞) mu).toReal +
      (Real.toNNReal (2 ^ (finrank ℝ E + 1) /
        (finrank ℝ E * mu.real (ball 0 1)) *
        (finrank ℝ E * mu.real (ball 0 1) * (p - 1) / (p - finrank ℝ E)) ^
          (1 - 1 / (p : ℝ)) * 2 ^ (1 - finrank ℝ E / (p : ℝ))) *
            ‖W1p.gradient u‖₊) := by
  rw [W1p.morreyHolderSpace]
  exact HolderWith.norm_toHolderSpace_le _ _ _ _

omit [FiniteDimensional ℝ E] in
private theorem W1p.toReal_morreyEmbedding_bound (A : ℝ≥0) (V : ℝ≥0∞) (hV : V ≠ ∞)
    (u : W1p mu ⊤ (p : ℝ≥0∞)) :
    ((A * ‖W1p.gradient u‖₊ : ℝ≥0) + V * ‖W1p.value u‖ₑ).toReal +
        (A * ‖W1p.gradient u‖₊ : ℝ≥0) =
      (A : ℝ) * ‖W1p.gradient u‖ + V.toReal * ‖W1p.value u‖ +
        (A : ℝ) * ‖W1p.gradient u‖ := by
  rw [ENNReal.toReal_add ENNReal.coe_ne_top (ENNReal.mul_ne_top hV eNorm_ne_top),
    ENNReal.toReal_mul, toReal_eNorm]
  simp only [ENNReal.coe_toReal, NNReal.coe_mul, coe_nnNorm]

private theorem W1p.exists_bound_morreyEmbeddingLinearMap
    (hp : (finrank ℝ E : ℝ≥0) < p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : W1p mu ⊤ (p : ℝ≥0∞),
      ‖W1p.morreyEmbeddingLinearMap hp u‖ ≤ B * ‖u‖ := by
  let A : ℝ≥0 := Real.toNNReal (2 ^ (finrank ℝ E + 1) /
    (finrank ℝ E * mu.real (ball 0 1)) *
    (finrank ℝ E * mu.real (ball 0 1) * (p - 1) / (p - finrank ℝ E)) ^
      (1 - 1 / (p : ℝ)) * 2 ^ (1 - finrank ℝ E / (p : ℝ)))
  let V : ℝ≥0∞ := mu (ball (0 : E) 1) ^ (-(((p : ℝ≥0∞).toReal)⁻¹))
  refine ⟨(V.toReal + 2 * A : ℝ), by positivity, fun u => ?_⟩
  have hrep : eLpNorm (W1p.morreyRepresentative u hp) (p : ℝ≥0∞) mu =
      ‖W1p.value u‖ₑ := by
    calc
      _ = eLpNorm (W1p.value u) (p : ℝ≥0∞) mu :=
        eLpNorm_congr_ae (W1p.value_ae_eq_morreyRepresentative u hp).symm
      _ = _ := by
        rw [Lp.eNorm_def]
        simp only [Opens.coe_top, Measure.restrict_univ]
  have hV : V ≠ ∞ := by
    exact ENNReal.rpow_ne_top_of_ne_zero (measure_ball_pos mu 0 one_pos).ne'
      measure_ball_lt_top.ne
  have hbase := W1p.norm_morreyHolderSpace_le_aux hp u
  have hbase' : ‖W1p.morreyEmbeddingLinearMap hp u‖ ≤
      ((A * ‖W1p.gradient u‖₊ : ℝ≥0) +
        V * eLpNorm (W1p.morreyRepresentative u hp) (p : ℝ≥0∞) mu).toReal +
          (A * ‖W1p.gradient u‖₊ : ℝ≥0) := by
    convert hbase using 1
    · rfl
    · rfl
  rw [hrep, W1p.toReal_morreyEmbedding_bound A V hV u] at hbase'
  calc
    ‖W1p.morreyEmbeddingLinearMap hp u‖ ≤
        (A : ℝ) * ‖W1p.gradient u‖ + V.toReal * ‖W1p.value u‖ +
      (A : ℝ) * ‖W1p.gradient u‖ := by
        simpa only [mul_assoc] using hbase'
    _ ≤ (A : ℝ) * ‖u‖ + V.toReal * ‖u‖ + (A : ℝ) * ‖u‖ := by
      gcongr
      · exact W1p.norm_gradient_le u
      · exact W1p.norm_value_le u
      · exact W1p.norm_gradient_le u
    _ = (V.toReal + 2 * A : ℝ) * ‖u‖ := by ring

/-- **Morrey's embedding into the Hölder Banach space.**  If `p` exceeds the dimension of `E`,
this continuous linear map sends a whole-space `W^{1,p}` function to its unique continuous
representative in the global Hölder space of exponent `1 - n / p`. -/
def W1p.morreyEmbedding (hp : (finrank ℝ E : ℝ≥0) < p) :
    W1p mu ⊤ (p : ℝ≥0∞) →L[ℝ] HolderSpace (1 - finrank ℝ E / p) E ℝ := by
  let h := W1p.exists_bound_morreyEmbeddingLinearMap (mu := mu) hp
  exact (W1p.morreyEmbeddingLinearMap hp).mkContinuous h.choose h.choose_spec.2

private theorem W1p.morreyEmbedding_apply (hp : (finrank ℝ E : ℝ≥0) < p)
    (u : W1p mu ⊤ (p : ℝ≥0∞)) :
    W1p.morreyEmbedding hp u = W1p.morreyHolderSpace hp u := by
  rw [W1p.morreyEmbedding]
  rfl

/-- Evaluating the Morrey embedding gives the canonical continuous representative. -/
@[simp↓]
theorem W1p.morreyEmbedding_apply_apply (hp : (finrank ℝ E : ℝ≥0) < p)
    (u : W1p mu ⊤ (p : ℝ≥0∞)) (x : E) :
    W1p.morreyEmbedding hp u x = W1p.morreyRepresentative u hp x := by
  rw [W1p.morreyEmbedding_apply, W1p.morreyHolderSpace_apply]

/-- The Hölder function produced by Morrey's embedding represents the original Sobolev value. -/
theorem W1p.value_ae_eq_morreyEmbedding (hp : (finrank ℝ E : ℝ≥0) < p)
    (u : W1p mu ⊤ (p : ℝ≥0∞)) :
    W1p.value u =ᵐ[mu] W1p.morreyEmbedding hp u := by
  filter_upwards [W1p.value_ae_eq_morreyRepresentative u hp] with x hx
  simpa only [W1p.morreyEmbedding_apply_apply] using hx

/-- Morrey's continuous linear map is an embedding: the continuous representative determines its
Sobolev class. -/
theorem W1p.morreyEmbedding_injective (hp : (finrank ℝ E : ℝ≥0) < p) :
    Function.Injective (W1p.morreyEmbedding (mu := mu) hp) := by
  intro u v huv
  apply W1p.ext_value
  apply Lp.ext
  have hae : W1p.value u =ᵐ[mu] W1p.value v := by
    filter_upwards [W1p.value_ae_eq_morreyEmbedding hp u,
      W1p.value_ae_eq_morreyEmbedding hp v] with x hu hv
    rw [hu, hv]
    exact congrArg (fun g : HolderSpace (1 - finrank ℝ E / p) E ℝ => g x) huv
  simpa only [Opens.coe_top, Measure.restrict_univ] using hae

/-- If Sobolev classes `a n` converge to `u`, their Morrey embeddings converge uniformly. -/
theorem W1p.tendsto_enorm_morreyEmbedding_sub (hp : (finrank ℝ E : ℝ≥0) < p)
    {a : ℕ → W1p mu ⊤ (p : ℝ≥0∞)} {u : W1p mu ⊤ (p : ℝ≥0∞)} (ha : Tendsto a atTop (𝓝 u)) :
    Tendsto (fun n => ‖W1p.morreyEmbedding hp (a n) - W1p.morreyEmbedding hp u‖ₑ) atTop
      (𝓝 0) := by
  have ha_morrey : Tendsto (fun n => W1p.morreyEmbedding hp (a n)) atTop
      (𝓝 (W1p.morreyEmbedding hp u)) :=
    ((W1p.morreyEmbedding (mu := mu) hp).continuous.tendsto u).comp ha
  have hsub : Tendsto (fun n => W1p.morreyEmbedding hp (a n) -
      W1p.morreyEmbedding hp u) atTop (𝓝 0) := by
    simpa only [sub_self] using ha_morrey.sub_const (W1p.morreyEmbedding hp u)
  simpa only [Function.comp_def, eNorm_zero] using (continuous_eNorm.tendsto 0).comp hsub

/-- The canonical Morrey representative is bounded by the norm of the Morrey embedding. -/
theorem W1p.norm_morreyRepresentative_le_norm_morreyEmbedding
    (hp : (finrank ℝ E : ℝ≥0) < p) (u : W1p mu ⊤ (p : ℝ≥0∞)) (x : E) :
    ‖W1p.morreyRepresentative u hp x‖ ≤ ‖W1p.morreyEmbedding hp u‖ := by
  rw [← W1p.morreyEmbedding_apply_apply, ← HolderSpace.toBoundedContinuousFunction_apply]
  exact (BoundedContinuousFunction.norm_coe_le_norm
    (W1p.morreyEmbedding hp u).toBoundedContinuousFunction x).trans
      (HolderSpace.norm_toBoundedContinuousFunction_le (W1p.morreyEmbedding hp u))

/-- The canonical Morrey representative is essentially bounded, for every measure. -/
theorem W1p.memLp_top_morreyRepresentative (hp : (finrank ℝ E : ℝ≥0) < p)
    (u : W1p mu ⊤ (p : ℝ≥0∞)) {ν : Measure E} :
    MemLp (W1p.morreyRepresentative u hp) ∞ ν := by
  refine ((W1p.morreyEmbedding hp u).toBoundedContinuousFunction.memLp_top (μ := ν)).ae_eq ?_
  filter_upwards with x
  rw [HolderSpace.toBoundedContinuousFunction_apply,
    W1p.morreyEmbedding_apply_apply]

/-! ### Extension domains -/

/-- **Morrey's embedding on an extension domain.** Let `T : W^{1,p}(Ω) → W^{1,p}(E)` be a bounded
linear extension operator, a right inverse of restriction to the open set `Ω`, and let
`n < p < ∞`. Then every `u ∈ W^{1,p}(Ω)` agrees almost everywhere on `Ω` with a function on
`closure Ω` that is Hölder of exponent `1 - n / p`, through a bounded linear map
`S : W^{1,p}(Ω) → C^{0,1-n/p}(closure Ω)` with `‖S‖ ≤ C ‖T‖`, where `C` is the norm of the
whole-space embedding `TauCeti.W1p.morreyEmbedding`. So `C` depends only on the dimension, `p`
and `mu`, and `Ω` enters only through the extension constant `‖T‖`. -/
theorem W1p.exists_morreyEmbeddingL_of_restrictL_comp_eq_id {Omega : Opens E}
    (hp : (finrank ℝ E : ℝ≥0) < p) {T : W1p mu Omega (p : ℝ≥0∞) →L[ℝ] W1p mu ⊤ (p : ℝ≥0∞)}
    (hT : (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ (W1p mu Omega (p : ℝ≥0∞))) :
    ∃ S : W1p mu Omega (p : ℝ≥0∞) →L[ℝ]
        HolderSpace (1 - finrank ℝ E / p) (closure (Omega : Set E)) ℝ,
      ‖S‖ ≤ ‖W1p.morreyEmbedding (mu := mu) hp‖ * ‖T‖ ∧
        ∀ u, ∀ᵐ x ∂mu, ∀ hx : x ∈ Omega, S u ⟨x, subset_closure hx⟩ = W1p.value u x := by
  let R := HolderSpace.compLipschitzL (α := 1 - finrank ℝ E / p) (Y := ℝ)
    (Subtype.val : closure (Omega : Set E) → E) (LipschitzWith.subtypeVal _)
  refine ⟨R.comp ((W1p.morreyEmbedding hp).comp T), ?_, fun u => ?_⟩
  · calc ‖R.comp ((W1p.morreyEmbedding hp).comp T)‖
        ≤ ‖R‖ * (‖W1p.morreyEmbedding (mu := mu) hp‖ * ‖T‖) :=
          (R.opNorm_comp_le _).trans (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ 1 * (‖W1p.morreyEmbedding (mu := mu) hp‖ * ‖T‖) := by
          gcongr
          exact HolderSpace.norm_compLipschitzL_le_one _
      _ = ‖W1p.morreyEmbedding (mu := mu) hp‖ * ‖T‖ := one_mul _
  · filter_upwards [(ae_restrict_iff' Omega.isOpen.measurableSet).1
        (W1p.value_ae_eq_of_restrictL_comp_eq_id le_top hT u),
      W1p.value_ae_eq_morreyEmbedding (mu := mu) hp (T u)] with x hx₁ hx₂ hx
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      HolderSpace.compLipschitzL_apply, ← hx₁ hx, hx₂]

/-! ### Zero boundary values -/

section Zero

variable {Omega : Opens E}

/-- **Morrey's embedding for `W^{1,p}_0(Ω)`.** For an arbitrary open set `Ω` and `n < p < ∞`, this
continuous linear map sends `u ∈ W^{1,p}_0(Ω)` to the continuous representative of its extension
by zero to the whole space, an element of the global Hölder space of exponent `1 - n / p`. It
represents `u` on `Ω` (`TauCeti.W1p0.value_ae_eq_morreyEmbedding`) and vanishes at every point
off `Ω` (`TauCeti.W1p0.morreyEmbedding_apply_of_notMem`). -/
def W1p0.morreyEmbedding (hp : (finrank ℝ E : ℝ≥0) < p) :
    W1p0 mu Omega (p : ℝ≥0∞) →L[ℝ] HolderSpace (1 - finrank ℝ E / p) E ℝ :=
  (W1p.morreyEmbedding hp).comp
    ((w1p0Submodule mu ⊤ (p : ℝ≥0∞)).toSubmodule.subtypeL.comp (W1p0.extendByZeroL le_top))

/-- Morrey's embedding of `u ∈ W^{1,p}_0(Ω)` is the whole-space Morrey embedding of its extension
by zero. -/
theorem W1p0.morreyEmbedding_apply (hp : (finrank ℝ E : ℝ≥0) < p)
    (u : W1p0 mu Omega (p : ℝ≥0∞)) :
    W1p0.morreyEmbedding hp u =
      W1p.morreyEmbedding hp (W1p0.extendByZeroL le_top u : W1p mu ⊤ (p : ℝ≥0∞)) :=
  (rfl)

/-- **The constant of Morrey's embedding for `W^{1,p}_0(Ω)`.** Its norm is at most that of the
whole-space embedding `TauCeti.W1p.morreyEmbedding`, for every open set `Ω`: the constant depends
only on the dimension, `p` and `mu`. -/
theorem W1p0.opNorm_morreyEmbedding_le (hp : (finrank ℝ E : ℝ≥0) < p) :
    ‖W1p0.morreyEmbedding (mu := mu) (Omega := Omega) hp‖ ≤
      ‖W1p.morreyEmbedding (mu := mu) hp‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun u => ?_
  rw [W1p0.morreyEmbedding_apply]
  calc _ ≤ ‖W1p.morreyEmbedding (mu := mu) hp‖ *
        ‖(W1p0.extendByZeroL le_top u : W1p mu ⊤ (p : ℝ≥0∞))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖W1p.morreyEmbedding (mu := mu) hp‖ * ‖u‖ := by
        rw [← W1p0.norm_extendByZeroL le_top u, Submodule.norm_coe]

/-- The Hölder function produced by Morrey's embedding represents `u ∈ W^{1,p}_0(Ω)` on `Ω`. -/
theorem W1p0.value_ae_eq_morreyEmbedding (hp : (finrank ℝ E : ℝ≥0) < p)
    (u : W1p0 mu Omega (p : ℝ≥0∞)) :
    W1p.value (u : W1p mu Omega (p : ℝ≥0∞)) =ᵐ[mu.restrict Omega] W1p0.morreyEmbedding hp u := by
  rw [W1p0.morreyEmbedding_apply]
  filter_upwards [ae_restrict_of_ae (W1p.value_ae_eq_morreyEmbedding hp
      (W1p0.extendByZeroL le_top u : W1p mu ⊤ (p : ℝ≥0∞))),
    ae_restrict_of_ae (W1p0.value_extendByZeroL_top_ae u),
    ae_restrict_mem Omega.isOpen.measurableSet] with x h₁ h₂ hx
  rw [← h₁, h₂, indicator_of_mem hx]

/-- Morrey's embedding of a test function on `Ω` is the test function itself. -/
@[simp]
theorem W1p0.morreyEmbedding_ofTestFunctionₗ_apply (hp : (finrank ℝ E : ℝ≥0) < p)
    (phi : 𝓓(Omega, ℝ)) (x : E) :
    W1p0.morreyEmbedding hp ⟨W1p.ofTestFunctionₗ mu Omega (p : ℝ≥0∞) phi,
      W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩ x = phi x := by
  have hext : (W1p0.extendByZeroL le_top ⟨W1p.ofTestFunctionₗ mu Omega (p : ℝ≥0∞) phi,
      W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩ : W1p mu ⊤ (p : ℝ≥0∞)) =
        W1p.ofTestFunctionₗ mu ⊤ (p : ℝ≥0∞) (TestFunction.monoCLM ℝ phi) :=
    Subtype.ext (by
      rw [W1p0.coe_extendByZeroL]
      exact Sobolev1JetLp.extendByZeroₗᵢ_ofTestFunctionₗ le_top phi)
  rw [W1p0.morreyEmbedding_apply, hext, W1p.morreyEmbedding_apply_apply,
    W1p.morreyRepresentative_ofTestFunctionₗ, TestFunction.coe_monoCLM_of_le le_rfl le_top]

/-- **Functions of `W^{1,p}_0(Ω)` vanish off `Ω`.** For `n < p < ∞`, Morrey's embedding of
`u ∈ W^{1,p}_0(Ω)` vanishes at every point outside `Ω`, for an arbitrary open set `Ω`. This
includes frontier points that are not limits of exterior points, such as the points of a slit. -/
theorem W1p0.morreyEmbedding_apply_of_notMem (hp : (finrank ℝ E : ℝ≥0) < p)
    (u : W1p0 mu Omega (p : ℝ≥0∞)) {x : E} (hx : x ∉ (Omega : Set E)) :
    W1p0.morreyEmbedding hp u x = 0 := by
  obtain ⟨phi, hphi⟩ := mem_w1p0Submodule_iff_exists_seq_tendsto.1 u.property
  -- The test functions converge to `u` in `W^{1,p}_0(Ω)`, and evaluation at `x` after Morrey's
  -- embedding is continuous.
  let s : ℕ → W1p0 mu Omega (p : ℝ≥0∞) := fun k =>
    ⟨W1p.ofTestFunctionₗ mu Omega (p : ℝ≥0∞) (phi k),
      W1p.ofTestFunctionₗ_mem_w1p0Submodule (phi k)⟩
  have hlim : Tendsto s atTop (𝓝 u) := tendsto_subtype_rng.2 hphi
  have hcont : Tendsto (fun k => W1p0.morreyEmbedding hp (s k) x) atTop
      (𝓝 (W1p0.morreyEmbedding hp u x)) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, HolderSpace.evalCLM_apply]
      using (((HolderSpace.evalCLM x).comp (W1p0.morreyEmbedding hp)).continuous.tendsto
        u).comp hlim
  have hs : ∀ k, W1p0.morreyEmbedding hp (s k) x = 0 := fun k => by
    rw [W1p0.morreyEmbedding_ofTestFunctionₗ_apply, (phi k).zero_on_compl hx, Pi.zero_apply]
  refine tendsto_nhds_unique hcont ?_
  simp only [hs]
  exact tendsto_const_nhds

/-- **Morrey's estimate for `W^{1,p}_0(Ω)`.** For `n < p < ∞` there is a constant `C`, depending
only on `n`, `p` and `mu`, such that for every open set `Ω`, Morrey's embedding of every
`u ∈ W^{1,p}_0(Ω)` is Hölder of exponent `1 - n / p` on the whole space with constant
`C ‖∇u‖_{Lᵖ(Ω)}`. No regularity of `Ω` is needed, and only the gradient of `u` enters. -/
theorem W1p0.exists_holderWith_morreyEmbedding (hp : (finrank ℝ E : ℝ≥0) < p) :
    ∃ C : ℝ≥0, ∀ (Omega : Opens E) (u : W1p0 mu Omega (p : ℝ≥0∞)),
      HolderWith (C * ‖W1p.gradient (u : W1p mu Omega (p : ℝ≥0∞))‖₊) (1 - finrank ℝ E / p)
        (W1p0.morreyEmbedding hp u) := by
  -- The constant is the whole-space Morrey constant; unification with `h` below supplies it.
  refine ⟨?C, fun Omega u => ?hC⟩
  case hC =>
    have hgrad : ‖W1p.gradient (W1p0.extendByZeroL le_top u : W1p mu ⊤ (p : ℝ≥0∞))‖₊ =
        ‖W1p.gradient (u : W1p mu Omega (p : ℝ≥0∞))‖₊ :=
      NNReal.eq (W1p0.norm_gradient_extendByZeroL le_top u)
    have h := W1p.holderWith_morreyRepresentative
      (W1p0.extendByZeroL le_top u : W1p mu ⊤ (p : ℝ≥0∞)) hp
    rw [hgrad] at h
    have hfun : (W1p0.morreyEmbedding hp u : E → ℝ) =
        W1p.morreyRepresentative (W1p0.extendByZeroL le_top u : W1p mu ⊤ (p : ℝ≥0∞)) hp :=
      funext fun x => by rw [W1p0.morreyEmbedding_apply, W1p.morreyEmbedding_apply_apply]
    rw [hfun]
    exact h

/-- **Decay towards the complement.** For `n < p < ∞` there is a constant `C`, depending only on
`n`, `p` and `mu`, such that for every open set `Ω`, every `u ∈ W^{1,p}_0(Ω)` and every point `z`
outside `Ω`, Morrey's embedding of `u` satisfies `|u(x)| ≤ C ‖∇u‖_{Lᵖ(Ω)} |x - z| ^ (1 - n / p)`
at every point `x`. -/
theorem W1p0.exists_norm_morreyEmbedding_apply_le (hp : (finrank ℝ E : ℝ≥0) < p) :
    ∃ C : ℝ≥0, ∀ (Omega : Opens E) (u : W1p0 mu Omega (p : ℝ≥0∞)) (x z : E),
      z ∉ (Omega : Set E) →
      ‖W1p0.morreyEmbedding hp u x‖ ≤
        C * ‖W1p.gradient (u : W1p mu Omega (p : ℝ≥0∞))‖ *
          dist x z ^ ((1 - finrank ℝ E / p : ℝ≥0) : ℝ) := by
  obtain ⟨C, hC⟩ := W1p0.exists_holderWith_morreyEmbedding (mu := mu) hp
  refine ⟨C, fun Omega u x z hz => ?_⟩
  have h := (hC Omega u).dist_le x z
  rwa [W1p0.morreyEmbedding_apply_of_notMem hp u hz, dist_zero_right, NNReal.coe_mul,
    coe_nnNorm] at h

/-- Morrey's embedding of `W^{1,p}_0(Ω)` is injective: the continuous representative determines
the Sobolev class. -/
theorem W1p0.morreyEmbedding_injective (hp : (finrank ℝ E : ℝ≥0) < p) :
    Function.Injective (W1p0.morreyEmbedding (mu := mu) (Omega := Omega) hp) := by
  intro u v huv
  have hext : W1p0.extendByZeroL le_top u = W1p0.extendByZeroL le_top v :=
    Subtype.ext (W1p.morreyEmbedding_injective hp huv)
  have hnorm : ‖u - v‖ = 0 := by
    rw [← W1p0.norm_extendByZeroL le_top (u - v), map_sub, hext, sub_self, norm_zero]
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm)

/-- **Zero boundary values are attained pointwise.** Let `n < p < ∞`, `u ∈ W^{1,p}_0(Ω)` and let
`g` be a continuous representative of `u` on `Ω ∩ U` for an open set `U`. Then `g` tends to `0`
at every point `z ∉ Ω`, in particular at every frontier point of `Ω` in `U`: on `Ω ∩ U` it is
Morrey's embedding of `u`, which is continuous on the whole space and vanishes at `z`. -/
theorem W1p0.tendsto_nhdsWithin_zero_of_ae_eq (hp : (finrank ℝ E : ℝ≥0) < p)
    (u : W1p0 mu Omega (p : ℝ≥0∞)) {U : Set E} (hU : IsOpen U) {g : E → ℝ}
    (hg : ContinuousOn g ((Omega : Set E) ∩ U))
    (hug : W1p.value (u : W1p mu Omega (p : ℝ≥0∞)) =ᵐ[mu.restrict ((Omega : Set E) ∩ U)] g)
    {z : E} (hz : z ∉ (Omega : Set E)) :
    Tendsto g (𝓝[(Omega : Set E) ∩ U] z) (𝓝 0) := by
  have hcont := (W1p0.morreyEmbedding hp u).continuous
  have h₁ : W1p.value (u : W1p mu Omega (p : ℝ≥0∞)) =ᵐ[mu.restrict ((Omega : Set E) ∩ U)]
      W1p0.morreyEmbedding hp u :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (W1p0.value_ae_eq_morreyEmbedding hp u)
  have heq : EqOn (W1p0.morreyEmbedding hp u) g ((Omega : Set E) ∩ U) :=
    Measure.eqOn_open_of_ae_eq (μ := mu) (h₁.symm.trans hug) (Omega.isOpen.inter hU)
      hcont.continuousOn hg
  have h0 : Tendsto (W1p0.morreyEmbedding hp u) (𝓝[(Omega : Set E) ∩ U] z) (𝓝 0) := by
    have h := (hcont.continuousAt (x := z)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := (Omega : Set E) ∩ U))
    rwa [W1p0.morreyEmbedding_apply_of_notMem hp u hz] at h
  exact h0.congr' (eventually_nhdsWithin_of_forall heq)

end Zero

end TauCeti
