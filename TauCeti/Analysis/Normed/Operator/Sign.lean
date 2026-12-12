/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Basic.Sign.Basic
import Mathlib.Topology.Instances.Sign

/-!
# Signs of rescaled convergent evaluations of linear forms

If eventually positive multiples `cₙ Lₙ` of continuous linear forms converge to `L₀`, the
vectors `vₙ` converge to `v₀` and `L₀ v₀ ≠ 0`, then `Lₙ vₙ` eventually has the sign of `L₀ v₀`
(`TauCeti.eventually_sign_apply_eq_of_tendsto_smul`): `cₙ Lₙ vₙ → L₀ v₀`, the sign is locally
constant away from `0`, and the eventually positive factors `cₙ` do not change it. So, for every
real `s`, `s Lₙ vₙ` is eventually positive exactly when `s L₀ v₀` is
(`TauCeti.eventually_pos_mul_apply_iff_of_tendsto_smul`).

This is how a sign is read off a derivative which, rescaled by positive factors, converges to a
derivative not vanishing on the limiting vector.
-/

public section

open Filter Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} {l : Filter ι}
  {c : ι → ℝ} {L : ι → V →L[ℝ] ℝ} {L₀ : V →L[ℝ] ℝ} {v : ι → V} {v₀ : V}

/-- **Signs of rescaled convergent evaluations stabilise.** If eventually positive multiples
`cₙ Lₙ` of linear forms converge to `L₀`, the vectors `vₙ` converge to `v₀` and `L₀ v₀ ≠ 0`, then
`Lₙ vₙ` eventually has the sign of `L₀ v₀`. -/
theorem eventually_sign_apply_eq_of_tendsto_smul (hc : ∀ᶠ n in l, 0 < c n)
    (hL : Tendsto (fun n ↦ c n • L n) l (𝓝 L₀)) (hv : Tendsto v l (𝓝 v₀)) (h0 : L₀ v₀ ≠ 0) :
    ∀ᶠ n in l, SignType.sign (L n (v n)) = SignType.sign (L₀ v₀) := by
  have hsign := (continuousAt_sign_of_ne_zero h0).tendsto.comp
    (((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.tendsto _).comp (hL.prodMk_nhds hv))
  rw [nhds_discrete, tendsto_pure] at hsign
  filter_upwards [hsign, hc] with n hn hcn
  simpa only [Function.comp_apply, smul_apply, smul_eq_mul, sign_mul,
    sign_pos hcn, one_mul] using hn

/-- If eventually positive multiples `cₙ Lₙ` of linear forms converge to `L₀`, the vectors `vₙ`
converge to `v₀` and `L₀ v₀ ≠ 0`, then eventually `s Lₙ vₙ` is positive exactly when `s L₀ v₀`
is, since `Lₙ vₙ` eventually has the sign of `L₀ v₀`. -/
theorem eventually_pos_mul_apply_iff_of_tendsto_smul (hc : ∀ᶠ n in l, 0 < c n)
    (hL : Tendsto (fun n ↦ c n • L n) l (𝓝 L₀)) (hv : Tendsto v l (𝓝 v₀)) (h0 : L₀ v₀ ≠ 0)
    (s : ℝ) : ∀ᶠ n in l, (0 < s * L n (v n) ↔ 0 < s * L₀ v₀) := by
  filter_upwards [eventually_sign_apply_eq_of_tendsto_smul hc hL hv h0] with n hn
  rw [← sign_eq_one_iff, ← sign_eq_one_iff, sign_mul, sign_mul, hn]

end TauCeti
