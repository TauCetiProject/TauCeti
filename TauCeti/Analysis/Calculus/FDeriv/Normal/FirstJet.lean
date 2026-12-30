/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Maps with the same first jet along the zero section

On a product `E × N`, think of `E × {0}` as a zero section and of `N` as the normal directions. If
two maps `f` and `g` agree on the zero section near `x` and are strictly differentiable at `(x, 0)`
with the same normal derivative, then `f (z, ξ) - g (z, ξ) = o(‖ξ‖)`, uniformly in `z` near `x`
(`HasStrictFDerivAt.isLittleO_sub_snd`). Strict differentiability holds for `C¹` maps, so no second
derivative is needed. The maps may agree only on part of the zero section, such as over a compact
set of base points; the estimate then holds over that part.

If moreover the derivative of `g` is bounded below, then two points `p` and `q` near `(x, 0)` with
`f p = g q` satisfy `q - p = o(‖ξ‖)`, where `ξ` is the normal component of `p`
(`HasStrictFDerivAt.eventually_norm_sub_le_of_apply_eq`). For instance, the coordinates of a point
in two tubes around a submanifold with the same first jet along it differ by `o(‖ξ‖)`.
-/

public section

open Asymptotics Filter Topology
open scoped NNReal

variable {𝕜 E N G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup N] [NormedSpace 𝕜 N] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Maps with the same first jet along the zero section differ by `o(‖ξ‖)`.** Let `f` and `g` be
strictly differentiable at `(x, 0)` with the same derivative in the normal directions, and let
`f (z, 0) = g (z, 0)` for the base points `z` met by a filter `l ≤ 𝓝 (x, 0)`. Then
`f (z, ξ) - g (z, ξ) = o(‖ξ‖)` along `l`. -/
theorem HasStrictFDerivAt.isLittleO_sub_snd {f g : E × N → G} {f' g' : E × N →L[𝕜] G} {x : E}
    (hf : HasStrictFDerivAt f f' (x, 0)) (hg : HasStrictFDerivAt g g' (x, 0))
    (h' : ∀ ξ, f' (0, ξ) = g' (0, ξ)) {l : Filter (E × N)} (hl : l ≤ 𝓝 (x, 0))
    (h₀ : ∀ᶠ p in l, f (p.1, 0) = g (p.1, 0)) :
    (fun p ↦ f p - g p) =o[l] fun p ↦ p.2 := by
  -- Subtracting from `h = f - g` its value at the foot `(z, 0)` gives a map vanishing on the whole
  -- zero section, with the same normal derivative `0` as `h`.
  have hfoot : HasStrictFDerivAt (fun p : E × N ↦ (p.1, (0 : N)))
      ((ContinuousLinearMap.fst 𝕜 E N).prod 0) (x, 0) :=
    hasStrictFDerivAt_fst.prodMk (hasStrictFDerivAt_const 0 _)
  have h := (hf.sub hg).sub (HasStrictFDerivAt.comp (x, (0 : N)) (hf.sub hg) hfoot)
  refine ((h.isLittleO_sub_apply_inr (.of_forall fun z ↦ by simp)).mono hl).congr' ?_ .rfl
  filter_upwards [h₀] with p hp
  simp [h', hp]

/-- **Coordinates for maps with the same first jet along the zero section.** Let `f` and `g` be
strictly differentiable at `(x, 0)` with the same derivative in the normal directions, let them
agree on the zero section near `x`, and let the derivative of `g` be antilipschitz. Then for every
`ε > 0`, points `p = (z, ξ)` and `q` near `(x, 0)` with `f p = g q` satisfy `‖q - p‖ ≤ ε * ‖ξ‖`. -/
theorem HasStrictFDerivAt.eventually_norm_sub_le_of_apply_eq {f g : E × N → G}
    {f' g' : E × N →L[𝕜] G} {x : E} (hf : HasStrictFDerivAt f f' (x, 0))
    (hg : HasStrictFDerivAt g g' (x, 0)) (h' : ∀ ξ, f' (0, ξ) = g' (0, ξ))
    (h₀ : ∀ᶠ z in 𝓝 x, f (z, 0) = g (z, 0)) {K : ℝ≥0} (hK : AntilipschitzWith K g') {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ p : (E × N) × (E × N) in 𝓝 ((x, 0), (x, 0)), f p.1 = g p.2 →
      ‖p.2 - p.1‖ ≤ ε * ‖p.1.2‖ := by
  -- `‖q - p‖` is at most a multiple of `‖g q - g p‖ = ‖f p - g p‖`, which is `o(‖ξ‖)`.
  have hK' : (fun p : (E × N) × (E × N) ↦ p.1 - p.2) =O[𝓝 ((x, 0), (x, 0))]
      fun p ↦ g' (p.1 - p.2) :=
    .of_bound K (.of_forall fun p ↦ by simpa using hK.le_mul_dist (p.1 - p.2) 0)
  have hrev : (fun p : (E × N) × (E × N) ↦ p.1 - p.2) =O[𝓝 ((x, 0), (x, 0))]
      fun p ↦ g p.1 - g p.2 :=
    (hK'.trans (hg.isLittleO.trans_isBigO hK').right_isBigO_add).congr_right fun p ↦ by simp
  obtain ⟨C, hC, hCb⟩ := hrev.exists_pos
  have hswap : Tendsto (fun p : (E × N) × (E × N) ↦ (p.2, p.1)) (𝓝 ((x, 0), (x, 0)))
      (𝓝 ((x, 0), (x, 0))) := (continuous_swap.tendsto ((x, (0 : N)), (x, (0 : N))))
  have hfst : Tendsto (fun p : (E × N) × (E × N) ↦ p.1) (𝓝 ((x, 0), (x, 0))) (𝓝 (x, 0)) :=
    continuous_fst.tendsto ((x, (0 : N)), (x, (0 : N)))
  have ho := hf.isLittleO_sub_snd hg h' le_rfl
    ((continuous_fst.tendsto (x, (0 : N))).eventually h₀)
  filter_upwards [hswap.eventually hCb.bound, hfst.eventually (ho.def (div_pos hε hC))]
    with p h1 h2 hp
  calc ‖p.2 - p.1‖ ≤ C * ‖f p.1 - g p.1‖ := hp ▸ h1
    _ ≤ C * (ε / C * ‖p.1.2‖) := by gcongr
    _ = ε * ‖p.1.2‖ := by field_simp
