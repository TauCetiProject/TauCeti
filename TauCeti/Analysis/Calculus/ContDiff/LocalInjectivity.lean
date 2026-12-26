/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Local injectivity from an injective derivative within a convex set

A map on a finite-dimensional normed space over `ℝ` or `ℂ` (more generally, over a field `𝕜`
with `IsRCLikeNormedField 𝕜`) whose derivative at `x` is injective, and whose derivative is
continuous at `x`, is injective near `x`. This file proves this *within* a convex
set `s`, using only derivatives within `s`. The inverse function theorem is not available there,
since `s` need not be open, but the mean value inequality is: near `x` within `s`, the map
differs from its derivative `L` at `x` by a map with small Lipschitz constant, while `L` is
antilipschitz.

The relative form is what applies to a manifold with boundary or corners, read in an extended
chart, where the coordinate expression of a `C¹` map is only `C¹` within the convex range of the
model with corners.

## Main results

* `Convex.exists_nhdsWithin_injOn_of_hasFDerivWithinAt`: a map with derivatives within a convex
  set `s` near `x`, continuous within `s` at `x` and injective at `x`, is injective on a
  neighbourhood of `x` within `s`.
* `ContDiffWithinAt.exists_nhdsWithin_injOn`: the same for a map that is `C^n`, `n ≠ 0`, within
  `s` at `x ∈ s`, with injective derivative within `s` at `x`.
* `ContDiffAt.eventually_eq_of_apply_eq_of_injective_fderiv`: in a `C^n` family `u x`, `n ≠ 0`,
  with the derivative of `u x₀` at `z₀` injective, the maps `u x` with `x` near `x₀` are injective
  on a common neighbourhood of `z₀`.
* `IsCompact.eventually_forall_eq_of_apply_eq`: if the only pairs `(z, w)` in a compact set with
  `u x₀ z = u x₀ w` are diagonal pairs `z = w` at which `u x₀` is immersed, the same set contains no
  pair `z ≠ w` with `u x z = u x w` for `x` near `x₀`.
* `HasFDerivAt.antilipschitzWith`: conversely, over any nontrivially normed field and without
  finite dimension, a map that is `K`-antilipschitz on a neighbourhood of `x` has a
  `K`-antilipschitz, in particular injective, derivative at `x`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 4, where the local injectivity of immersions is derived from the rank
  theorem on open sets.
-/

public section

open Function Set Filter
open scoped NNReal Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {x : E} {f : E → F}

/-- Let `s` be a convex set in a finite-dimensional normed space over `ℝ` or `ℂ` and `f` a map
with derivatives `f' y` within `s` at all points `y` near `x` within `s`. If `f'` is continuous
within `s` at `x` and `f' x` is injective, then `f` is injective on a neighbourhood of `x`
within `s`. -/
theorem Convex.exists_nhdsWithin_injOn_of_hasFDerivWithinAt (hs : Convex ℝ s)
    {f' : E → E →L[𝕜] F} (hder : ∀ᶠ y in 𝓝[s] x, HasFDerivWithinAt f (f' y) s y)
    (hcont : ContinuousWithinAt f' s x) (hinj : Injective (f' x)) :
    ∃ t ∈ 𝓝[s] x, InjOn f t := by
  let := IsRCLikeNormedField.rclike 𝕜
  set L := f' x
  obtain ⟨K, hK, hL⟩ := (L : E →ₗ[𝕜] F).injective_iff_antilipschitz.1 hinj
  -- Near `x` within `s`, the difference `f - L` has derivative close to `f' x - L = 0`, so it is
  -- Lipschitz with constant `(2 * K)⁻¹`, below the antilipschitz modulus `K⁻¹` of `L`.
  obtain ⟨t, ht, hlip⟩ := hs.exists_nhdsWithin_lipschitzOnWith_of_hasFDerivWithinAt_of_nnNorm_lt
    (f := fun y ↦ f y - L y) (f' := fun y ↦ f' y - L)
    (hder.mono fun y hy ↦ hy.sub L.hasFDerivWithinAt) (hcont.sub continuousWithinAt_const)
    (2 * K)⁻¹ (by simpa [L] using hK)
  refine ⟨t, ht, injOn_iff_injective.2 ?_⟩
  exact ((hL.domRestrict t).add_sub_lipschitzWith (g := t.domRestrict f) hlip.to_restrict
    (by gcongr; exact lt_two_mul_self hK)).injective

/-- A map that is `C^n`, `n ≠ 0`, within a convex set `s` at a point `x ∈ s` where `s` has
unique derivatives, and whose derivative within `s` at `x` is injective, is injective on a
neighbourhood of `x` within `s`. -/
theorem ContDiffWithinAt.exists_nhdsWithin_injOn {n : WithTop ℕ∞}
    (hf : ContDiffWithinAt 𝕜 n f s x) (hn : n ≠ 0) (hs : Convex ℝ s) (hx : x ∈ s)
    (hu : UniqueDiffWithinAt 𝕜 s x) (hinj : Injective (fderivWithin 𝕜 f s x)) :
    ∃ t ∈ 𝓝[s] x, InjOn f t := by
  have hf : ContDiffWithinAt 𝕜 (0 + 1) f s x :=
    hf.of_le (by simpa using ENat.one_le_iff_ne_zero_withTop.2 hn)
  obtain ⟨u, hu', -, -, f', hder, hcont⟩ :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt' (by simp)).1 hf
  rw [insert_eq_of_mem hx] at hu'
  have hxu : x ∈ u := mem_of_mem_nhdsWithin hx hu'
  rw [(hder x hxu).fderivWithin hu] at hinj
  exact hs.exists_nhdsWithin_injOn_of_hasFDerivWithinAt (Filter.mem_of_superset hu' hder)
    hcont.continuousWithinAt hinj

section Family

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
  {u : X → E → F} {x₀ : X} {n : WithTop ℕ∞}

/-- **Local injectivity, uniformly in a parameter.** Let `(x, z) ↦ u x z` be `C^n`, `n ≠ 0`, at
`(x₀, z₀)`, and let the derivative of `u x₀` at `z₀` be injective. Then for `x` near `x₀` two points
near `z₀` with the same image under `u x` are equal. -/
theorem ContDiffAt.eventually_eq_of_apply_eq_of_injective_fderiv {z₀ : E}
    (hu : ContDiffAt 𝕜 n (uncurry u) (x₀, z₀)) (hn : n ≠ 0)
    (hinj : Injective (fderiv 𝕜 (u x₀) z₀)) :
    ∀ᶠ q : X × E × E in 𝓝 (x₀, z₀, z₀), u q.1 q.2.1 = u q.1 q.2.2 → q.2.1 = q.2.2 := by
  let := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  -- The map `(x, z) ↦ (x, u x z)` has injective derivative at `(x₀, z₀)`.
  have hd := hu.differentiableAt hn
  have hslice : fderiv 𝕜 (u x₀) z₀ =
      (fderiv 𝕜 (uncurry u) (x₀, z₀)).comp (ContinuousLinearMap.inr 𝕜 X E) :=
    (hd.hasFDerivAt.comp z₀ (hasFDerivAt_prodMk_right x₀ z₀)).fderiv
  have hG : ContDiffAt 𝕜 n (fun q : X × E ↦ (q.1, uncurry u q)) (x₀, z₀) :=
    contDiffAt_fst.prodMk hu
  have hGinj : Injective (fderiv 𝕜 (fun q : X × E ↦ (q.1, uncurry u q)) (x₀, z₀)) := by
    rw [(hasFDerivAt_fst.prodMk hd.hasFDerivAt).fderiv, injective_iff_map_eq_zero]
    rintro ⟨a, v⟩ h
    obtain ⟨rfl : a = 0, h₂⟩ := Prod.mk.inj h
    rw [Prod.mk_eq_zero]
    exact ⟨rfl, (injective_iff_map_eq_zero _).1 hinj v (by rw [hslice]; exact h₂)⟩
  obtain ⟨t, ht, htinj⟩ := (contDiffWithinAt_univ.2 hG).exists_nhdsWithin_injOn hn convex_univ
    (mem_univ _) uniqueDiffWithinAt_univ (by rwa [fderivWithin_univ])
  rw [nhdsWithin_univ] at ht
  have h₁ : ∀ᶠ q : X × E × E in 𝓝 (x₀, z₀, z₀), (q.1, q.2.1) ∈ t :=
    (by fun_prop : Continuous fun q : X × E × E ↦ (q.1, q.2.1)).continuousAt.eventually_mem ht
  have h₂ : ∀ᶠ q : X × E × E in 𝓝 (x₀, z₀, z₀), (q.1, q.2.2) ∈ t :=
    (by fun_prop : Continuous fun q : X × E × E ↦ (q.1, q.2.2)).continuousAt.eventually_mem ht
  filter_upwards [h₁, h₂] with q hq₁ hq₂ h
  exact congrArg Prod.snd (htinj hq₁ hq₂ (Prod.ext rfl h))

/-- **Double points do not appear away from old ones.** Let `(x, z) ↦ u x z` be `C^n`, `n ≠ 0`, and
let `Q` be a compact set of pairs such that every `(z, w) ∈ Q` with `u x₀ z = u x₀ w` is a diagonal
pair `z = w` at which `u x₀` has injective derivative. Then for `x` near `x₀` every `(z, w) ∈ Q`
with `u x z = u x w` is diagonal. -/
theorem IsCompact.eventually_forall_eq_of_apply_eq {Q : Set (E × E)} (hQ : IsCompact Q)
    (hu : ContDiff 𝕜 n (uncurry u)) (hn : n ≠ 0)
    (h₀ : ∀ q ∈ Q, u x₀ q.1 = u x₀ q.2 → q.1 = q.2 ∧ Injective (fderiv 𝕜 (u x₀) q.1)) :
    ∀ᶠ x in 𝓝 x₀, ∀ q ∈ Q, u x q.1 = u x q.2 → q.1 = q.2 := by
  refine hQ.eventually_forall_of_forall_eventually fun q hq ↦ ?_
  by_cases h : u x₀ q.1 = u x₀ q.2
  · obtain ⟨z, w⟩ := q
    obtain ⟨rfl : z = w, hinj⟩ := h₀ _ hq h
    exact hu.contDiffAt.eventually_eq_of_apply_eq_of_injective_fderiv hn hinj
  · have hc := hu.continuous
    have h₁ : Continuous fun r : X × E × E ↦ u r.1 r.2.1 :=
      hc.comp (by fun_prop : Continuous fun r : X × E × E ↦ (r.1, r.2.1))
    have h₂ : Continuous fun r : X × E × E ↦ u r.1 r.2.2 :=
      hc.comp (by fun_prop : Continuous fun r : X × E × E ↦ (r.1, r.2.2))
    filter_upwards [(isOpen_ne_fun h₁ h₂).mem_nhds h] with r hr hr'
    exact absurd hr' hr

end Family

section Antilipschitz

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {x : E} {f : E → F} {f' : E →L[𝕜] F}
  {K : ℝ≥0}

/-- **A map that is antilipschitz near a point has an antilipschitz derivative there.** If `f` is
`K`-antilipschitz on a neighbourhood `s` of `x` and has derivative `f'` at `x`, then
`‖v‖ ≤ K ‖f' v‖` for every `v`. -/
theorem HasFDerivAt.antilipschitzWith (hf : HasFDerivAt f f' x)
    (hK : AntilipschitzWith K (s.domRestrict f)) (hs : s ∈ 𝓝 x) : AntilipschitzWith K f' := by
  refine f'.antilipschitz_of_bound fun v ↦ ?_
  obtain ⟨k, hk⟩ := NormedField.exists_one_lt_norm 𝕜
  have hc : Tendsto (fun n : ℕ ↦ ‖k ^ n‖) atTop atTop := by
    simpa only [norm_pow] using tendsto_pow_atTop_atTop_of_one_lt hk
  have hk0 (n : ℕ) : 0 < ‖k ^ n‖ := by
    rw [norm_pow]
    exact pow_pos (one_pos.trans hk) n
  -- The points `x + k⁻ⁿ v` eventually lie in `s`.
  have hmem : ∀ᶠ n in atTop, x + (k ^ n)⁻¹ • v ∈ s := by
    have h0 : Tendsto (fun n : ℕ ↦ (k ^ n)⁻¹) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_inv]
      exact tendsto_inv_atTop_zero.comp hc
    have hx : Tendsto (fun n : ℕ ↦ x + (k ^ n)⁻¹ • v) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add (h0.smul_const v)
    exact hx.eventually hs
  -- Along them the difference quotients tend to `f' v` and have norm at least `‖v‖ / K`.
  refine ge_of_tendsto ((continuous_const.mul continuous_norm).tendsto _ |>.comp (hf.lim v hc)) ?_
  filter_upwards [hmem] with n hn
  have h := hK.le_mul_dist ⟨_, hn⟩ ⟨x, mem_of_mem_nhds hs⟩
  simp only [Subtype.dist_eq, Set.domRestrict_apply, dist_eq_norm, add_sub_cancel_left,
    norm_smul, norm_inv] at h
  simp only [Function.comp_apply, Pi.mul_apply, norm_smul]
  calc ‖v‖ = ‖k ^ n‖ * (‖k ^ n‖⁻¹ * ‖v‖) := by field_simp [(hk0 n).ne']
    _ ≤ ‖k ^ n‖ * (K * ‖f (x + (k ^ n)⁻¹ • v) - f x‖) := by gcongr
    _ = K * (‖k ^ n‖ * ‖f (x + (k ^ n)⁻¹ • v) - f x‖) := by ring

end Antilipschitz
