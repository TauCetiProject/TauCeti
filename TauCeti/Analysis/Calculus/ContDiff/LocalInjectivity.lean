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
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.Compactness.Injectivity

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
* `HasFDerivAt.antilipschitzWith`: conversely, over any nontrivially normed field and without
  finite dimension, a map that is `K`-antilipschitz on a neighbourhood of `x` has a
  `K`-antilipschitz, in particular injective, derivative at `x`.
* `TauCeti.eventually_injOn_of_hasStrictFDerivAt`: in a family of maps with injective derivatives,
  strictly differentiable jointly with the parameter, injectivity on a compact set persists.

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

section Family

variable {𝕜 P E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Injectivity on a compact set persists in a family of immersions.** Let `φ : P × E → F` have
strict derivative `φ' x` at `(p₀, x)` for every point `x` of a compact set `s`, with `φ' x`
injective in the `E` direction. If the slice `x ↦ φ (p₀, x)` is injective on `s`, so is
`x ↦ φ (p, x)` for every `p` near `p₀`. -/
theorem TauCeti.eventually_injOn_of_hasStrictFDerivAt {φ : P × E → F}
    {φ' : E → P × E →L[𝕜] F} {p₀ : P} {s : Set E} (hs : IsCompact s)
    (hφ : ∀ x ∈ s, HasStrictFDerivAt φ (φ' x) (p₀, x))
    (hφ' : ∀ x ∈ s, Injective (φ' x ∘L ContinuousLinearMap.inr 𝕜 P E))
    (hinj : InjOn (fun x ↦ φ (p₀, x)) s) : ∀ᶠ p in 𝓝 p₀, InjOn (fun x ↦ φ (p, x)) s := by
  refine eventually_injOn_of_injOn_fst_prodMk hs (fun x hx ↦ (hφ x hx).continuousAt)
    (fun x hx ↦ ?_) hinj
  obtain ⟨K, hK, hL⟩ :=
    ((φ' x ∘L ContinuousLinearMap.inr 𝕜 P E : E →L[𝕜] F) :
      E →ₗ[𝕜] F).injective_iff_antilipschitz.1 (hφ' x hx)
  -- Near `(p₀, x)`, the map `φ` differs from `φ' x` by a map with Lipschitz constant below `K⁻¹`.
  have h := (hφ x hx).isLittleO.def (c := (2 * K : ℝ)⁻¹) (by positivity)
  rw [nhds_prod_eq] at h
  obtain ⟨t, ht, h⟩ := eventually_prod_self_iff'.1 h
  refine ⟨t, ht, ?_⟩
  rintro ⟨p, y⟩ hy ⟨q, z⟩ hz hyz
  obtain ⟨rfl, hyz⟩ : p = q ∧ φ (p, y) = φ (q, z) := by simpa using hyz
  have hle : ‖φ' x (0, y - z)‖ ≤ (2 * K : ℝ)⁻¹ * ‖y - z‖ := by simpa [hyz] using h _ hy _ hz
  have hge : ‖y - z‖ ≤ K * ‖φ' x (0, y - z)‖ := by simpa using hL.le_mul_norm (map_zero _) (y - z)
  have : (0 : ℝ) < K := hK
  have hhalf : ‖y - z‖ ≤ ‖y - z‖ / 2 := by
    calc ‖y - z‖ ≤ K * ((2 * K : ℝ)⁻¹ * ‖y - z‖) := hge.trans (by gcongr)
      _ = ‖y - z‖ / 2 := by field_simp
  rw [sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith) : y - z = 0)]

end Family
