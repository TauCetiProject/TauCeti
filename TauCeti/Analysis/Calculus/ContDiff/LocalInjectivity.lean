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
public import Mathlib.Topology.DerivedSet
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Topology.Compactness.Injectivity

/-!
# Local injectivity from an injective derivative

A map on a finite-dimensional normed space over `ℝ` or `ℂ` (more generally, over a field `𝕜`
with `IsRCLikeNormedField 𝕜`) whose derivative at `x` is injective, and whose derivative is
continuous at `x`, is injective near `x`. This file proves this in three settings.

First, *within* a convex set `s`, using only derivatives within `s`. The inverse function theorem
is not available there, since `s` need not be open, but the mean value inequality is: near `x`
within `s`, the map differs from its derivative `L` at `x` by a map with small Lipschitz constant,
while `L` is antilipschitz.

The relative form is what applies to a manifold with boundary or corners, read in an extended
chart, where the coordinate expression of a `C¹` map is only `C¹` within the convex range of the
model with corners.

Second, uniformly in a parameter: for a family `u x` of maps that is `C^n`, `n ≠ 0`, jointly in
the parameter `x` and the point, with the derivative of `u x₀` at `z₀` injective, the maps `u x`
with `x` near `x₀` are injective on a common neighbourhood of `z₀`. The parameter ranges over any
normed space, possibly of infinite dimension. Here no convex set is involved: the proof uses the
strict derivative of `(x, z) ↦ u x z` at `(x₀, z₀)`, whose increments in `z` are close to those of
the derivative of `u x₀`. A compactness argument then shows that a perturbation `u x` acquires no
new double points on a compact set `Q` of pairs `(z, w)` on which the only coincidences of `u x₀`
are diagonal pairs at which `u x₀` is immersed. This is what confines the double points of a
perturbed holomorphic curve near a critical point to a small bidisc, where they are counted.

Third, uniformly in a perturbation: a map `u` with injective strict derivative at `a` stays
injective on a fixed neighbourhood of `a` after adding any map whose Lipschitz constant on that
neighbourhood is small enough. This holds over any complete nontrivially normed field. In particular
the double points of `u`, the pairs `z ≠ w` with `u z = u w`, do not accumulate at `(a, a)`.

## Main results

* `Convex.exists_nhdsWithin_injOn_of_hasFDerivWithinAt`: a map with derivatives within a convex
  set `s` near `x`, continuous within `s` at `x` and injective at `x`, is injective on a
  neighbourhood of `x` within `s`.
* `ContDiffWithinAt.exists_nhdsWithin_injOn`: the same for a map that is `C^n`, `n ≠ 0`, within
  `s` at `x ∈ s`, with injective derivative within `s` at `x`.
* `ContDiffAt.exists_mem_nhds_injOn_fst_prodMk`: in a `C^n` family `u x`, `n ≠ 0`, with the
  derivative of `u x₀` at `z₀` injective, the maps `u x` with `x` near `x₀` are injective on a
  common neighbourhood of `z₀`. The parameter `x` ranges over any normed space.
* `IsCompact.eventually_forall_eq_of_apply_eq`: if the only pairs `(z, w)` in a compact set with
  `u x₀ z = u x₀ w` are diagonal pairs `z = w` at which `u x₀` is immersed, the same set contains no
  pair `z ≠ w` with `u x z = u x w` for `x` near `x₀`.
* `HasStrictFDerivAt.exists_mem_nhds_forall_injOn_add`: a map with injective strict derivative at
  `a` stays injective on a fixed neighbourhood of `a` after adding any map with small enough
  Lipschitz constant there.
* `HasStrictFDerivAt.notMem_derivedSet_of_injective`: the double points of a map do not accumulate
  at a point of the diagonal where its strict derivative is injective.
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

variable {𝕜 X E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {u : X → E → F} {x₀ : X} {n : WithTop ℕ∞}

/-- **Local injectivity, uniformly in a parameter.** Let `(x, z) ↦ u x z` be `C^n`, `n ≠ 0`, at
`(x₀, z₀)`, and let the derivative of `u x₀` at `z₀` be injective. Then `(x, z) ↦ (x, u x z)` is
injective on a neighbourhood of `(x₀, z₀)`: for `x` near `x₀`, two points near `z₀` with the same
image under `u x` are equal. The parameter space may have infinite dimension. -/
theorem ContDiffAt.exists_mem_nhds_injOn_fst_prodMk {z₀ : E}
    (hu : ContDiffAt 𝕜 n (uncurry u) (x₀, z₀)) (hn : n ≠ 0)
    (hinj : Injective (fderiv 𝕜 (u x₀) z₀)) :
    ∃ t ∈ 𝓝 (x₀, z₀), InjOn (fun q : X × E ↦ (q.1, uncurry u q)) t := by
  let := IsRCLikeNormedField.rclike 𝕜
  obtain ⟨K, hK, hL⟩ := (fderiv 𝕜 (u x₀) z₀ : E →ₗ[𝕜] F).injective_iff_antilipschitz.1 hinj
  -- Near `(x₀, z₀)`, increments of `u` differ from those of its derivative by a small error.
  obtain ⟨t, ht, hA⟩ := (hu.hasStrictFDerivAt_fderiv hn).approximates_deriv_on_nhds
    (c := (2 * K)⁻¹) (Or.inr (by positivity))
  refine ⟨t, ht, ?_⟩
  rintro ⟨x, z⟩ hz ⟨y, w⟩ hw h
  simp only [uncurry_apply_pair, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  -- For equal images this bounds the derivative of `u x₀`, which is antilipschitz, on `z - w`.
  have hslice : fderiv 𝕜 (uncurry u) (x₀, z₀) (0, z - w) = fderiv 𝕜 (u x₀) z₀ (z - w) := by
    simpa using congrArg (· (z - w)) (TauCeti.fderiv_slice_right (hu.differentiableAt hn)).symm
  have hsmall : ‖fderiv 𝕜 (u x₀) z₀ (z - w)‖ ≤ (2 * K : ℝ)⁻¹ * ‖z - w‖ := by
    simpa [h, hslice, Prod.norm_def, norm_sub_rev] using hA _ hz _ hw
  have hbound : ‖z - w‖ ≤ K * ‖fderiv 𝕜 (u x₀) z₀ (z - w)‖ := by
    simpa [dist_eq_norm] using hL.le_mul_dist z w
  have hhalf : ‖z - w‖ ≤ ‖z - w‖ / 2 := calc
    ‖z - w‖ ≤ K * ((2 * K : ℝ)⁻¹ * ‖z - w‖) := hbound.trans (by gcongr)
    _ = ‖z - w‖ / 2 := by field_simp
  rw [Prod.mk.injEq, ← sub_eq_zero (a := z), ← norm_le_zero_iff]
  exact ⟨rfl, by linarith⟩

/-- **Double points do not appear away from old ones.** Let `Q` be a compact set of pairs such that
`(x, z) ↦ u x z` is `C^n`, `n ≠ 0`, at `(x₀, z)` and at `(x₀, w)` for every `(z, w) ∈ Q`, and such
that every `(z, w) ∈ Q` with `u x₀ z = u x₀ w` is a diagonal pair `z = w` at which `u x₀` has
injective derivative. Then for `x` near `x₀` every `(z, w) ∈ Q` with `u x z = u x w` is
diagonal. -/
theorem IsCompact.eventually_forall_eq_of_apply_eq {Q : Set (E × E)} (hQ : IsCompact Q)
    (hu : ∀ q ∈ Q, ContDiffAt 𝕜 n (uncurry u) (x₀, q.1) ∧ ContDiffAt 𝕜 n (uncurry u) (x₀, q.2))
    (hn : n ≠ 0)
    (h₀ : ∀ q ∈ Q, u x₀ q.1 = u x₀ q.2 → q.1 = q.2 ∧ Injective (fderiv 𝕜 (u x₀) q.1)) :
    ∀ᶠ x in 𝓝 x₀, ∀ q ∈ Q, u x q.1 = u x q.2 → q.1 = q.2 :=
  hQ.eventually_forall_eq_of_injOn_fst_prodMk (φ := uncurry u)
    (fun q hq ↦ ⟨(hu q hq).1.continuousAt, (hu q hq).2.continuousAt⟩) fun q hq h ↦
      (h₀ q hq h).imp_right ((hu q hq).1.exists_mem_nhds_injOn_fst_prodMk hn)

end Family

section Perturbation

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {u : E → F} {a : E} {f' : E →L[𝕜] F}

/-- **An immersion stays locally injective under perturbations with small Lipschitz
constant**, on a neighbourhood that does not depend on the perturbation. Let `u` have injective
strict derivative `f'` at `a`. There are a neighbourhood `t` of `a` and `δ > 0` such that `u + h` is
injective on `t` for every `h` that is `δ`-Lipschitz on `t`. Over `ℝ` or `ℂ` this includes every
differentiable `h` whose derivative has norm at most `δ` everywhere. -/
theorem HasStrictFDerivAt.exists_mem_nhds_forall_injOn_add (hu : HasStrictFDerivAt u f' a)
    (himm : Injective f') :
    ∃ t ∈ 𝓝 a, ∃ δ : ℝ≥0, 0 < δ ∧ ∀ h : E → F, LipschitzOnWith δ h t →
      InjOn (fun z ↦ u z + h z) t := by
  obtain ⟨C, hC, hL⟩ := (f' : E →ₗ[𝕜] F).injective_iff_antilipschitz.1 himm
  have hc : 0 < (3 * C)⁻¹ := by positivity
  obtain ⟨t, ht, hA⟩ := hu.approximates_deriv_on_nhds (c := (3 * C)⁻¹) (Or.inr hc)
  refine ⟨t, ht, (3 * C)⁻¹, hc, fun h hh ↦ injOn_iff_injective.2 ?_⟩
  have hlip : LipschitzOnWith ((3 * C)⁻¹ + (3 * C)⁻¹)
      ((fun z ↦ u z + h z) - ⇑f') t := by
    convert (ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith.1 hA).add hh using 1
    ext z
    simp [sub_add_eq_add_sub]
  refine ((hL.domRestrict t).add_sub_lipschitzWith (g := t.domRestrict fun z ↦ u z + h z)
    hlip.to_restrict ?_).injective
  rw [← two_mul, mul_inv, ← mul_assoc]
  refine mul_lt_of_lt_one_left (inv_pos.2 hC) ?_
  rw [← div_eq_mul_inv]
  exact (div_lt_one (by norm_num)).2 (by norm_num)

/-- **Double points do not accumulate where a map is immersed.** Let `u` have injective strict
derivative at `a`, and let `S` be a set of double points of `u`, that is of pairs `(z, w)` with
`z ≠ w` and `u z = u w`. Then `(a, a)` is not an accumulation point of `S`. -/
theorem HasStrictFDerivAt.notMem_derivedSet_of_injective (hu : HasStrictFDerivAt u f' a)
    (himm : Injective f') {S : Set (E × E)} (hS : ∀ q ∈ S, q.1 ≠ q.2 ∧ u q.1 = u q.2) :
    (a, a) ∉ derivedSet S := by
  intro ha
  obtain ⟨t, ht, δ, -, hinj⟩ := hu.exists_mem_nhds_forall_injOn_add himm
  have hinj : InjOn u t := by
    simpa using hinj (fun _ ↦ 0) ((LipschitzWith.const 0).weaken zero_le).lipschitzOnWith
  obtain ⟨q, ⟨-, hqS⟩, hqt⟩ :=
    ((accPt_iff_frequently.1 ha).and_eventually (prod_mem_nhds ht ht)).exists
  exact (hS q hqS).1 (hinj hqt.1 hqt.2 (hS q hqS).2)

end Perturbation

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
