/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Star-convex sets: dilates, germs and complements of closed half-subspaces

The dilates of a set `s` star-convex about `0` increase with the factor: `p • s ⊆ q • s` for
`0 ≤ p ≤ q` (`StarConvex.smul_mono`), and in particular for a convex set containing `0`
(`Convex.smul_mono_of_zero_mem`). Thresholds defined by dilates, such as successive minima, are
monotone because of this. A step `ε • w` that stays in a set star-convex at `p` may be shrunk to
any smaller nonnegative step (`StarConvex.add_smul_mem_of_le`). A function continuous on a set
star-convex about `a` is continuous along each segment `t ↦ a + t • (p - a)`, `t ∈ [0, 1]`
(`StarConvex.continuousOn_comp_add_smul_sub`), and every segment from a point of the set towards
the centre stays in the set (`StarConvex.add_smul_center_sub_mem`).

For a subspace `W` of a vector space `E` over a linearly ordered field and a linear functional
`φ` on `E`, the set `{x ∈ W | φ x ≤ 0}` is a closed half of `W`. Its complement in `E` is
star-convex about any `v ∈ W` with `0 < φ v`
(`TauCeti.starConvex_compl_setOf_mem_and_nonpos`): a segment from `v` that ends outside `W`
leaves `W` at once, and one that ends in `W` stays where `φ` is positive. This is the
subspace analogue of Mathlib's `starConvex_compl_Iic`. Every neighbourhood of `0` in a real
topological vector space contains such a centre outside the closed half-subspace, a small
positive multiple of any `v ∈ W` with `0 < φ v`
(`TauCeti.exists_mem_starConvex_compl_setOf_mem_and_nonpos`).

Steps from the centre `c` of a star-convex set `S` only depend on `S` near `c`: if `S` contains
`c + ε • w` for some `ε > 0` and agrees with `S'` near `c`, then `S'` contains `c + t • w` for all
small `t > 0` (`StarConvex.eventually_add_smul_mem_of_eventuallyEq`), and likewise for two-sided
steps `c ± t • w` (`StarConvex.exists_add_sub_smul_mem_of_eventuallyEq`). In particular, two sets
`C` and `C'` closed under multiplication by nonnegative scalars whose translates `c +ᵥ C` and
`c +ᵥ C'` agree near `c` are equal (`TauCeti.eq_of_vadd_eventuallyEq`). If a set `Δ` agrees with
`c +ᵥ C` near `c`, then a small step `c + r • ν` lies in `Δ` exactly when `r • ν ∈ C`
(`Filter.EventuallyEq.eventually_add_smul_mem_iff_smul_mem`).

A convex set `Δ` which is a translated cone near each of two points looks the same near both when
they lie on a segment that `Δ` extends beyond. Let `Δ` contain `v` and `a + δ • (a - v)` for some
`δ > 0`, and agree with `a +ᵥ C` near `a` and with `s +ᵥ C'` near `s = v + t • (a - v)`,
`0 < t ≤ 1`, for cones `C` and `C'`. Then `C = C'`
(`Convex.eq_of_vadd_eventuallyEq_of_add_smul_sub_mem`), so the translate `(a - s) +ᵥ Δ` agrees
with `Δ` near `a` (`Convex.vadd_eventuallyEq_of_vadd_eventuallyEq`). For a polytope this says that
the tangent cone is constant along the relative interior of a face.

If a nonempty set `t` is star-convex about every point of `s`, then `s ⊆ t`
(`Set.Nonempty.subset_of_forall_starConvex`). The points about which a set is star-convex form a
convex set (`Set.convex_setOf_starConvex`).

## References

`Convex.smul_mono_of_zero_mem` follows the lemma of the same name in the successive-minima
proposal for Mathlib by Kevin H. Wilson, `Mathlib/Analysis/Convex/Basic.lean` at
<https://github.com/khwilson/mathlib4/blob/8423d1c878e50d8504a230ffd9b6ec76ce6a08eb/Mathlib/Analysis/Convex/Basic.lean>
(Apache 2.0).
-/

public section

namespace TauCeti

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E]

/-- The complement of the closed half-subspace `{x ∈ W | φ x ≤ 0}` is star-convex about any
`v ∈ W` with `0 < φ v`. -/
theorem starConvex_compl_setOf_mem_and_nonpos {W : Submodule 𝕜 E} {φ : E →ₗ[𝕜] 𝕜} {v : E}
    (hv : v ∈ W) (hφv : 0 < φ v) : StarConvex 𝕜 v {x | x ∈ W ∧ φ x ≤ 0}ᶜ := by
  rintro x hx a b ha hb hab ⟨hmem, hle⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hle
  rcases hb.eq_or_lt with rfl | hb
  · rw [add_zero] at hab
    subst hab
    linarith
  · have hxW : x ∈ W := by
      have h : b • x ∈ W := by simpa using W.sub_mem hmem (W.smul_mem a hv)
      exact (W.smul_mem_iff hb.ne').1 h
    exact hx ⟨hxW, by nlinarith⟩

open Topology in
/-- A neighbourhood `K` of `0` in a real topological vector space contains a point `c` outside the
closed half-subspace `{x ∈ W | φ x ≤ 0}` about which its complement is star-convex, as soon as
`0 < φ v` for some `v ∈ W`: `K` is absorbent, so it contains a positive multiple of `v`. -/
theorem exists_mem_starConvex_compl_setOf_mem_and_nonpos {F : Type*} [AddCommGroup F]
    [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F] {K : Set F} (hK : K ∈ 𝓝 (0 : F))
    {W : Submodule ℝ F} {φ : F →ₗ[ℝ] ℝ} {v : F} (hv : v ∈ W) (hφv : 0 < φ v) :
    ∃ c ∈ K, c ∉ {x | x ∈ W ∧ φ x ≤ 0} ∧ StarConvex ℝ c {x | x ∈ W ∧ φ x ≤ 0}ᶜ := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t • v ∈ K :=
    ((absorbent_nhds_zero hK).eventually_nhdsNE_zero v).filter_mono
      (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)
  obtain ⟨t, htK, ht : 0 < t⟩ := (hev.and self_mem_nhdsWithin).exists
  have htv : 0 < φ (t • v) := by simpa using mul_pos ht hφv
  exact ⟨t • v, htK, fun h ↦ (not_le.2 htv) h.2,
    starConvex_compl_setOf_mem_and_nonpos (W.smul_mem t hv) htv⟩

end TauCeti

section Dilate

open scoped Pointwise

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {s : Set E} {p q : 𝕜}

/-- The dilates of a set star-convex about `0` increase with the factor: `p • s ⊆ q • s` whenever
`0 ≤ p ≤ q`. -/
theorem StarConvex.smul_mono (hs : StarConvex 𝕜 0 s) (hp : 0 ≤ p) (hpq : p ≤ q) :
    p • s ⊆ q • s := by
  rintro _ ⟨x, hx, rfl⟩
  rcases (hp.trans hpq).eq_or_lt with rfl | hq
  · obtain rfl := le_antisymm hpq hp
    exact Set.smul_mem_smul_set hx
  · -- `p • x = q • ((q⁻¹ * p) • x)`, and `(q⁻¹ * p) • x ∈ s` as `0 ≤ q⁻¹ * p ≤ 1`.
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hq.ne', smul_smul]
    exact hs.smul_mem hx (mul_nonneg (inv_nonneg.2 hq.le) hp) ((inv_mul_le_one₀ hq).2 hpq)

/-- The dilates of a convex set containing `0` increase with the factor: `p • s ⊆ q • s` whenever
`0 ≤ p ≤ q`. -/
theorem Convex.smul_mono_of_zero_mem (hs : Convex 𝕜 s) (h₀ : (0 : E) ∈ s) (hp : 0 ≤ p)
    (hpq : p ≤ q) : p • s ⊆ q • s :=
  (hs.starConvex h₀).smul_mono hp hpq

/-- **Shrinking a step inside a star-convex set.** If a set `s` is star-convex at `p` and contains
`p + η • w`, then it contains `p + ε • w` for every `ε ∈ [0, η]`. -/
theorem StarConvex.add_smul_mem_of_le {p w : E} {ε η : 𝕜} (hs : StarConvex 𝕜 p s)
    (hw : p + η • w ∈ s) (hε : 0 ≤ ε) (hεη : ε ≤ η) : p + ε • w ∈ s := by
  obtain rfl | hη := (hε.trans hεη).eq_or_lt
  · obtain rfl := le_antisymm hεη hε
    simpa using hw
  have h := hs.add_smul_mem hw (div_nonneg hε hη.le) (div_le_one_of_le₀ hεη hη.le)
  rwa [smul_smul, div_mul_cancel₀ _ hη.ne'] at h

end Dilate

/-- **Continuity along the segments of a star-convex set.** If `s` is star-convex about `a` and
`G` is continuous on `s`, then for every `p ∈ s` the map `t ↦ G (a + t • (p - a))` is continuous
on `[0, 1]`. -/
theorem StarConvex.continuousOn_comp_add_smul_sub {𝕜 E F : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddRightMono 𝕜] [TopologicalSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul 𝕜 E] [TopologicalSpace F] {s : Set E} {a p : E}
    (hs : StarConvex 𝕜 a s) (hp : p ∈ s) {G : E → F} (hG : ContinuousOn G s) :
    ContinuousOn (fun t : 𝕜 ↦ G (a + t • (p - a))) (Set.Icc 0 1) :=
  hG.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    fun _ ht ↦ hs.add_smul_sub_mem hp ht.1 ht.2

/-- **Segments towards a star centre.** If `s` is star-convex about `a` and `p ∈ s`, then
`p + t • (a - p) ∈ s` for every `t ∈ [0, 1]`. This is `StarConvex.add_smul_sub_mem` with the
segment run from `p` towards the centre. -/
theorem StarConvex.add_smul_center_sub_mem {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddRightMono 𝕜] [AddCommGroup E] [Module 𝕜 E] {s : Set E} {a p : E}
    (hs : StarConvex 𝕜 a s) (hp : p ∈ s) {t : 𝕜} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    p + t • (a - p) ∈ s := by
  apply hs.segment_subset hp
  rw [segment_symm 𝕜, segment_eq_image']
  exact Set.mem_image_of_mem _ ⟨ht₀, ht₁⟩

/-- If `t` is nonempty and star-convex about every point of `s`, then `s ⊆ t`. Nonemptiness is
needed because the empty set is star-convex about every point. -/
theorem Set.Nonempty.subset_of_forall_starConvex {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [ZeroLEOneClass 𝕜] [AddCommMonoid E] [Module 𝕜 E] {s t : Set E} (ht : t.Nonempty)
    (h : ∀ y ∈ s, StarConvex 𝕜 y t) : s ⊆ t :=
  fun _ hy ↦ (h _ hy).mem ht

/-- The points about which a set `t` is star-convex form a convex set: if `t` is star-convex about
`y₁` and `y₂`, then it is star-convex about every point of the segment between them. -/
theorem Set.convex_setOf_starConvex {𝕜 E : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsOrderedRing 𝕜] [AddCommMonoid E] [Module 𝕜 E] (t : Set E) :
    Convex 𝕜 {y | StarConvex 𝕜 y t} := by
  -- `div_nonneg` needs `PosMulReflectLT 𝕜`, which follows from the linear order.
  have := PosMulMono.toPosMulReflectLT (α := 𝕜)
  intro y₁ h₁ y₂ h₂ a b ha hb hab z hz c d hc hd hcd
  -- Write `c • (a • y₁ + b • y₂) + d • z` as `(c * a) • y₁ + β • w` with `β = c * b + d` and
  -- `w = (c * b / β) • y₂ + (d / β) • z`, a point of the segment from `y₂` to `z`.
  rcases (add_nonneg (mul_nonneg hc hb) hd).eq_or_lt with hβ | hβ
  · obtain ⟨hcb, rfl⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg hc hb) hd).1 hβ.symm
    obtain rfl : c = 1 := by simpa using hcd
    obtain rfl : b = 0 := by simpa using hcb
    obtain rfl : a = 1 := by simpa using hab
    simpa using h₁.mem ⟨z, hz⟩
  have hw : (c * b / (c * b + d)) • y₂ + (d / (c * b + d)) • z ∈ t :=
    h₂ hz (div_nonneg (mul_nonneg hc hb) hβ.le) (div_nonneg hd hβ.le) (by
      rw [← add_div, div_self hβ.ne'])
  have h := h₁ hw (mul_nonneg hc ha) hβ.le (by rw [← add_assoc, ← mul_add, hab, mul_one, hcd])
  convert h using 1
  match_scalars <;> field_simp

/-! ### Germs of star-convex sets and of cones -/

section Germ

open Filter Topology
open scoped Pointwise

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V]
  [ContinuousSMul ℝ V] {S S' : Set V} {c w : V} {ε : ℝ}

/-- **Steps from the centre of a star-convex set only depend on the set near the centre.** If `S`
is star-convex at `c`, contains `c + ε • w` for some `ε > 0`, and agrees with `S'` near `c`, then
`S'` contains `c + t • w` for all small enough `t > 0`. -/
theorem StarConvex.eventually_add_smul_mem_of_eventuallyEq (hS : StarConvex ℝ c S)
    (hSS' : S =ᶠ[𝓝 c] S') (hε : 0 < ε) (hw : c + ε • w ∈ S) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), c + t • w ∈ S' := by
  have hlim : Tendsto (fun t : ℝ ↦ c + t • w) (𝓝[>] 0) (𝓝 c) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) c
      (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [hlim.eventually hSS'.mem_iff, Ioc_mem_nhdsGT hε] with t ht htε
  exact ht.1 (hS.add_smul_mem_of_le hw htε.1.le htε.2)

/-- **Two-sided directions of a star-convex set only depend on the set near the centre.** If `S`
is star-convex at `c` and contains `c + ε • w` and `c - ε • w` for some `ε > 0`, then any set
`S'` agreeing with `S` near `c` contains `c + t • w` and `c - t • w` for some `t > 0`. -/
theorem StarConvex.exists_add_sub_smul_mem_of_eventuallyEq (hS : StarConvex ℝ c S)
    (hSS' : S =ᶠ[𝓝 c] S') (hε : 0 < ε) (hp : c + ε • w ∈ S) (hm : c - ε • w ∈ S) :
    ∃ t : ℝ, 0 < t ∧ c + t • w ∈ S' ∧ c - t • w ∈ S' := by
  rw [sub_eq_add_neg, ← smul_neg] at hm
  obtain ⟨t, htp, htm, ht⟩ := ((hS.eventually_add_smul_mem_of_eventuallyEq hSS' hε hp).and
    ((hS.eventually_add_smul_mem_of_eventuallyEq hSS' hε hm).and self_mem_nhdsWithin)).exists
  rw [smul_neg, ← sub_eq_add_neg] at htm
  exact ⟨t, ht, htp, htm⟩

namespace TauCeti

/-- **Cones agreeing near their vertex are nested.** Let `C` and `C'` be sets closed under
multiplication by nonnegative scalars. If the translates `c +ᵥ C` and `c +ᵥ C'` agree near `c`,
then `C ⊆ C'`: a small positive multiple of a vector of `C` lies in `C'`, and so does the
vector. -/
theorem subset_of_vadd_eventuallyEq {C C' : Set V} (hC : ∀ ν ∈ C, ∀ t : ℝ, 0 ≤ t → t • ν ∈ C)
    (hC' : ∀ ν ∈ C', ∀ t : ℝ, 0 ≤ t → t • ν ∈ C') (h : c +ᵥ C =ᶠ[𝓝 c] c +ᵥ C') : C ⊆ C' := by
  intro ν hν
  -- The translate `c +ᵥ C` is star-convex at its vertex `c`.
  have hS : StarConvex ℝ c (c +ᵥ C) := by
    rintro _ ⟨μ, hμ, rfl⟩ a b - hb hab
    refine ⟨b • μ, hC μ hμ b hb, ?_⟩
    simp only [vadd_eq_add]
    rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul]
  have hν₁ : c + (1 : ℝ) • ν ∈ c +ᵥ C := by
    rw [one_smul, ← vadd_eq_add]
    exact Set.vadd_mem_vadd_set hν
  obtain ⟨t, htC, ht⟩ :=
    ((hS.eventually_add_smul_mem_of_eventuallyEq h one_pos hν₁).and self_mem_nhdsWithin).exists
  rw [← vadd_eq_add] at htC
  have htν : t • ν ∈ C' := Set.vadd_mem_vadd_set_iff.1 htC
  simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using hC' _ htν t⁻¹ (inv_nonneg.2 ht.le)

/-- **Cones agreeing near their vertex are equal.** Let `C` and `C'` be sets closed under
multiplication by nonnegative scalars. If the translates `c +ᵥ C` and `c +ᵥ C'` agree near `c`,
then `C = C'`. -/
theorem eq_of_vadd_eventuallyEq {C C' : Set V} (hC : ∀ ν ∈ C, ∀ t : ℝ, 0 ≤ t → t • ν ∈ C)
    (hC' : ∀ ν ∈ C', ∀ t : ℝ, 0 ≤ t → t • ν ∈ C') (h : c +ᵥ C =ᶠ[𝓝 c] c +ᵥ C') : C = C' :=
  (subset_of_vadd_eventuallyEq hC hC' h).antisymm (subset_of_vadd_eventuallyEq hC' hC h.symm)

end TauCeti

/-- **Small steps in a set agreeing with a translate near the base point.** If `Δ` agrees with the
translate `c +ᵥ C` near `c`, then for all small `r` the step `c + r • ν` lies in `Δ` exactly when
`r • ν ∈ C`. -/
theorem Filter.EventuallyEq.eventually_add_smul_mem_iff_smul_mem {Δ C : Set V}
    (h : Δ =ᶠ[𝓝 c] c +ᵥ C) (ν : V) : ∀ᶠ r in 𝓝 (0 : ℝ), c + r • ν ∈ Δ ↔ r • ν ∈ C := by
  have hlim : Tendsto (fun r : ℝ ↦ c + r • ν) (𝓝 0) (𝓝 c) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) c (by simp)
  filter_upwards [hlim.eventually h.mem_iff] with r hr
  rw [hr, ← vadd_eq_add, Set.vadd_mem_vadd_set_iff]

/-- **Local cones of a convex set along a segment.** Let `Δ` be convex and contain `v` and a point
`a + δ • (a - v)` beyond `a`, `δ > 0`. If near `a` the set `Δ` agrees with a translated cone
`a +ᵥ C`, and near `v + t • (a - v)`, `0 < t ≤ 1`, with a translated cone `(v + t • (a - v)) +ᵥ C'`,
where `C` and `C'` are closed under multiplication by nonnegative scalars, then `C = C'`. -/
theorem Convex.eq_of_vadd_eventuallyEq_of_add_smul_sub_mem {Δ C C' : Set V} (hΔ : Convex ℝ Δ)
    {a v : V} (hv : v ∈ Δ) {δ : ℝ} (hδ : 0 < δ) (hw : a + δ • (a - v) ∈ Δ) {t : ℝ} (ht : 0 < t)
    (ht₁ : t ≤ 1) (hC : ∀ ν ∈ C, ∀ r : ℝ, 0 ≤ r → r • ν ∈ C)
    (hC' : ∀ ν ∈ C', ∀ r : ℝ, 0 ≤ r → r • ν ∈ C') (ha : Δ =ᶠ[𝓝 a] a +ᵥ C)
    (hs : Δ =ᶠ[𝓝 (v + t • (a - v))] (v + t • (a - v)) +ᵥ C') :
    C = C' := by
  set d := a - v
  set s := v + t • d
  have hcone {D : Set V} (hD : ∀ ν ∈ D, ∀ r : ℝ, 0 ≤ r → r • ν ∈ D) {ν : V} {r : ℝ} (hr : 0 < r)
      (hrν : r • ν ∈ D) : ν ∈ D := by
    simpa [smul_smul, inv_mul_cancel₀ hr.ne'] using hD _ hrν r⁻¹ (inv_nonneg.2 hr.le)
  have hscale (q : ℝ) : Tendsto (fun r : ℝ ↦ q * r) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero q)).mono_left nhdsWithin_le_nhds
  -- `C ⊆ C'`: from `a + r • ν ∈ Δ`, convexity with `v` gives `s + (t * r) • ν ∈ Δ`.
  have hCC' : C ⊆ C' := fun ν hν ↦ by
    obtain ⟨r, hra, hrs, hr⟩ := ((eventually_nhdsWithin_of_eventually_nhds
      (EventuallyEq.eventually_add_smul_mem_iff_smul_mem ha ν)).and
      (((hscale t).eventually (EventuallyEq.eventually_add_smul_mem_iff_smul_mem hs ν)).and
        self_mem_nhdsWithin)).exists
    have hmem : (1 - t) • v + t • (a + r • ν) ∈ Δ :=
      hΔ hv (hra.2 (hC ν hν r (le_of_lt hr))) (by linarith) ht.le (by ring)
    have heq : (1 - t) • v + t • (a + r • ν) = s + (t * r) • ν := by
      simp only [s, d, mul_smul]
      module
    exact hcone hC' (mul_pos ht hr) (hrs.1 (heq ▸ hmem))
  -- `C' ⊆ C`: `a` lies between `s` and `w = a + δ • d`, so `s + r • ν ∈ Δ` gives a step from `a`.
  have hC'C : C' ⊆ C := fun ν hν ↦ by
    set l := (1 - t) / (1 + δ - t)
    have hpos : 0 < 1 + δ - t := by linarith
    have hl : 0 ≤ l := div_nonneg (by linarith) hpos.le
    have hl₁ : 0 < 1 - l := by
      rw [sub_pos, div_lt_one hpos]
      linarith
    have hcomb : (1 - l) * t + l * (1 + δ) = 1 := by
      simp only [l]
      field_simp
      ring
    obtain ⟨r, hrs, hra, hr⟩ := ((eventually_nhdsWithin_of_eventually_nhds
      (EventuallyEq.eventually_add_smul_mem_iff_smul_mem hs ν)).and
      (((hscale (1 - l)).eventually (EventuallyEq.eventually_add_smul_mem_iff_smul_mem ha ν)).and
        self_mem_nhdsWithin)).exists
    have hmem : (1 - l) • (s + r • ν) + l • (a + δ • d) ∈ Δ :=
      hΔ (hrs.2 (hC' ν hν r (le_of_lt hr))) hw hl₁.le hl (by ring)
    have heq : (1 - l) • (s + r • ν) + l • (a + δ • d) = a + ((1 - l) * r) • ν := by
      have ha' : a = v + d := by simp [d]
      rw [ha']
      simp only [s, mul_smul]
      linear_combination (norm := module) hcomb • d
    exact hcone hC (mul_pos hl₁ hr) (hra.1 (heq ▸ hmem))
  exact hCC'.antisymm hC'C

/-- **Translating a locally conic convex set along a segment.** Let `Δ` be convex and contain `v`
and a point `a + δ • (a - v)` beyond `a`, `δ > 0`. Suppose that near `a` the set `Δ` agrees with a
translated cone `a +ᵥ C`, and near `s = v + t • (a - v)`, `0 < t ≤ 1`, with a translated cone
`s +ᵥ C'`, where `C` and `C'` are closed under multiplication by nonnegative scalars. Then the
translate `(a - s) +ᵥ Δ = (1 - t) • (a - v) +ᵥ Δ` agrees with `Δ` near `a`. -/
theorem Convex.vadd_eventuallyEq_of_vadd_eventuallyEq {Δ C C' : Set V} (hΔ : Convex ℝ Δ)
    {a v : V} (hv : v ∈ Δ) {δ : ℝ} (hδ : 0 < δ) (hw : a + δ • (a - v) ∈ Δ) {t : ℝ} (ht : 0 < t)
    (ht₁ : t ≤ 1) (hC : ∀ ν ∈ C, ∀ r : ℝ, 0 ≤ r → r • ν ∈ C)
    (hC' : ∀ ν ∈ C', ∀ r : ℝ, 0 ≤ r → r • ν ∈ C') (ha : Δ =ᶠ[𝓝 a] a +ᵥ C)
    (hs : Δ =ᶠ[𝓝 (v + t • (a - v))] (v + t • (a - v)) +ᵥ C') :
    (1 - t) • (a - v) +ᵥ Δ =ᶠ[𝓝 a] Δ := by
  have hCeq := hΔ.eq_of_vadd_eventuallyEq_of_add_smul_sub_mem hv hδ hw ht ht₁ hC hC' ha hs
  set d := a - v
  set s := v + t • d
  -- Near `a`, `y ∈ (a - s) +ᵥ Δ` exactly when `y - (a - s)` lies in `s +ᵥ C' = s +ᵥ C`.
  have hlim : Tendsto (fun y : V ↦ y - (1 - t) • d) (𝓝 a) (𝓝 s) := by
    have hc : Continuous fun y : V ↦ y + -((1 - t) • d) := continuous_id.add continuous_const
    simpa only [sub_eq_add_neg] using hc.tendsto' a s (by simp only [s, d]; module)
  rw [eventuallyEqSet_iff]
  filter_upwards [ha.mem_iff, hlim.eventually hs.mem_iff] with y hya hys
  have hsy : y - (1 - t) • d - s = y - a := by simp only [s, d]; module
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, hys, hya,
    Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, vadd_eq_add,
    neg_add_eq_sub, neg_add_eq_sub, hsy, hCeq]

end Germ
