/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Clarke.Basic
import Mathlib.Topology.Order.Rolle
import TauCeti.Analysis.Convex.Cone.Extension
import TauCeti.Topology.Instances.EReal

/-!
# Fermat's rule, the sum and scaling rules and Lebourg's mean value theorem for Clarke's gradient

This file proves the basic calculus rules for Clarke's generalized gradient `∂f(x)`
(`TauCeti.clarkeSubdiff`), following F. Clarke, *Functional Analysis, Calculus of Variations and
Optimal Control*, GTM 264, Springer 2013, §10.1.

* **Fermat's rule** (Clarke, Exercise 10.7(a), p. 197): at a local minimum or a local maximum of
  `f`, `0 ∈ ∂f(x)`. No Lipschitz hypothesis is needed.
* **The sum rule** (Clarke, Theorem 10.13, p. 200): for `f`, `g` Lipschitz near `x`,
  `∂(f + g)(x) ⊆ ∂f(x) + ∂g(x)`. Equality for regular `f` and `g` is
  `TauCeti.ClarkeRegularAt.clarkeSubdiff_add`.
* **The scaling rule** (Clarke, Proposition 10.11, p. 199): `∂(c • f)(x) = c • ∂f(x)` for every
  real `c ≠ 0` and every `f`, and for `c = 0` when `f` is Lipschitz near `x`; in particular
  `∂(-f)(x) = -∂f(x)`.
* **Lebourg's mean value theorem** (Clarke, Theorem 10.17, p. 201): if `f` is continuous on the
  segment `[x, y]` and Lipschitz near each point of the open segment, then
  `f y - f x = ζ (y - x)` for some `ζ ∈ ∂f(z)` at a point `z` of the open segment.

Along the way we record that adding a linear function `ℓ` shifts `f°(x; v)` by `ℓ v`, that the
restriction of `f` to a line has generalized directional derivatives bounded by those of `f`, that
`(f + g)°(x; v) ≤ f°(x; v) + g°(x; v)` for `f` Lipschitz near `x`, and that
`(c • f)°(x; v) = c * f°(x; v)` for `c ≥ 0`.

The sum rule compares support functions: a functional below `(f + g)°(x; ·) ≤ f°(x; ·) + g°(x; ·)`
is split by the Hahn–Banach theorem (`TauCeti.exists_linearMap_le_sublinear_add_eq`). Lebourg's
theorem applies Fermat's rule to `t ↦ f (x + t • (y - x)) + t (f x - f y)`, which takes equal
values at `0` and `1` and so has an interior extremum.

## Main results

* `TauCeti.clarkeDirDeriv_add_linearMap`, `TauCeti.clarkeDirDeriv_comp_add_smul_le`,
  `TauCeti.clarkeDirDeriv_add_le_add`, `TauCeti.clarkeDirDeriv_const_smul`: generalized
  directional derivatives of `f + ℓ`, of the restriction of `f` to a line, of a sum and of a
  nonnegative multiple;
* `IsLocalMin.zero_mem_clarkeSubdiff`, `IsLocalMax.zero_mem_clarkeSubdiff`,
  `IsLocalExtr.zero_mem_clarkeSubdiff`: Fermat's rule;
* `TauCeti.clarkeSubdiff_add_subset`: the sum rule;
* `TauCeti.clarkeSubdiff_neg`, `TauCeti.clarkeSubdiff_const_smul_of_pos`,
  `TauCeti.clarkeSubdiff_const_smul_of_ne_zero`, `TauCeti.clarkeSubdiff_const_smul`: the scaling
  rule;
* `TauCeti.exists_mem_clarkeSubdiff_eq_sub_of_continuousOn`,
  `TauCeti.exists_mem_clarkeSubdiff_eq_sub`: Lebourg's mean value theorem.
-/

public section

noncomputable section

open Filter Topology Set
open scoped NNReal Pointwise

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

namespace TauCeti

/-- Adding a linear function `ℓ` to `f` adds `ℓ v` to the generalized directional derivative in the
direction `v`. -/
theorem clarkeDirDeriv_add_linearMap (f : E → ℝ) (ℓ : E →ₗ[ℝ] ℝ) (x v : E) :
    clarkeDirDeriv (fun y => f y + ℓ y) x v = clarkeDirDeriv f x v + ℓ v := by
  have key : (fun p : E × ℝ =>
      ((((f (p.1 + p.2 • v) + ℓ (p.1 + p.2 • v)) - (f p.1 + ℓ p.1)) / p.2 : ℝ) : EReal)) =ᶠ[
        𝓝 x ×ˢ 𝓝[>] (0 : ℝ)]
        fun p => ((ℓ v : ℝ) : EReal) + (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal) := by
    filter_upwards [tendsto_snd.eventually (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))]
      with p (hp : 0 < p.2)
    simp only [← EReal.coe_add, map_add, map_smul, smul_eq_mul]
    congr 1
    field_simp
    ring
  rw [clarkeDirDeriv, limsup_congr key, EReal.limsup_coe_add, clarkeDirDeriv_def, add_comm]

/-- Clarke's derivative of `c • f` for a constant `c ≥ 0` is `c` times that of `f`, for every
function. -/
theorem clarkeDirDeriv_const_smul (f : E → ℝ) (x v : E) {c : ℝ} (hc : 0 ≤ c) :
    clarkeDirDeriv (c • f) x v = c * clarkeDirDeriv f x v := by
  have key : (fun p : E × ℝ => ((((c • f) (p.1 + p.2 • v) - (c • f) p.1) / p.2 : ℝ) : EReal)) =
      fun p => (c : EReal) * (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal) := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, ← EReal.coe_mul, ← mul_sub, mul_div_assoc]
  rw [clarkeDirDeriv, key,
    EReal.limsup_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc) (EReal.coe_ne_top c),
    clarkeDirDeriv]

/-- **The scaling rule** for a positive constant, for every function:
`∂(c • f)(x) = c • ∂f(x)`. -/
theorem clarkeSubdiff_const_smul_of_pos (f : E → ℝ) (x : E) {c : ℝ} (hc : 0 < c) :
    clarkeSubdiff (c • f) x = c • clarkeSubdiff f x := by
  ext ζ
  rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_clarkeSubdiff_iff, mem_clarkeSubdiff_iff]
  refine forall_congr' fun v => ?_
  rw [clarkeDirDeriv_const_smul f x v hc.le, ← EReal.div_le_iff_le_mul (EReal.coe_pos.2 hc)
    (EReal.coe_ne_top c), ← EReal.coe_div]
  simp [inv_mul_eq_div]

end TauCeti

variable [ContinuousAdd E] [ContinuousSMul ℝ E]

namespace TauCeti

/-- The generalized directional derivatives of the restriction `τ ↦ f (x + τ • w)` of `f` to a line
are bounded by those of `f` in the corresponding directions: the one-variable chain rule for an
affine line. -/
theorem clarkeDirDeriv_comp_add_smul_le (f : E → ℝ) (x w : E) (t s : ℝ) :
    clarkeDirDeriv (fun τ : ℝ => f (x + τ • w)) t s ≤ clarkeDirDeriv f (x + t • w) (s • w) := by
  have hΦ : Tendsto (Prod.map (fun τ : ℝ => x + τ • w) id) (𝓝 t ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 (x + t • w) ×ˢ 𝓝[>] (0 : ℝ)) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto t).prodMap tendsto_id
  have key : (fun p : ℝ × ℝ =>
      (((f (x + (p.1 + p.2 • s) • w) - f (x + p.1 • w)) / p.2 : ℝ) : EReal)) =
        (fun q : E × ℝ => (((f (q.1 + q.2 • (s • w)) - f q.1) / q.2 : ℝ) : EReal)) ∘
          Prod.map (fun τ : ℝ => x + τ • w) id := by
    funext p
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, add_smul, smul_smul,
      smul_eq_mul, add_assoc]
  rw [clarkeDirDeriv, key, limsup_comp, clarkeDirDeriv]
  exact limsup_le_limsup_of_le hΦ

/-- The generalized gradient of `-f` is the negative of that of `f`, for every function
(Clarke, Proposition 10.11, p. 199, for `c = -1`). -/
@[simp]
theorem clarkeSubdiff_neg (f : E → ℝ) (x : E) : clarkeSubdiff (-f) x = -clarkeSubdiff f x := by
  ext ζ
  rw [Set.mem_neg, mem_clarkeSubdiff_iff, mem_clarkeSubdiff_iff]
  refine ⟨fun h v => ?_, fun h v => ?_⟩
  · simpa [clarkeDirDeriv_neg] using h (-v)
  · simpa [clarkeDirDeriv_neg] using h (-v)

/-- **The scaling rule** for a nonzero constant, for every function:
`∂(c • f)(x) = c • ∂f(x)`. -/
theorem clarkeSubdiff_const_smul_of_ne_zero (f : E → ℝ) (x : E) {c : ℝ} (hc : c ≠ 0) :
    clarkeSubdiff (c • f) x = c • clarkeSubdiff f x := by
  rcases hc.lt_or_gt with hc | hc
  · have h : c • f = (-c) • -f := by rw [smul_neg, neg_smul, neg_neg]
    rw [h, clarkeSubdiff_const_smul_of_pos _ x (neg_pos.2 hc), clarkeSubdiff_neg, smul_set_neg,
      neg_smul_set, neg_neg]
  · exact clarkeSubdiff_const_smul_of_pos f x hc

end TauCeti

/-- **Fermat's rule** at a local minimum: `0` is a generalized gradient. No Lipschitz hypothesis is
needed. -/
theorem IsLocalMin.zero_mem_clarkeSubdiff {f : E → ℝ} {x : E} (h : IsLocalMin f x) :
    0 ∈ TauCeti.clarkeSubdiff f x := by
  intro v
  have hline : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 x
      (by simp)).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : EReal) ≤ (((f (x + t • v) - f x) / t : ℝ) : EReal) := by
    filter_upwards [hline.eventually h, self_mem_nhdsWithin] with t ht (ht₀ : 0 < t)
    exact EReal.coe_nonneg.2 (div_nonneg (sub_nonneg.2 ht) ht₀.le)
  have hfreq := (tendsto_const_nhds.prodMk tendsto_id :
    Tendsto (fun t : ℝ => (x, t)) (𝓝[>] 0) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ))).frequently
      (p := fun q : E × ℝ => (0 : EReal) ≤ (((f (q.1 + q.2 • v) - f q.1) / q.2 : ℝ) : EReal))
      hev.frequently
  rw [zero_apply, EReal.coe_zero, TauCeti.clarkeDirDeriv_def]
  exact le_limsup_of_frequently_le hfreq (by isBoundedDefault)

/-- **Fermat's rule** at a local maximum: `0` is a generalized gradient. No Lipschitz hypothesis is
needed. -/
theorem IsLocalMax.zero_mem_clarkeSubdiff {f : E → ℝ} {x : E} (h : IsLocalMax f x) :
    0 ∈ TauCeti.clarkeSubdiff f x := by
  intro v
  have h' : 0 ∈ TauCeti.clarkeSubdiff (-f) x := h.neg.zero_mem_clarkeSubdiff
  replace h' := h' (-v)
  rw [zero_apply, TauCeti.clarkeDirDeriv_neg, neg_neg] at h'
  rwa [zero_apply]

/-- **Fermat's rule** (Clarke, Exercise 10.7(a), p. 197): at a local extremum, `0` is a generalized
gradient. No Lipschitz hypothesis is needed. -/
theorem IsLocalExtr.zero_mem_clarkeSubdiff {f : E → ℝ} {x : E} (h : IsLocalExtr f x) :
    0 ∈ TauCeti.clarkeSubdiff f x :=
  h.elim IsLocalMin.zero_mem_clarkeSubdiff IsLocalMax.zero_mem_clarkeSubdiff

end TopologicalVectorSpace

namespace TauCeti

section Lipschitz

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → ℝ} {x : E} {K : ℝ≥0} {U : Set E}

/-- For `f` Lipschitz near `x` and any `g`, `(f + g)°(x; v) ≤ f°(x; v) + g°(x; v)`. -/
theorem clarkeDirDeriv_add_le_add (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (g : E → ℝ)
    (v : E) : clarkeDirDeriv (f + g) x v ≤ clarkeDirDeriv f x v + clarkeDirDeriv g x v := by
  have key : (fun p : E × ℝ => ((((f + g) (p.1 + p.2 • v) - (f + g) p.1) / p.2 : ℝ) : EReal)) =
      (fun p : E × ℝ => (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal)) +
        fun p : E × ℝ => (((g (p.1 + p.2 • v) - g p.1) / p.2 : ℝ) : EReal) := by
    funext p
    simp only [Pi.add_apply, ← EReal.coe_add]
    congr 1
    ring
  rw [clarkeDirDeriv, key]
  exact EReal.limsup_add_le
    (.inl (by rw [← clarkeDirDeriv_def]; exact clarkeDirDeriv_ne_bot hU hf v))
    (.inl (by rw [← clarkeDirDeriv_def]; exact clarkeDirDeriv_ne_top hU hf v))

/-- **The sum rule** (Clarke, Theorem 10.13, p. 200): for `f`, `g` Lipschitz near `x`, every
generalized gradient of `f + g` at `x` is the sum of a generalized gradient of `f` and one of `g`.
-/
theorem clarkeSubdiff_add_subset (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hg : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K g U) :
    clarkeSubdiff (f + g) x ⊆ clarkeSubdiff f x + clarkeSubdiff g x := by
  obtain ⟨Kf, Uf, hUf, hfU⟩ := hf
  obtain ⟨Kg, Ug, hUg, hgU⟩ := hg
  obtain ⟨φ, hφ, -, hφsmul, hφadd, -⟩ := clarkeDirDeriv_spec hUf hfU
  obtain ⟨ψ, hψ, -, hψsmul, hψadd, -⟩ := clarkeDirDeriv_spec hUg hgU
  intro ζ hζ
  have hle (v : E) : ζ v ≤ φ v + ψ v := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, ← hφ, ← hψ]
    exact (hζ v).trans (clarkeDirDeriv_add_le_add hUf hfU g v)
  obtain ⟨ℓ₁, ℓ₂, hℓ₁, hℓ₂, hsum⟩ := exists_linearMap_le_sublinear_add_eq φ ψ
    (fun c hc v => hφsmul v c hc.le) hφadd (fun c hc v => hψsmul v c hc.le) hψadd
    (ζ : E →ₗ[ℝ] ℝ) hle
  obtain ⟨ζ₁, hζ₁, rfl⟩ := exists_mem_clarkeSubdiff_toLinearMap_eq hUf hfU (ℓ := ℓ₁)
    fun v => by rw [hφ]; exact EReal.coe_le_coe_iff.2 (hℓ₁ v)
  obtain ⟨ζ₂, hζ₂, rfl⟩ := exists_mem_clarkeSubdiff_toLinearMap_eq hUg hgU (ℓ := ℓ₂)
    fun v => by rw [hψ]; exact EReal.coe_le_coe_iff.2 (hℓ₂ v)
  refine ⟨ζ₁, hζ₁, ζ₂, hζ₂, ContinuousLinearMap.ext fun v => ?_⟩
  simpa using LinearMap.congr_fun hsum v

/-- **The scaling rule** (Clarke, Proposition 10.11, p. 199): for `f` Lipschitz near `x` and every
real `c`, `∂(c • f)(x) = c • ∂f(x)`. For `c ≠ 0` no hypothesis on `f` is needed
(`TauCeti.clarkeSubdiff_const_smul_of_ne_zero`); for `c = 0` both sides are `{0}` because `∂f(x)`
is nonempty. -/
theorem clarkeSubdiff_const_smul (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U) (c : ℝ) :
    clarkeSubdiff (c • f) x = c • clarkeSubdiff f x := by
  rcases eq_or_ne c 0 with rfl | hc
  · obtain ⟨K, U, hU, hfU⟩ := hf
    rw [zero_smul_set (clarkeSubdiff_spec hU hfU).1]
    ext ζ
    simp only [mem_clarkeSubdiff_iff, clarkeDirDeriv_const_smul f x _ le_rfl, EReal.coe_zero,
      zero_mul, EReal.coe_nonpos, Set.mem_zero]
    refine ⟨fun h => ContinuousLinearMap.ext fun v => le_antisymm (h v) ?_, fun h v => by simp [h]⟩
    simpa using h (-v)
  · exact clarkeSubdiff_const_smul_of_ne_zero f x hc

/-- **Lebourg's mean value theorem** (Clarke, Theorem 10.17, p. 201), for `f` continuous on the
segment `[x, y]` and Lipschitz near each point of the open segment: some point `z` of the open
segment carries a generalized gradient `ζ` with `f y - f x = ζ (y - x)`. -/
theorem exists_mem_clarkeSubdiff_eq_sub_of_continuousOn {y : E}
    (hc : ContinuousOn f (segment ℝ x y))
    (hl : ∀ z ∈ openSegment ℝ x y, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 z, LipschitzOnWith K f U) :
    ∃ z ∈ openSegment ℝ x y, ∃ ζ ∈ clarkeSubdiff f z, f y - f x = ζ (y - x) := by
  -- `g t = f (x + t • (y - x)) + t (f x - f y)` takes the value `f x` at `0` and at `1`.
  set c := f x - f y
  set ℓ : ℝ →ₗ[ℝ] ℝ := c • LinearMap.id
  have hℓ (t : ℝ) : ℓ t = c * t := by simp [ℓ]
  set g : ℝ → ℝ := fun t => f (x + t • (y - x)) + ℓ t
  have hline : Continuous fun t : ℝ => x + t • (y - x) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hgc : ContinuousOn g (Icc 0 1) := by
    refine (hc.comp hline.continuousOn fun t ht => ?_).add
      ℓ.continuous_of_finiteDimensional.continuousOn
    rw [segment_eq_image']
    exact mem_image_of_mem _ ht
  have hg01 : g 0 = g 1 := by simp [g, hℓ, c]
  obtain ⟨t, ht, hext⟩ := exists_isLocalExtr_Ioo zero_lt_one hgc hg01
  set z := x + t • (y - x)
  have hz : z ∈ openSegment ℝ x y := by
    rw [openSegment_eq_image']
    exact mem_image_of_mem _ ht
  obtain ⟨K, U, hU, hfU⟩ := hl z hz
  have hφ := coe_toReal_clarkeDirDeriv hU hfU
  -- Fermat's rule for `g` at `t` bounds `f°(z; ±(y - x))` below.
  have hferm (s : ℝ) : -(c * s) ≤ (clarkeDirDeriv f z (s • (y - x))).toReal := by
    have h := hext.zero_mem_clarkeSubdiff s
    rw [zero_apply, clarkeDirDeriv_add_linearMap, hℓ] at h
    have h' := h.trans (add_le_add (clarkeDirDeriv_comp_add_smul_le f x (y - x) t s) le_rfl)
    rw [← hφ, ← EReal.coe_add, EReal.coe_le_coe_iff] at h'
    linarith
  -- These bounds place `f y - f x = -c` among the values `ζ (y - x)` of gradients at `z`.
  obtain ⟨ζ, hζ, hζv⟩ := exists_mem_clarkeSubdiff_apply_eq hU hfU (a := f y - f x) (w := y - x)
    (by rw [← hφ, EReal.coe_le_coe_iff]; simpa [c] using hferm 1)
    (by rw [← hφ, EReal.coe_le_coe_iff]; simpa [c] using hferm (-1))
  exact ⟨z, hz, ζ, hζ, hζv.symm⟩

/-- **Lebourg's mean value theorem** (Clarke, Theorem 10.17, p. 201): for `f` Lipschitz on an open
set containing the segment `[x, y]`, some point `z` of the open segment carries a generalized
gradient `ζ` with `f y - f x = ζ (y - x)`. -/
theorem exists_mem_clarkeSubdiff_eq_sub {y : E} (hU : IsOpen U) (hxy : segment ℝ x y ⊆ U)
    (hf : LipschitzOnWith K f U) :
    ∃ z ∈ openSegment ℝ x y, ∃ ζ ∈ clarkeSubdiff f z, f y - f x = ζ (y - x) :=
  exists_mem_clarkeSubdiff_eq_sub_of_continuousOn (hf.continuousOn.mono hxy) fun _ hz =>
    ⟨K, U, hU.mem_nhds (hxy (openSegment_subset_segment ℝ x y hz)), hf⟩

end Lipschitz

end TauCeti
