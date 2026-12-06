/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Clarke.Basic
import Mathlib.Topology.Order.Rolle
import TauCeti.Analysis.Convex.Cone.Extension

/-!
# Fermat's rule, the sum rule and Lebourg's mean value theorem for Clarke's gradient

This file proves the basic calculus rules for Clarke's generalized gradient `∂f(x)`
(`TauCeti.clarkeSubdiff`), following F. Clarke, *Functional Analysis, Calculus of Variations and
Optimal Control*, GTM 264, Springer 2013, §10.1.

* **Fermat's rule** (Clarke, Exercise 10.7(a), p. 197): at a local minimum or a local maximum of
  `f`, `0 ∈ ∂f(x)`. No Lipschitz hypothesis is needed.
* **The sum rule** (Clarke, Theorem 10.13, p. 200): for `f`, `g` Lipschitz near `x`,
  `∂(f + g)(x) ⊆ ∂f(x) + ∂g(x)`.
* **Lebourg's mean value theorem** (Clarke, Theorem 10.17, p. 201): if `f` is continuous on the
  segment `[x, y]` and Lipschitz near each point of the open segment, then
  `f y - f x = ζ (y - x)` for some `ζ ∈ ∂f(z)` at a point `z` of the open segment.

Along the way we record that adding a linear function `ℓ` shifts `f°(x; v)` by `ℓ v`, that the
restriction of `f` to a line has generalized directional derivatives bounded by those of `f`, and,
for `f` Lipschitz near `x`, that every linear functional bounded above by `f°(x; ·)` is a
generalized gradient and that the values `ζ w` over `ζ ∈ ∂f(x)` fill the interval
`[-f°(x; -w), f°(x; w)]`.

The sum rule compares support functions: a functional below `(f + g)°(x; ·) ≤ f°(x; ·) + g°(x; ·)`
is split by the Hahn–Banach theorem (`TauCeti.exists_linearMap_le_sublinear_add_eq`). Lebourg's
theorem applies Fermat's rule to `t ↦ f (x + t • (y - x)) + t (f x - f y)`, which takes equal
values at `0` and `1` and so has an interior extremum.

## Main results

* `TauCeti.clarkeDirDeriv_add_linearMap`, `TauCeti.clarkeDirDeriv_comp_add_smul_le`,
  `TauCeti.clarkeDirDeriv_add_le_add`: generalized directional derivatives of `f + ℓ`, of the
  restriction of `f` to a line, and of a sum;
* `IsLocalMin.zero_mem_clarkeSubdiff`, `IsLocalMax.zero_mem_clarkeSubdiff`,
  `IsLocalExtr.zero_mem_clarkeSubdiff`: Fermat's rule;
* `TauCeti.exists_mem_clarkeSubdiff_toLinearMap_eq`: linear minorants of `f°(x; ·)` are generalized
  gradients;
* `TauCeti.exists_mem_clarkeSubdiff_apply_eq`: the values of generalized gradients at `w` fill
  `[-f°(x; -w), f°(x; w)]`;
* `TauCeti.clarkeSubdiff_add_subset`: the sum rule;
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
  set u : E × ℝ → EReal := fun p => (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal)
  have key : (fun p : E × ℝ =>
      ((((f (p.1 + p.2 • v) + ℓ (p.1 + p.2 • v)) - (f p.1 + ℓ p.1)) / p.2 : ℝ) : EReal)) =ᶠ[
        𝓝 x ×ˢ 𝓝[>] (0 : ℝ)] u + fun _ => ((ℓ v : ℝ) : EReal) := by
    filter_upwards [tendsto_snd.eventually (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))]
      with p (hp : 0 < p.2)
    simp only [u, Pi.add_apply, ← EReal.coe_add, map_add, map_smul, smul_eq_mul]
    congr 1
    field_simp
    ring
  rw [clarkeDirDeriv, limsup_congr key]
  refine le_antisymm (EReal.limsup_add_le (u := u) (v := fun _ => ((ℓ v : ℝ) : EReal))
    (f := 𝓝 x ×ˢ 𝓝[>] (0 : ℝ))
    (.inr (by rw [limsup_const]; exact EReal.coe_ne_top _))
    (.inr (by rw [limsup_const]; exact EReal.coe_ne_bot _)) |>.trans_eq
      (by rw [limsup_const, clarkeDirDeriv_def])) ?_
  calc clarkeDirDeriv f x v + ((ℓ v : ℝ) : EReal)
      = limsup u (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) +
          liminf (fun _ => ((ℓ v : ℝ) : EReal)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) := by
        rw [liminf_const, clarkeDirDeriv_def]
    _ ≤ _ := EReal.le_limsup_add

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
  have h₁ := coe_toReal_clarkeDirDeriv hU hf v
  have key : (fun p : E × ℝ => ((((f + g) (p.1 + p.2 • v) - (f + g) p.1) / p.2 : ℝ) : EReal)) =
      (fun p : E × ℝ => (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal)) +
        fun p : E × ℝ => (((g (p.1 + p.2 • v) - g p.1) / p.2 : ℝ) : EReal) := by
    funext p
    simp only [Pi.add_apply, ← EReal.coe_add]
    congr 1
    ring
  rw [clarkeDirDeriv, key]
  exact EReal.limsup_add_le (.inl (by rw [← clarkeDirDeriv_def, ← h₁]; exact EReal.coe_ne_bot _))
    (.inl (by rw [← clarkeDirDeriv_def, ← h₁]; exact EReal.coe_ne_top _))

/-- For `f` Lipschitz of rank `K` on a neighbourhood of `x`, every linear functional bounded above
by `f°(x; ·)` is continuous, hence a generalized gradient. -/
theorem exists_mem_clarkeSubdiff_toLinearMap_eq (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    {ℓ : E →ₗ[ℝ] ℝ} (hℓ : ∀ v, ((ℓ v : ℝ) : EReal) ≤ clarkeDirDeriv f x v) :
    ∃ ζ ∈ clarkeSubdiff f x, (ζ : E →ₗ[ℝ] ℝ) = ℓ := by
  have hle (v : E) : ℓ v ≤ K * ‖v‖ :=
    EReal.coe_le_coe_iff.1 ((hℓ v).trans (clarkeDirDeriv_le_mul_norm hU hf v))
  have hbound (v : E) : ‖ℓ v‖ ≤ K * ‖v‖ := by
    have h := hle (-v)
    rw [map_neg, norm_neg] at h
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hle v]
  exact ⟨ℓ.mkContinuous K hbound, fun v => by simpa using hℓ v, by ext; simp⟩

/-- For `f` Lipschitz near `x`, every value between `-f°(x; -w)` and `f°(x; w)` is the value at `w`
of some generalized gradient: the values `ζ w` over `ζ ∈ ∂f(x)` form the whole interval
`[-f°(x; -w), f°(x; w)]`. -/
theorem exists_mem_clarkeSubdiff_apply_eq (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) {w : E}
    {a : ℝ} (ha : ((a : ℝ) : EReal) ≤ clarkeDirDeriv f x w)
    (ha' : ((-a : ℝ) : EReal) ≤ clarkeDirDeriv f x (-w)) :
    ∃ ζ ∈ clarkeSubdiff f x, ζ w = a := by
  obtain ⟨ζ₁, hζ₁, hζ₁w⟩ := exists_mem_clarkeSubdiff_coe_apply_eq hU hf w
  obtain ⟨ζ₂, hζ₂, hζ₂w⟩ := exists_mem_clarkeSubdiff_coe_apply_eq hU hf (-w)
  rw [← hζ₁w, EReal.coe_le_coe_iff] at ha
  rw [← hζ₂w, EReal.coe_le_coe_iff, map_neg] at ha'
  have hconv := ((convex_clarkeSubdiff f x).is_linear_image (f := fun ζ : StrongDual ℝ E => ζ w)
    ⟨fun ζ η => add_apply ζ η w, fun c ζ => by simp⟩).ordConnected
  have hmem : a ∈ Icc (ζ₂ w) (ζ₁ w) := ⟨by linarith, ha⟩
  obtain ⟨ζ, hζ, hζw⟩ := hconv.out (mem_image_of_mem _ hζ₂) (mem_image_of_mem _ hζ₁) hmem
  exact ⟨ζ, hζ, hζw⟩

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
  -- Fermat's rule for `g` at `t` bounds `f°(z; ±(y - x))` below.
  have hferm (s : ℝ) : (0 : EReal) ≤ clarkeDirDeriv f z (s • (y - x)) + ((c * s : ℝ) : EReal) := by
    have h := hext.zero_mem_clarkeSubdiff s
    rw [zero_apply, clarkeDirDeriv_add_linearMap, hℓ] at h
    exact h.trans (add_le_add (clarkeDirDeriv_comp_add_smul_le f x (y - x) t s) le_rfl)
  -- These bounds place `f y - f x = -c` among the values `ζ (y - x)` of gradients at `z`.
  have hφ := coe_toReal_clarkeDirDeriv hU hfU
  obtain ⟨ζ, hζ, hζv⟩ := exists_mem_clarkeSubdiff_apply_eq hU hfU (a := f y - f x) (w := y - x)
    (by
      have h := hferm 1
      rw [one_smul, mul_one, ← hφ, ← EReal.coe_add, EReal.coe_nonneg] at h
      rw [← hφ, EReal.coe_le_coe_iff]
      linarith)
    (by
      have h := hferm (-1)
      rw [neg_one_smul, mul_neg_one, ← hφ, ← EReal.coe_add, EReal.coe_nonneg] at h
      rw [← hφ, EReal.coe_le_coe_iff]
      linarith)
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
