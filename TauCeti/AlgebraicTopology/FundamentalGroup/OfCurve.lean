/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import TauCeti.Geometry.Manifold.ContMDiff.Curve
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The loop class of a curve between two times

A continuous curve `γ : ℝ → X` passing through `x` at the times `s` and `t` defines a loop at `x`
by its affine reparametrization `τ ↦ γ (s + τ (t - s))`, `τ ∈ [0, 1]`.
`TauCeti.FundamentalGroup.ofCurve` is its class in `π₁(X, x)`, and
`TauCeti.FundamentalGroup.ofCurve_eq_fromPath` is its defining equation, through `Path.ofLine` and
`FundamentalGroup.fromPath`.

Since `ℝ` is simply connected, the affine reparametrization can be replaced by the image under `γ`
of any path of times from `s` to `t` (`TauCeti.FundamentalGroup.ofCurve_eq_fromPath_map`). Hence
the loop class is invariant under every continuous change of time
(`TauCeti.FundamentalGroup.ofCurve_comp`), it is trivial from a time to itself
(`TauCeti.FundamentalGroup.ofCurve_self`), and loop classes over consecutive time intervals
multiply, `[s, u] = [t, u] * [s, t]` in Mathlib's convention `p * q = q.trans p`
(`TauCeti.FundamentalGroup.ofCurve_trans`, `TauCeti.FundamentalGroup.ofCurve_symm`). The loop
class of a concatenation `TauCeti.curveConcat γ₁ γ₂` of two loops resting at `x` near the junction
is the product of their loop classes (`TauCeti.FundamentalGroup.ofCurve_curveConcat`).

This lets statements about curves parametrized by `ℝ`, such as the holonomy of a connection from
time `s` to time `t`, be read on the fundamental group
(`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomy_ofCurve`).
-/

public section

namespace TauCeti.FundamentalGroup

variable {X : Type*} [TopologicalSpace X] {x : X} {γ : ℝ → X}

/-- The **loop class of a curve between two times**: for a continuous curve `γ` with `γ s = x` and
`γ t = x`, the class in `π₁(X, x)` of its affine reparametrization `τ ↦ γ (s + τ (t - s))`,
`τ ∈ [0, 1]`. -/
def ofCurve (hγ : Continuous γ) {s t : ℝ} (hs : γ s = x) (ht : γ t = x) :
    _root_.FundamentalGroup X x :=
  .fromPath (.mk (Path.ofLine (f := fun τ ↦ γ (s + τ * (t - s)))
    (hγ.comp (by fun_prop)).continuousOn (by simpa using hs) (by simpa using ht)))

/-- The loop class of a curve between two times is the class of the restriction to `[0, 1]` of
its affine reparametrization `τ ↦ γ (s + τ (t - s))`. -/
theorem ofCurve_eq_fromPath (hγ : Continuous γ) {s t : ℝ} (hs : γ s = x) (ht : γ t = x) :
    ofCurve hγ hs ht = .fromPath (.mk (Path.ofLine (f := fun τ ↦ γ (s + τ * (t - s)))
      (hγ.comp (by fun_prop)).continuousOn (by simpa using hs) (by simpa using ht))) :=
  (rfl)

/-- **The loop class of a curve through any path of times.** For every path `a` in `ℝ` from `s` to
`t`, the loop class of `γ` between the times `s` and `t` is the class of the image of `a` under
`γ`. -/
theorem ofCurve_eq_fromPath_map (hγ : Continuous γ) {s t : ℝ} (hs : γ s = x) (ht : γ t = x)
    (a : Path s t) :
    ofCurve hγ hs ht = .fromPath (.mk ((a.map hγ).cast hs.symm ht.symm)) := by
  have hseg : Continuous fun τ : ℝ ↦ s + τ * (t - s) := by fun_prop
  let b : Path s t := Path.ofLine hseg.continuousOn (by simp) (by simp)
  have hb : ((b.map hγ).cast hs.symm ht.symm).Homotopic ((a.map hγ).cast hs.symm ht.symm) :=
    ((SimplyConnectedSpace.paths_homotopic b a).map ⟨γ, hγ⟩).pathCast hs.symm ht.symm
  rw [ofCurve_eq_fromPath, ← Path.Homotopic.Quotient.eq.2 hb]
  rfl

/-- The loop class of a curve only depends on its values between the two times. -/
theorem ofCurve_congr (hγ : Continuous γ) {γ' : ℝ → X} (hγ' : Continuous γ') {s t : ℝ}
    (hs : γ s = x) (ht : γ t = x) (h : Set.EqOn γ γ' (Set.uIcc s t)) :
    ofCurve hγ hs ht =
      ofCurve hγ' ((h Set.left_mem_uIcc).symm.trans hs) ((h Set.right_mem_uIcc).symm.trans ht) := by
  rw [ofCurve_eq_fromPath, ofCurve_eq_fromPath]
  congr 2
  ext τ
  obtain ⟨τ, h₀, h₁⟩ := τ
  refine h ?_
  rcases le_total s t with hst | hst
  · exact Set.mem_uIcc_of_le (by nlinarith) (by nlinarith)
  · exact Set.mem_uIcc_of_ge (by nlinarith) (by nlinarith)

/-- **Reparametrization.** For a continuous change of time `φ : ℝ → ℝ`, the loop class of `γ ∘ φ`
between the times `s` and `t` is the loop class of `γ` between the times `φ s` and `φ t`. No
monotonicity of `φ` is needed. -/
theorem ofCurve_comp (hγ : Continuous γ) {φ : ℝ → ℝ} (hφ : Continuous φ) {s t : ℝ}
    (hs : γ (φ s) = x) (ht : γ (φ t) = x) :
    ofCurve (γ := γ ∘ φ) (hγ.comp hφ) hs ht = ofCurve hγ hs ht := by
  have hseg : Continuous fun τ : ℝ ↦ s + τ * (t - s) := by fun_prop
  let b : Path s t := Path.ofLine hseg.continuousOn (by simp) (by simp)
  rw [ofCurve_eq_fromPath_map _ _ _ b, ofCurve_eq_fromPath_map hγ hs ht (b.map hφ), Path.map_map]

/-- The loop class of a curve from a time to itself is trivial. -/
@[simp]
theorem ofCurve_self (hγ : Continuous γ) {s : ℝ} (hs : γ s = x) : ofCurve hγ hs hs = 1 := by
  rw [ofCurve_eq_fromPath_map hγ hs hs (Path.refl s)]
  subst hs
  rfl

/-- **Composition of loop classes.** For a curve through `x` at the times `s`, `t` and `u`, the
loop class between `s` and `u` is the product of the loop classes between `t` and `u` and between
`s` and `t`, in the order `[s, u] = [t, u] * [s, t]` of Mathlib's convention `p * q = q.trans p`. -/
theorem ofCurve_trans (hγ : Continuous γ) {s t u : ℝ} (hs : γ s = x) (ht : γ t = x)
    (hu : γ u = x) : ofCurve hγ hs hu = ofCurve hγ ht hu * ofCurve hγ hs ht := by
  have hseg (a b : ℝ) : Continuous fun τ : ℝ ↦ a + τ * (b - a) := by fun_prop
  let p : Path s t := Path.ofLine (hseg s t).continuousOn (by simp) (by simp)
  let q : Path t u := Path.ofLine (hseg t u).continuousOn (by simp) (by simp)
  rw [ofCurve_eq_fromPath_map hγ hs hu (p.trans q), ofCurve_eq_fromPath_map hγ hs ht p,
    ofCurve_eq_fromPath_map hγ ht hu q, Path.map_trans, Path.cast_trans (hb := ht.symm)]
  rfl

/-- **Reversal.** The loop class of a curve between the times `t` and `s` is the inverse of its
loop class between `s` and `t`. -/
theorem ofCurve_symm (hγ : Continuous γ) {s t : ℝ} (hs : γ s = x) (ht : γ t = x) :
    ofCurve hγ ht hs = (ofCurve hγ hs ht)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← ofCurve_trans, ofCurve_self])

/-- **Concatenation of loops.** Let `γ₁` and `γ₂` be continuous loops at `x` over `[0, 1]`, the
first resting at `x` from time `1` on and the second resting at `x` up to time `0`. The loop class
of their concatenation `TauCeti.curveConcat γ₁ γ₂` between the times `0` and `1` is the product of
their loop classes, in the order `[γ₂] * [γ₁]` of Mathlib's convention `p * q = q.trans p`. -/
theorem ofCurve_curveConcat {γ₁ γ₂ : ℝ → X} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (h₁ : ∀ t, 1 ≤ t → γ₁ t = x) (h₂ : ∀ t ≤ 0, γ₂ t = x) (h₁₀ : γ₁ 0 = x) (h₂₁ : γ₂ 1 = x) :
    ofCurve (hγ₁.curveConcat hγ₂ h₁ h₂) (curveConcat_zero.trans h₁₀) (curveConcat_one.trans h₂₁) =
      ofCurve hγ₂ (h₂ 0 le_rfl) h₂₁ * ofCurve hγ₁ h₁₀ (h₁ 1 le_rfl) := by
  -- The concatenation is `c ∘ ψ`, where `c` runs through `γ₁` up to time `1` and then through
  -- `γ₂`, and `ψ` is a continuous change of time from `0` to `2`, constant on `[1/3, 2/3]`.
  set c : ℝ → X := fun u ↦ if u ≤ 1 then γ₁ u else γ₂ (u - 1) with hcdef
  have hc₁ : ∀ u ≤ 1, c u = γ₁ u := fun u hu ↦ by simp [hcdef, hu]
  have hc₂ : ∀ u, 1 ≤ u → c u = γ₂ (u - 1) := fun u hu ↦ by
    rcases hu.lt_or_eq with hu | rfl
    · simp [hcdef, hu.not_ge]
    · rw [hc₁ 1 le_rfl, h₁ 1 le_rfl, sub_self, h₂ 0 le_rfl]
  have hc : Continuous c := Continuous.if_le hγ₁ (hγ₂.comp (by fun_prop)) continuous_id
    continuous_const fun u hu ↦ by rw [hu, h₁ 1 le_rfl, sub_self, h₂ 0 le_rfl]
  set ψ : ℝ → ℝ := fun τ ↦ max (min (3 * τ) 1) (3 * τ - 1) with hψdef
  have hψ : Continuous ψ := by fun_prop
  have heq : curveConcat γ₁ γ₂ = c ∘ ψ := by
    ext τ
    rcases le_or_gt τ 2⁻¹ with hτ | hτ
    · rw [curveConcat_of_le hτ, Function.comp_apply, hψdef]
      beta_reduce
      rw [max_eq_left (le_min (by linarith) (by linarith)), hc₁ _ (min_le_right _ _)]
      rcases le_total (3 * τ) 1 with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, h₁ _ h, h₁ 1 le_rfl]
    · rw [curveConcat_of_lt hτ, Function.comp_apply, hψdef]
      beta_reduce
      rw [min_eq_right (by linarith), hc₂ _ (le_max_left _ _)]
      rcases le_total (3 * τ - 1) 1 with h | h
      · rw [max_eq_left h, sub_self, h₂ _ (by linarith), h₂ 0 le_rfl]
      · rw [max_eq_right h, sub_sub, show (1 : ℝ) + 1 = 2 by norm_num]
  have hψ₀ : ψ 0 = 0 := by norm_num [hψdef]
  have hψ₁ : ψ 1 = 2 := by norm_num [hψdef]
  have hx₀ : c (ψ 0) = x := by rw [hψ₀, hc₁ 0 zero_le_one, h₁₀]
  have hx₁ : c (ψ 1) = x := by rw [hψ₁, hc₂ 2 one_le_two]; norm_num [h₂₁]
  have hx : c 1 = x := by rw [hc₁ 1 le_rfl, h₁ 1 le_rfl]
  have hconcat : ofCurve (hγ₁.curveConcat hγ₂ h₁ h₂) (curveConcat_zero.trans h₁₀)
      (curveConcat_one.trans h₂₁) = ofCurve (γ := c ∘ ψ) (hc.comp hψ) hx₀ hx₁ := by
    congr
  rw [hconcat, ofCurve_comp hc hψ hx₀ hx₁, ofCurve_trans hc hx₀ hx hx₁]
  congr 1
  · -- The second factor: `c` between `1` and `2` is `γ₂` between `0` and `1`, shifted.
    have hshift : ofCurve hc hx hx₁ = ofCurve (γ := c ∘ (· + 1)) (s := 0) (t := 1)
        (hc.comp (by fun_prop)) (show c (0 + 1) = x by rw [zero_add]; exact hx)
        (show c (1 + 1) = x by rw [one_add_one_eq_two, ← hψ₁]; exact hx₁) := by
      rw [ofCurve_comp hc (φ := (· + 1)) (by fun_prop)]
      congr 1
      · norm_num
      · rw [hψ₁]; norm_num
    rw [hshift, ofCurve_congr _ hγ₂ _ _ fun u hu ↦ ?_]
    rw [Set.uIcc_of_le zero_le_one] at hu
    rw [Function.comp_apply, hc₂ _ (by linarith [hu.1]), add_sub_cancel_right]
  · -- The first factor: `c` between `0` and `1` is `γ₁`.
    have hstart : ofCurve hc hx₀ hx = ofCurve hc (s := 0) (by rw [hc₁ 0 zero_le_one, h₁₀]) hx := by
      congr 1
    rw [hstart, ofCurve_congr _ hγ₁ _ _ fun u hu ↦ ?_]
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact hc₁ u hu.2

end TauCeti.FundamentalGroup
