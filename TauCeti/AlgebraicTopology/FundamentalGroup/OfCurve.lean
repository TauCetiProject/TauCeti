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
  have hline : Path.ofLine (f := fun τ ↦ γ (s + τ * (t - s))) (hγ.comp hseg).continuousOn
      (by simpa using hs) (by simpa using ht) = (b.map hγ).cast hs.symm ht.symm := by
    ext τ
    simp [b, Path.ofLine]
  rw [ofCurve_eq_fromPath, ← Path.Homotopic.Quotient.eq.2 hb, hline]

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
  subst hs
  have hrefl : ((Path.refl s).map hγ).cast rfl rfl = Path.refl (γ s) := by
    ext τ
    simp
  rw [ofCurve_eq_fromPath_map hγ rfl rfl (Path.refl s), hrefl, Path.Homotopic.Quotient.mk_refl,
    _root_.FundamentalGroup.one_def]

/-- **Composition of loop classes.** For a curve through `x` at the times `s`, `t` and `u`, the
loop class between `s` and `u` is the product of the loop classes between `t` and `u` and between
`s` and `t`, in the order `[s, u] = [t, u] * [s, t]` of Mathlib's convention `p * q = q.trans p`. -/
theorem ofCurve_trans (hγ : Continuous γ) {s t u : ℝ} (hs : γ s = x) (ht : γ t = x)
    (hu : γ u = x) : ofCurve hγ hs hu = ofCurve hγ ht hu * ofCurve hγ hs ht := by
  have hseg (a b : ℝ) : Continuous fun τ : ℝ ↦ a + τ * (b - a) := by fun_prop
  let p : Path s t := Path.ofLine (hseg s t).continuousOn (by simp) (by simp)
  let q : Path t u := Path.ofLine (hseg t u).continuousOn (by simp) (by simp)
  rw [ofCurve_eq_fromPath_map hγ hs hu (p.trans q), ofCurve_eq_fromPath_map hγ hs ht p,
    ofCurve_eq_fromPath_map hγ ht hu q, Path.map_trans, Path.cast_trans (hb := ht.symm),
    Path.Homotopic.Quotient.mk_trans, _root_.FundamentalGroup.mul_def]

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
  have hδ := hγ₁.curveConcat hγ₂ h₁ h₂
  have hx : curveConcat γ₁ γ₂ (1 / 2) = x := curveConcat_eq_of_mem_Icc h₁ h₂ (by norm_num)
  rw [ofCurve_trans hδ (curveConcat_zero.trans h₁₀) hx (curveConcat_one.trans h₂₁)]
  congr 1
  · -- On `[1/2, 1]` the concatenation is `γ₂` after the change of time `τ ↦ max (3 τ - 2) 0`.
    have h : Set.EqOn (curveConcat γ₁ γ₂) (γ₂ ∘ fun τ ↦ max (3 * τ - 2) 0)
        (Set.uIcc (1 / 2) 1) := fun τ hτ ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hτ
      rw [eqOn_curveConcat_right h₁ h₂ (Set.mem_Ioi.2 (by linarith [hτ.1])), Function.comp_apply]
      beta_reduce
      rcases le_total (3 * τ - 2) 0 with h | h
      · rw [max_eq_right h, h₂ _ h, h₂ 0 le_rfl]
      · rw [max_eq_left h]
    have hφ : Continuous fun τ : ℝ ↦ max (3 * τ - 2) 0 := by fun_prop
    refine (ofCurve_congr hδ (hγ₂.comp hφ) _ _ h).trans ((ofCurve_comp hγ₂ hφ _ _).trans ?_)
    congr 1 <;> norm_num
  · -- On `[0, 1/2]` the concatenation is `γ₁` after the change of time `τ ↦ min (3 τ) 1`.
    have h : Set.EqOn (curveConcat γ₁ γ₂) (γ₁ ∘ fun τ ↦ min (3 * τ) 1)
        (Set.uIcc 0 (1 / 2)) := fun τ hτ ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hτ
      rw [eqOn_curveConcat_left h₁ h₂ (Set.mem_Iio.2 (by linarith [hτ.2])), Function.comp_apply]
      beta_reduce
      rcases le_total (3 * τ) 1 with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, h₁ _ h, h₁ 1 le_rfl]
    have hφ : Continuous fun τ : ℝ ↦ min (3 * τ) 1 := by fun_prop
    refine (ofCurve_congr hδ (hγ₁.comp hφ) _ _ h).trans ((ofCurve_comp hγ₁ hφ _ _).trans ?_)
    congr 1 <;> norm_num

end TauCeti.FundamentalGroup
