/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Geometry.Manifold.ContMDiff.Curve
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Topology.Homotopy.Path
import TauCeti.Topology.Path.Basic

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

In a continuous family of curves through `x` at both times, the loop class is constant on each path
component of the parameter space (`TauCeti.FundamentalGroup.ofCurve_eq_of_continuous_uncurry`). The
loop class does not change when a loop inside the curve is exchanged for another one of the same
class (`TauCeti.FundamentalGroup.ofCurve_eq_of_eqOn`). In particular, running along a path, around a
null-homotopic loop at its end and back along the path gives a null-homotopic loop
(`TauCeti.FundamentalGroup.ofCurve_curveConcat_curveConcat_comp_one_sub_eq_one`).

For a covering of `X`, the monodromy of the loop class of `γ` takes the value at time `s` of a lift
of `γ` to its value at time `t` (`IsCoveringMap.coe_monodromyPerm_ofCurve`).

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

/-- **Homotopy invariance.** Let `Ψ u` be a continuous family of curves, with parameters `u` in a
topological space, which all pass through `x` at the times `s` and `t`. If `u` and `v` are joined by
a path of parameters, then `Ψ u` and `Ψ v` have the same loop class between `s` and `t`. -/
theorem ofCurve_eq_of_continuous_uncurry {Y : Type*} [TopologicalSpace Y] {Ψ : Y → ℝ → X}
    (hΨ : Continuous fun z : Y × ℝ ↦ Ψ z.1 z.2) {s t : ℝ} (hs : ∀ u, Ψ u s = x)
    (ht : ∀ u, Ψ u t = x) {u v : Y} (huv : Joined u v) :
    ofCurve (hΨ.comp (.prodMk_right u)) (hs u) (ht u) =
      ofCurve (hΨ.comp (.prodMk_right v)) (hs v) (ht v) := by
  rw [ofCurve_eq_fromPath, ofCurve_eq_fromPath]
  let p := huv.somePath
  refine congrArg _ (Path.Homotopic.Quotient.eq.2 (Path.homotopic_of_continuous_square
    (fun z ↦ Ψ (p z.1) (s + z.2 * (t - s))) ?_ (fun τ ↦ ?_) (fun τ ↦ ?_) (fun r ↦ ?_) fun r ↦ ?_))
  · exact hΨ.comp ((p.continuous.comp continuous_fst).prodMk (by fun_prop))
  · simp [Path.ofLine]
  · simp [Path.ofLine]
  · simp [hs]
  · simp [ht]

/-- **Exchanging a loop inside a curve.** Let `γ` and `γ'` agree between the times `s` and `a` and
between the times `b` and `t`, where all four are at `x`, `y`, `y`, `x`. If the two curves have the
same loop class at `y` between `a` and `b`, they have the same loop class at `x` between `s` and
`t`. -/
theorem ofCurve_eq_of_eqOn (hγ : Continuous γ) {γ' : ℝ → X} (hγ' : Continuous γ') {y : X}
    {s a b t : ℝ} (hs : γ s = x) (ha : γ a = y) (hb : γ b = y) (ht : γ t = x)
    (h₁ : Set.EqOn γ γ' (Set.uIcc s a)) (h₂ : Set.EqOn γ γ' (Set.uIcc b t))
    (h : ofCurve hγ ha hb = ofCurve hγ' ((h₁ Set.right_mem_uIcc).symm.trans ha)
      ((h₂ Set.left_mem_uIcc).symm.trans hb)) :
    ofCurve hγ hs ht = ofCurve hγ' ((h₁ Set.left_mem_uIcc).symm.trans hs)
      ((h₂ Set.right_mem_uIcc).symm.trans ht) := by
  have hseg (c d : ℝ) : Continuous fun τ : ℝ ↦ c + τ * (d - c) := by fun_prop
  let p (c d : ℝ) : Path c d := Path.ofLine (hseg c d).continuousOn (by simp) (by simp)
  have hp (c d : ℝ) (τ : unitInterval) : p c d τ ∈ Set.uIcc c d := by
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨τ, τ.property, by simp [p, Path.ofLine]⟩
  have hp₁ : ((p s a).map hγ).cast hs.symm ha.symm = ((p s a).map hγ').cast
      ((h₁ Set.left_mem_uIcc).symm.trans hs).symm ((h₁ Set.right_mem_uIcc).symm.trans ha).symm := by
    ext τ
    exact h₁ (hp s a τ)
  have hp₂ : ((p b t).map hγ).cast hb.symm ht.symm = ((p b t).map hγ').cast
      ((h₂ Set.left_mem_uIcc).symm.trans hb).symm ((h₂ Set.right_mem_uIcc).symm.trans ht).symm := by
    ext τ
    exact h₂ (hp b t τ)
  rw [ofCurve_eq_fromPath_map hγ ha hb (p a b), ofCurve_eq_fromPath_map hγ' _ _ (p a b)] at h
  have h' : Path.Homotopic.Quotient.mk (((p a b).map hγ).cast ha.symm hb.symm) =
      Path.Homotopic.Quotient.mk (((p a b).map hγ').cast
        ((h₁ Set.right_mem_uIcc).symm.trans ha).symm ((h₂ Set.left_mem_uIcc).symm.trans hb).symm) :=
    congrArg _root_.FundamentalGroup.toPath h
  rw [ofCurve_eq_fromPath_map hγ hs ht ((p s a).trans ((p a b).trans (p b t))),
    ofCurve_eq_fromPath_map hγ' _ _ ((p s a).trans ((p a b).trans (p b t)))]
  simp only [Path.map_trans, Path.cast_trans (hb := ha.symm), Path.cast_trans (hb := hb.symm),
    Path.cast_trans (hb := ((h₁ Set.right_mem_uIcc).symm.trans ha).symm),
    Path.cast_trans (hb := ((h₂ Set.left_mem_uIcc).symm.trans hb).symm),
    Path.Homotopic.Quotient.mk_trans, hp₁, hp₂, h']

/-- The loop class of a curve which rests at `x` between two times is trivial. -/
theorem ofCurve_eq_one_of_forall_mem_uIcc (hγ : Continuous γ) {s t : ℝ}
    (h : ∀ τ ∈ Set.uIcc s t, γ τ = x) :
    ofCurve hγ (h s Set.left_mem_uIcc) (h t Set.right_mem_uIcc) = 1 := by
  refine (ofCurve_congr hγ (γ' := (fun _ ↦ x) ∘ fun _ : ℝ ↦ (0 : ℝ)) continuous_const
    (h s Set.left_mem_uIcc) (h t Set.right_mem_uIcc) h).trans ?_
  exact (ofCurve_comp (γ := fun _ ↦ x) (φ := fun _ ↦ 0) continuous_const continuous_const rfl
    rfl).trans (ofCurve_self _ _)

/-- **Conjugating a null-homotopic loop.** Let `σ` run from `x` to `y` over `[0, 1]`, resting at `y`
from time `1` on, and let `δ` be a null-homotopic loop at `y` over `[0, 1]`, resting at `y` outside
`[0, 1]`. Then the loop at `x` which runs along `σ`, along `δ` and back along `σ` is
null-homotopic. -/
theorem ofCurve_curveConcat_curveConcat_comp_one_sub_eq_one {σ δ : ℝ → X} {y : X}
    (hσ : Continuous σ) (hδ : Continuous δ) (hσ₀ : σ 0 = x) (hσ₁ : ∀ t, 1 ≤ t → σ t = y)
    (hδ₀ : ∀ t ≤ 0, δ t = y) (hδ₁ : ∀ t, 1 ≤ t → δ t = y)
    (h : ofCurve hδ (hδ₀ 0 le_rfl) (hδ₁ 1 le_rfl) = 1) :
    ofCurve (γ := curveConcat (curveConcat σ δ) fun t ↦ σ (1 - t)) (s := 0) (t := 1) (x := x)
      ((hσ.curveConcat hδ hσ₁ hδ₀).curveConcat (hσ.comp (continuous_const.sub continuous_id))
        (fun _ ↦ curveConcat_eq_of_one_le hδ₁) fun _ ht ↦ hσ₁ _ (by simpa using ht))
      (curveConcat_zero.trans (curveConcat_zero.trans hσ₀))
      (curveConcat_one.trans (by simpa using hσ₀)) = 1 := by
  have hεδ {t : ℝ} (ht : t ∈ Set.Icc (1 / 9) (1 / 2)) :=
    curveConcat_curveConcat_comp_one_sub_apply hσ₁ hδ₀ ht
  -- Without `δ` the curve is `σ` after a change of time which returns to `0`.
  have hφ : Continuous fun t : ℝ ↦ min (9 * t) (3 - 3 * t) := by fun_prop
  have hφ₀ : σ (min (9 * 0) (3 - 3 * 0)) = x := by simpa using hσ₀
  have hφ₁ : σ (min (9 * 1) (3 - 3 * 1)) = x := by norm_num [hσ₀]
  have hrest (t : ℝ) (ht : t ∈ Set.Icc (1 / 9) (1 / 2)) : σ (min (9 * t) (3 - 3 * t)) = y :=
    hσ₁ _ (le_min (by linarith [ht.1]) (by linarith [ht.2]))
  have h19 : (1 / 9 : ℝ) ∈ Set.Icc (1 / 9 : ℝ) (1 / 2) := by norm_num
  have h13 : (1 / 3 : ℝ) ∈ Set.Icc (1 / 9 : ℝ) (1 / 2) := by norm_num
  have hsub : Set.uIcc (1 / 9 : ℝ) (1 / 3) ⊆ Set.Icc (1 / 9) (1 / 2) :=
    Set.uIcc_subset_Icc h19 h13
  have ha : curveConcat (curveConcat σ δ) (fun t ↦ σ (1 - t)) (1 / 9) = y := by
    rw [hεδ h19, hδ₀ _ (by norm_num)]
  have hb : curveConcat (curveConcat σ δ) (fun t ↦ σ (1 - t)) (1 / 3) = y := by
    rw [hεδ h13, hδ₁ _ (by norm_num)]
  refine (ofCurve_eq_of_eqOn _ (γ' := σ ∘ fun t ↦ min (9 * t) (3 - 3 * t)) (hσ.comp hφ)
    _ ha hb _ (fun t ht ↦ ?_) (fun t ht ↦ ?_) ?_).trans
      ((ofCurve_comp hσ hφ hφ₀ hφ₁).trans ?_)
  · rw [Set.uIcc_of_le (by norm_num)] at ht
    rw [curveConcat_of_le (by linarith [ht.2]), curveConcat_of_le (by linarith [ht.2]),
      Function.comp_apply, min_eq_left (by linarith [ht.2])]
    congr 1
    ring
  · rw [Set.uIcc_of_le (by norm_num)] at ht
    rcases le_or_gt t 2⁻¹ with h' | h'
    · rw [hεδ ⟨by linarith [ht.1], by linarith⟩, Function.comp_apply,
        hrest t ⟨by linarith [ht.1], by linarith⟩, hδ₁ _ (le_max_of_le_left (by linarith [ht.1]))]
    · rw [curveConcat_of_lt h', Function.comp_apply, min_eq_right (by linarith)]
      congr 1
      ring
  · have hψ : Continuous fun t : ℝ ↦ max (9 * t - 2) 0 := by fun_prop
    rw [ofCurve_eq_one_of_forall_mem_uIcc (hσ.comp hφ) fun t ht ↦ hrest t (hsub ht)]
    refine (ofCurve_congr _ (hδ.comp hψ) ha hb fun t ht ↦ hεδ (hsub ht)).trans
      ((ofCurve_comp hδ hψ _ _).trans (Eq.trans ?_ h))
    congr 1 <;> norm_num
  · refine Eq.trans ?_ (ofCurve_self hσ hσ₀)
    congr 1 <;> norm_num

/-- **Monodromy of a loop class from an explicit lift.** Let `p` be a covering of `X` and let `Γ` be
a continuous curve which lifts `γ` between the times `s` and `t`. The monodromy of the loop class of
`γ` between these times takes the value of `Γ` at time `s` to its value at time `t`. -/
theorem _root_.IsCoveringMap.coe_monodromyPerm_ofCurve {E : Type*} [TopologicalSpace E] {p : E → X}
    (hp : IsCoveringMap p) (hγ : Continuous γ) {s t : ℝ} (hs : γ s = x) (ht : γ t = x) {Γ : ℝ → E}
    (hΓ : Continuous Γ)
    (hproj : ∀ u : unitInterval, p (Γ (s + u * (t - s))) = γ (s + u * (t - s)))
    {e : p ⁻¹' {x}} (he : Γ s = e) :
    (hp.monodromyPerm x (ofCurve hγ hs ht) e : E) = Γ t := by
  let Γ' : C(unitInterval, E) := ⟨fun u ↦ Γ (s + u * (t - s)), hΓ.comp (by fun_prop)⟩
  rw [IsCoveringMap.coe_monodromyPerm, ofCurve_eq_fromPath]
  refine (hp.monodromy_eq_apply_one (Γ := Γ') (funext fun u ↦ ?_) (by simpa [Γ'] using he)).trans
    (by simp [Γ'])
  simpa only [Γ', Function.comp_apply, ContinuousMap.coe_mk, Path.ofLine_apply] using hproj u

end TauCeti.FundamentalGroup
