/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Path
public import TauCeti.Geometry.Manifold.ThinPath.Map
public import TauCeti.Geometry.Manifold.ThinPath.Sitting
import TauCeti.Geometry.Manifold.ContMDiff.LineMap
import TauCeti.Geometry.Manifold.ThinPath.Concat
import TauCeti.Topology.Homotopy.ConcatProjIcc
import TauCeti.Topology.Homotopy.Homotopic.Rel
import TauCeti.Topology.Homotopy.TimeReparam
import TauCeti.Topology.UnitInterval.Half
import TauCeti.Topology.UnitInterval.ProjIcc

/-!
# Thin homotopies of smooth paths

Two smooth paths with sitting instants and the same ends are *thinly homotopic*
(`TauCeti.SittingPath.ThinHomotopic`) if they are joined by a smooth homotopy with fixed ends whose
differential has rank at most one everywhere. The homotopies used here rest near all four sides of
the square (`TauCeti.IsThinHomotopy`), so Mathlib's operations on homotopies of paths, which run
through their arguments at double speed, preserve them. Requiring this does not change the relation:
any smooth homotopy with fixed ends and rank at most one will do
(`TauCeti.SittingPath.thinHomotopic_iff_exists_isThinMap`).

Let two paths run along the same curve `δ`, as `δ ∘ φ` and `δ ∘ ψ` with smooth parameter maps `φ`
and `ψ`, where `δ` is smooth at all parameters between `φ t` and `ψ t`. Then the straight-line
homotopy from `φ` to `ψ` gives a homotopy which factors through `δ` and is therefore thin. It has
fixed ends, and rests there, if for every time `t` near `0` or near `1` the curve `δ` is constant
between `φ t` and `ψ t`; then the two paths are thinly homotopic
(`TauCeti.SittingPath.ThinHomotopic.of_comp`). This condition at the ends is needed: a constant loop
and a loop running once around the circle both run along the same smooth curve. This one
construction gives invariance under smooth reparametrizations, which may pause and backtrack
(`TauCeti.SittingPath.ThinHomotopic.reparam`), and the unit, inverse and associativity laws of
concatenation.

## Main definitions

* `TauCeti.IsThinHomotopy I F`: the homotopy `F` of paths is thin and rests near the four sides of
  the square.
* `TauCeti.SittingPath.ThinHomotopic γ₀ γ₁`: thin homotopy of paths with sitting instants.
* `TauCeti.SittingPath.thinSetoid I x y`: thin homotopy as a setoid on the paths with sitting
  instants from `x` to `y`.

## Main results

* `TauCeti.SittingPath.ThinHomotopic.equivalence`: thin homotopy is an equivalence relation.
* `TauCeti.SittingPath.ThinHomotopic.hcomp`, `TauCeti.SittingPath.ThinHomotopic.symm₂`: it is
  compatible with concatenation and reversal.
* `TauCeti.SittingPath.ThinHomotopic.refl_trans`, `TauCeti.SittingPath.ThinHomotopic.trans_refl`,
  `TauCeti.SittingPath.ThinHomotopic.trans_symm`, `TauCeti.SittingPath.ThinHomotopic.symm_trans`,
  `TauCeti.SittingPath.ThinHomotopic.trans_assoc`: the groupoid laws up to thin homotopy.
* `TauCeti.SittingPath.ThinHomotopic.homotopic`: thinly homotopic paths are homotopic.

## References

* U. Schreiber and K. Waldorf, [*Parallel transport and functors*](https://arxiv.org/abs/0705.0452),
  J. Homotopy Relat. Struct. 4 (2009), Definition 2.2 and Lemma 2.3.
-/

public section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {x y z : M}

/-! ### Thin homotopies -/

variable (I) in
/-- A homotopy of paths with fixed ends is a **thin homotopy** if it is smooth, its differential has
rank at most one everywhere, and it rests near the four sides of the square: near the two sides
where the time of the paths is `0` or `1` it is constant, and near the two sides where the time of
the homotopy is `0` or `1` it is the first or the second path. -/
structure IsThinHomotopy {p q : Path x y} (F : p.Homotopy q) : Prop where
  /-- A thin homotopy is smooth, with differential of rank at most one. -/
  isThinMap : IsThinMap ((𝓡∂ 1).prod (𝓡∂ 1)) I F
  /-- The paths of a thin homotopy have a common sitting instant at their source. -/
  eventually_eq_source : ∀ᶠ t in 𝓝 0, ∀ s, F (s, t) = x
  /-- The paths of a thin homotopy have a common sitting instant at their target. -/
  eventually_eq_target : ∀ᶠ t in 𝓝 1, ∀ s, F (s, t) = y
  /-- A thin homotopy rests at the first path near time `0`. -/
  eventually_eq_left : ∀ᶠ s in 𝓝 0, ∀ t, F (s, t) = p t
  /-- A thin homotopy rests at the second path near time `1`. -/
  eventually_eq_right : ∀ᶠ s in 𝓝 1, ∀ t, F (s, t) = q t

namespace IsThinHomotopy

/-- The constant homotopy of a path with sitting instants is thin. -/
protected theorem refl (γ : SittingPath I x y) :
    IsThinHomotopy I (Path.Homotopy.refl γ.toPath) where
  isThinMap := by
    rw [funext (Path.Homotopy.refl_apply γ.toPath)]
    exact (γ.contMDiff.isThinMap_of_finrank_le_one (by simp)).comp_contMDiff contMDiff_snd
  eventually_eq_source := γ.eventually_eq_source.mono fun _ h _ ↦
    (Path.Homotopy.refl_apply _ _).trans h
  eventually_eq_target := γ.eventually_eq_target.mono fun _ h _ ↦
    (Path.Homotopy.refl_apply _ _).trans h
  eventually_eq_left := .of_forall fun _ _ ↦ Path.Homotopy.refl_apply _ _
  eventually_eq_right := .of_forall fun _ _ ↦ Path.Homotopy.refl_apply _ _

variable {p q r : Path x y} {p' q' : Path y z} {F : p.Homotopy q}

/-- The reversed homotopy of a thin homotopy is thin. -/
protected theorem symm (hF : IsThinHomotopy I F) : IsThinHomotopy I F.symm where
  isThinMap := by
    rw [funext (Path.Homotopy.symm_apply F)]
    exact hF.isThinMap.comp_contMDiff
      (f := fun s : unitInterval × unitInterval ↦ (unitInterval.symm s.1, s.2))
      ((unitInterval.contMDiff_symm.comp contMDiff_fst).prodMk contMDiff_snd)
  eventually_eq_source := by
    filter_upwards [hF.eventually_eq_source] with t h s
    rw [Path.Homotopy.symm_apply, h]
  eventually_eq_target := by
    filter_upwards [hF.eventually_eq_target] with t h s
    rw [Path.Homotopy.symm_apply, h]
  eventually_eq_left := by
    filter_upwards [(unitInterval.continuous_symm.tendsto' 0 1 unitInterval.symm_zero).eventually
      hF.eventually_eq_right] with s h t
    rw [Path.Homotopy.symm_apply, h]
  eventually_eq_right := by
    filter_upwards [(unitInterval.continuous_symm.tendsto' 1 0 unitInterval.symm_one).eventually
      hF.eventually_eq_left] with s h t
    rw [Path.Homotopy.symm_apply, h]

/-- Reversing all paths of a thin homotopy gives a thin homotopy. -/
protected theorem symm₂ (hF : IsThinHomotopy I F) : IsThinHomotopy I F.symm₂ where
  isThinMap := by
    rw [funext (Path.Homotopy.symm₂_apply F)]
    exact hF.isThinMap.comp_contMDiff
      (f := fun s : unitInterval × unitInterval ↦ (s.1, unitInterval.symm s.2))
      (contMDiff_fst.prodMk (unitInterval.contMDiff_symm.comp contMDiff_snd))
  eventually_eq_source := by
    filter_upwards [(unitInterval.continuous_symm.tendsto' 0 1 unitInterval.symm_zero).eventually
      hF.eventually_eq_target] with t h s
    rw [Path.Homotopy.symm₂_apply, h]
  eventually_eq_target := by
    filter_upwards [(unitInterval.continuous_symm.tendsto' 1 0 unitInterval.symm_one).eventually
      hF.eventually_eq_source] with t h s
    rw [Path.Homotopy.symm₂_apply, h]
  eventually_eq_left := by
    filter_upwards [hF.eventually_eq_left] with s h t
    rw [Path.Homotopy.symm₂_apply, h, Path.symm_apply, Function.comp_apply]
  eventually_eq_right := by
    filter_upwards [hF.eventually_eq_right] with s h t
    rw [Path.Homotopy.symm₂_apply, h, Path.symm_apply, Function.comp_apply]

/-- Concatenating the paths of two thin homotopies gives a thin homotopy. -/
protected theorem hcomp (hF : IsThinHomotopy I F) {G : p'.Homotopy q'} (hG : IsThinHomotopy I G) :
    IsThinHomotopy I (F.hcomp G) where
  isThinMap := by
    rw [show ⇑(F.hcomp G) = _ from funext fun r ↦ F.hcomp_apply_projIcc G r.1 r.2]
    exact hF.isThinMap.ite_projIcc_snd hG.isThinMap
      (fun q ↦ ((continuous_snd.tendsto (q, 1)).eventually hF.eventually_eq_target).mono
        fun r h ↦ (h r.1).trans (F.target r.1).symm)
      (fun q ↦ ((continuous_snd.tendsto (q, 0)).eventually hG.eventually_eq_source).mono
        fun r h ↦ (h r.1).trans (G.source r.1).symm)
      fun s ↦ (F.target s).trans (G.source s).symm
  eventually_eq_source := by
    filter_upwards [unitInterval.eventually_lt_half,
      unitInterval.tendsto_projIcc_two_mul_zero.eventually hF.eventually_eq_source] with t ht h s
    rw [Path.Homotopy.hcomp_apply_projIcc, ite_eq_left ht.le, h]
  eventually_eq_target := by
    filter_upwards [unitInterval.eventually_half_lt,
      unitInterval.tendsto_projIcc_two_mul_sub_one_one.eventually hG.eventually_eq_target]
      with t ht h s
    rw [Path.Homotopy.hcomp_apply_projIcc, ite_eq_right ht.not_ge, h]
  eventually_eq_left := by
    filter_upwards [hF.eventually_eq_left, hG.eventually_eq_left] with s h h' t
    rw [Path.Homotopy.hcomp_apply_projIcc, Path.trans_apply_projIcc, h, h']
  eventually_eq_right := by
    filter_upwards [hF.eventually_eq_right, hG.eventually_eq_right] with s h h' t
    rw [Path.Homotopy.hcomp_apply_projIcc, Path.trans_apply_projIcc, h, h']

/-- Running through one thin homotopy and then through another gives a thin homotopy. -/
protected theorem trans (hF : IsThinHomotopy I F) {G : q.Homotopy r} (hG : IsThinHomotopy I G) :
    IsThinHomotopy I (F.trans G) where
  isThinMap := by
    have hswap : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞
        (Prod.swap : unitInterval × unitInterval → unitInterval × unitInterval) :=
      contMDiff_snd.prodMk contMDiff_fst
    rw [show ⇑(F.trans G) = _ from funext fun r ↦ F.trans_apply_projIcc G r.1 r.2]
    exact ((hF.isThinMap.comp_contMDiff hswap).ite_projIcc_snd (hG.isThinMap.comp_contMDiff hswap)
      (fun q ↦ ((continuous_snd.tendsto (q, 1)).eventually hF.eventually_eq_right).mono
        fun r h ↦ (h r.1).trans (F.apply_one r.1).symm)
      (fun q ↦ ((continuous_snd.tendsto (q, 0)).eventually hG.eventually_eq_left).mono
        fun r h ↦ (h r.1).trans (G.apply_zero r.1).symm)
      fun t ↦ (F.apply_one t).trans (G.apply_zero t).symm).comp_contMDiff hswap
  eventually_eq_source := by
    filter_upwards [hF.eventually_eq_source, hG.eventually_eq_source] with t h h' s
    rw [Path.Homotopy.trans_apply_projIcc, h, h', ite_self]
  eventually_eq_target := by
    filter_upwards [hF.eventually_eq_target, hG.eventually_eq_target] with t h h' s
    rw [Path.Homotopy.trans_apply_projIcc, h, h', ite_self]
  eventually_eq_left := by
    filter_upwards [unitInterval.eventually_lt_half,
      unitInterval.tendsto_projIcc_two_mul_zero.eventually hF.eventually_eq_left] with s hs h t
    rw [Path.Homotopy.trans_apply_projIcc, ite_eq_left hs.le, h]
  eventually_eq_right := by
    filter_upwards [unitInterval.eventually_half_lt,
      unitInterval.tendsto_projIcc_two_mul_sub_one_one.eventually hG.eventually_eq_right]
      with s hs h t
    rw [Path.Homotopy.trans_apply_projIcc, ite_eq_right hs.not_ge, h]

end IsThinHomotopy

namespace SittingPath

/-- Two smooth paths with sitting instants are **thinly homotopic** if they are joined by a thin
homotopy with fixed ends. By `TauCeti.SittingPath.thinHomotopic_iff_exists_isThinMap` it is enough
that the homotopy is smooth with differential of rank at most one. -/
def ThinHomotopic (γ₀ γ₁ : SittingPath I x y) : Prop :=
  ∃ F : γ₀.toPath.Homotopy γ₁.toPath, IsThinHomotopy I F

variable {γ γ₀ γ₁ γ₂ : SittingPath I x y}

/-- Two paths are thinly homotopic exactly when they are joined by a thin homotopy. -/
theorem thinHomotopic_iff :
    ThinHomotopic γ₀ γ₁ ↔ ∃ F : γ₀.toPath.Homotopy γ₁.toPath, IsThinHomotopy I F :=
  Iff.rfl

namespace ThinHomotopic

/-- Thinly homotopic paths are homotopic. -/
theorem homotopic (h : ThinHomotopic γ₀ γ₁) : γ₀.toPath.Homotopic γ₁.toPath :=
  ⟨h.choose⟩

/-- **Paths along a common curve are thinly homotopic if the curve rests at the ends.** Let
`γ₀ = δ ∘ φ` and `γ₁ = δ ∘ ψ` for smooth parameter maps `φ` and `ψ` and a curve `δ` which is smooth
at all parameters between `φ t` and `ψ t`, for every time `t`. If for every `t` near `0` the curve
`δ` is constantly `x` between `φ t` and `ψ t`, and for every `t` near `1` it is constantly `y`
there, the paths are thinly homotopic, by moving the parameter from `φ` to `ψ` along straight
lines. -/
theorem of_comp {δ : ℝ → M} {φ ψ : unitInterval → ℝ}
    (hδ : ∀ t, ∀ u ∈ uIcc (φ t) (ψ t), ContMDiffAt 𝓘(ℝ) I ∞ δ u)
    (hφ : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ φ) (hψ : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ ψ)
    (h₀ : ∀ t, γ₀.toPath t = δ (φ t)) (h₁ : ∀ t, γ₁.toPath t = δ (ψ t))
    (hx : ∀ᶠ t in 𝓝 0, ∀ u ∈ uIcc (φ t) (ψ t), δ u = x)
    (hy : ∀ᶠ t in 𝓝 1, ∀ u ∈ uIcc (φ t) (ψ t), δ u = y) : ThinHomotopic γ₀ γ₁ := by
  let c := collaredSmoothTransitionMap (n := ∞) le_rfl
  let θ : unitInterval × unitInterval → ℝ := fun p ↦ AffineMap.lineMap (φ p.2) (ψ p.2) (c p.1 : ℝ)
  have hθ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ θ :=
    (hφ.comp contMDiff_snd).lineMap (hψ.comp contMDiff_snd)
      (contMDiff_subtypeVal_Icc.comp (c.contMDiff.comp contMDiff_fst))
  have hmem (s t : unitInterval) : θ (s, t) ∈ uIcc (φ t) (ψ t) := by
    rw [← segment_eq_uIcc]
    exact lineMap_mem_segment ℝ _ _ (c s).property
  have hthin : IsThinMap ((𝓡∂ 1).prod (𝓡∂ 1)) I (δ ∘ θ) :=
    isThinMap_iff_forall_isThinMapAt.2 fun p ↦
      ((hδ _ _ (hmem p.1 p.2)).isThinMapAt_of_finrank_le_one
        (Module.finrank_self ℝ).le).comp_contMDiffAt (hθ p)
  have hθ₀ {s : unitInterval} (hs : c s = 0) (t : unitInterval) : δ (θ (s, t)) = γ₀.toPath t := by
    simp only [θ, hs, Icc.coe_zero, AffineMap.lineMap_apply_zero, h₀]
  have hθ₁ {s : unitInterval} (hs : c s = 1) (t : unitInterval) : δ (θ (s, t)) = γ₁.toPath t := by
    simp only [θ, hs, Icc.coe_one, AffineMap.lineMap_apply_one, h₁]
  let F : γ₀.toPath.Homotopy γ₁.toPath :=
    { toFun := δ ∘ θ
      continuous_toFun := hthin.contMDiff.continuous
      map_zero_left := hθ₀ (collaredSmoothTransitionMap_zero le_rfl)
      map_one_left := hθ₁ (collaredSmoothTransitionMap_one le_rfl)
      prop' := by
        rintro s t (rfl | rfl)
        · exact (hx.self_of_nhds _ (hmem s 0)).trans γ₀.toPath.source.symm
        · exact (hy.self_of_nhds _ (hmem s 1)).trans γ₀.toPath.target.symm }
  exact ⟨F, hthin, hx.mono fun t ht s ↦ ht _ (hmem s t), hy.mono fun t ht s ↦ ht _ (hmem s t),
    (collaredSmoothTransitionMap_eventually_eq_zero le_rfl).mono fun _ hs ↦ hθ₀ hs,
    (collaredSmoothTransitionMap_eventually_eq_one le_rfl).mono fun _ hs ↦ hθ₁ hs⟩

/-- Two paths which run along the extension of the same path `η` to the real line, with smooth
parameter maps leading from parameters at most `0` to parameters at least `1`, are thinly
homotopic. -/
theorem of_extend (η : SittingPath I x y) {φ ψ : unitInterval → ℝ}
    (hφ : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ φ) (hψ : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ ψ)
    (h₀ : ∀ t, γ₀.toPath t = η.toPath.extend (φ t))
    (h₁ : ∀ t, γ₁.toPath t = η.toPath.extend (ψ t))
    (hφ₀ : φ 0 ≤ 0) (hψ₀ : ψ 0 ≤ 0) (hφ₁ : 1 ≤ φ 1) (hψ₁ : 1 ≤ ψ 1) : ThinHomotopic γ₀ γ₁ := by
  obtain ⟨ε, hε, hx⟩ := η.exists_extend_eq_source
  obtain ⟨ε', hε', hy⟩ := η.exists_extend_eq_target
  refine of_comp (fun _ _ _ ↦ η.contMDiff_extend _) hφ hψ h₀ h₁ ?_ ?_
  · filter_upwards [hφ.continuous.continuousAt.eventually_lt_const (hφ₀.trans_lt hε),
      hψ.continuous.continuousAt.eventually_lt_const (hψ₀.trans_lt hε)] with t ht ht' u hu
    exact hx u (hu.2.trans_lt (max_lt ht ht'))
  · filter_upwards [hφ.continuous.continuousAt.eventually_const_lt
        (show 1 - ε' < φ 1 by linarith),
      hψ.continuous.continuousAt.eventually_const_lt
        (show 1 - ε' < ψ 1 by linarith)] with t ht ht' u hu
    exact hy u ((lt_min ht ht').trans_le hu.1)

/-! ### Equivalence relation and compatibility with the operations -/

/-- **Invariance under reparametrization.** A path is thinly homotopic to its reparametrization by
any smooth map of the unit interval fixing `0` and `1`. The map need not be monotone, so a path
which pauses or backtracks along `γ` is thinly homotopic to `γ`. -/
theorem reparam (γ : SittingPath I x y) (φ : unitInterval → unitInterval)
    (hφ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ φ) (h₀ : φ 0 = 0) (h₁ : φ 1 = 1) :
    ThinHomotopic (γ.reparam φ hφ h₀ h₁) γ :=
  of_extend γ (contMDiff_subtypeVal_Icc.comp hφ) contMDiff_subtypeVal_Icc
    (fun t ↦ by
      rw [reparam_toPath, Path.coe_reparam]
      exact (γ.toPath.extend_extends' (φ t)).symm)
    (fun t ↦ (γ.toPath.extend_extends' t).symm)
    (by simp [h₀]) (by simp) (by simp [h₁]) (by simp)

/-- A path is thinly homotopic to its reparametrization by the smooth step used in
`Path.toSittingPath`. -/
theorem toSittingPath (γ : SittingPath I x y) :
    ThinHomotopic (γ.toPath.toSittingPath γ.contMDiff) γ := by
  rw [toSittingPath_eq_reparam]
  exact reparam γ _ _ _ _

@[refl]
protected theorem refl (γ : SittingPath I x y) : ThinHomotopic γ γ :=
  ⟨.refl γ.toPath, .refl γ⟩

@[symm]
protected theorem symm (h : ThinHomotopic γ₀ γ₁) : ThinHomotopic γ₁ γ₀ :=
  h.elim fun F hF ↦ ⟨F.symm, hF.symm⟩

@[trans]
protected theorem trans (h : ThinHomotopic γ₀ γ₁) (h' : ThinHomotopic γ₁ γ₂) :
    ThinHomotopic γ₀ γ₂ :=
  h.elim fun F hF ↦ h'.elim fun G hG ↦ ⟨F.trans G, hF.trans hG⟩

variable (I x y) in
/-- Thin homotopy is an equivalence relation. -/
theorem equivalence : Equivalence (ThinHomotopic : SittingPath I x y → SittingPath I x y → Prop) :=
  ⟨.refl, .symm, .trans⟩

/-- Reversals of thinly homotopic paths are thinly homotopic. -/
theorem symm₂ (h : ThinHomotopic γ₀ γ₁) : ThinHomotopic γ₀.symm γ₁.symm := by
  rw [thinHomotopic_iff, symm_toPath, symm_toPath]
  exact h.elim fun F hF ↦ ⟨F.symm₂, hF.symm₂⟩

/-- Concatenations of thinly homotopic paths are thinly homotopic. -/
theorem hcomp (h : ThinHomotopic γ₀ γ₁) {γ₀' γ₁' : SittingPath I y z}
    (h' : ThinHomotopic γ₀' γ₁') : ThinHomotopic (γ₀.trans γ₀') (γ₁.trans γ₁') := by
  rw [thinHomotopic_iff, trans_toPath, trans_toPath]
  exact h.elim fun F hF ↦ h'.elim fun G hG ↦ ⟨F.hcomp G, hF.hcomp hG⟩

/-! ### The groupoid laws up to thin homotopy -/

/-- Concatenation with a constant path on the left does not change the thin homotopy class. -/
theorem refl_trans (γ : SittingPath I x y) : ThinHomotopic ((SittingPath.refl I x).trans γ) γ := by
  refine of_extend γ (ContDiff.contMDiff_comp_subtypeVal_Icc (f := fun t ↦ 2 * t - 1) (by fun_prop))
    contMDiff_subtypeVal_Icc (fun t ↦ ?_) (fun t ↦ (γ.toPath.extend_extends' t).symm)
    (by simp) (by simp) (by norm_num) (by simp)
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · rw [trans_toPath_apply_of_le_half _ _ ht, refl_toPath, Path.refl_extend,
      ContinuousMap.const_apply, Path.extend_of_le_zero _ (by linarith)]
  · rw [trans_toPath_apply_of_half_le _ _ ht]

/-- Concatenation with a constant path on the right does not change the thin homotopy class. -/
theorem trans_refl (γ : SittingPath I x y) : ThinHomotopic (γ.trans (SittingPath.refl I y)) γ := by
  refine of_extend γ (ContDiff.contMDiff_comp_subtypeVal_Icc (f := fun t ↦ 2 * t) (by fun_prop))
    contMDiff_subtypeVal_Icc (fun t ↦ ?_) (fun t ↦ (γ.toPath.extend_extends' t).symm)
    (by simp) (by simp) (by norm_num) (by simp)
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · rw [trans_toPath_apply_of_le_half _ _ ht]
  · rw [trans_toPath_apply_of_half_le _ _ ht, refl_toPath, Path.refl_extend,
      ContinuousMap.const_apply, Path.extend_of_one_le _ (by linarith)]

/-- A path followed by its reversal is thinly homotopic to the constant path. -/
theorem trans_symm (γ : SittingPath I x y) :
    ThinHomotopic (γ.trans γ.symm) (SittingPath.refl I x) := by
  -- After flattening `γ` by the smooth step, both paths run along `γ`, the second one with
  -- constant parameter `0`.
  refine ((toSittingPath γ).symm.hcomp (toSittingPath γ).symm.symm₂).trans ?_
  have hs := contDiff_collaredSmoothTransition (n := ∞) le_rfl
  have hφ := ContDiff.contMDiff_comp_subtypeVal_Icc (a := 0) (b := 1)
    (f := fun t ↦ collaredSmoothTransition (2 * t) * collaredSmoothTransition (2 - 2 * t))
    (by fun_prop)
  obtain ⟨ε, hε, hx⟩ := γ.exists_extend_eq_source
  have hrest {t₀ : unitInterval}
      (h : collaredSmoothTransition (2 * t₀) * collaredSmoothTransition (2 - 2 * t₀) = 0) :
      ∀ᶠ t : unitInterval in 𝓝 t₀,
        ∀ u ∈ uIcc (collaredSmoothTransition (2 * t) * collaredSmoothTransition (2 - 2 * t)) 0,
          γ.toPath.extend u = x := by
    filter_upwards [hφ.continuous.continuousAt.eventually_lt_const (h.trans_lt hε)] with t ht u hu
    exact hx u (hu.2.trans_lt (max_lt ht hε))
  refine of_comp (fun _ _ _ ↦ γ.contMDiff_extend _) hφ (contMDiff_const (c := (0 : ℝ))) (fun t ↦ ?_)
    (fun t ↦ by simp) (hrest (t₀ := 0) (by norm_num [collaredSmoothTransition_eq_zero_of_le]))
    (hrest (t₀ := 1) (by norm_num [collaredSmoothTransition_eq_zero_of_le]))
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · rw [trans_toPath_apply_of_le_half _ _ ht, Path.extend_toSittingPath,
      collaredSmoothTransition_eq_one_of_ge (t := 2 - 2 * (t : ℝ)) (by linarith), mul_one]
  · rw [trans_toPath_apply_of_half_le _ _ ht, symm_toPath, Path.extend_symm_apply,
      Path.extend_toSittingPath,
      collaredSmoothTransition_eq_one_of_ge (t := 2 * (t : ℝ)) (by linarith), one_mul]
    ring_nf

/-- The reversal of a path followed by the path is thinly homotopic to the constant path. -/
theorem symm_trans (γ : SittingPath I x y) :
    ThinHomotopic (γ.symm.trans γ) (SittingPath.refl I y) := by
  simpa only [symm_symm] using trans_symm γ.symm

section Assoc

/-! The two ways of concatenating three paths run through them in time intervals of different
lengths. The following three lemmas compare the concatenation `(p'.trans q').trans r'` at a time `t`
with `p.trans (q.trans r)` at a time `u`, when both are running through the first, the second or the
third path. -/

variable {w : M} (p p' : Path x y) (q q' : Path y z) (r r' : Path z w) {t u : ℝ}

private theorem extend_trans_trans_first (ht : t ≤ 1 / 4) (hu : u ≤ 1 / 2)
    (h : p'.extend (2 * (2 * t)) = p.extend (2 * u)) :
    ((p'.trans q').trans r').extend t = (p.trans (q.trans r)).extend u := by
  rw [Path.extend_trans_of_le_half (p'.trans q') r' (by linarith),
    Path.extend_trans_of_le_half p' q' (by linarith),
    Path.extend_trans_of_le_half p (q.trans r) hu, h]

private theorem extend_trans_trans_second (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2) (hu : 1 / 2 ≤ u)
    (hu' : u ≤ 3 / 4) (h : q'.extend (2 * (2 * t) - 1) = q.extend (2 * (2 * u - 1))) :
    ((p'.trans q').trans r').extend t = (p.trans (q.trans r)).extend u := by
  rw [Path.extend_trans_of_le_half (p'.trans q') r' ht',
    Path.extend_trans_of_half_le p' q' (by linarith),
    Path.extend_trans_of_half_le p (q.trans r) hu,
    Path.extend_trans_of_le_half q r (by linarith), h]

private theorem extend_trans_trans_third (ht : 1 / 2 ≤ t) (hu : 3 / 4 ≤ u)
    (h : r'.extend (2 * t - 1) = r.extend (2 * (2 * u - 1) - 1)) :
    ((p'.trans q').trans r').extend t = (p.trans (q.trans r)).extend u := by
  rw [Path.extend_trans_of_half_le (p'.trans q') r' ht,
    Path.extend_trans_of_half_le p (q.trans r) (by linarith),
    Path.extend_trans_of_half_le q r (by linarith), h]

end Assoc

/-- Concatenation of paths is associative up to thin homotopy. -/
theorem trans_assoc {w : M} (γ : SittingPath I x y) (η : SittingPath I y z)
    (ζ : SittingPath I z w) :
    ThinHomotopic ((γ.trans η).trans ζ) (γ.trans (η.trans ζ)) := by
  -- After flattening the three paths by the smooth step, the left-hand side runs along the
  -- right-hand side, whose three pieces have lengths `1 / 2`, `1 / 4` and `1 / 4`.
  refine (((toSittingPath γ).symm.hcomp (toSittingPath η).symm).hcomp
    (toSittingPath ζ).symm).trans ?_
  have hs := contDiff_collaredSmoothTransition (n := ∞) le_rfl
  refine of_extend (γ.trans (η.trans ζ)) (ContDiff.contMDiff_comp_subtypeVal_Icc
      (f := fun t ↦ collaredSmoothTransition (4 * t) / 2 +
        collaredSmoothTransition (4 * t - 1) / 4 + collaredSmoothTransition (2 * t - 1) / 4)
      (by fun_prop))
    contMDiff_subtypeVal_Icc (fun t ↦ ?_) (fun t ↦ (Path.extend_extends' _ t).symm)
    (by norm_num [collaredSmoothTransition_eq_zero_of_le]) (by simp)
    (by norm_num [collaredSmoothTransition_eq_one_of_ge]) (by simp)
  have h₁ := collaredSmoothTransition_mem (4 * (t : ℝ))
  have h₂ := collaredSmoothTransition_mem (4 * (t : ℝ) - 1)
  have h₃ := collaredSmoothTransition_mem (2 * (t : ℝ) - 1)
  rw [← Path.extend_extends']
  simp only [trans_toPath]
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · have h₃' := collaredSmoothTransition_eq_zero_of_le (t := 2 * (t : ℝ) - 1) (by linarith)
    rcases le_total (t : ℝ) (1 / 4) with ht' | ht'
    · have h₂' := collaredSmoothTransition_eq_zero_of_le (t := 4 * (t : ℝ) - 1) (by linarith)
      refine extend_trans_trans_first _ _ _ _ _ _ ht' (by linarith [h₁.2]) ?_
      rw [Path.extend_toSittingPath, h₂', h₃']
      ring_nf
    · have h₁' := collaredSmoothTransition_eq_one_of_ge (t := 4 * (t : ℝ)) (by linarith)
      refine extend_trans_trans_second _ _ _ _ _ _ ht' ht (by linarith [h₂.1])
        (by linarith [h₂.2]) ?_
      rw [Path.extend_toSittingPath, h₁', h₃']
      ring_nf
  · have h₁' := collaredSmoothTransition_eq_one_of_ge (t := 4 * (t : ℝ)) (by linarith)
    have h₂' := collaredSmoothTransition_eq_one_of_ge (t := 4 * (t : ℝ) - 1) (by linarith)
    refine extend_trans_trans_third _ _ _ _ _ _ ht (by linarith [h₃.1]) ?_
    rw [Path.extend_toSittingPath, h₁', h₂']
    ring_nf

end ThinHomotopic

variable (I) in
/-- Thin homotopy as a setoid on the paths with sitting instants from `x` to `y`. -/
@[expose, instance_reducible]
def thinSetoid (x y : M) : Setoid (SittingPath I x y) :=
  ⟨ThinHomotopic, ThinHomotopic.equivalence I x y⟩

/-- **Thin homotopies need not rest near the boundary.** Two paths with sitting instants are thinly
homotopic as soon as they are joined by a smooth homotopy with fixed ends whose differential has
rank at most one. -/
theorem thinHomotopic_iff_exists_isThinMap : ThinHomotopic γ₀ γ₁ ↔
    ∃ F : γ₀.toPath.Homotopy γ₁.toPath, IsThinMap ((𝓡∂ 1).prod (𝓡∂ 1)) I F := by
  refine ⟨fun ⟨F, hF⟩ ↦ ⟨F, hF.isThinMap⟩, fun ⟨F, hF⟩ ↦ ?_⟩
  -- Running through both parameters of `F` along the smooth step makes `F` rest near the boundary.
  -- It then joins the reparametrizations of `γ₀` and `γ₁` by the smooth step.
  let β : C^∞⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯ := collaredSmoothTransitionMap le_rfl
  have hβ₀ : ∀ᶠ t in 𝓝 0, β t = 0 := collaredSmoothTransitionMap_eventually_eq_zero le_rfl
  have hβ₁ : ∀ᶠ t in 𝓝 1, β t = 1 := collaredSmoothTransitionMap_eventually_eq_one le_rfl
  have h₀ : β 0 = 0 := hβ₀.self_of_nhds
  have h₁ : β 1 = 1 := hβ₁.self_of_nhds
  refine (ThinHomotopic.reparam γ₀ β β.contMDiff h₀ h₁).symm.trans
    (.trans ?_ (.reparam γ₁ β β.contMDiff h₀ h₁))
  rw [thinHomotopic_iff, reparam_toPath, reparam_toPath]
  have hmaps : ({0, 1} : Set unitInterval) ⊆ β ⁻¹' {0, 1} := by
    rintro t (rfl | rfl)
    exacts [Or.inl h₀, Or.inr h₁]
  let K := (ContinuousMap.HomotopyRel.precomp F ⟨β, β.contMDiff.continuous⟩).mono hmaps
  let G : (γ₀.toPath.reparam β β.contMDiff.continuous h₀ h₁).Homotopy
      (γ₁.toPath.reparam β β.contMDiff.continuous h₀ h₁) :=
    ContinuousMap.HomotopyWith.reparamTime K β β.contMDiff.continuous h₀ h₁
  have hG (s t : unitInterval) : G (s, t) = F (β s, β t) :=
    (ContinuousMap.HomotopyWith.reparamTime_apply K _ h₀ h₁ (s, t)).trans <|
      (ContinuousMap.HomotopyRel.mono_apply _ hmaps _).trans <|
        ContinuousMap.HomotopyRel.precomp_apply F _ _
  refine ⟨G, ?_, hβ₀.mono fun t ht s ↦ ?_, hβ₁.mono fun t ht s ↦ ?_, hβ₀.mono fun s hs t ↦ ?_,
    hβ₁.mono fun s hs t ↦ ?_⟩
  · rw [show ⇑G = fun p ↦ F (β p.1, β p.2) from funext fun p ↦ hG p.1 p.2]
    exact hF.comp_contMDiff (f := fun p : unitInterval × unitInterval ↦ (β p.1, β p.2))
      ((β.contMDiff.comp contMDiff_fst).prodMk (β.contMDiff.comp contMDiff_snd))
  · rw [hG, ht, F.source]
  · rw [hG, ht, F.target]
  · simp [hG, hs]
  · simp [hG, hs]

end SittingPath

end TauCeti
