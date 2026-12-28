/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Path
public import TauCeti.Geometry.Manifold.ThinPath.Map
public import TauCeti.Geometry.Manifold.ThinPath.Sitting
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Topology.UnitInterval.ProjIcc

/-!
# Thin homotopies of smooth paths

Two smooth paths with sitting instants and the same ends are *thinly homotopic*
(`TauCeti.SittingPath.ThinHomotopic`) if they are joined by a smooth homotopy with fixed ends whose
differential has rank at most one everywhere. The homotopies used here rest near all four sides of
the square (`TauCeti.IsThinHomotopy`), so Mathlib's operations on homotopies of paths, which run
through their arguments at double speed, preserve them. Requiring this does not change the relation:
any smooth homotopy with fixed ends and rank at most one will do
(`TauCeti.SittingPath.thinHomotopic_iff_exists_isThin`).

If two paths run along the same smooth curve `δ`, as `δ ∘ φ` and `δ ∘ ψ`, then the straight-line
homotopy from `φ` to `ψ` gives a homotopy which factors through `δ` and is therefore thin
(`TauCeti.SittingPath.ThinHomotopic.of_comp`). This one construction gives invariance under
reparametrizations, which may pause and backtrack (`TauCeti.SittingPath.ThinHomotopic.reparam`), and
the unit, inverse and associativity laws of concatenation.

## Main definitions

* `TauCeti.IsThinHomotopy I F`: the homotopy `F` of paths is thin and rests near the four sides of
  the square.
* `TauCeti.SittingPath.ThinHomotopic γ₀ γ₁`: thin homotopy of paths with sitting instants.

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
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {x y z : M}

/-! ### Gluing thin families of paths -/

section Glue

variable [FiniteDimensional ℝ E'] {F G : N × unitInterval → M}

/-- If a thin map on `N × [0, 1]` rests near both ends of the interval, its extension to `N × ℝ` by
the projection of the real line onto the interval is thin. -/
theorem IsThin.comp_projIcc_snd (hF : IsThin (J.prod (𝓡∂ 1)) I F)
    (h₀ : ∀ᶠ t in 𝓝 0, ∀ q, F (q, t) = F (q, 0)) (h₁ : ∀ᶠ t in 𝓝 1, ∀ q, F (q, t) = F (q, 1)) :
    IsThin (J.prod 𝓘(ℝ)) I fun p : N × ℝ ↦ F (p.1, projIcc 0 1 zero_le_one p.2) := by
  obtain ⟨ε, hε, hε'⟩ := unitInterval.exists_forall_lt_projIcc h₀
  obtain ⟨δ, hδ, hδ'⟩ := unitInterval.exists_forall_gt_projIcc h₁
  have hrest (t : unitInterval) : IsThin (J.prod 𝓘(ℝ)) I fun p : N × ℝ ↦ F (p.1, t) :=
    hF.comp_contMDiff (f := fun p : N × ℝ ↦ (p.1, t)) (contMDiff_fst.prodMk contMDiff_const)
  refine isThin_iff_forall_isThinAt.2 fun ⟨q, u⟩ ↦ ?_
  rcases le_or_gt u 0 with hu | hu
  · refine ((hrest 0).isThinAt _).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually_lt_const
      (show (q, u).2 < ε from hu.trans_lt hε)] with p hp using hε' _ hp _
  rcases le_or_gt 1 u with hu' | hu'
  · refine ((hrest 1).isThinAt _).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually_const_lt
      (show 1 - δ < (q, u).2 by dsimp only; linarith)] with p hp using hδ' _ hp _
  · exact (hF.isThinAt _).comp_contMDiffAt (f := fun p : N × ℝ ↦ (p.1, projIcc 0 1 zero_le_one p.2))
      (contMDiffAt_fst.prodMk ((contMDiffOn_projIcc.contMDiffAt (Icc_mem_nhds hu hu')).comp
        (q, u) contMDiffAt_snd))

/-- **Concatenation of thin families of paths.** Two thin maps on `N × [0, 1]` which rest near both
ends of the interval, the first ending where the second starts, are glued to a thin map by running
through each of them at double speed. -/
theorem IsThin.ite_projIcc_snd (hF : IsThin (J.prod (𝓡∂ 1)) I F)
    (hG : IsThin (J.prod (𝓡∂ 1)) I G)
    (hF₀ : ∀ᶠ t in 𝓝 0, ∀ q, F (q, t) = F (q, 0)) (hF₁ : ∀ᶠ t in 𝓝 1, ∀ q, F (q, t) = F (q, 1))
    (hG₀ : ∀ᶠ t in 𝓝 0, ∀ q, G (q, t) = G (q, 0)) (hG₁ : ∀ᶠ t in 𝓝 1, ∀ q, G (q, t) = G (q, 1))
    (hFG : ∀ q, F (q, 1) = G (q, 0)) :
    IsThin (J.prod (𝓡∂ 1)) I fun p : N × unitInterval ↦
      if (p.2 : ℝ) ≤ 1 / 2 then F (p.1, projIcc 0 1 zero_le_one (2 * p.2))
      else G (p.1, projIcc 0 1 zero_le_one (2 * p.2 - 1)) := by
  obtain ⟨ε, hε, hε'⟩ := unitInterval.exists_forall_gt_projIcc hF₁
  obtain ⟨δ, hδ, hδ'⟩ := unitInterval.exists_forall_lt_projIcc hG₀
  have hcoe : Continuous fun p : N × unitInterval ↦ (p.2 : ℝ) :=
    continuous_subtypeVal.comp continuous_snd
  have hspeed {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : ContMDiff (J.prod (𝓡∂ 1)) (J.prod 𝓘(ℝ)) ∞
      fun p : N × unitInterval ↦ (p.1, a p.2) :=
    contMDiff_fst.prodMk (ha.contMDiff.comp (contMDiff_subtypeVal_Icc.comp contMDiff_snd))
  refine ((hF.comp_projIcc_snd hF₀ hF₁).comp_contMDiff
    (hspeed (a := fun t ↦ 2 * t) (by fun_prop))).ite_le
    ((hG.comp_projIcc_snd hG₀ hG₁).comp_contMDiff
      (hspeed (a := fun t ↦ 2 * t - 1) (by fun_prop))) hcoe fun p hp ↦ ?_
  -- Near the junction both maps rest at their common value there.
  filter_upwards [hcoe.continuousAt.eventually_const_lt
      (show 1 / 2 - ε / 2 < (p.2 : ℝ) by linarith),
    hcoe.continuousAt.eventually_lt_const
      (show (p.2 : ℝ) < 1 / 2 + δ / 2 by linarith)] with r hr hr'
  exact (hε' _ (by linarith) _).trans ((hFG _).trans (hδ' _ (by linarith) _).symm)

end Glue

/-! ### Thin homotopies -/

variable (I) in
/-- A homotopy of paths with fixed ends is a **thin homotopy** if it is smooth, its differential has
rank at most one everywhere, and it rests near the four sides of the square: near the two sides
where the time of the paths is `0` or `1` it is constant, and near the two sides where the time of
the homotopy is `0` or `1` it is the first or the second path. -/
structure IsThinHomotopy {p q : Path x y} (F : p.Homotopy q) : Prop where
  /-- A thin homotopy is smooth, with differential of rank at most one. -/
  isThin : IsThin ((𝓡∂ 1).prod (𝓡∂ 1)) I F
  /-- The paths of a thin homotopy have a common sitting instant at their source. -/
  eventually_eq_source : ∀ᶠ t in 𝓝 0, ∀ s, F (s, t) = x
  /-- The paths of a thin homotopy have a common sitting instant at their target. -/
  eventually_eq_target : ∀ᶠ t in 𝓝 1, ∀ s, F (s, t) = y
  /-- A thin homotopy rests at the first path near time `0`. -/
  eventually_eq_left : ∀ᶠ s in 𝓝 0, ∀ t, F (s, t) = p t
  /-- A thin homotopy rests at the second path near time `1`. -/
  eventually_eq_right : ∀ᶠ s in 𝓝 1, ∀ t, F (s, t) = q t

namespace IsThinHomotopy

variable {p q r : Path x y} {p' q' : Path y z} {F : p.Homotopy q}

/-- The reversed homotopy of a thin homotopy is thin. -/
protected theorem symm (hF : IsThinHomotopy I F) : IsThinHomotopy I F.symm where
  isThin := hF.isThin.comp_contMDiff
    (f := fun s : unitInterval × unitInterval ↦ (unitInterval.symm s.1, s.2))
    ((unitInterval.contMDiff_symm.comp contMDiff_fst).prodMk contMDiff_snd)
  eventually_eq_source := hF.eventually_eq_source.mono fun _ h _ ↦ h _
  eventually_eq_target := hF.eventually_eq_target.mono fun _ h _ ↦ h _
  eventually_eq_left :=
    (unitInterval.continuous_symm.tendsto' 0 1 unitInterval.symm_zero).eventually
      hF.eventually_eq_right
  eventually_eq_right :=
    (unitInterval.continuous_symm.tendsto' 1 0 unitInterval.symm_one).eventually
      hF.eventually_eq_left

/-- Reversing all paths of a thin homotopy gives a thin homotopy. -/
protected theorem symm₂ (hF : IsThinHomotopy I F) : IsThinHomotopy I F.symm₂ where
  isThin := hF.isThin.comp_contMDiff
    (f := fun s : unitInterval × unitInterval ↦ (s.1, unitInterval.symm s.2))
    (contMDiff_fst.prodMk (unitInterval.contMDiff_symm.comp contMDiff_snd))
  eventually_eq_source :=
    (unitInterval.continuous_symm.tendsto' 0 1 unitInterval.symm_zero).eventually
      hF.eventually_eq_target
  eventually_eq_target :=
    (unitInterval.continuous_symm.tendsto' 1 0 unitInterval.symm_one).eventually
      hF.eventually_eq_source
  eventually_eq_left := hF.eventually_eq_left.mono fun _ h _ ↦ h _
  eventually_eq_right := hF.eventually_eq_right.mono fun _ h _ ↦ h _

private theorem tendsto_projIcc_two_mul :
    Tendsto (fun t : unitInterval ↦ projIcc (0 : ℝ) 1 zero_le_one (2 * t)) (𝓝 0) (𝓝 0) :=
  (show Continuous fun t : unitInterval ↦ projIcc (0 : ℝ) 1 zero_le_one (2 * t) from
    continuous_projIcc.comp (by fun_prop)).tendsto' _ _ (by simp)

private theorem tendsto_projIcc_two_mul_sub_one :
    Tendsto (fun t : unitInterval ↦ projIcc (0 : ℝ) 1 zero_le_one (2 * t - 1)) (𝓝 1) (𝓝 1) :=
  (show Continuous fun t : unitInterval ↦ projIcc (0 : ℝ) 1 zero_le_one (2 * t - 1) from
    continuous_projIcc.comp (by fun_prop)).tendsto' _ _ (by norm_num)

private theorem eventually_le_half : ∀ᶠ t : unitInterval in 𝓝 0, (t : ℝ) ≤ 1 / 2 :=
  continuous_subtypeVal.continuousAt.eventually_le_const (by norm_num)

private theorem eventually_not_le_half : ∀ᶠ t : unitInterval in 𝓝 1, ¬(t : ℝ) ≤ 1 / 2 :=
  (continuous_subtypeVal.continuousAt.eventually_const_lt
    (show 1 / 2 < ((1 : unitInterval) : ℝ) by norm_num)).mono fun _ ↦ not_le_of_gt

/-- Concatenating the paths of two thin homotopies gives a thin homotopy. -/
protected theorem hcomp (hF : IsThinHomotopy I F) {G : p'.Homotopy q'} (hG : IsThinHomotopy I G) :
    IsThinHomotopy I (F.hcomp G) where
  isThin := hF.isThin.ite_projIcc_snd hG.isThin
    (hF.eventually_eq_source.mono fun _ h s ↦ (h s).trans (F.source s).symm)
    (hF.eventually_eq_target.mono fun _ h s ↦ (h s).trans (F.target s).symm)
    (hG.eventually_eq_source.mono fun _ h s ↦ (h s).trans (G.source s).symm)
    (hG.eventually_eq_target.mono fun _ h s ↦ (h s).trans (G.target s).symm)
    fun s ↦ (F.target s).trans (G.source s).symm
  eventually_eq_source := by
    filter_upwards [eventually_le_half, tendsto_projIcc_two_mul.eventually hF.eventually_eq_source]
      with t ht h s using (ite_eq_left ht).trans (h s)
  eventually_eq_target := by
    filter_upwards [eventually_not_le_half,
      tendsto_projIcc_two_mul_sub_one.eventually hG.eventually_eq_target]
      with t ht h s using (ite_eq_right ht).trans (h s)
  eventually_eq_left := by
    filter_upwards [hF.eventually_eq_left, hG.eventually_eq_left] with s h h' t
      using congrArg₂ (ite ((t : ℝ) ≤ 1 / 2)) (h _) (h' _)
  eventually_eq_right := by
    filter_upwards [hF.eventually_eq_right, hG.eventually_eq_right] with s h h' t
      using congrArg₂ (ite ((t : ℝ) ≤ 1 / 2)) (h _) (h' _)

/-- Running through one thin homotopy and then through another gives a thin homotopy. -/
protected theorem trans (hF : IsThinHomotopy I F) {G : q.Homotopy r} (hG : IsThinHomotopy I G) :
    IsThinHomotopy I (F.trans G) where
  isThin := ((hF.isThin.comp_contMDiff
      (f := Prod.swap) (contMDiff_snd.prodMk contMDiff_fst)).ite_projIcc_snd
    (hG.isThin.comp_contMDiff (f := Prod.swap) (contMDiff_snd.prodMk contMDiff_fst))
    (hF.eventually_eq_left.mono fun _ h t ↦ (h t).trans (F.apply_zero t).symm)
    (hF.eventually_eq_right.mono fun _ h t ↦ (h t).trans (F.apply_one t).symm)
    (hG.eventually_eq_left.mono fun _ h t ↦ (h t).trans (G.apply_zero t).symm)
    (hG.eventually_eq_right.mono fun _ h t ↦ (h t).trans (G.apply_one t).symm)
    fun t ↦ (F.apply_one t).trans (G.apply_zero t).symm).comp_contMDiff
      (f := Prod.swap) (contMDiff_snd.prodMk contMDiff_fst)
  eventually_eq_source := by
    filter_upwards [hF.eventually_eq_source, hG.eventually_eq_source] with t h h' s
      using (congrArg₂ (ite ((s : ℝ) ≤ 1 / 2)) (h _) (h' _)).trans (ite_self x)
  eventually_eq_target := by
    filter_upwards [hF.eventually_eq_target, hG.eventually_eq_target] with t h h' s
      using (congrArg₂ (ite ((s : ℝ) ≤ 1 / 2)) (h _) (h' _)).trans (ite_self y)
  eventually_eq_left := by
    filter_upwards [eventually_le_half, tendsto_projIcc_two_mul.eventually hF.eventually_eq_left]
      with s hs h t using (ite_eq_left hs).trans (h t)
  eventually_eq_right := by
    filter_upwards [eventually_not_le_half,
      tendsto_projIcc_two_mul_sub_one.eventually hG.eventually_eq_right]
      with s hs h t using (ite_eq_right hs).trans (h t)

end IsThinHomotopy

namespace SittingPath

/-- Two smooth paths with sitting instants are **thinly homotopic** if they are joined by a thin
homotopy with fixed ends. By `TauCeti.SittingPath.thinHomotopic_iff_exists_isThin` it is enough that
the homotopy is smooth with differential of rank at most one. -/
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

/-- **Paths along a common curve are thinly homotopic.** Let `γ₀ = δ ∘ φ` and `γ₁ = δ ∘ ψ` be paths
running along a smooth curve `δ`. If near each end of the unit interval `δ` rests between the
parameters `φ t` and `ψ t`, the paths are thinly homotopic, by moving the parameter from `φ` to `ψ`
along straight lines. -/
theorem of_comp {δ : ℝ → M} (hδ : ContMDiff 𝓘(ℝ) I ∞ δ) {φ ψ : unitInterval → ℝ}
    (hφ : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ φ) (hψ : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ ψ)
    (h₀ : ∀ t, γ₀.toPath t = δ (φ t)) (h₁ : ∀ t, γ₁.toPath t = δ (ψ t))
    (hx : ∀ᶠ t in 𝓝 0, ∀ u ∈ uIcc (φ t) (ψ t), δ u = x)
    (hy : ∀ᶠ t in 𝓝 1, ∀ u ∈ uIcc (φ t) (ψ t), δ u = y) : ThinHomotopic γ₀ γ₁ := by
  let c : unitInterval → unitInterval := fun s ↦ collaredSmoothTransitionUnit s
  let θ : unitInterval × unitInterval → ℝ := fun p ↦ φ p.2 + (c p.1 : ℝ) * (ψ p.2 - φ p.2)
  have hc : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ c :=
    (contMDiff_collaredSmoothTransitionUnit le_rfl).comp contMDiff_subtypeVal_Icc
  have hθ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ θ := by
    have hφ' : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
        fun p : unitInterval × unitInterval ↦ φ p.2 := hφ.comp contMDiff_snd
    have hψ' : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
        fun p : unitInterval × unitInterval ↦ ψ p.2 := hψ.comp contMDiff_snd
    have hc' : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
        fun p : unitInterval × unitInterval ↦ (c p.1 : ℝ) :=
      contMDiff_subtypeVal_Icc.comp (hc.comp contMDiff_fst)
    exact hφ'.add (hc'.mul (hψ'.sub hφ'))
  have hmem (s t : unitInterval) : θ (s, t) ∈ uIcc (φ t) (ψ t) := by
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨c s, (c s).property, rfl⟩
  have hθ₀ {s : unitInterval} (hs : (s : ℝ) ≤ 1 / 4) (t : unitInterval) :
      δ (θ (s, t)) = γ₀.toPath t := by
    simp only [θ, c, collaredSmoothTransitionUnit_eq_zero_of_le hs, Icc.coe_zero, zero_mul,
      add_zero, h₀]
  have hθ₁ {s : unitInterval} (hs : 3 / 4 ≤ (s : ℝ)) (t : unitInterval) :
      δ (θ (s, t)) = γ₁.toPath t := by
    simp only [θ, c, collaredSmoothTransitionUnit_eq_one_of_ge hs, Icc.coe_one, one_mul,
      add_sub_cancel, h₁]
  let F : γ₀.toPath.Homotopy γ₁.toPath :=
    { toFun := δ ∘ θ
      continuous_toFun := hδ.continuous.comp hθ.continuous
      map_zero_left := hθ₀ (by norm_num)
      map_one_left := hθ₁ (by norm_num)
      prop' := by
        rintro s t (rfl | rfl)
        · exact (hx.self_of_nhds _ (hmem s 0)).trans γ₀.toPath.source.symm
        · exact (hy.self_of_nhds _ (hmem s 1)).trans γ₀.toPath.target.symm }
  refine ⟨F, ?_, hx.mono fun t ht s ↦ ht _ (hmem s t), hy.mono fun t ht s ↦ ht _ (hmem s t), ?_, ?_⟩
  · exact (hδ.isThin_of_finrank_le_one (Module.finrank_self ℝ).le).comp_contMDiff hθ
  · filter_upwards [continuous_subtypeVal.continuousAt.eventually_lt_const
      (show ((0 : unitInterval) : ℝ) < 1 / 4 by norm_num)] with s hs using hθ₀ hs.le
  · filter_upwards [continuous_subtypeVal.continuousAt.eventually_const_lt
      (show 3 / 4 < ((1 : unitInterval) : ℝ) by norm_num)] with s hs using hθ₁ hs.le

/-- Two paths which run along the extension of the same path `η` to the real line, from parameters
at most `0` to parameters at least `1`, are thinly homotopic. -/
theorem of_extend (η : SittingPath I x y) {φ ψ : unitInterval → ℝ}
    (hφ : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ φ) (hψ : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ ψ)
    (h₀ : ∀ t, γ₀.toPath t = η.toPath.extend (φ t))
    (h₁ : ∀ t, γ₁.toPath t = η.toPath.extend (ψ t))
    (hφ₀ : φ 0 ≤ 0) (hψ₀ : ψ 0 ≤ 0) (hφ₁ : 1 ≤ φ 1) (hψ₁ : 1 ≤ ψ 1) : ThinHomotopic γ₀ γ₁ := by
  obtain ⟨ε, hε, hx⟩ := η.exists_extend_eq_source
  obtain ⟨ε', hε', hy⟩ := η.exists_extend_eq_target
  refine of_comp η.contMDiff_extend hφ hψ h₀ h₁ ?_ ?_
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
    (fun t ↦ (γ.toPath.extend_extends' (φ t)).symm) (fun t ↦ (γ.toPath.extend_extends' t).symm)
    (by simp [h₀]) (by simp) (by simp [h₁]) (by simp)

/-- A path is thinly homotopic to its reparametrization by the smooth step used in
`TauCeti.SittingPath.ofPath`. -/
theorem ofPath (γ : SittingPath I x y) : ThinHomotopic (ofPath γ.toPath γ.contMDiff) γ :=
  reparam γ _ (ContMDiffMap.contMDiff _) _ _

@[refl]
protected theorem refl (γ : SittingPath I x y) : ThinHomotopic γ γ :=
  reparam γ id contMDiff_id rfl rfl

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
theorem symm₂ (h : ThinHomotopic γ₀ γ₁) : ThinHomotopic γ₀.symm γ₁.symm :=
  h.elim fun F hF ↦ ⟨F.symm₂, hF.symm₂⟩

/-- Concatenations of thinly homotopic paths are thinly homotopic. -/
theorem hcomp (h : ThinHomotopic γ₀ γ₁) {γ₀' γ₁' : SittingPath I y z}
    (h' : ThinHomotopic γ₀' γ₁') : ThinHomotopic (γ₀.trans γ₀') (γ₁.trans γ₁') :=
  h.elim fun F hF ↦ h'.elim fun G hG ↦ ⟨F.hcomp G, hF.hcomp hG⟩

/-! ### The groupoid laws up to thin homotopy -/

private theorem toPath_trans_apply_of_le (γ : SittingPath I x y) (η : SittingPath I y z)
    {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    (γ.trans η).toPath t = γ.toPath.extend (2 * t) := by
  rw [trans_toPath, ← Path.extend_extends', Path.extend_trans_of_le_half _ _ ht]

private theorem toPath_trans_apply_of_ge (γ : SittingPath I x y) (η : SittingPath I y z)
    {t : unitInterval} (ht : 1 / 2 ≤ (t : ℝ)) :
    (γ.trans η).toPath t = η.toPath.extend (2 * t - 1) := by
  rw [trans_toPath, ← Path.extend_extends', Path.extend_trans_of_half_le _ _ ht]

private theorem contMDiff_comp_val {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ fun t : unitInterval ↦ a t :=
  ha.contMDiff.comp contMDiff_subtypeVal_Icc

/-- The smooth step of `TauCeti.SittingPath.ofPath`, as a real function. -/
private def step (u : ℝ) : ℝ :=
  collaredSmoothTransitionUnit u

@[fun_prop]
private theorem contDiff_step : ContDiff ℝ ∞ step :=
  contDiff_coe_collaredSmoothTransitionUnit

private theorem step_of_le {u : ℝ} (hu : u ≤ 1 / 4) : step u = 0 :=
  congrArg Subtype.val (collaredSmoothTransitionUnit_eq_zero_of_le hu)

private theorem step_of_ge {u : ℝ} (hu : 3 / 4 ≤ u) : step u = 1 :=
  congrArg Subtype.val (collaredSmoothTransitionUnit_eq_one_of_ge hu)

private theorem step_mem (u : ℝ) : step u ∈ Icc (0 : ℝ) 1 :=
  (collaredSmoothTransitionUnit u).property

private theorem extend_ofPath_eq (γ : SittingPath I x y) (u : ℝ) :
    (SittingPath.ofPath γ.toPath γ.contMDiff).toPath.extend u = γ.toPath.extend (step u) :=
  extend_ofPath _ _ u

/-- Concatenation with a constant path on the left does not change the thin homotopy class. -/
theorem refl_trans (γ : SittingPath I x y) : ThinHomotopic ((SittingPath.refl I x).trans γ) γ := by
  refine of_extend γ (contMDiff_comp_val (a := fun t ↦ 2 * t - 1) (by fun_prop))
    contMDiff_subtypeVal_Icc (fun t ↦ ?_) (fun t ↦ (γ.toPath.extend_extends' t).symm)
    (by simp) (by simp) (by norm_num) (by simp)
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · rw [toPath_trans_apply_of_le _ _ ht, refl_toPath, Path.refl_extend, ContinuousMap.const_apply,
      Path.extend_of_le_zero _ (by linarith)]
  · rw [toPath_trans_apply_of_ge _ _ ht]

/-- Concatenation with a constant path on the right does not change the thin homotopy class. -/
theorem trans_refl (γ : SittingPath I x y) : ThinHomotopic (γ.trans (SittingPath.refl I y)) γ := by
  refine of_extend γ (contMDiff_comp_val (a := fun t ↦ 2 * t) (by fun_prop))
    contMDiff_subtypeVal_Icc (fun t ↦ ?_) (fun t ↦ (γ.toPath.extend_extends' t).symm)
    (by simp) (by simp) (by norm_num) (by simp)
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · rw [toPath_trans_apply_of_le _ _ ht]
  · rw [toPath_trans_apply_of_ge _ _ ht, refl_toPath, Path.refl_extend, ContinuousMap.const_apply,
      Path.extend_of_one_le _ (by linarith)]

/-- A path followed by its reversal is thinly homotopic to the constant path. -/
theorem trans_symm (γ : SittingPath I x y) :
    ThinHomotopic (γ.trans γ.symm) (SittingPath.refl I x) := by
  -- After flattening `γ` by the smooth step, both paths run along `γ`, the second one with
  -- constant parameter `0`.
  refine ((ofPath γ).symm.hcomp (ofPath γ).symm.symm₂).trans ?_
  have hφ := contMDiff_comp_val (a := fun t ↦ step (2 * t) * step (2 - 2 * t)) (by fun_prop)
  obtain ⟨ε, hε, hx⟩ := γ.exists_extend_eq_source
  have hrest {t₀ : unitInterval} (h : step (2 * t₀) * step (2 - 2 * t₀) = 0) :
      ∀ᶠ t : unitInterval in 𝓝 t₀, ∀ u ∈ uIcc (step (2 * t) * step (2 - 2 * t)) 0,
        γ.toPath.extend u = x := by
    filter_upwards [hφ.continuous.continuousAt.eventually_lt_const (h.trans_lt hε)] with t ht u hu
    exact hx u (hu.2.trans_lt (max_lt ht hε))
  refine of_comp γ.contMDiff_extend hφ (contMDiff_const (c := (0 : ℝ))) (fun t ↦ ?_)
    (fun t ↦ by simp) (hrest (t₀ := 0) (by norm_num [step_of_le]))
    (hrest (t₀ := 1) (by norm_num [step_of_le]))
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · rw [toPath_trans_apply_of_le _ _ ht, extend_ofPath_eq,
      step_of_ge (u := 2 - 2 * (t : ℝ)) (by linarith), mul_one]
  · rw [toPath_trans_apply_of_ge _ _ ht, symm_toPath, Path.extend_symm_apply, extend_ofPath_eq,
      step_of_ge (u := 2 * (t : ℝ)) (by linarith), one_mul]
    ring_nf

/-- The reversal of a path followed by the path is thinly homotopic to the constant path. -/
theorem symm_trans (γ : SittingPath I x y) :
    ThinHomotopic (γ.symm.trans γ) (SittingPath.refl I y) := by
  simpa only [symm_symm] using trans_symm γ.symm

/-- Concatenation of paths is associative up to thin homotopy. -/
theorem trans_assoc {w : M} (γ : SittingPath I x y) (η : SittingPath I y z)
    (ζ : SittingPath I z w) :
    ThinHomotopic ((γ.trans η).trans ζ) (γ.trans (η.trans ζ)) := by
  -- After flattening the three paths by the smooth step, the left-hand side runs along the
  -- right-hand side, whose three pieces have lengths `1 / 2`, `1 / 4` and `1 / 4`.
  refine (((ofPath γ).symm.hcomp (ofPath η).symm).hcomp (ofPath ζ).symm).trans ?_
  refine of_extend (γ.trans (η.trans ζ)) (contMDiff_comp_val
      (a := fun t ↦ step (4 * t) / 2 + step (4 * t - 1) / 4 + step (2 * t - 1) / 4) (by fun_prop))
    contMDiff_subtypeVal_Icc (fun t ↦ ?_) (fun t ↦ (Path.extend_extends' _ t).symm)
    (by norm_num [step_of_le]) (by simp) (by norm_num [step_of_ge]) (by simp)
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · rw [toPath_trans_apply_of_le _ _ ht, trans_toPath, trans_toPath, trans_toPath,
      step_of_le (u := 2 * (t : ℝ) - 1) (by linarith)]
    have h := step_mem (4 * (t : ℝ) - 1)
    rcases le_total (t : ℝ) (1 / 4) with ht' | ht'
    · rw [Path.extend_trans_of_le_half _ _ (by linarith), extend_ofPath_eq,
        step_of_le (u := 4 * (t : ℝ) - 1) (by linarith),
        Path.extend_trans_of_le_half _ _ (by linarith [(step_mem (4 * (t : ℝ))).2])]
      ring_nf
    · rw [Path.extend_trans_of_half_le _ _ (by linarith), extend_ofPath_eq,
        step_of_ge (u := 4 * (t : ℝ)) (by linarith),
        Path.extend_trans_of_half_le _ _ (by linarith [h.1]),
        Path.extend_trans_of_le_half _ _ (by linarith [h.2])]
      ring_nf
  · have h := (step_mem (2 * (t : ℝ) - 1)).1
    rw [toPath_trans_apply_of_ge _ _ ht, extend_ofPath_eq, trans_toPath, trans_toPath,
      step_of_ge (u := 4 * (t : ℝ)) (by linarith), step_of_ge (u := 4 * (t : ℝ) - 1) (by linarith),
      Path.extend_trans_of_half_le _ _ (by linarith),
      Path.extend_trans_of_half_le _ _ (by linarith)]
    ring_nf

end ThinHomotopic

/-- **Thin homotopies need not rest near the boundary.** Two paths with sitting instants are thinly
homotopic as soon as they are joined by a smooth homotopy with fixed ends whose differential has
rank at most one. -/
theorem thinHomotopic_iff_exists_isThin : ThinHomotopic γ₀ γ₁ ↔
    ∃ F : γ₀.toPath.Homotopy γ₁.toPath, IsThin ((𝓡∂ 1).prod (𝓡∂ 1)) I F := by
  refine ⟨fun ⟨F, hF⟩ ↦ ⟨F, hF.isThin⟩, fun ⟨F, hF⟩ ↦ ?_⟩
  -- Running through both parameters of `F` along the smooth step makes `F` rest near the boundary.
  -- It then joins the reparametrizations of `γ₀` and `γ₁` by the smooth step.
  refine (ThinHomotopic.ofPath γ₀).symm.trans (.trans ?_ (.ofPath γ₁))
  let β : C^∞⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯ := collaredSmoothTransitionMap le_rfl
  have hβ₀ : ∀ᶠ t in 𝓝 0, β t = 0 := collaredSmoothTransitionMap_eventually_eq_zero le_rfl
  have hβ₁ : ∀ᶠ t in 𝓝 1, β t = 1 := collaredSmoothTransitionMap_eventually_eq_one le_rfl
  let G : (ofPath γ₀.toPath γ₀.contMDiff).toPath.Homotopy (ofPath γ₁.toPath γ₁.contMDiff).toPath :=
    { toFun := fun p ↦ F (β p.1, β p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun t ↦ (congrArg (fun s ↦ F (s, β t)) hβ₀.self_of_nhds).trans
        (F.apply_zero _)
      map_one_left := fun t ↦ (congrArg (fun s ↦ F (s, β t)) hβ₁.self_of_nhds).trans
        (F.apply_one _)
      prop' := by
        rintro s t (rfl | rfl)
        · exact ((congrArg (fun t ↦ F (β s, t)) hβ₀.self_of_nhds).trans (F.source _)).trans
            (Path.source _).symm
        · exact ((congrArg (fun t ↦ F (β s, t)) hβ₁.self_of_nhds).trans (F.target _)).trans
            (Path.target _).symm }
  exact ⟨G, hF.comp_contMDiff ((β.contMDiff.comp contMDiff_fst).prodMk
      (β.contMDiff.comp contMDiff_snd)),
    hβ₀.mono fun t ht s ↦ (congrArg (fun t ↦ F (β s, t)) ht).trans (F.source _),
    hβ₁.mono fun t ht s ↦ (congrArg (fun t ↦ F (β s, t)) ht).trans (F.target _),
    hβ₀.mono fun s hs t ↦ (congrArg (fun s ↦ F (s, β t)) hs).trans (F.apply_zero _),
    hβ₁.mono fun s hs t ↦ (congrArg (fun s ↦ F (s, β t)) hs).trans (F.apply_one _)⟩

end SittingPath

end TauCeti
