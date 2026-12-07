/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Incidence.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# Graphs transverse to a linear subspace

Let `E` and `F` be finite-dimensional real normed spaces, `b : E → F` a map and `L` a linear
subspace of `E × F`. The graph `{(x, b x)}` of `b` is transverse to `L` at a point `x` of
incidence, `(x, b x) ∈ L`, when the tangent space of the graph and `L` together span `E × F`:

`range (id × Db(x)) ⊔ L = ⊤`.

This file proves the two facts about this condition that a perturbation argument needs.

* **Generic vertical translates are transverse.** If `b` is `C^n` above the Morse–Sard threshold
  `dim L - dim F + 1 ≤ n`, then for almost every `v ∈ F`, for any additive Haar measure, the graph
  of `b + v` is transverse to `L` at every point of incidence
  (`TauCeti.ae_forall_range_id_prod_fderiv_sup_eq_top`). The translates form the family
  `(x, v) ↦ (x, b x + v)`, which is universally transverse to `L`: its derivative
  `(u, w) ↦ (u, Db(x) u + w)` is already onto `E × F`. Parametric transversality
  (`TauCeti.ae_isRegularIncidenceParameter`) then applies to it. When `dim L ≤ dim F`, for instance
  when `L` is the tangent plane of a submanifold of complementary or smaller dimension, `C¹`
  suffices.
* **Transversality over a compact set is `C¹`-open.** If the graph of `b` is transverse to `L`
  at every point of incidence over a compact set `K`, on which `b` and `Db` are continuous, then
  so is the graph of every map `g` with `‖g - b‖ < δ` and `‖Dg - Db‖ < δ` on `K`, for some
  `δ > 0` (`IsCompact.exists_pos_forall_range_id_prod_fderiv_sup_eq_top`). Transversality is the
  surjectivity of `(u, w) ↦ (u, A u) + w` from `E × L` to `E × F`, an open condition on
  `A = Db(x)`, and incidence is a closed condition on `(x, b x)` since `L` is closed.

Together they make a compact piece of a graph transverse to `L` by an arbitrarily small vertical
translation, and keep it transverse under every later perturbation which is small enough in `C¹`
on that piece. A map which is only `C¹` is first smoothed on a compact set, after which no
Morse–Sard threshold is needed: every `C¹` map is `C¹`-close on a compact set to a smooth map
whose graph is transverse to `L`
(`ContDiffOn.exists_contDiff_norm_sub_lt_and_range_id_prod_fderiv_sup_eq_top`).

This is the local step in the proof that transversality of stable and unstable manifolds is
generic: in coordinates in which a level set of a stable manifold is a linear subspace `L`, the
matching level set of an unstable manifold is a graph, which a translation makes transverse to
`L`.

## Main results

* `TauCeti.ae_forall_range_id_prod_fderiv_sup_eq_top`: almost every vertical translate of a
  graph is transverse to `L`.
* `ContDiffOn.exists_contDiff_norm_sub_lt_and_range_id_prod_fderiv_sup_eq_top`: a `C¹` map has
  smooth `C¹`-approximations on compact sets whose graphs are transverse to `L`.
* `IsCompact.exists_pos_forall_range_id_prod_fderiv_sup_eq_top`: transversality to `L` over a
  compact set survives `C¹`-small perturbations.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 3, Theorems 2.1 (transversality is open) and 2.7 (parametric transversality).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2012, Theorem 6.35.
-/

public section

open Filter Function MeasureTheory Metric Module Set
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

namespace TauCeti

/-- **Generic vertical translates of a graph are transverse to a linear subspace.** Let `b : E → F`
be `C^n` above the Morse–Sard threshold `dim L - dim F + 1 ≤ n`, for a linear subspace `L` of
`E × F`. For almost every `v ∈ F`, the graph of `b + v` is transverse to `L` at every point of
incidence: whenever `(x, b x + v) ∈ L`, the tangent space `range (id × Db(x))` of the graph and
`L` span `E × F`. -/
theorem ae_forall_range_id_prod_fderiv_sup_eq_top [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] {n : ℕ∞ω} {b : E → F} (hb : ContDiff ℝ n b)
    (L : Submodule ℝ (E × F)) (hn : ((finrank ℝ L - finrank ℝ F + 1 : ℕ) : ℕ∞ω) ≤ n) :
    ∀ᵐ v ∂μ, ∀ x, (x, b x + v) ∈ L →
      ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ b x)).range ⊔ L = ⊤ := by
  have hn1 : (1 : ℕ∞ω) ≤ n := le_trans (by exact_mod_cast Nat.le_add_left 1 _) hn
  have hbd : Differentiable ℝ b := hb.differentiable (zero_lt_one.trans_le hn1).ne'
  -- The family of vertical translates and its derivative `(u, w) ↦ (u, Db(x) u + w)`.
  set T : E × F → E × F := fun p ↦ (p.1, b p.1 + p.2)
  have hTd (p : E × F) : HasFDerivAt T ((ContinuousLinearMap.fst ℝ E F).prod
      ((fderiv ℝ b p.1).comp (ContinuousLinearMap.fst ℝ E F) + ContinuousLinearMap.snd ℝ E F))
      p :=
    hasFDerivAt_fst.prodMk (((hbd p.1).hasFDerivAt.comp p hasFDerivAt_fst).add hasFDerivAt_snd)
  have hTc : ContDiff ℝ n T := contDiff_fst.prodMk ((hb.comp contDiff_fst).add contDiff_snd)
  -- The family is universally transverse to `L`: its derivative alone is onto `E × F`.
  have htotal : ∀ z, incidenceEquation T L.subtypeL z = 0 →
      Surjective (fderiv ℝ (incidenceEquation T L.subtypeL) z) := by
    rintro ⟨⟨x, y⟩, v⟩ -
    rw [surjective_fderiv_incidenceEquation_iff_surjective_coprod (hTd (x, v)).differentiableAt
      L.subtypeL.differentiableAt, (hTd (x, v)).fderiv]
    rintro ⟨a, c⟩
    exact ⟨((a, c - fderiv ℝ b x a), 0), by simp⟩
  have hn' : ((finrank ℝ E + finrank ℝ L - finrank ℝ (E × F) + 1 : ℕ) : ℕ∞ω) ≤ n := by
    rwa [finrank_prod, Nat.add_sub_add_left]
  filter_upwards [ae_isRegularIncidenceParameter μ hTc L.subtypeL.contDiff htotal hn'] with v hv
  intro x hx
  have hreg := (isRegularIncidenceParameterOn_iff_range_sup_eq_top
    (fun x _ _ _ ↦ (hTd (x, v)).differentiableAt)
    (fun _ _ _ _ ↦ L.subtypeL.differentiableAt)).1
    (isRegularIncidenceParameterOn_univ.2 hv) x ⟨_, hx⟩ (mem_univ _) rfl
  have hslice : fderiv ℝ (fun x' ↦ T (x', v)) x =
      (ContinuousLinearMap.id ℝ E).prod (fderiv ℝ b x) :=
    ((hasFDerivAt_id x).prodMk ((hbd x).hasFDerivAt.add_const v)).fderiv
  rw [hslice, ContinuousLinearMap.fderiv] at hreg
  simpa using hreg

/-- **Smooth transverse approximation of a graph.** Let `b : E → F` be `C¹` on an open set `U`,
let `C ⊆ U` be compact and let `L` be a linear subspace of `E × F`. For every `η > 0` there is a
smooth map `b'`, within `η` of `b` in value and in first derivative on `C`, whose graph is
transverse to `L` at every point of incidence. It is a vertical translate of a smoothing of `b`,
so no Morse–Sard threshold is needed for `b`. -/
theorem _root_.ContDiffOn.exists_contDiff_norm_sub_lt_and_range_id_prod_fderiv_sup_eq_top
    {U C : Set E} {b : E → F} (hb : ContDiffOn ℝ 1 b U) (hU : IsOpen U) (hC : IsCompact C)
    (hCU : C ⊆ U) (L : Submodule ℝ (E × F)) {η : ℝ} (hη : 0 < η) :
    ∃ b' : E → F, ContDiff ℝ ∞ b' ∧
      (∀ x ∈ C, ‖b' x - b x‖ < η ∧ ‖fderiv ℝ b' x - fderiv ℝ b x‖ < η) ∧
      ∀ x, (x, b' x) ∈ L → ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ b' x)).range ⊔ L = ⊤ := by
  -- Smooth `b` on `C`, then translate the smoothing by a small generic vector.
  obtain ⟨g, hg, hgb⟩ :=
    hb.exists_contDiff_norm_sub_lt_and_norm_fderiv_sub_lt hU hC hCU (half_pos hη)
  borelize F
  have hae := ae_forall_range_id_prod_fderiv_sup_eq_top (Measure.addHaar : Measure F) hg L
    (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨v, hv, hvη⟩ := (Measure.dense_of_ae hae).exists_mem_open isOpen_ball
    (nonempty_ball.2 (half_pos hη))
  rw [mem_ball_zero_iff] at hvη
  refine ⟨fun x ↦ g x + v, hg.add contDiff_const, fun x hx ↦ ⟨?_, ?_⟩, fun x hx ↦ ?_⟩
  · calc ‖g x + v - b x‖ = ‖(g x - b x) + v‖ := by rw [add_sub_right_comm]
      _ ≤ ‖g x - b x‖ + ‖v‖ := norm_add_le _ _
      _ < η / 2 + η / 2 := add_lt_add (hgb x hx).1 hvη
      _ = η := add_halves η
  · rw [fderiv_add_const]
    exact (hgb x hx).2.trans (half_lt_self hη)
  · rw [fderiv_add_const]
    exact hv x hx

/-- Surjectivity of `(u, w) ↦ (u, A u) + j w` is an open condition on `A`. -/
private theorem isOpen_setOf_surjective_id_prod_coprod {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (j : W →L[ℝ] E × F) :
    IsOpen {A : E →L[ℝ] F | Surjective (((ContinuousLinearMap.id ℝ E).prod A).coprod j)} := by
  -- The map `A ↦ (id × A).coprod j` is a translate of `A ↦ inr ∘ A ∘ fst`, hence continuous.
  have hΦ : (fun A : E →L[ℝ] F ↦ ((ContinuousLinearMap.id ℝ E).prod A).coprod j) = fun A ↦
      ((ContinuousLinearMap.id ℝ E).prod 0).coprod j +
        (ContinuousLinearMap.inr ℝ E F).comp (A.comp (ContinuousLinearMap.fst ℝ E W)) := by
    funext A; ext <;> simp
  refine isOpen_setOf_surjective.preimage (f := fun A : E →L[ℝ] F ↦
    ((ContinuousLinearMap.id ℝ E).prod A).coprod j) ?_
  rw [hΦ]
  exact continuous_const.add (continuous_const.clm_comp (continuous_id.clm_comp continuous_const))

/-- **Transversality to a linear subspace over a compact set is `C¹`-open.** Let `b : E → F` be a
map such that `b` and `Db` are continuous on a compact set `K`, and whose graph is transverse to a
linear subspace `L` of `E × F` at every point of incidence over `K`. Then for some `δ > 0`, every
map `g` with `‖g x - b x‖ < δ` and `‖Dg(x) - Db(x)‖ < δ` for `x ∈ K` has the same property. -/
theorem _root_.IsCompact.exists_pos_forall_range_id_prod_fderiv_sup_eq_top {K : Set E}
    (hK : IsCompact K) {b : E → F} (hb : ContinuousOn b K) (hb' : ContinuousOn (fderiv ℝ b) K)
    {L : Submodule ℝ (E × F)}
    (htr : ∀ x ∈ K, (x, b x) ∈ L →
      ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ b x)).range ⊔ L = ⊤) :
    ∃ δ > 0, ∀ g : E → F, (∀ x ∈ K, ‖g x - b x‖ < δ ∧ ‖fderiv ℝ g x - fderiv ℝ b x‖ < δ) →
      ∀ x ∈ K, (x, g x) ∈ L →
        ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ g x)).range ⊔ L = ⊤ := by
  -- The triples `(x, y, A)` such that `(x, y) ∈ L` implies `range (id × A) ⊔ L = ⊤` form an open
  -- set: incidence is closed, and transversality is open in `A`.
  let S : Set (E × F × (E →L[ℝ] F)) :=
    {p | (p.1, p.2.1) ∈ L → ((ContinuousLinearMap.id ℝ E).prod p.2.2).range ⊔ L = ⊤}
  have hS : IsOpen S := by
    have hopen := (L.isClosed_of_finiteDimensional.preimage
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).isOpen_compl.union
      ((isOpen_setOf_surjective_id_prod_coprod L.subtypeL).preimage
        (continuous_snd.comp continuous_snd))
    convert hopen using 1
    ext p
    simp [S, imp_iff_not_or, ContinuousLinearMap.surjective_coprod_iff]
  -- The triples of `b` over `K` form a compact subset of `S`, which has a thickening inside `S`.
  have hC : IsCompact ((fun x ↦ (x, b x, fderiv ℝ b x)) '' K) :=
    hK.image_of_continuousOn (continuousOn_id.prodMk (hb.prodMk hb'))
  obtain ⟨δ, hδ, hδS⟩ := hC.exists_thickening_subset_open hS (by
    rintro _ ⟨x, hx, rfl⟩
    exact htr x hx)
  refine ⟨δ, hδ, fun g hg x hx hgx ↦ ?_⟩
  have hmem : (x, g x, fderiv ℝ g x) ∈ thickening δ ((fun x ↦ (x, b x, fderiv ℝ b x)) '' K) := by
    refine mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hx, ?_⟩
    rw [Prod.dist_eq, Prod.dist_eq, dist_self]
    simp only [dist_eq_norm]
    exact max_lt hδ (max_lt (hg x hx).1 (hg x hx).2)
  exact (hδS hmem : (x, g x, fderiv ℝ g x) ∈ S) hgx

end TauCeti
