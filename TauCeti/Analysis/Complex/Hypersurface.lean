/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Analysis.Analytic.ImplicitFunction
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Analytic discs in a complex hypersurface

In complex dimension at least two, every open set meeting the zero locus of a scalar
holomorphic function contains an injectively parametrized analytic disc in that locus.
The disc need not pass through the given zero. This is useful for ruling out critical
points of injective holomorphic maps by applying the result to their Jacobian.

We follow the hypersurface argument of Curry and Lebl, *Tasty Bits of Several Complex
Variables* (arXiv:2411.01056, Theorem 1.9), using Rouché's theorem for persistence of zeros
on transverse slices. Mathlib's implicit function coordinates straighten a regular equation
vanishing on the zero locus, even when the original function has only multiple zeros.
-/

public section

open Set Function Filter Metric Module
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- If the zeros of a holomorphic germ at the origin are confined to the coordinate
hyperplane and include the origin, then they fill that hyperplane near the origin. -/
theorem AnalyticAt.eventually_eq_zero_of_eq_zero_imp_fst_eq_zero {f : ℂ × E → ℂ}
    (hf : AnalyticAt ℂ f (0, 0)) (h0 : f (0, 0) = 0)
    (hz : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : E)), f p = 0 → p.1 = 0) :
    ∀ᶠ y in 𝓝 (0 : E), f (0, y) = 0 := by
  have ht : Tendsto (fun z : ℂ ↦ (z, (0 : E))) (𝓝 0) (𝓝 (0, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.eventually_iff.mp
    (ht.eventually (hf.eventually_analyticAt.and (eventually_eventually_nhds.mpr hz)))
  have hnear : ∀ᶠ y in 𝓝 (0 : E), ∀ z ∈ closedBall (0 : ℂ) r,
      AnalyticAt ℂ f (z, y) ∧ (f (z, y) = 0 → z = 0) := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro z h
    exact (continuous_swap.tendsto (0, z)).eventually
      ((hball h).1.eventually_analyticAt.and (hball h).2)
  have hbound : ∀ᶠ y in 𝓝 (0 : E), ∀ z ∈ sphere (0 : ℂ) r,
      ‖f (z, 0) - f (z, y)‖ < ‖f (z, 0)‖ := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro z h
    obtain ⟨ha, he⟩ := hball (sphere_subset_closedBall h)
    have hn : f (z, 0) ≠ 0 := fun e ↦ (ne_of_mem_sphere h hr.ne') (he.self_of_nhds e)
    have hc : ContinuousAt (fun p : E × ℂ ↦ f (p.2, 0)) (0, z) :=
      ha.continuousAt.comp (f := fun p : E × ℂ ↦ (p.2, 0)) (by fun_prop)
    have hc' : ContinuousAt (fun p : E × ℂ ↦ f p.swap) (0, z) :=
      ha.continuousAt.comp (f := Prod.swap) continuous_swap.continuousAt
    exact (hc.sub hc').norm.eventually_lt
      hc.norm (by simpa using norm_pos_iff.mpr hn)
  filter_upwards [hnear, hbound] with y hy hb
  have ha (w : E) (hw : ∀ z ∈ closedBall (0 : ℂ) r,
      AnalyticAt ℂ f (z, w) ∧ (f (z, w) = 0 → z = 0)) :
      AnalyticOnNhd ℂ (fun z ↦ f (z, w)) (closedBall 0 r) :=
    fun z h ↦ (hw z h).1.comp₂ analyticAt_id analyticAt_const
  obtain ⟨z, h, he⟩ := (TauCeti.rouche_exists_eq_zero_iff (ha 0 hnear.self_of_nhds) (ha y hy) hb).mp
    ⟨0, mem_ball_self hr, h0⟩
  rwa [(hy z (ball_subset_closedBall h)).2 he] at he

variable {f : E → ℂ} {U : Set E} {a : E}

-- Unless the germ is zero, some derivative vanishes on the whole zero locus but has
-- nonzero differential at one of its points. Otherwise all derivatives vanish there.
private theorem exists_regular_equation (hf : AnalyticOnNhd ℂ f U)
    (ha : a ∈ U) (h0 : f a = 0) (hne : ¬ ∀ᶠ x in 𝓝 a, f x = 0) :
    ∃ (g : E → ℂ) (p : E), AnalyticOnNhd ℂ g U ∧ p ∈ U ∧ f p = 0 ∧
      (∀ x ∈ U, f x = 0 → g x = 0) ∧ fderiv ℂ g p ≠ 0 := by
  by_contra! h
  have hd (n : ℕ) (v : Fin n → E) (p : E) (hp : p ∈ U) (hz : f p = 0) :
      iteratedFDeriv ℂ n f p v = 0 := by
    induction n generalizing p with
    | zero => simpa using hz
    | succ n ih =>
      have ha' := hf.iteratedFDeriv n
      rw [(ha' p hp).differentiableAt.iteratedFDeriv_succ_apply_left']
      have hg : AnalyticOnNhd ℂ (fun x ↦ iteratedFDeriv ℂ n f x (Fin.tail v)) U :=
        fun x hx ↦ ((ContinuousMultilinearMap.apply ℂ (fun _ ↦ E) ℂ (Fin.tail v)).analyticAt _).comp
          (ha' x hx)
      rw [h _ p hg hp hz (ih (Fin.tail v))]
      simp
  obtain ⟨q, r, hq⟩ := hf a ha
  apply hne
  have ht : Tendsto (fun x ↦ x - a) (𝓝 a) (𝓝 0) := by
    simpa using (tendsto_id (α := E) (x := 𝓝 a)).sub_const a
  filter_upwards [ht.eventually (eball_mem_nhds _ hq.r_pos)] with x hx
  have hs := hq.hasSum_iteratedFDeriv hx
  simpa [hd _ _ a ha h0] using hs.unique (by simp [hd _ _ a ha h0] : HasSum _ (0 : ℂ))

-- In implicit function coordinates the auxiliary equation cuts out the coordinate
-- hyperplane. The slice theorem above gives the reverse inclusion of germs.
private theorem eventually_zero_in_implicit_chart [CompleteSpace E] {g : E → ℂ}
    (hf : AnalyticAt ℂ f a) (h0 : f a = 0) (hg : AnalyticAt ℂ g a)
    (hsub : ∀ᶠ x in 𝓝 a, f x = 0 → g x = 0)
    (hr : (fderiv ℂ g a).range = ⊤) :
    ∃ (φ : (fderiv ℂ g a).ker → E) (s : Set (fderiv ℂ g a).ker),
      φ 0 = a ∧ AnalyticAt ℂ φ 0 ∧ s ∈ 𝓝 0 ∧ InjOn φ s ∧ ∀ᶠ y in 𝓝 0, f (φ y) = 0 := by
  have hd := hg.hasStrictFDerivAt
  have hga := hsub.self_of_nhds h0
  have ha := hd.analyticAt_implicitFunction hr hg
  have he := hd.implicitFunction_apply_image hr
  have hm := hd.map_implicitFunction_eq hr
  obtain ⟨s, hs, hi, -⟩ := hd.exists_mem_nhds_injOn_implicitFunction hr
  rw [hga] at ha he hm hi
  refine ⟨_, s, he, ha.comp₂ analyticAt_const analyticAt_id, hs, hi, ?_⟩
  apply (hf.comp_of_eq ha he).eventually_eq_zero_of_eq_zero_imp_fst_eq_zero
  · simp [uncurry, he, h0]
  have ht := ha.continuousAt.tendsto
  simp only [uncurry, he] at ht
  filter_upwards [ht.eventually hsub, hm] with p hp hmem hfp
  exact hmem.symm.trans (hp hfp)

private theorem disc_of_parametrization {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace E] {φ : V → E} {s : Set V} (ha : AnalyticAt ℂ φ 0)
    (hs : s ∈ 𝓝 0) (hi : InjOn φ s) (hu : ∀ᶠ y in 𝓝 0, φ y ∈ U ∧ f (φ y) = 0)
    {v : V} (hv : v ≠ 0) :
    ∃ (γ : ℂ → E) (r : ℝ), 0 < r ∧ AnalyticOnNhd ℂ γ (ball 0 r) ∧
      InjOn γ (ball 0 r) ∧ ∀ z ∈ ball 0 r, γ z ∈ U ∧ f (γ z) = 0 := by
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have hγ := ha.comp_of_eq (L.analyticAt 0) (map_zero L)
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa using (L.continuous.tendsto 0)
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
    (hγ.eventually_analyticAt.and (ht.eventually ((eventually_mem_set.mpr hs).and hu)))
  exact ⟨φ ∘ L, r, hr, fun _ hz ↦ (h hz).1,
    hi.comp (smul_left_injective ℂ hv).injOn (fun _ hz ↦ (h hz).2.1),
    fun _ hz ↦ (h hz).2.2⟩

/-- In complex dimension at least two an open set meeting the zero locus of a holomorphic
function contains an injectively parametrized analytic disc in that locus. The centre
of the disc may be a different zero from the one supplied. -/
theorem AnalyticOnNhd.exists_injOn_ball_eq_zero [FiniteDimensional ℂ E]
    (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U) (ha : a ∈ U) (h0 : f a = 0)
    (hdim : 1 < finrank ℂ E) :
    ∃ (γ : ℂ → E) (r : ℝ), 0 < r ∧ AnalyticOnNhd ℂ γ (ball 0 r) ∧
      InjOn γ (ball 0 r) ∧ ∀ z ∈ ball 0 r, γ z ∈ U ∧ f (γ z) = 0 := by
  have := FiniteDimensional.completeSpace ℂ E
  by_cases h : ∀ᶠ x in 𝓝 a, f x = 0
  · obtain ⟨v, hv⟩ := finrank_pos_iff_exists_ne_zero.mp (zero_lt_one.trans hdim)
    have ht : Tendsto (fun y ↦ a + y) (𝓝 0) (𝓝 a) := by
      simpa using (show Continuous (fun y ↦ a + y) by fun_prop).tendsto 0
    exact disc_of_parametrization (φ := fun y ↦ a + y) (analyticAt_const.add analyticAt_id)
      univ_mem (add_right_injective a).injOn
      (ht.eventually ((eventually_mem_set.mpr (hU.mem_nhds ha)).and h)) hv
  obtain ⟨g, p, hg, hp, hz, hsub, hne⟩ := exists_regular_equation hf ha h0 h
  have hr : (fderiv ℂ g p).range = ⊤ := LinearMap.range_eq_top.mpr
    (ContinuousLinearMap.surjective_iff_ne_zero.mpr hne)
  obtain ⟨φ, s, he, hφ, hs, hi, hzero⟩ := eventually_zero_in_implicit_chart
    (hf p hp) hz (hg p hp) (eventually_of_mem (hU.mem_nhds hp) hsub) hr
  have hk := Dual.finrank_ker_add_one_of_ne_zero
    (ContinuousLinearMap.toLinearMap_eq_zero.not.mpr hne)
  obtain ⟨v, hv⟩ := finrank_pos_iff_exists_ne_zero.mp
    (show 0 < finrank ℂ (fderiv ℂ g p).ker by omega)
  exact disc_of_parametrization hφ hs hi
    ((hφ.continuousAt.eventually (eventually_mem_set.mpr (hU.mem_nhds (he.symm ▸ hp)))).and
      hzero) hv
