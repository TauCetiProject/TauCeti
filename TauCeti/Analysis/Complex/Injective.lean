/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Calculus.ImplicitFunction.Data
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Hypersurface
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Injective holomorphic maps in several variables

An injective holomorphic map between open subsets of complex vector spaces of the same
finite dimension has invertible differential everywhere. The local form only requires
injectivity and differentiability on a neighbourhood of the point.

We follow Curry and Lebl, *Tasty Bits of Several Complex Variables* (arXiv:2411.01056,
Theorem 1.9). At a point of positive rank, slice along a regular scalar component of
the map and apply induction to the map between level sets. Thus every singular point
has rank zero. In dimension at least two, a nonempty singular locus contains an analytic
disc by `AnalyticOnNhd.exists_injOn_ball_eq_zero`, and the map would be constant there.
The one-dimensional input is `TauCeti.exists_injOn_nhds_iff_deriv_ne_zero`.
-/

public section

open Set Function Filter Metric Module
open scoped Topology ContDiff

universe u v

variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {f : E → F} {a : E} {s : Set E}

-- A scalar component with nonzero derivative drops the dimensions on both sides by
-- one. Projecting the target to the kernel loses no information on a single level.
private theorem injective_fderiv_of_positive_rank
    (hf : AnalyticAt ℂ f a) (hs : s ∈ 𝓝 a) (hi : InjOn f s)
    (hdim : finrank ℂ E = finrank ℂ F) (hne : fderiv ℂ f a ≠ 0)
    (ih : ∀ {V : Type u} {W : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
      [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
      [FiniteDimensional ℂ W] {g : V → W} {t : Set V},
      finrank ℂ V < finrank ℂ E → finrank ℂ V = finrank ℂ W →
      AnalyticAt ℂ g 0 → t ∈ 𝓝 0 → InjOn g t → Injective (fderiv ℂ g 0)) :
    Injective (fderiv ℂ f a) := by
  have := FiniteDimensional.completeSpace ℂ E
  have := FiniteDimensional.completeSpace ℂ F
  obtain ⟨v, hv⟩ := not_forall.mp (mt ContinuousLinearMap.ext_iff.mpr hne)
  obtain ⟨L, hL⟩ := SeparatingDual.exists_eq_one (R := ℂ) hv
  let D := L.comp (fderiv ℂ f a)
  have hD : D ≠ 0 := fun h ↦ one_ne_zero (hL.symm.trans (DFunLike.congr_fun h v))
  have hL' : L ≠ 0 := fun h ↦ one_ne_zero (hL.symm.trans (DFunLike.congr_fun h _))
  have hsurj : D.range = ⊤ := LinearMap.range_eq_top.mpr
    (ContinuousLinearMap.surjective_iff_ne_zero.mpr hD)
  have hg : HasStrictFDerivAt (L ∘ f) D a := L.hasStrictFDerivAt.comp _ hf.hasStrictFDerivAt
  let ψ := hg.implicitFunction _ _ hsurj ((L ∘ f) a)
  have he : ψ 0 = a := hg.implicitFunction_apply_image hsurj
  have ha : AnalyticAt ℂ ψ 0 :=
    (hg.analyticAt_implicitFunction hsurj ((L.analyticAt _).comp hf)).comp₂
      analyticAt_const analyticAt_id
  obtain ⟨t, ht, hit⟩ := hg.exists_mem_nhds_injOn_implicitFunction hsurj
  obtain ⟨u, hu, hlevel⟩ := (hg.map_implicitFunction_eq hsurj).curry_nhds.self_of_nhds.exists_mem
  have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr
    (ContinuousLinearMap.surjective_iff_ne_zero.mpr hL')
  let e := L.implicitCoordEquiv hr L.ker_closedComplemented_of_finiteDimensional_range
  let P := (ContinuousLinearMap.snd ℂ ℂ L.ker).comp e.toContinuousLinearMap
  have hK := Dual.finrank_ker_add_one_of_ne_zero
    (ContinuousLinearMap.toLinearMap_eq_zero.not.mpr hD)
  have hT := Dual.finrank_ker_add_one_of_ne_zero
    (ContinuousLinearMap.toLinearMap_eq_zero.not.mpr hL')
  have hm : (t ∩ u) ∩ ψ ⁻¹' s ∈ 𝓝 0 :=
    inter_mem (inter_mem ht hu) (ha.continuousAt.preimage_mem_nhds (he.symm ▸ hs))
  have hinj : InjOn (P ∘ f ∘ ψ) ((t ∩ u) ∩ ψ ⁻¹' s) := by
    intro x hx y hy hxy
    refine hit hx.1.1 hy.1.1 (hi hx.2 hy.2 (e.injective (Prod.ext ?_ hxy)))
    simpa only [ψ, e, ContinuousLinearMap.implicitCoordEquiv_apply, comp_apply] using
      (hlevel x hx.1.2).trans (hlevel y hy.1.2).symm
  have hh := ih (V := D.ker) (W := L.ker) (by omega) (by omega)
    ((P.analyticAt _).comp (hf.comp_of_eq ha he)) hm hinj
  have hdf := hf.differentiableAt.hasFDerivAt
  rw [← he] at hdf
  -- The derivative of the slice embeds the kernel of the scalar component.
  have hd := (hg.to_implicitFunction hsurj).hasFDerivAt
  rw [(P.hasFDerivAt.comp _ (hdf.comp 0 hd)).fderiv, he] at hh
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  let y : D.ker := ⟨x, by simp [D, hx]⟩
  have hy := (injective_iff_map_eq_zero _).mp hh y ((congrArg P hx).trans (map_zero P))
  exact congrArg Subtype.val hy

private theorem fderiv_ne_zero_rank_one (hf : AnalyticAt ℂ f a)
    (hs : s ∈ 𝓝 a) (hi : InjOn f s) (hE : finrank ℂ E = 1) (hF : finrank ℂ F = 1) :
    fderiv ℂ f a ≠ 0 := by
  let e : ℂ ≃L[ℂ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  let d : F ≃L[ℂ] ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [hF])
  have ha := (d.analyticAt _).comp (hf.comp_of_eq (e.analyticAt (e.symm a))
    (e.apply_symm_apply a))
  have hn := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).mp
    ⟨e ⁻¹' s, e.continuous.continuousAt.preimage_mem_nhds (by simpa),
      d.injective.injOn.comp (hi.comp e.injective.injOn (mapsTo_preimage _ _)) (mapsTo_univ _ _)⟩
  intro hz
  have hd := hf.differentiableAt.hasFDerivAt
  rw [hz] at hd
  have h' : HasFDerivAt f (0 : E →L[ℂ] F) (e (e.symm a)) := by simpa
  apply hn
  rw [deriv, (d.hasFDerivAt.comp _ (h'.comp _ e.hasFDerivAt)).fderiv]
  simp

-- Every singular point has rank zero. A disc in the singular set therefore contradicts
-- injectivity by the mean value theorem applied on the parameter ball.
private theorem injective_fderiv_of_singular_rank_zero
    (hf : AnalyticOnNhd ℂ f s) (hs : IsOpen s) (ha : a ∈ s) (hi : InjOn f s)
    (hdim : finrank ℂ E = finrank ℂ F) (hn : 1 < finrank ℂ E)
    (hr : ∀ x ∈ s, fderiv ℂ f x ≠ 0 → Injective (fderiv ℂ f x)) :
    Injective (fderiv ℂ f a) := by
  have := FiniteDimensional.completeSpace ℂ F
  have := FiniteDimensional.completeSpace ℂ E
  let e : F ≃L[ℂ] E := ContinuousLinearEquiv.ofFinrankEq hdim.symm
  let J := fun x ↦ LinearMap.det ((e.toContinuousLinearMap.comp (fderiv ℂ f x)).toLinearMap)
  have hJ : AnalyticOnNhd ℂ J s := by
    intro x hx
    have h := ((ContinuousLinearMap.compL ℂ E F E e.toContinuousLinearMap).analyticAt _).comp
      (hf x hx).fderiv
    exact (ContinuousLinearMap.contDiff_det.contDiffAt.comp x h.contDiffAt).analyticAt
  have iffJ (x : E) : J x ≠ 0 ↔ Injective (fderiv ℂ f x) := by
    dsimp only [J]
    rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]
    exact ⟨fun h ↦ Injective.of_comp h, fun h ↦ e.injective.comp h⟩
  by_contra h
  obtain ⟨γ, r, hr', hγ, hiγ, hz⟩ :=
    hJ.exists_injOn_ball_eq_zero hs ha (by_contra fun hn ↦ h ((iffJ a).mp hn))
      (Module.one_lt_rank_of_one_lt_finrank hn)
  have hd : ∀ z ∈ ball (0 : ℂ) r, HasFDerivAt (f ∘ γ) (0 : ℂ →L[ℂ] F) z := by
    intro z hmem
    obtain ⟨hm, h0⟩ := hz z hmem
    have heq : fderiv ℂ f (γ z) = 0 := by
      by_contra hne
      exact (iffJ _).mpr (hr _ hm hne) h0
    simpa [heq] using ((hf _ hm).differentiableAt.hasFDerivAt.comp z
      (hγ z hmem).differentiableAt.hasFDerivAt)
  have hb : ball (0 : ℂ) r ∈ 𝓝[≠] (0 : ℂ) := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr')
  obtain ⟨z, hne, hmem⟩ := (eventually_mem_nhdsWithin.and (eventually_mem_set.mpr hb)).exists
  have hc := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
    (fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hd x hx).fderiv) hmem (mem_ball_self hr')
  exact hne (hiγ hmem (mem_ball_self hr') (hi (hz z hmem).1 (hz 0 (mem_ball_self hr')).1 hc))

private theorem injective_fderiv_aux (n : ℕ) (hE : finrank ℂ E = n)
    (hdim : finrank ℂ E = finrank ℂ F) (hf : AnalyticAt ℂ f a)
    (hs : s ∈ 𝓝 a) (hi : InjOn f s) :
    Injective (fderiv ℂ f a) := by
  induction n using Nat.strong_induction_on generalizing E F with
  | ind n ih =>
    by_cases hn : n = 0
    · have := finrank_zero_iff.mp (hE.trans hn)
      exact injective_of_subsingleton _
    have hpos (x : E) (hx : AnalyticAt ℂ f x) (hxs : s ∈ 𝓝 x)
        (hne : fderiv ℂ f x ≠ 0) : Injective (fderiv ℂ f x) :=
      injective_fderiv_of_positive_rank hx hxs hi hdim hne fun hlt hdim' hg ht hit ↦
        ih _ (hlt.trans_eq hE) rfl hdim' hg ht hit
    by_cases h1 : n = 1
    · exact hpos a hf hs (fderiv_ne_zero_rank_one hf hs hi (hE.trans h1)
        (hdim.symm.trans (hE.trans h1)))
    have := FiniteDimensional.completeSpace ℂ F
    obtain ⟨t, ht, hto, hat⟩ := _root_.mem_nhds_iff.mp (inter_mem hs hf.eventually_analyticAt)
    exact injective_fderiv_of_singular_rank_zero (fun _ hx ↦ (ht hx).2) hto hat
      (hi.mono fun _ hx ↦ (ht hx).1) hdim (by omega) fun x hx ↦
        hpos x (ht hx).2 (mem_of_superset (hto.mem_nhds hx) fun _ hy ↦ (ht hy).1)

/-- The complex derivative of a holomorphic injection between spaces of equal finite
dimension is bijective at every interior point of its domain of injectivity. -/
theorem DifferentiableOn.bijective_fderiv_of_injOn (hf : DifferentiableOn ℂ f s)
    (hs : s ∈ 𝓝 a) (hi : InjOn f s) (hdim : finrank ℂ E = finrank ℂ F) :
    Bijective (fderiv ℂ f a) := by
  have := FiniteDimensional.completeSpace ℂ F
  have ha := (hf.mono interior_subset).analyticOnNhd_of_finiteDimensional isOpen_interior
    a (mem_interior_iff_mem_nhds.mpr hs)
  have h := injective_fderiv_aux _ rfl hdim ha hs hi
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (fderiv ℂ f a).toLinearMap)).mp h⟩

/-- The Jacobian determinant of an injective holomorphic map on an open set never vanishes. -/
theorem DifferentiableOn.det_fderiv_ne_zero_of_injOn {g : E → E}
    (hg : DifferentiableOn ℂ g s) (hs : s ∈ 𝓝 a) (hi : InjOn g s) :
    LinearMap.det (fderiv ℂ g a).toLinearMap ≠ 0 := by
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]
  exact (hg.bijective_fderiv_of_injOn hs hi rfl).injective
