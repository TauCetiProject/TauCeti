/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Period
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.NormalCollar.BandComplement
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.NormalCollar.Crossing.Form
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# The period of a normal crossing

A loop which crosses the compact collar once and returns off the support of the crossing form
has period one. Thus the exactness of the crossing form forces separation. The crossing form
comes from Bott and Tu's construction. The use of exactness to prove separation follows Lima's
argument for hypersurfaces in Euclidean space.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Chapter I, §5.
* E. L. Lima, *The Jordan–Brouwer separation theorem for smooth hypersurfaces*,
  American Mathematical Monthly 95 (1988), 39–42.
-/

public section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

namespace TauCeti.NormalCollar

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  {c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N ∞} {ε r s : ℝ} {f : M → N}

omit [CompactSpace M] [T2Space N] [FiniteDimensional ℝ V] [IsManifold J ∞ N] in
/-- The normal segment lies in the image of the collar. -/
private theorem exists_path_normalSegment
    (hc : c.toOpenPartialHomeomorph.source = univ ×ˢ Ioo (-ε) ε)
    (hr : 0 ≤ r) (hre : r < ε) (x : M) :
    JoinedIn c.target (c (x, -r)) (c (x, r)) := by
  have hs : MapsTo (Prod.mk x) (Icc (-r) r) c.source := by
    intro t ht
    rw [← c.toOpenPartialHomeomorph_source, hc]
    exact ⟨mem_univ _, Icc_subset_Ioo (neg_lt_neg hre) hre ht⟩
  have hcont : ContinuousOn (fun t ↦ c (x, t)) (Icc (-r) r) :=
    c.contMDiffOn.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hs
  exact ((JoinedIn.of_segment_subset (segment_eq_Icc (by linarith)).subset).map hcont).mono
    (image_subset_iff.2 fun _ ht ↦ c.map_source (hs ht))

omit [CompactSpace M] in
private theorem pathClassIntegral_normalSegment {α : RoughForm J N ℝ 1}
    (hα : IsSmoothForm J 1 α) (hd : mextDeriv α = 0)
    (hc : c.toOpenPartialHomeomorph.source = univ ×ˢ Ioo (-ε) ε) (hr : 0 < r) (hre : r < ε)
    (x : M) {χ : ℝ → ℝ} (hχpos : χ r = 1) (hχneg : χ (-r) = 0)
    (hcut : IsPrimitiveOn α (χ ∘ coordinate c.toOpenPartialHomeomorph) c.target)
    (p : Path (c (x, -r)) (c (x, r))) (hp : ∀ t, p t ∈ c.target) :
    pathClassIntegral α (.mk p) = 1 := by
  rw [pathClassIntegral_mk_eq_sub_of_isPrimitiveOn hα hd hcut p hp]
  have hp'' : coordinate c.toOpenPartialHomeomorph (c (x, r)) = r := by
    simpa only [c.toFun'_toOpenPartialHomeomorph] using
      coordinate_apply ((mem_source_iff hc).2 ⟨by linarith, hre⟩)
  have hm'' : coordinate c.toOpenPartialHomeomorph (c (x, -r)) = -r := by
    simpa only [c.toFun'_toOpenPartialHomeomorph] using
      coordinate_apply ((mem_source_iff hc).2 ⟨neg_lt_neg hre, by linarith⟩)
  simp only [Function.comp_apply, hp'', hm'', hχpos, hχneg, sub_zero]

/-- If a path in the complement joins the two sides, the crossing form has period one on
the loop made of a normal segment and a pushed-off return path. -/
theorem exists_period_eq_one_of_joinedIn_compl
    (hc : c.toOpenPartialHomeomorph.source = univ ×ˢ Ioo (-ε) ε)
    (hc0 : ∀ x, c.toOpenPartialHomeomorph (x, 0) = f x)
    (hr : 0 < r) (hre : r < ε) (x : M)
    (h : JoinedIn (range f)ᶜ (c (x, r)) (c (x, -r))) :
    ∃ φ : closedForms J N 1, ∃ γ : Additive (FundamentalGroup N (c (x, -r))),
      periodHom (φ.val : RoughForm J N ℝ 1) (c (x, -r)) γ = 1 := by
  let s := r / 2
  have hs : 0 < s := half_pos hr
  have hsr : s < r := half_lt_self hr
  let χ (t : ℝ) := Real.smoothTransition ((t + s) / (2 * s))
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)
  have hχa (t : ℝ) (ht : t < -s) : χ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith) (mul_pos (by norm_num) hs).le)
  have hχb (t : ℝ) (ht : s < t) : χ t = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (mul_pos (by norm_num) hs)).2 (by linarith))
  obtain ⟨α, hα, hd, hband, hcut⟩ :=
    exists_crossingForm hc (neg_lt_neg (hsr.trans hre)) (hsr.trans hre) hχ hχa hχb
  have hα₁ := hα.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  let C := _root_.tsupport (α := V [⋀^Fin 1]→L[ℝ] ℝ) α
  have hzero : IsPrimitiveOn α 0 Cᶜ := by
    refine ⟨(isClosed_tsupport _).isOpen_compl, mdifferentiableOn_const, fun y hy ↦ ?_⟩
    rw [mextDeriv_ofFunction_zero, Pi.zero_apply]
    exact (image_eq_zero_of_notMem_tsupport hy).symm
  obtain ⟨p, hp⟩ := exists_path_normalSegment hc hr.le hre x
  have hreturn : JoinedIn (c '' (univ ×ˢ Icc (-s) s))ᶜ (c (x, r)) (c (x, -r)) := by
    simpa only [c.toFun'_toOpenPartialHomeomorph] using joinedIn_compl_band hc hc0 hr hre hsr x
      (by simpa only [c.toFun'_toOpenPartialHomeomorph] using h)
  obtain ⟨q, hq⟩ := hreturn
  have hpint := pathClassIntegral_normalSegment hα₁ hd hc hr hre x
    (hχb r hsr) (hχa (-r) (neg_lt_neg hsr)) hcut p hp
  have hqint : pathClassIntegral α (.mk q) = 0 := by
    rw [pathClassIntegral_mk_eq_sub_of_isPrimitiveOn hα₁ hd hzero q
      (fun t hc' ↦ hq t (hband hc'))]
    simp
  let φ : closedForms J N 1 := ⟨⟨α, hα.mem_smoothBundleForms⟩, (mem_closedForms J _).2 hd⟩
  refine ⟨φ, Additive.ofMul (FundamentalGroup.fromPath (.mk (p.trans q))), ?_⟩
  rw [periodHom_apply, toMul_ofMul, FundamentalGroup.toPath_fromPath,
    Path.Homotopic.Quotient.mk_trans, pathClassIntegral_trans, hpint, hqint, add_zero]

/-- Opposite collar points cannot be joined in the complement of the hypersurface if the first
de Rham cohomology vanishes. The obstruction is the period of the crossing form. -/
theorem not_joinedIn_compl_of_subsingleton_deRhamCohomology_one
    (hc : c.toOpenPartialHomeomorph.source = univ ×ˢ Ioo (-ε) ε)
    (hc0 : ∀ x, c.toOpenPartialHomeomorph (x, 0) = f x)
    (hr : 0 < r) (hre : r < ε) (x : M)
    (hH : Subsingleton (deRhamCohomology J N 1)) :
    ¬ JoinedIn (range f)ᶜ (c (x, r)) (c (x, -r)) := by
  intro h
  obtain ⟨φ, γ, hγ⟩ := exists_period_eq_one_of_joinedIn_compl hc hc0 hr hre x h
  have hex : φ.val ∈ exactForms J N 1 :=
    (deRhamCohomology.mk_eq_zero_iff J 1 φ).1 (Subsingleton.elim _ _)
  have hper := periodHom_eq_zero_of_mem_exactForms hex (c (x, -r))
  rw [hper, AddMonoidHom.zero_apply] at hγ
  exact zero_ne_one hγ

end TauCeti.NormalCollar
