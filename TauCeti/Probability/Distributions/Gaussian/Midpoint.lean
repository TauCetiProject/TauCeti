/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.IsoperimetricProfile
public import TauCeti.Probability.Distributions.Gaussian.Section
public import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Convex.Distance
import TauCeti.Analysis.Convex.Midpoint.Basic
import TauCeti.Analysis.Convex.Prod
import TauCeti.Analysis.Convex.Recession.Basic
import TauCeti.Probability.Distributions.Gaussian.LargeBall
import TauCeti.Probability.Distributions.Gaussian.PrekopaLeindler

/-!
# Midpoint interpolation for Gaussian sections

For a measurable convex family of sets, the pairs of parameters and admissible Gaussian
levels form a convex set exactly when they are closed under midpoints. Prékopa–Leindler
bounds the section masses from below between two parameters. We can then apply Jensen's
midpoint theorem to the quantiles, capped at a finite height to allow sections of full mass.

For a closed convex family it suffices to test Ehrhard's inequality at weight one half
on closed convex pairs in the ambient space. Orthogonal projection transfers these tests
to subspaces. Applying the criterion to the epigraph of distance gives Gaussian enlargement
and the half-space lower bound for outer Minkowski content.

## References

* A. Ehrhard, *Symétrisation dans l'espace de Gauss*, Math. Scand. 53 (1983), Theorem 3.2.
-/

public section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology TauCeti.Probability
open scoped Pointwise InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (hmid : ∀ ⦃A B : Set E⦄, Convex ℝ A → IsClosed A → Convex ℝ B → IsClosed B →
    ∀ ⦃a b : ℝ⦄, cdf (gaussianReal 0 1) a ≤ (stdGaussian E).real A →
      cdf (gaussianReal 0 1) b ≤ (stdGaussian E).real B →
      cdf (gaussianReal 0 1) ((a + b) / 2) ≤
        (stdGaussian E).real ((2 : ℝ)⁻¹ • A + (2 : ℝ)⁻¹ • B))

include hmid

/-- A midpoint interpolation bound for closed convex sets descends to every subspace
with its own standard Gaussian measure. -/
theorem Submodule.cdf_le_measureReal_stdGaussian_midpoint (F : Submodule ℝ E)
    {A B : Set F} (hA : Convex ℝ A) (hcA : IsClosed A) (hB : Convex ℝ B) (hcB : IsClosed B)
    {a b : ℝ} (ha : cdf (gaussianReal 0 1) a ≤ (stdGaussian F).real A)
    (hb : cdf (gaussianReal 0 1) b ≤ (stdGaussian F).real B) :
    cdf (gaussianReal 0 1) ((a + b) / 2) ≤
      (stdGaussian F).real ((2 : ℝ)⁻¹ • A + (2 : ℝ)⁻¹ • B) := by
  let P := F.orthogonalProjectionOnto
  have he (S : Set F) : (stdGaussian E).real (P ⁻¹' S) = (stdGaussian F).real S :=
    congrArg ENNReal.toReal (F.stdGaussian_preimage_orthogonalProjectionOnto S)
  rw [← he] at ha hb ⊢
  refine (hmid (hA.linear_preimage P.toLinearMap) (hcA.preimage P.continuous)
    (hB.linear_preimage P.toLinearMap) (hcB.preimage P.continuous) ha hb).trans
      (measureReal_mono ?_)
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  rw [mem_preimage, map_add, map_smul, map_smul]
  exact add_mem_add (smul_mem_smul_set hx) (smul_mem_smul_set hy)

namespace Convex

variable {X : Type*} [AddCommGroup X] [Module ℝ X]
  {S : Set (X × E)}

omit hmid in
/-- The lower Gaussian quantile levels of a measurable convex family form a convex set
if and only if they pass the midpoint test. A section of mass zero admits no levels,
and one of mass one admits every real level. No continuity of the section masses is
required. -/
theorem convex_setOf_cdf_le_measureReal_stdGaussian_preimage_prodMk_iff_midpoint
    [MeasurableSpace X] (hs : Convex ℝ S) (hc : MeasurableSet S) :
    Convex ℝ {p : X × ℝ | cdf (gaussianReal 0 1) p.2 ≤
      (stdGaussian E).real (Prod.mk p.1 ⁻¹' S)} ↔
    ∀ x y : X, ∀ a b : ℝ, cdf (gaussianReal 0 1) a ≤ (stdGaussian E).real (Prod.mk x ⁻¹' S) →
      cdf (gaussianReal 0 1) b ≤ (stdGaussian E).real (Prod.mk y ⁻¹' S) →
      cdf (gaussianReal 0 1) ((a + b) / 2) ≤
        (stdGaussian E).real (Prod.mk (midpoint ℝ x y) ⁻¹' S) := by
  constructor
  · intro h x y a b ha hb
    simpa [midpoint_eq_smul_add, Prod.mk_add_mk, Prod.smul_mk, invOf_eq_inv, inv_mul_eq_div] using
      h.midpoint_mem (x := (x, a)) (y := (y, b)) ha hb
  intro htest
  let F (x : X) := (stdGaussian E).real (Prod.mk x ⁻¹' S)
  let Φ := cdf (gaussianReal 0 1)
  have hΦ : StrictMono Φ := strictMono_cdf_gaussianReal 0 one_ne_zero
  have hlevel (a : ℝ) : Convex ℝ {x | Φ a ≤ F x} := by
    simp only [F, measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact (hs.logConcave_measure_preimage_prodMk
      (fun _ h₀ h₁ ↦ hasPrekopaLeindler_stdGaussian E h₀ h₁) hc).convex_ge _
  rintro ⟨x, a⟩ (ha : Φ a ≤ F x) ⟨y, b⟩ (hb : Φ b ≤ F y) u v hu hv huv
  let D := {z | Φ (min a b) ≤ F z}
  have hD : Convex ℝ D := hlevel _
  have hx : x ∈ D := (hΦ.monotone (min_le_left _ _)).trans ha
  have hy : y ∈ D := (hΦ.monotone (min_le_right _ _)).trans hb
  let g (z : X) := (gaussianReal 0 1).quantile (min (F z) (Φ (max a b)))
  have hg (z) (hz : z ∈ D) : Φ (g z) = min (F z) (Φ (max a b)) :=
    cdf_quantile_gaussianReal 0 one_ne_zero
      ⟨lt_min ((cdf_gaussianReal_pos 0 one_ne_zero _).trans_le hz)
        (cdf_gaussianReal_pos 0 one_ne_zero _),
        (min_le_right _ _).trans_lt (cdf_gaussianReal_lt_one 0 one_ne_zero _)⟩
  have hiff (z) (hz : z ∈ D) (t : ℝ) : t ≤ g z ↔ Φ t ≤ F z ∧ t ≤ max a b := by
    rw [← hΦ.le_iff_le, hg z hz, le_min_iff, hΦ.le_iff_le]
  have hcv : ConvexOn ℝ D (-g) := by
    refine hD.convexOn_of_bddAbove_of_midpoint ?_ ?_
    · intro z hz t ht
      refine ⟨-min a b, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      have hp' := hD.segment_subset hz ht hp
      exact neg_le_neg ((hiff p hp' _).mpr ⟨hp', min_le_max⟩)
    · intro z hz t ht
      have hz' := (hiff z hz _).mp le_rfl
      have ht' := (hiff t ht _).mp le_rfl
      simp only [Pi.neg_apply, ← neg_add, neg_div, neg_le_neg_iff]
      exact (hiff _ (hD.midpoint_mem hz ht) _).mpr
        ⟨htest z t _ _ hz'.1 ht'.1, by linarith [hz'.2, ht'.2]⟩
  have h := hcv.2 hx hy hu hv huv
  simp only [Pi.neg_apply, smul_neg, ← neg_add, neg_le_neg_iff] at h
  have hle : u • a + v • b ≤ g (u • x + v • y) := by
    refine le_trans ?_ h
    exact add_le_add (smul_le_smul_of_nonneg_left ((hiff _ hx _).2 ⟨ha, le_max_left _ _⟩) hu)
      (smul_le_smul_of_nonneg_left ((hiff _ hy _).2 ⟨hb, le_max_right _ _⟩) hv)
  exact ((hiff _ (hD hx hy hu hv huv) _).mp hle).1

/-- Ambient midpoint interpolation suffices for joint convexity in the parameter and
the Gaussian level of any closed convex family. -/
theorem convex_setOf_cdf_le_measureReal_stdGaussian_preimage_prodMk_of_midpoint
    [TopologicalSpace X] (hs : Convex ℝ S) (hc : IsClosed S) :
    Convex ℝ {p : X × ℝ | cdf (gaussianReal 0 1) p.2 ≤
      (stdGaussian E).real (Prod.mk p.1 ⁻¹' S)} := by
  let := borel X
  have : BorelSpace X := ⟨rfl⟩
  rw [hs.convex_setOf_cdf_le_measureReal_stdGaussian_preimage_prodMk_iff_midpoint hc.measurableSet]
  intro x y a b ha hb
  have hclosed (p : X) : IsClosed (Prod.mk p ⁻¹' S) :=
    hc.preimage (continuous_const.prodMk continuous_id)
  rw [midpoint_eq_smul_add, invOf_eq_inv, smul_add]
  refine (hmid (hs.preimage_prodMk x) (hclosed x) (hs.preimage_prodMk y) (hclosed y)
    ha hb).trans (measureReal_mono ?_)
  exact hs.smul_preimage_prodMk_add_smul_preimage_prodMk_subset x y
    (by norm_num) (by norm_num) (by norm_num)

variable {C : Set E}

/-- Midpoint interpolation for closed convex sets implies sharp Gaussian enlargement
for every convex set. Gaussian concentration gives a single ray of slope one in the
set of admissible radius and level pairs, hence a recession direction of its closure. -/
theorem cdf_add_le_measureReal_stdGaussian_thickening_of_midpoint (hC : Convex ℝ C)
    {a r : ℝ} (ha : cdf (gaussianReal 0 1) a ≤ (stdGaussian E).real C) (hr : 0 < r) :
    cdf (gaussianReal 0 1) (a + r) ≤ (stdGaussian E).real (Metric.thickening r C) := by
  have hne : C.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, measureReal_empty] at ha
    exact (cdf_gaussianReal_pos 0 one_ne_zero a).not_ge ha
  let S := {p : ℝ × E | infDist p.2 C ≤ p.1}
  have hs : Convex ℝ S := by
    simpa [S, preimage] using hC.convexOn_infDist.convex_epigraph.linear_preimage
      (LinearEquiv.prodComm ℝ ℝ E).toLinearMap
  have hc : IsClosed S := isClosed_le ((continuous_infDist_pt C).comp continuous_snd) continuous_fst
  let D := {p : ℝ × ℝ | cdf (gaussianReal 0 1) p.2 ≤
    (stdGaussian E).real {x | infDist x C ≤ p.1}}
  have hD : Convex ℝ D :=
    hs.convex_setOf_cdf_le_measureReal_stdGaussian_preimage_prodMk_of_midpoint hmid hc
  have h0 : ((0 : ℝ), a) ∈ D :=
    ha.trans (measureReal_mono (fun _ hx ↦ (infDist_zero_of_mem hx).le))
  let M := (∫ y, infDist y C ∂stdGaussian E) + 2
  have hray (t : ℝ) (ht : 0 ≤ t) : (M, (0 : ℝ)) + t • ((1 : ℝ), (1 : ℝ)) ∈ D := by
    simpa [D, M, Prod.mk_add_mk, Prod.smul_mk, add_assoc, add_comm t 2] using
      (lipschitz_infDist_pt C).cdf_gaussianReal_le_measureReal_stdGaussian_setOf_le ht
  have hp : (M, (0 : ℝ)) ∈ D := by simpa using hray 0 le_rfl
  have hv : ((1 : ℝ), (1 : ℝ)) ∈ recessionCone ℝ (closure D) :=
    (hD.closure.mem_recessionCone_iff_of_mem isClosed_closure (subset_closure hp)).mpr
      fun t ht ↦ subset_closure (hray t ht)
  have hΦ : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have ht : Tendsto (fun s : ℝ ↦ cdf (gaussianReal 0 1) (a + s)) (𝓝[<] r)
      (𝓝 (cdf (gaussianReal 0 1) (a + r))) :=
    (hΦ.comp (continuous_const.add continuous_id)).continuousWithinAt
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT hr] with s hs'
  have hcl : (s, a + s) ∈ closure D := by
    simpa [Prod.smul_mk, Prod.mk_add_mk] using
      mem_recessionCone.mp hv _ (subset_closure h0) s hs'.1.le
  have ho : IsOpen {p : ℝ × ℝ | p.1 < r} := isOpen_lt continuous_fst continuous_const
  refine ContinuousWithinAt.closure_le (ho.inter_closure ⟨hs'.2, hcl⟩)
    (hΦ.comp continuous_snd).continuousWithinAt continuousWithinAt_const ?_
  rintro p ⟨hpr, hp'⟩
  exact le_trans hp' (measureReal_mono fun x hx ↦
    (mem_thickening_iff_infDist_lt hne).mpr (lt_of_le_of_lt hx hpr))

/-- The height profile obtained by replacing transverse sections by Gaussian half-lines
is concave wherever the levels are finite, assuming ambient midpoint interpolation. -/
theorem concaveOn_of_cdf_eq_gaussianSectionMass_of_midpoint (hC : Convex ℝ C)
    (hc : IsClosed C) {ν : E} {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ}
    (hf : ∀ t ∈ D, cdf (gaussianReal 0 1) (f t) = gaussianSectionMass ν C t) :
    ConcaveOn ℝ D f := by
  let F := (ℝ ∙ ν)ᗮ
  let L : (ℝ × F) →ₗ[ℝ] E :=
    (LinearMap.fst ℝ ℝ F).smulRight ν + F.subtype.comp (LinearMap.snd ℝ ℝ F)
  have hgraph : Convex ℝ {p : ℝ × ℝ |
      cdf (gaussianReal 0 1) p.2 ≤ gaussianSectionMass ν C p.1} := by
    simp only [gaussianSectionMass_def]
    exact convex_setOf_cdf_le_measureReal_stdGaussian_preimage_prodMk_of_midpoint
      (fun _ _ hA hcA hB hcB _ _ ha hb ↦
        F.cdf_le_measureReal_stdGaussian_midpoint hmid hA hcA hB hcB ha hb)
      (hC.linear_preimage L) (hc.preimage L.continuous_of_finiteDimensional)
  refine ⟨hD, fun x hx y hy a b ha hb hab ↦ ?_⟩
  apply (strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le.mp
  rw [hf _ (hD hx hy ha hb hab)]
  exact hgraph (x := (x, f x)) (y := (y, f y)) (hf x hx).le (hf y hy).le ha hb hab

/-- Gaussian enlargement gives the half-space lower bound for any limiting outer
Minkowski content of a convex set, including the zero and full mass cases. -/
theorem gaussianIsoperimetricProfile_le_of_tendsto_cthickening_of_midpoint
    (hC : Convex ℝ C) {d : ℝ}
    (hd : Tendsto (fun h : ℝ ↦
      ((stdGaussian E).real (Metric.cthickening h C) - (stdGaussian E).real C) / h)
      (𝓝[>] 0) (𝓝 d)) :
    gaussianIsoperimetricProfile ((stdGaussian E).real C) ≤ d := by
  by_cases hm : (stdGaussian E).real C ∈ Ioo (0 : ℝ) 1
  case neg =>
    rw [gaussianIsoperimetricProfile_of_notMem_Ioo hm]
    refine ge_of_tendsto hd ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact div_nonneg (sub_nonneg.mpr (measureReal_mono (self_subset_cthickening C))) hh.le
  let q := (gaussianReal 0 1).quantile ((stdGaussian E).real C)
  have hq : cdf (gaussianReal 0 1) q = (stdGaussian E).real C :=
    cdf_quantile_gaussianReal 0 one_ne_zero hm
  have ht : Tendsto (fun h ↦ (cdf (gaussianReal 0 1) (q + h) -
      cdf (gaussianReal 0 1) q) / h) (𝓝[>] 0) (𝓝 (gaussianPDFReal 0 1 q)) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero q).tendsto_slope_zero_right
  rw [← hq, gaussianIsoperimetricProfile_cdf]
  refine le_of_tendsto_of_tendsto ht hd ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [hq]
  exact div_le_div_of_nonneg_right (sub_le_sub_right
    ((hC.cdf_add_le_measureReal_stdGaussian_thickening_of_midpoint hmid hq.le hh).trans
      (measureReal_mono (thickening_subset_cthickening _ _))) _) hh.le

end Convex
