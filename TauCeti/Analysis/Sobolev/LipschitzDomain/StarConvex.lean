/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import Mathlib.Analysis.Convex.Star
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.Analysis.Convex.Star
import TauCeti.MeasureTheory.Function.Lp.MeanZero
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Star-shaped patches of a Lipschitz domain

A bounded Lipschitz domain is a finite union of open sets star-convex about every point
of a ball. This allows a smooth averaging weight in Bogovskii's formula for the divergence
equation whose support keeps all the segments of integration inside the patch.

Near the boundary, narrow the chart cylinder horizontally until a cap near its top
sees the entire part of the domain inside the cylinder.

For a connected domain, `IsConnected.exists_sum_integral_eq_zero` gives bounded linear
maps to the local Lᵖ spaces. For data of integral zero, the pieces have zero integral on
their own patches and recover the original data after extension by zero.

For the application to the Stokes inf-sup condition see A. Ern and J.-L. Guermond,
*Finite Elements II*, Lemma 53.9, p. 409. The support property of Bogovskii's formula
is formalized in `TauCeti.tsupport_bogovskiiField_subset`.
-/

public section

open Metric TauCeti
open scoped NNReal

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set F}

namespace IsLipschitzChart

variable {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {K : ℝ≥0} {h r : ℝ}

/-- Every point of the chart cylinder above height `γ 0 + 3Kr`
is a star centre for the part of the domain in the cylinder. -/
theorem starConvex_inter_preimage_normalCylinder (hc : IsLipschitzChart Ω e γ K h r)
    {x : F} (hx : e x ∈ normalCylinder h r) (ht : γ 0 + 3 * K * r < (e x).fst) :
    StarConvex ℝ x (Ω ∩ e ⁻¹' normalCylinder h r) := by
  rw [starConvex_iff_segment_subset]
  rintro y ⟨hy, hyc⟩ z hz
  have hz' : e z ∈ segment ℝ (e y) (e x) := by
    rw [segment_symm] at hz
    have him : e '' segment ℝ y x = segment ℝ (e y) (e x) :=
      image_segment ℝ (e.toAffineEquiv : F →ᵃ[ℝ] WithLp 2 (ℝ × E)) y x
    rw [← him]
    exact mem_image_of_mem e hz
  have hzc := (convex_normalCylinder h r).segment_subset hyc hx hz'
  refine ⟨(hc.mem_iff hzc).2 ?_, hzc⟩
  have hbase := (hc.mem_iff hyc).1 hy
  have htop : γ (e y).snd + K * ‖(e x).snd - (e y).snd‖ < (e x).fst := by
    have hyb := (mem_normalCylinder.mp hyc).2.2
    have hxb := (mem_normalCylinder.mp hx).2.2
    have hg := hc.lipschitzWith.dist_le_mul (e y).snd 0
    rw [Real.dist_eq, dist_zero_right] at hg
    have hd := (norm_sub_le (e x).snd (e y).snd).trans (add_le_add hxb.le hyb.le)
    linarith only [ht, (abs_le.mp hg).2, mul_le_mul_of_nonneg_left hd K.coe_nonneg,
      mul_le_mul_of_nonneg_left hyb.le K.coe_nonneg]
  rw [segment_eq_image'] at hz'
  obtain ⟨t, ⟨ht₀, ht₁⟩, he⟩ := hz'
  have hl := hc.lipschitzWith.dist_le_mul ((e y).snd + t • ((e x).snd - (e y).snd)) (e y).snd
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀] at hl
  rw [← he]
  simp only [WithLp.add_snd, WithLp.smul_snd, WithLp.sub_snd, WithLp.add_fst, WithLp.smul_fst,
    WithLp.sub_fst, smul_eq_mul]
  rcases ht₀.eq_or_lt with ht₀ | ht₀
  · simpa [← ht₀] using hbase
  linarith only [(abs_le.mp hl).2, mul_lt_mul_of_pos_left htop ht₀,
    mul_le_mul_of_nonneg_left hbase.le (sub_nonneg.mpr ht₁)]

end IsLipschitzChart

namespace IsLipschitzDomain

/-- Every point of the closure has an open neighbourhood cutting out a patch star-convex
about every point of an interior ball. -/
theorem exists_starConvex_inter (hΩ : Ω.IsLipschitzDomain E) {x : F} (hx : x ∈ closure Ω) :
    ∃ U : Set F, IsOpen U ∧ x ∈ U ∧ ∃ c : F, ∃ ρ > 0, ball c ρ ⊆ Ω ∩ U ∧
      ∀ y ∈ ball c ρ, StarConvex ℝ y (Ω ∩ U) := by
  by_cases h : x ∈ Ω
  · obtain ⟨ρ, hρ, hsub⟩ := isOpen_iff.mp hΩ.isOpen x h
    refine ⟨ball x ρ, isOpen_ball, mem_ball_self hρ, x, ρ, hρ, ?_⟩
    rw [inter_eq_self_of_subset_right hsub]
    exact ⟨Subset.rfl, fun _ hy ↦ (convex_ball x ρ).starConvex hy⟩
  have hfr : x ∈ frontier Ω := ⟨hx, fun h' ↦ h (interior_subset h')⟩
  obtain ⟨e₀, γ₀, K, a₀, b₀, hc₀, hx₀⟩ :=
    isLipschitzDomain_iff_exists_mem_normalCylinder.mp hΩ x hfr
  obtain ⟨e, γ, a, b, hc, hex⟩ := hc₀.exists_isLipschitzChart_eq_zero hx₀
  have ha := hc.height_pos
  have hb := hc.radius_pos
  let r := min b (a / (8 * (K + 1)))
  have hr : 0 < r := by unfold r; positivity
  have hkr : 3 * K * r < a / 2 := by
    have hr' : r ≤ a / (8 * (K + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at hr'
    linarith
  have hc' := hc.mono ha hr le_rfl (min_le_left _ _)
  let U := e ⁻¹' normalCylinder a r
  have hu : IsOpen U := (isOpen_normalCylinder a r).preimage e.continuous
  have hxU : x ∈ U := mem_preimage.mpr (hex ▸ zero_mem_normalCylinder ha hr)
  refine ⟨U, hu, hxU, ?_⟩
  let c := e.symm (WithLp.toLp 2 (a / 2, (0 : E)))
  have hcap : IsOpen (U ∩ {y | 3 * K * r < (e y).fst}) :=
    hu.inter (isOpen_lt continuous_const ((WithLp.prod_continuous_ofLp 2 ℝ E).fst.comp
      e.continuous))
  have hmem : c ∈ U ∩ {y | 3 * K * r < (e y).fst} := by
    simp only [c, U, mem_inter_iff, mem_preimage, mem_ofPred_eq, e.apply_symm_apply,
      mem_normalCylinder, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero]
    exact ⟨⟨by linarith, by linarith, hr⟩, hkr⟩
  obtain ⟨ρ, hρ, hsub⟩ := isOpen_iff.mp hcap c hmem
  have hstar : ∀ y ∈ ball c ρ, StarConvex ℝ y (Ω ∩ U) := fun y hy ↦
    hc'.starConvex_inter_preimage_normalCylinder (hsub hy).1
      (by rw [hc.apply_zero_of_mem_frontier hfr hex, zero_add]; exact (hsub hy).2)
  have hne : (Ω ∩ U).Nonempty := by
    rw [inter_comm]
    exact mem_closure_iff.mp hx U hu hxU
  exact ⟨c, ρ, hρ, hne.subset_of_forall_starConvex hstar, hstar⟩

/-- A bounded Lipschitz domain is a finite union of open patches, each star-convex
about every point of a ball contained in the patch. -/
theorem exists_finite_cover_starConvex [ProperSpace F] (hΩ : Ω.IsLipschitzDomain E)
    (hb : Bornology.IsBounded Ω) :
    ∃ n : ℕ, ∃ U : Fin n → Set F, (⋃ i, U i) = Ω ∧ ∀ i, IsOpen (U i) ∧
      ∃ c : F, ∃ ρ > 0, ball c ρ ⊆ U i ∧ ∀ y ∈ ball c ρ, StarConvex ℝ y (U i) := by
  choose V hopen hmem hstar using fun x : closure Ω ↦ hΩ.exists_starConvex_inter x.property
  obtain ⟨s, hs⟩ := hb.isCompact_closure.elim_finite_subcover V hopen fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  let f := (Fintype.equivFin s).symm
  refine ⟨_, fun i ↦ Ω ∩ V (f i), ?_, fun i ↦ ⟨hΩ.isOpen.inter (hopen _), hstar _⟩⟩
  refine Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun x hx ↦ ?_
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hs (subset_closure hx))
  obtain ⟨i, hi⟩ := f.surjective ⟨j, hj⟩
  exact mem_iUnion.mpr ⟨i, hx, by simpa [hi] using hxj⟩

open MeasureTheory TopologicalSpace
open scoped ENNReal

/-- **Localization of mean-zero data on a bounded connected Lipschitz domain.**
There is a finite open cover by patches star-shaped with respect to balls, and bounded
linear maps into the local Lᵖ spaces. On data of integral zero, the pieces have integral
zero, their zero extensions sum to the data, and the sum of their norms is bounded by a
fixed multiple of the original norm. In particular, each piece satisfies the compatibility
condition for a local divergence equation with zero boundary values. -/
theorem exists_sum_extendByZeroLpₗᵢ_of_integral_eq_zero [ProperSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace F] {μ : Measure F} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hΩ : Ω.IsLipschitzDomain E)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω) :
    ∃ n : ℕ, ∃ U : Fin n → Opens F, ∃ hU : (⋃ i, (U i : Set F)) = Ω,
      (∀ i, ∃ c : F, ∃ ρ > 0, ball c ρ ⊆ U i ∧ ∀ y ∈ ball c ρ, StarConvex ℝ y (U i : Set F)) ∧
      ∃ C > (0 : ℝ), ∃ T : ∀ i, Lp G p (μ.restrict Ω) →L[ℝ] Lp G p (μ.restrict (U i)),
        ∀ f, (∫ x in Ω, f x ∂μ) = 0 →
          (∀ i, (∫ x in (U i : Set F), T i f x ∂μ) = 0) ∧
          (∑ i, extendByZeroLpₗᵢ ℝ μ (U i).isOpen.nullMeasurableSet
            ((subset_iUnion (fun j ↦ (U j : Set F)) i).trans hU.subset) (T i f)) = f ∧
          (∑ i, ‖T i f‖) ≤ C * ‖f‖ := by
  obtain ⟨n, V, hV, hstar⟩ := hΩ.exists_finite_cover_starConvex hb
  have ho (i) := (hstar i).1
  have hsub (i) := (subset_iUnion V i).trans hV.subset
  obtain ⟨A, hA⟩ := hc.exists_sum_integral_eq_zero (E := G) (p := p)
    (μ := μ) hb.measure_lt_top.ne ho hV
  let T (i) := (Lp.restrictOfSubsetL (hsub i)).comp (A i)
  refine ⟨n, fun i ↦ ⟨V i, ho i⟩, hV, fun i ↦ (hstar i).2,
    (∑ i, ‖T i‖) + 1, by positivity, T, fun f hf ↦ ?_⟩
  obtain ⟨hsum, hloc⟩ := hA f hf
  have he (i) : extendByZeroLpₗᵢ ℝ μ (ho i).nullMeasurableSet (hsub i) (T i f) = A i f := by
    apply Lp.ext
    refine (coeFn_extendByZeroLpₗᵢ ℝ _ _ _).trans ?_
    have hres : T i f =ᵐ[μ.restrict (V i)] A i f := Lp.coeFn_restrictOfSubsetL _ _
    refine Filter.EventuallyEq.trans (ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq
      (ho i).measurableSet).mp hres)) ?_
    exact Lp.indicatorMultiplication_eq_iff.mp (Lp.indicatorMultiplication_eq_self_of_ae_notMem
      (𝕜 := ℝ) (ho i).measurableSet (Lp.mem_vanishingOn_iff.mp (hloc i).1))
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · have h := setIntegral_extendByZeroLpₗᵢ ℝ (ho i).nullMeasurableSet (hsub i)
      (fun _ x ↦ x) (fun _ ↦ rfl) (T i f)
    rw [he] at h
    exact h.symm.trans (hloc i).2
  · exact (Finset.sum_congr rfl fun i _ ↦ he i).trans hsum
  · exact (Finset.sum_le_sum fun i _ ↦ (T i).le_opNorm f).trans (by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

end IsLipschitzDomain

end Set
