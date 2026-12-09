/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Sobolev
public import TauCeti.Analysis.Sobolev.Wkp.Exponent

/-!
# Aleksandrov–Bakelman–Pucci comparison on balls

The local strong-subsolution estimate gives an upper bound on a Euclidean ball in
terms of the boundary values and the negative part of the forcing. Uniform ellipticity
bounds the determinant appearing in the estimate from below. Applying the estimate to both
signs gives uniqueness for boundary-zero homogeneous solutions.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 9.3 and Theorem 9.1.
-/

public section

open Filter Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

local notation "E" => EuclideanSpace ℝ ι

omit [Nonempty ι] in
private theorem memLp_negPart_div_det_rpow_and_toReal_le
    {μ ν : Measure E} (hμν : μ ≤ ν) {a : E → Matrix ι ι ℝ} {f : E → ℝ} {lam : ℝ}
    (hlam : 0 < lam)
    (hD : ∀ᵐ y ∂ν, lam ≤ (a y).det ^ (Fintype.card ι : ℝ)⁻¹)
    (hM : AEStronglyMeasurable (fun y ↦ (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) ν)
    (hf : MemLp (fun y ↦ (f y)⁻) (Fintype.card ι) ν) :
    MemLp (fun y ↦ (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι) μ ∧
      (eLpNorm (fun y ↦ (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι) μ).toReal ≤
        lam⁻¹ * (eLpNorm (fun y ↦ (f y)⁻) (Fintype.card ι) ν).toReal := by
  let F : E → ℝ := fun y ↦ (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹
  have hbound : ∀ᵐ y ∂ν, ‖F y‖ ≤ lam⁻¹ * ‖(f y)⁻‖ := by
    filter_upwards [hD] with y hy
    have hpos := hlam.trans_le hy
    rw [Real.norm_of_nonneg (show 0 ≤ F y by exact div_nonneg (negPart_nonneg _) hpos.le),
      Real.norm_of_nonneg (negPart_nonneg _), mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (negPart_nonneg _) hlam hy
  refine ⟨(hf.of_le_mul hM hbound).mono_measure hμν, ?_⟩
  have h := (eLpNorm_mono_measure F hμν).trans
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hM hbound (Fintype.card ι))
  have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := lam⁻¹)) hf.eLpNorm_ne_top
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hlam.le)] using
    ENNReal.toReal_mono hfin h

private theorem strongSolution_abp_le_of_le_boundary
    {z : E} {r lam Lam b : ℝ} (hr : 0 < r)
    {u f : E → ℝ} {a : E → Matrix ι ι ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : (Fintype.card ι : ℝ≥0∞) ≤ p)
    (huc : ContinuousOn u (closedBall z r))
    (hM : AEStronglyMeasurable (fun y ↦ (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹)
      (volume.restrict (ball z r)))
    (hell : UniformlyEllipticOn (ball z r) a lam Lam)
    (hsymm : ∀ x ∈ ball z r, (a x).IsSymm)
    (hf : MemLp (fun x ↦ (f x)⁻) (Fintype.card ι) (volume.restrict (ball z r)))
    (hu : ∀ K ⊆ ball z r, IsCompact K →
      ∃ (V : Opens E) (v : Wkp (volume : Measure E) V p 2), K ⊆ V ∧ (V : Set E) ⊆ ball z r ∧
        (Wkp.value 2 v : E → ℝ) =ᵐ[volume.restrict V] u ∧
        ∀ᵐ y ∂volume.restrict V,
          f y ≤ ∑ i, ∑ j, a y i j * Wkp.iteratedGradient 1 v y (EuclideanSpace.single j 1) i)
    (hboundary : ∀ y ∈ sphere z r, u y ≤ b) {x : E} (hx : x ∈ ball z r) :
    u x ≤ b + diam (ball z r) /
      ((Fintype.card ι : ℝ) * (volume.real (ball (0 : E) 1)) ^ (Fintype.card ι : ℝ)⁻¹) / lam *
        (eLpNorm (fun y ↦ (f y)⁻) (Fintype.card ι) (volume.restrict (ball z r))).toReal := by
  let B : Opens E := ⟨ball z r, isOpen_ball⟩
  let G := upperContactSet u (B : Set E)
  let ν := volume.restrict (B : Set E)
  let μ := volume.restrict G
  let m : ℕ := Fintype.card ι
  let F : E → ℝ := fun y ↦ (f y)⁻ / (a y).det ^ (m : ℝ)⁻¹
  have hm : m ≠ 0 := Fintype.card_ne_zero
  have hμν : μ ≤ ν := Measure.restrict_mono upperContactSet_subset le_rfl
  have hD (y : E) (hy : y ∈ ball z r) : lam ≤ (a y).det ^ (m : ℝ)⁻¹ := by
    rw [← Real.pow_rpow_inv_natCast hell.pos.le hm]
    exact Real.rpow_le_rpow (pow_nonneg hell.pos.le _) (hell.pow_card_le_det hy (hsymm y hy))
      (by positivity)
  obtain ⟨hfG, hNorm⟩ := memLp_negPart_div_det_rpow_and_toReal_le hμν hell.pos
    ((ae_restrict_mem measurableSet_ball).mono hD) hM hf
  have : Fact (1 ≤ (Fintype.card ι : ℝ≥0∞)) := ⟨by exact_mod_cast Fintype.card_pos⟩
  have hloc : ∀ K ⊆ (B : Set E), IsCompact K →
      ∃ (V : Opens E) (v : Wkp (volume : Measure E) V (Fintype.card ι) 2), K ⊆ V ∧
        (Wkp.value 2 v : E → ℝ) =ᵐ[volume.restrict V] u ∧
        ∀ᵐ y ∂volume.restrict (G ∩ V),
          f y ≤ ∑ i, ∑ j, a y i j * Wkp.iteratedGradient 1 v y (EuclideanSpace.single j 1) i := by
    intro K hKB hK
    obtain ⟨V, v, hKV, hVB, hv, hvf⟩ := hu K hKB hK
    have : IsFiniteMeasure (volume.restrict (V : Set E)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (hVB.trans ball_subset_closedBall)).trans_lt
        (isCompact_closedBall z r).measure_lt_top
    let w := Wkp.ofExponentLEL hp 2 v
    refine ⟨V, w, hKV, (Wkp.value_ofExponentLEL_ae hp 2 v).trans hv, ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hvf,
      ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (Wkp.iteratedGradient_ofExponentLEL_ae hp 1 v)] with y hy hH
    simpa only [w, hH] using hy
  have hpos : ∀ᵐ y ∂μ, (a y).PosDef := by
    apply ae_restrict_of_ae_restrict_of_subset (s := G) (t := (B : Set E))
      upperContactSet_subset
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact hell.posDef hy (hsymm y hy)
  have h := le_add_mul_eLpNorm_negPart_div_det_rpow_of_wkpLoc (Ω := B) (m := b)
    Metric.isBounded_ball rfl (by simpa only [B, Opens.coe_mk, closure_ball z hr.ne'] using huc)
    hloc hpos hfG (by simpa only [B, Opens.coe_mk, frontier_ball z hr.ne'] using hboundary) hx
  refine h.trans ?_
  let c := diam (ball z r) /
    ((Fintype.card ι : ℝ) * (volume.real (ball (0 : E) 1)) ^ (Fintype.card ι : ℝ)⁻¹)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  -- Express the contact-set estimate using the local norm and measure abbreviations;
  -- this only unfolds B, G, m, F, μ, ν and c to match the two sides.
  change b + c * (eLpNorm F (Fintype.card ι) μ).toReal ≤
    b + c / lam * (eLpNorm (fun y ↦ (f y)⁻) (Fintype.card ι) ν).toReal
  rw [div_eq_mul_inv, mul_assoc]
  exact add_le_add (le_refl b) (mul_le_mul_of_nonneg_left hNorm hc)

/-- The pointwise Aleksandrov–Bakelman–Pucci estimate on a ball with boundary values
bounded above by `b`. The forcing is measured by the Lebesgue norm of its negative part
on the whole ball. -/
theorem strongSolution_abp_le_of_forall_sphere_le
    {z : E} {r lam Lam b : ℝ} (hr : 0 < r)
    {u f : E → ℝ} {a : E → Matrix ι ι ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : (Fintype.card ι : ℝ≥0∞) ≤ p)
    (huc : ContinuousOn u (closedBall z r))
    (ha : AEStronglyMeasurable a (volume.restrict (ball z r)))
    (hell : UniformlyEllipticOn (ball z r) a lam Lam)
    (hsymm : ∀ x ∈ ball z r, (a x).IsSymm)
    (hf : MemLp (fun x ↦ (f x)⁻) (Fintype.card ι) (volume.restrict (ball z r)))
    (hu : ∀ K ⊆ ball z r, IsCompact K →
      ∃ (V : Opens E) (v : Wkp (volume : Measure E) V p 2), K ⊆ V ∧ (V : Set E) ⊆ ball z r ∧
        (Wkp.value 2 v : E → ℝ) =ᵐ[volume.restrict V] u ∧
        ∀ᵐ y ∂volume.restrict V,
          f y ≤ ∑ i, ∑ j, a y i j * Wkp.iteratedGradient 1 v y (EuclideanSpace.single j 1) i)
    (hboundary : ∀ y ∈ sphere z r, u y ≤ b) {x : E} (hx : x ∈ ball z r) :
    u x ≤ b + diam (ball z r) /
      ((Fintype.card ι : ℝ) * (volume.real (ball (0 : E) 1)) ^ (Fintype.card ι : ℝ)⁻¹) / lam *
        (eLpNorm (fun y ↦ (f y)⁻) (Fintype.card ι) (volume.restrict (ball z r))).toReal := by
  have hM : AEStronglyMeasurable (fun y ↦ (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹)
      (volume.restrict (ball z r)) :=
    (hf.aestronglyMeasurable.aemeasurable.div
      (((Real.continuous_rpow_const (by positivity)).comp
        (continuous_id.matrix_det)).comp_aestronglyMeasurable ha).aemeasurable).aestronglyMeasurable
  exact strongSolution_abp_le_of_le_boundary hr hp huc hM hell hsymm hf hu hboundary hx

/-- The upper Aleksandrov–Bakelman–Pucci estimate on a ball for continuous local strong
subsolutions. The forcing is measured by the Lebesgue norm of its negative part on the ball. -/
theorem strongSolution_abp_maximumPrinciple
    {z : E} {r lam Lam : ℝ} (hr : 0 < r)
    {u f : E → ℝ} {a : E → Matrix ι ι ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : (Fintype.card ι : ℝ≥0∞) ≤ p)
    (huc : ContinuousOn u (closedBall z r))
    (ha : AEStronglyMeasurable a (volume.restrict (ball z r)))
    (hell : UniformlyEllipticOn (ball z r) a lam Lam)
    (hsymm : ∀ x ∈ ball z r, (a x).IsSymm)
    (hf : MemLp (fun x ↦ (f x)⁻) (Fintype.card ι) (volume.restrict (ball z r)))
    (hu : ∀ K ⊆ ball z r, IsCompact K →
      ∃ (V : Opens E) (v : Wkp (volume : Measure E) V p 2), K ⊆ V ∧ (V : Set E) ⊆ ball z r ∧
        (Wkp.value 2 v : E → ℝ) =ᵐ[volume.restrict V] u ∧
        ∀ᵐ y ∂volume.restrict V,
          f y ≤ ∑ i, ∑ j, a y i j * Wkp.iteratedGradient 1 v y (EuclideanSpace.single j 1) i) :
    sSup (u '' ball z r) ≤ sSup ((fun y ↦ max (u y) 0) '' sphere z r) + diam (ball z r) /
      ((Fintype.card ι : ℝ) * (volume.real (ball (0 : E) 1)) ^ (Fintype.card ι : ℝ)⁻¹) / lam *
        (eLpNorm (fun y ↦ (f y)⁻) (Fintype.card ι) (volume.restrict (ball z r))).toReal := by
  have hbc : ContinuousOn (fun y ↦ max (u y) 0) (sphere z r) :=
    (huc.mono sphere_subset_closedBall).sup continuousOn_const
  have hb : BddAbove ((fun y ↦ max (u y) 0) '' sphere z r) :=
    ((isCompact_sphere z r).image_of_continuousOn hbc).bddAbove
  refine csSup_le ((nonempty_ball.2 hr).image u) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact strongSolution_abp_le_of_forall_sphere_le hr hp huc ha hell hsymm hf hu
    (fun y hy ↦ (le_max_left (u y) 0).trans (le_csSup hb (mem_image_of_mem _ hy))) hx

/-- A continuous boundary-zero local strong solution of the homogeneous equation vanishes on
the ball. The local Sobolev exponent can be any exponent at least the dimension. -/
theorem eqOn_zero_ball_of_eqOn_zero_sphere
    {z : E} {r lam Lam : ℝ} (hr : 0 < r)
    {u : E → ℝ} {a : E → Matrix ι ι ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : (Fintype.card ι : ℝ≥0∞) ≤ p)
    (huc : ContinuousOn u (closedBall z r))
    (hell : UniformlyEllipticOn (ball z r) a lam Lam)
    (hsymm : ∀ x ∈ ball z r, (a x).IsSymm)
    (hu : ∀ K ⊆ ball z r, IsCompact K →
      ∃ (V : Opens E) (v : Wkp (volume : Measure E) V p 2), K ⊆ V ∧ (V : Set E) ⊆ ball z r ∧
        (Wkp.value 2 v : E → ℝ) =ᵐ[volume.restrict V] u ∧
        ∀ᵐ y ∂volume.restrict V,
          ∑ i, ∑ j, a y i j * Wkp.iteratedGradient 1 v y (EuclideanSpace.single j 1) i = 0)
    (hboundary : EqOn u 0 (sphere z r)) : EqOn u 0 (ball z r) := by
  have h0 : MemLp (fun _ : E => (0 : ℝ)⁻) (Fintype.card ι)
      (volume.restrict (ball z r)) := by simp
  have hM : AEStronglyMeasurable (fun y ↦ ((0 : ℝ)⁻) / (a y).det ^ (Fintype.card ι : ℝ)⁻¹)
      (volume.restrict (ball z r)) := by
    simpa using aestronglyMeasurable_const (b := (0 : ℝ))
  have hsup {x : E} (hx : x ∈ ball z r) : u x ≤ 0 := by
    have h := strongSolution_abp_le_of_le_boundary (f := 0) (b := 0) hr hp huc hM hell hsymm h0
      (fun K hKB hK ↦ by
        obtain ⟨V, v, hKV, hVB, hv, hvEq⟩ := hu K hKB hK
        exact ⟨V, v, hKV, hVB, hv, hvEq.mono fun _ h ↦ h.ge⟩)
      (fun y hy ↦ (hboundary hy).le) hx
    simpa using h
  have hinf {x : E} (hx : x ∈ ball z r) : -u x ≤ 0 := by
    have h := strongSolution_abp_le_of_le_boundary (u := -u) (f := 0) (b := 0)
      hr hp huc.neg hM hell hsymm h0 (fun K hKB hK ↦ by
        obtain ⟨V, v, hKV, hVB, hv, hvEq⟩ := hu K hKB hK
        refine ⟨V, -v, hKV, hVB, (Wkp.value_neg_ae 2 v).trans (hv.neg), ?_⟩
        filter_upwards [hvEq, Wkp.iteratedGradient_neg_ae 1 v] with y heq hH
        simp only [Pi.zero_apply, hH, Pi.neg_apply, neg_apply, WithLp.ofLp_neg,
          mul_neg, Finset.sum_neg_distrib, heq, neg_zero, le_refl])
      (fun y hy ↦ by simp [hboundary hy]) hx
    simpa using h
  exact fun x hx ↦ le_antisymm (hsup hx) (neg_nonpos.mp (hinf hx))

end TauCeti.PDE
