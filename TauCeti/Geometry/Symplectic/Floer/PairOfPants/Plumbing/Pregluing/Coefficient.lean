/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Error
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Coefficient
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Restriction
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.FloerOperator
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction

/-!
# The linearized operator along the neck of the pre-glued composition

Composing two pair-of-pants products glues a Floer pair of pants `u'` on `S' = ℂ ∖ {0, 1}`, whose
output converges to an orbit `x`, into the input `q` of a pair of pants `u` on `S`, which converges
to the same orbit. Gluing starts from the pre-glued composition `w_R = preglueComposition q x u u'
R` (`TauCeti.Floer.preglueComposition`) on the plumbed four-punctured sphere of neck length `2R`: it
is `u` below the height `R - 1` of the end `q`, and `u' ∘ ψ⁻¹` beyond the height `R + 1`, for the
plumbing map `ψ`. The right inverses of the linearized operator along `w_R` are patched from those
along `u` and `u'` by cutoffs which vary over the long neck, between the heights `R / 2` and `3R /
2` of the end `q`. This needs the linearized operator along `w_R` to be close to that along `u` up
to the height `3R / 2`, and to that along `u' ∘ ψ⁻¹` from the height `R / 2` on. This file proves
both, for the coefficient field on conformal jets of the cylindrical weight of `S`
(`TauCeti.SymplecticForm.floerConformalJetCoeff`) and the data of the receiving pair of pants, which
are the data of the plumbed sphere on the neck.

The three maps are close on the long neck because all of them are close to the orbit in `C¹`. Read
in the end chart of `q`, their coefficient fields converge to the end model
`TauCeti.Floer.endModelCoeff` of the orbit:

* along `u` and along `u'`, since the two pairs of pants solve the Floer equation on their ends, the
  coefficient field is exactly the rotated coefficient field of the cylindrical datum `H_q(t) dt`
  along the end, which converges
  (`TauCeti.SymplecticForm.tendstoUniformlyOn_floerConformalJetCoeff_comp_transferCoeff`,
  `TauCeti.SymplecticForm.tendstoUniformlyOn_endModelRotation_comp_floerJetCoeff`);
* along `w_R`, on the band `R - 1 ≤ s ≤ R + 1` where it is neither `u` nor `u' ∘ ψ⁻¹`, it is so up
  to a multiple of the Floer operator of `w_R`, which is exponentially small there
  (`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglueComposition_comp_le`), and
  the coefficient field of the cylindrical datum along the pre-glued cylinder is close to those
  along the two ends (`TauCeti.SymplecticForm.eventually_forall_norm_floerJetCoeff_preglue_sub_le`).

## Main results

* `TauCeti.SymplecticForm.`
  `eventually_forall_norm_floerConformalJetCoeff_preglueComposition_sub_le`: for every `ε > 0` and
  every large `R`, the coefficient field along the pre-glued composition is within `ε` of that along
  `u` up to the height `3R / 2` of the end `q`, and of that along `u' ∘ ψ⁻¹` from the height `R / 2`
  on.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of pairs of pants along a common orbit.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the linearized operator along a pre-glued curve.
-/

public section

open Filter Set Function ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Topology

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {q : Puncture} {Ha Hb : Puncture → ℝ → V → ℝ} {x : ℝ → V} {u u' : ℝ × ℝ → V}

/-- **The pre-gluing error on the neck.** For every `ε > 0` and every large `R`, on the band
`R - 1 ≤ s ≤ R + 1` of the end `q`, the Floer operator of the cylindrical datum along the pre-glued
composition, times `(1 + ‖J‖)² ‖dJ‖`, is at most `ε`. -/
private theorem eventually_forall_mul_norm_floerOperator_preglueComposition_le
    (ω : SymplecticForm V)
    (hq : q ≠ inf) (hab : Hb q = Ha inf) (hHb : Periodic (Hb q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (Hb q))) {Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {T : ℝ} (hJbe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2)
    (hJae : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T → Ja (endChart inf ζ) = Je ζ.2)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb q t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z = 0)
    (hu'F : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
        u' z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u' (endChart inf (s, t)) - x t‖ ≤ C * Real.exp (κ * s))
    (hdu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u' ∘ endChart inf) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ ζ : ℝ × ℝ, R - 1 ≤ ζ.1 → ζ.1 ≤ R + 1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      (1 + ‖(Je ζ.2 (preglueComposition q x u u' R
          (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap‖) ^ 2 *
        ‖fderiv ℝ (fun y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap)
          (preglueComposition q x u u' R (positiveEndChart q ζ))‖ *
        ‖ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ Hb q p.2) (preglueComposition q x u u' R ∘ positiveEndChart q) ζ‖ ≤ ε := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  -- The Floer operator is exponentially small on the neck.
  obtain ⟨C', hC'⟩ := ω.exists_eventually_norm_floerOperator_preglueComposition_comp_le q
    (J := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) (T := max T 2) (T' := -max T 2)
    hHs hJe.continuous hx hxp hκ
    ((eventually_gt_atTop 0).mono fun s hs t _ ↦ ((contDiffAt_positiveEndChart_of_contDiffOn hu
      hs).comp _ (contDiff_positiveEndChart q 1).contDiffAt).differentiableAt one_ne_zero)
    hux hdux
    (fun ζ hζ ↦ by
      have h := floerOperator_comp_positiveEndChart_eq_zero_of_le ω hHb hHs hJbe
        (fun _ _ _ ↦ ⟨rfl, rfl⟩) hu huF hζ.1.le
      rwa [positiveEndHamiltonian_of_endSign_eq_one Hb (endSign_eq_one hq)] at h)
    ((eventually_lt_atBot 0).mono fun s hs t _ ↦ ((hu'.contDiffAt
      (isOpen_thricePuncturedSphereReal.mem_nhds (endChart_mem_thricePuncturedSphereReal
        (by rw [endSign_inf]; linarith)))).comp _
          (contDiff_endChart inf 1).contDiffAt).differentiableAt one_ne_zero)
    hu'x hdu'x
    (fun ζ hζ ↦ floerOperator_comp_endChart_inf_eq_zero_of_lt_neg_max ω hab (hab ▸ hHb) hHs hJae
      hu' hu'F hζ.1)
  -- The factor is bounded there, since the pre-glued composition stays close to the orbit.
  obtain ⟨M, hM⟩ := exists_eventually_norm_le_preglueEnd_comp (q := q)
    (Je := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) hJe.continuous hxc hxp
    (periodic_comp_endChart inf u') hκ hux hu'x
  obtain ⟨M', hM'⟩ := exists_eventually_norm_le_preglueEnd_comp (q := q)
    (Je := fun t ↦ fderiv ℝ fun y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
    (continuous_fderiv_slice_right (f := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) hJe)
    hxc hxp (periodic_comp_endChart inf u') hκ hux hu'x
  have hlim : Tendsto (fun R ↦ (1 + |M|) ^ 2 * |M'| * (C' * Real.exp (-(κ * R)))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_const_mul_exp_neg_mul_atTop C' hκ).const_mul ((1 + |M|) ^ 2 * |M'|)
  filter_upwards [hC', hM, hM', (tendsto_order.1 hlim).2 _ hε, eventually_ge_atTop (max T 2 + 2)]
    with R h₁ h₂ h₃ h₄ hR ζ hζ₁ hζ₂ hζt
  have h₁' := h₁ ζ ⟨⟨by linarith, by linarith [le_max_right T 2]⟩, hζt⟩
  have h₂' := (h₂ ζ ⟨⟨hζ₁, hζ₂⟩, hζt⟩).trans (le_abs_self M)
  have h₃' := (h₃ ζ ⟨⟨hζ₁, hζ₂⟩, hζt⟩).trans (le_abs_self M')
  rw [← preglueComposition_def] at h₂' h₃'
  refine le_trans ?_ h₄.le
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr; exact h₂') 2) h₃'
    (norm_nonneg _) (by positivity)) h₁' (norm_nonneg _) (by positivity)

/-- **The end of the receiving pair of pants converges to the orbit.** Far out on the end `q`, the
coefficient field of the linearized operator along `u`, read in the end chart, is within `ε` of the
end model of the orbit, and the coefficient field of the cylindrical datum along `u ∘ φ'_q` is
bounded. -/
private theorem exists_forall_ge_norm_sub_endModelCoeff_le_and_norm_le
    (ω : SymplecticForm V) (hq : q ≠ inf) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHs : ContDiff ℝ 2 (uncurry (Hb q))) {Jb : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1)
    {T : ℝ} (hJbe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb q t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z = 0)
    (hU : TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart q) (s, t)) x atTop)
    (hdU : TendstoUniformly (fun s t ↦ fderiv ℝ (u ∘ positiveEndChart q) (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))) atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S B : ℝ, ∀ s ≥ S, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (positiveEndChart q (s, t))).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)) -
          endModelCoeff q (fun t ↦ Je t (x t))
          (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (Hb q t)) (x t)) (0, t)‖ ≤ ε ∧
      ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ Hb q p.2) (u ∘ positiveEndChart q) (s, t)‖ ≤ B := by
  have hq1 : positiveEndHamiltonian Hb q = Hb q :=
    positiveEndHamiltonian_of_endSign_eq_one Hb (endSign_eq_one hq)
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  have hGu := ω.tendstoUniformlyOn_floerConformalJetCoeff_comp_transferCoeff hHb hHs hJe
    (J := Jb) (T₀ := max T 2) (fun ζ hζ ↦ hJbe ζ ((le_max_left _ _).trans hζ))
    (fun _ _ ↦ ⟨rfl, rfl⟩) (by rw [hq1]; exact hx)
    (fun ζ hζ ↦ contDiffAt_positiveEndChart_of_contDiffOn hu
      (zero_lt_two.trans_le ((le_max_right T 2).trans hζ)))
    (fun ζ hζ ↦ (ω.floerOperator_eq_zero_iff Jb _ _ u _).1 (huF _
      (positiveEndChart_mem_thricePuncturedSphereReal
        (zero_lt_two.trans_le ((le_max_right T 2).trans hζ)))))
    hU (by rw [hq1]; exact hdU)
  rw [hq1, Metric.tendstoUniformlyOn_iff] at hGu
  obtain ⟨B, hB⟩ := exists_eventually_forall_norm_floerJetCoeff_le ω (hHb q) hHs hJe hJep hxc hxp
    hU hdU
  obtain ⟨S, hS⟩ := eventually_atTop.1 ((hGu ε hε).and hB)
  refine ⟨S, B, fun s hs t ht ↦ ⟨?_, (hS s hs).2 t ht⟩⟩
  have h := (hS s hs).1 t ht
  rw [dist_comm, dist_eq_norm] at h
  exact h.le

/-- **The receiving pair of pants in the end chart of `q`.** Beyond the height `max T 2` of the end
`q`, the coefficient field along `u`, read in the end chart, is the rotated coefficient field of the
cylindrical datum along `u ∘ φ'_q`. -/
private theorem floerConformalJetCoeff_comp_transferCoeff_eq (ω : SymplecticForm V) (hq : q ≠ inf)
    (hHb : ∀ p, Periodic (Hb p) 1) (hHs : ContDiff ℝ 2 (uncurry (Hb q)))
    {Jb : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    {T : ℝ} (hJbe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z = 0)
    {s : ℝ} (t : ℝ) (hTs : max T 2 ≤ s) :
    (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
      u (positiveEndChart q (s, t))).comp
        ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)) =
      (endModelRotation q (fun t' ↦ Je t' ((u ∘ positiveEndChart q) (s, t'))) (s, t)).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ Hb q p.2) (u ∘ positiveEndChart q) (s, t)) := by
  have hT2 := le_max_right T 2
  have h := ω.norm_floerConformalJetCoeff_comp_sub_le_of_end hHb
    (fun t ↦ hHs.comp (contDiff_const.prodMk contDiff_id)) (Jq := Je) (J := Jb)
    (Ks := fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hT2.trans hTs) (hJbe (s, t) ((le_max_left _ _).trans hTs)) rfl rfl
    ((contDiffAt_positiveEndChart_of_contDiffOn (ζ := (s, t)) hu
      (by dsimp only; linarith)).differentiableAt one_ne_zero)
  rw [floerOperator_comp_positiveEndChart_eq_zero_of_le ω (hHb q) hHs hJbe
    (fun _ _ _ ↦ ⟨rfl, rfl⟩) hu huF hTs, norm_zero, mul_zero,
    positiveEndHamiltonian_of_endSign_eq_one Hb (endSign_eq_one hq)] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- **The output end of the inserted pair of pants converges to the orbit.** Far down the end at
`∞`, the coefficient field of the cylindrical datum along `u' ∘ φ_∞`, followed by the rotation of
the end chart of `q`, is within `ε` of the end model of the orbit, and it is bounded. -/
private theorem exists_forall_le_norm_sub_endModelCoeff_le_and_norm_le
    (ω : SymplecticForm V) (hq : q ≠ inf) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHs : ContDiff ℝ 2 (uncurry (Hb q))) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) (hxc : Continuous x) (hxp : Periodic x 1)
    (hv : TendstoUniformly (fun s t ↦ (u' ∘ endChart inf) (s, t)) x atBot)
    (hdv : TendstoUniformly (fun s t ↦ fderiv ℝ (u' ∘ endChart inf) (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))) atBot)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S B : ℝ, ∀ s ≤ S, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(endModelRotation q (fun t' ↦ Je t' ((u' ∘ endChart inf) (s, t'))) (s, t)).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ Hb q p.2) (u' ∘ endChart inf) (s, t)) -
          endModelCoeff q (fun t ↦ Je t (x t))
          (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (Hb q t)) (x t)) (0, t)‖ ≤ ε ∧
      ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ Hb q p.2) (u' ∘ endChart inf) (s, t)‖ ≤ B := by
  have hq1 : positiveEndHamiltonian Hb q = Hb q :=
    positiveEndHamiltonian_of_endSign_eq_one Hb (endSign_eq_one hq)
  have hGv := ω.tendstoUniformlyOn_endModelRotation_comp_floerJetCoeff (q := q) hHb hHs hJe hJep
    hxc hxp hv (by rw [hq1]; exact hdv)
  rw [hq1, Metric.tendstoUniformlyOn_iff] at hGv
  obtain ⟨B, hB⟩ := exists_eventually_forall_norm_floerJetCoeff_le ω (hHb q) hHs hJe hJep hxc hxp
    hv hdv
  obtain ⟨S, hS⟩ := eventually_atBot.1 ((hGv ε hε).and hB)
  refine ⟨S, B, fun s hs t ht ↦ ⟨?_, (hS s hs).2 t ht⟩⟩
  have h := (hS s hs).1 t ht
  rw [dist_comm, dist_eq_norm] at h
  exact h.le

/-- **The inserted pair of pants in the end chart of `q`.** Between the heights `max T 2` and
`2R - max T 2` of the end `q`, the coefficient field along `u' ∘ ψ⁻¹`, read in the end chart, is the
rotated coefficient field of the cylindrical datum along the output end `u' ∘ φ_∞`, at the height
`s - 2R` of that end. -/
private theorem floerConformalJetCoeff_comp_realChart_comp_transferCoeff_eq
    (ω : SymplecticForm V) (hq : q ≠ inf) (hab : Hb q = Ha inf) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHs : ContDiff ℝ 2 (uncurry (Hb q))) {Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V}
    {T : ℝ} (hJbe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2)
    (hJae : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T → Ja (endChart inf ζ) = Je ζ.2)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (hu'F : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
        u' z = 0)
    {R s : ℝ} (t : ℝ) (hTs : max T 2 ≤ s) (hsR : s < 2 * R - max T 2) :
    (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
      (u' ∘ realChart fun w ↦ (w - q.endCenter) / q.plumbingFactor (2 * R))
      (positiveEndChart q (s, t))).comp
        ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)) =
      (endModelRotation q (fun t' ↦ Je t' ((u' ∘ endChart inf) (s - 2 * R, t')))
        (s - 2 * R, t)).comp
          (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ Hb q p.2) (u' ∘ endChart inf) (s - 2 * R, t)) := by
  have hq1 : positiveEndHamiltonian Hb q = Hb q :=
    positiveEndHamiltonian_of_endSign_eq_one Hb (endSign_eq_one hq)
  have hT2 := le_max_right T 2
  set g := realChart fun w ↦ (w - q.endCenter) / q.plumbingFactor (2 * R)
  have hg (ζ : ℝ × ℝ) : g (positiveEndChart q ζ) = endChart inf (ζ - (2 * R, 0)) := by
    have h := endChart_add_eq_realChart_plumbingMap q (2 * R) (ζ - (2 * R, 0))
    rw [sub_add_cancel] at h
    rw [positiveEndChart_of_endSign_eq_one (endSign_eq_one hq), h]
    exact leftInverse_realChart_plumbingMap q (2 * R) _
  have hgv : (u' ∘ g) ∘ positiveEndChart q = fun ζ ↦ (u' ∘ endChart inf) (ζ - (2 * R, 0)) :=
    funext fun ζ ↦ congrArg u' (hg ζ)
  have hgd : DifferentiableAt ℝ (u' ∘ g) (positiveEndChart q (s, t)) := by
    refine DifferentiableAt.comp _ ?_ ((TauCeti.Complex.contDiff_realChart (n := 1)
      (by fun_prop)).differentiable one_ne_zero _)
    rw [hg]
    exact (hu'.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds
      (endChart_mem_thricePuncturedSphereReal (by
        rw [endSign_inf, Prod.fst_sub]; dsimp only; linarith)))).differentiableAt one_ne_zero
  have h := ω.norm_floerConformalJetCoeff_comp_sub_le_of_end hHb
    (fun t ↦ hHs.comp (contDiff_const.prodMk contDiff_id)) (Jq := Je) (J := Jb)
    (Ks := fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hT2.trans hTs) (hJbe (s, t) ((le_max_left _ _).trans hTs)) rfl rfl hgd
  -- The end of the inserted pair of pants solves the cylindrical Floer equation.
  have hF := floerOperator_comp_sub ω (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
    (Hb q) (u' ∘ endChart inf) (2 * R) (s, t)
  rw [floerOperator_comp_endChart_inf_eq_zero_of_lt_neg_max ω hab (hab ▸ hHb q) hHs hJae hu' hu'F
    (by rw [Prod.fst_sub]; dsimp only; linarith)] at hF
  have hC := ω.floerJetCoeff_comp_sub_eq
    (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) (Hb q) (u' ∘ endChart inf) (2 * R) s t
  have hr (t' : ℝ) : (u' ∘ g) (positiveEndChart q (s, t')) =
      (u' ∘ endChart inf) (s - 2 * R, t') := by
    simpa using congrFun hgv (s, t')
  rw [hq1, hgv, hF, norm_zero, mul_zero, hC] at h
  simp only [hr] at h
  rw [sub_eq_zero.1 (norm_le_zero_iff.1 h)]
  rw [endModelRotation_eq_of_snd_eq q _ (show (s, t).2 = (s - 2 * R, t).2 from rfl)]

omit [FiniteDimensional ℝ V] in
/-- The pre-glued composition is differentiable along the end `q` below the height `2R`. -/
private theorem differentiableAt_preglueComposition_positiveEndChart (hx : ContDiff ℝ 1 x)
    (hxp : Periodic x 1) (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal) {R : ℝ} (hR : 1 ≤ R) {ζ : ℝ × ℝ}
    (hζ : 0 < ζ.1) (hζR : ζ.1 < 2 * R) :
    DifferentiableAt ℝ (preglueComposition q x u u' R) (positiveEndChart q ζ) := by
  rw [preglueComposition_def]
  refine (contDiffAt_preglueEnd_positiveEndChart (n := 1) hx hxp (periodic_comp_endChart inf u') hR
    (contDiffAt_positiveEndChart_of_contDiffOn hu hζ) ?_).differentiableAt one_ne_zero
  exact (hu'.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds
    (endChart_mem_thricePuncturedSphereReal (by
      rw [endSign_inf, Prod.fst_sub]; dsimp only; linarith)))).comp _
        (contDiff_endChart inf 1).contDiffAt

/-- **Closeness to the orbit from closeness to an end.** Let `A` be within `ε / 4` of the rotated
coefficient field of the cylindrical datum along `w` at `(s, t)`, and let this field be close to the
one along a map `w'` at a point `(s', t)`, which is bounded and, rotated, within `ε / 2` of `G`.
Then `A` is within `ε` of `G`. -/
private theorem norm_sub_le_of_close (ω : SymplecticForm V) {Je : ℝ → V → AlmostComplexStructure V}
    {w w' : ℝ × ℝ → V} {s s' t : ℝ} {A G : V × V × V →L[ℝ] V} {ε ε₁ B : ℝ}
    (hε₁ : ε₁ ≤ 1) (hε₁e : (2 * B + 2) * ε₁ ≤ ε / 4)
    (hA : ‖A - (endModelRotation q (fun t' ↦ Je t' (w (s, t'))) (s, t)).comp
      (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ Hb q p.2) w (s, t))‖ ≤ ε / 4)
    (hG : ‖(endModelRotation q (fun t' ↦ Je t' (w' (s', t'))) (s', t)).comp
      (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ Hb q p.2) w' (s', t)) - G‖ ≤ ε / 2)
    (hB : ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ Hb q p.2) w' (s', t)‖ ≤ B)
    (h : ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ Hb q p.2) w (s, t) -
      ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ Hb q p.2) w' (s', t)‖ ≤ ε₁) :
    ‖A - G‖ ≤ ε := by
  rw [endModelRotation_eq_of_snd_eq q _ (show (s', t).2 = (s, t).2 from rfl),
    endModelRotation_eq] at hG
  rw [endModelRotation_eq] at hA
  have h' := ω.norm_sub_le_of_rotation_comp_floerJetCoeff (w := w) (w' := w') (ζ := (s, t))
    (ζ' := (s', t)) rfl (fst_endUnitTangent_sq_add_snd_sq q (s, t)) hA
    (by rw [sub_self, norm_zero]) h hε₁ hB
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h' hG).trans ?_)
  linarith

/-- **The cylindrical coefficient field on the neck.** For large `R` the coefficient field of the
cylindrical datum along the pre-glued composition, read in the end chart of `q`, is close to that
along `u ∘ φ'_q` below the height `R`, and to that along `u' ∘ φ_∞` at the height `s - 2R` beyond
it. -/
private theorem eventually_forall_norm_floerJetCoeff_preglueComposition_sub_le
    (ω : SymplecticForm V) (hHb : Periodic (Hb q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (Hb q))) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb q t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (hU : TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart q) (s, t)) x atTop)
    (hdU : TendstoUniformly (fun s t ↦ fderiv ℝ (u ∘ positiveEndChart q) (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))) atTop)
    (hv : TendstoUniformly (fun s t ↦ (u' ∘ endChart inf) (s, t)) x atBot)
    (hdv : TendstoUniformly (fun s t ↦ fderiv ℝ (u' ∘ endChart inf) (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))) atBot)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ s t : ℝ,
      (s < R →
        ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ Hb q p.2) (preglueComposition q x u u' R ∘ positiveEndChart q) (s, t) -
        ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ Hb q p.2) (u ∘ positiveEndChart q) (s, t)‖ ≤ ε) ∧
      (R ≤ s →
        ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ Hb q p.2) (preglueComposition q x u u' R ∘ positiveEndChart q) (s, t) -
        ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ Hb q p.2) (u' ∘ endChart inf) (s - 2 * R, t)‖ ≤ ε) := by
  have hcl := ω.eventually_forall_norm_floerJetCoeff_preglue_sub_le
    (J := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) hJe hHs
    (fun t ↦ funext fun y ↦ by simp only [hJep t]) hHb hx hxp
    ((eventually_gt_atTop 0).mono fun s hs t ↦ ((contDiffAt_positiveEndChart_of_contDiffOn hu
      hs).comp (s, t) (contDiff_positiveEndChart q 1).contDiffAt).differentiableAt one_ne_zero)
    hU hdU
    ((eventually_lt_atBot 0).mono fun s hs t ↦ ((hu'.contDiffAt
      (isOpen_thricePuncturedSphereReal.mem_nhds (endChart_mem_thricePuncturedSphereReal
        (by rw [endSign_inf]; linarith)))).comp (s, t)
          (contDiff_endChart inf 1).contDiffAt).differentiableAt one_ne_zero)
    hv hdv hε
  beta_reduce at hcl
  filter_upwards [hcl, eventually_ge_atTop 1] with R hR hR1 s t
  have h := hR (s - R, t)
  rw [← ω.floerJetCoeff_comp_sub_eq (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) (Hb q)
    (preglue x (u ∘ positiveEndChart q) (u' ∘ endChart inf) R) R s t,
    ← preglueComposition_comp_positiveEndChart hxp hR1, uncurry_apply_pair] at h
  refine ⟨fun hsR ↦ ?_, fun hsR ↦ ?_⟩
  · rwa [gluedCoeff_of_neg _ _ _ (by linarith : s - R < 0), curry_apply, sub_add_cancel] at h
  · rwa [gluedCoeff_of_nonneg _ _ _ (by linarith : 0 ≤ s - R), curry_apply,
      show s - R - R = s - 2 * R by ring] at h

/-- **The pre-glued composition on the neck.** For every `ε > 0` and every large `R`, at every point
`(s, t)` with `R - 1 ≤ s ≤ R + 1` and `t ∈ [0, 1]`, the coefficient field of the linearized operator
along the pre-glued composition, read in the end chart of `q`, is within `ε` of the end model of the
orbit. -/
private theorem eventually_forall_norm_preglueComposition_sub_endModelCoeff_le
    (ω : SymplecticForm V) (hq : q ≠ inf) (hab : Hb q = Ha inf) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHs : ContDiff ℝ 2 (uncurry (Hb q))) {Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1)
    {T : ℝ} (hJbe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2)
    (hJae : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T → Ja (endChart inf ζ) = Je ζ.2)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb q t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z = 0)
    (hu'F : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
        u' z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u' (endChart inf (s, t)) - x t‖ ≤ C * Real.exp (κ * s))
    (hdu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u' ∘ endChart inf) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ s t : ℝ, R - 1 ≤ s → s ≤ R + 1 → t ∈ Icc (0 : ℝ) 1 →
      ‖(ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
          (preglueComposition q x u u' R) (positiveEndChart q (s, t))).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)) -
          endModelCoeff q (fun t ↦ Je t (x t))
          (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (Hb q t)) (x t)) (0, t)‖ ≤ ε := by
  have hq1 : positiveEndHamiltonian Hb q = Hb q :=
    positiveEndHamiltonian_of_endSign_eq_one Hb (endSign_eq_one hq)
  have hx₁ : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHs.of_le one_le_two) hx
  -- The two ends converge to the orbit in `C¹`, uniformly in `t`.
  obtain ⟨hU, hdU, hv, hdv⟩ := ω.tendstoUniformly_atTop_and_atBot_of_exp_bounds
    (U := u ∘ positiveEndChart q) (v := u' ∘ endChart inf) (hHb q) hxp
    (fun s t ↦ by
      rw [positiveEndChart_of_endSign_eq_one (endSign_eq_one hq)]
      exact periodic_comp_endChart q u s t)
    (periodic_comp_endChart inf u') hκ hux hdux hu'x hdu'x
  obtain ⟨s₁, BU, hs₁⟩ := ω.exists_forall_ge_norm_sub_endModelCoeff_le_and_norm_le hq hHb hHs hJe
    hJep hJbe hx hxp hu huF hU hdU (half_pos hε)
  obtain ⟨s₂, Bv, hs₂⟩ := ω.exists_forall_le_norm_sub_endModelCoeff_le_and_norm_le hq hHb hHs hJe
    hJep hx₁.continuous hxp hv hdv (half_pos hε)
  set BF := |BU| + |Bv|
  have hBF : BF + 1 ≠ 0 := by positivity
  set ε₁ := min 1 (ε / (4 * (2 * BF + 2)))
  obtain ⟨hε₁, hε₁1⟩ : 0 < ε₁ ∧ ε₁ ≤ 1 := ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
  have hε₁e : (2 * BF + 2) * ε₁ ≤ ε / 4 := by
    calc (2 * BF + 2) * ε₁ ≤ (2 * BF + 2) * (ε / (4 * (2 * BF + 2))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε / 4 := by field_simp
  filter_upwards [ω.eventually_forall_norm_floerJetCoeff_preglueComposition_sub_le (hHb q) hHs hJe
    hJep hx hxp hu hu' hU hdU hv hdv hε₁,
    eventually_forall_mul_norm_floerOperator_preglueComposition_le ω hq hab
      (hHb q) hHs hJe hJbe hJae hx hxp hu hu' huF hu'F hκ hux hdux hu'x hdu'x
      (by positivity : 0 < ε / 4), eventually_gt_atTop (max T 2 + |s₁| + |s₂| + 2)]
    with R hRcl hRE hR s t hs₁R hs₂R ht
  have hT2 := le_max_right T 2
  have hTs : max T 2 ≤ s := by linarith [abs_nonneg s₁, abs_nonneg s₂]
  -- The coefficient field along the pre-glued composition is that of the cylindrical datum, up to
  -- the small Floer operator.
  have hEw := ω.norm_floerConformalJetCoeff_comp_sub_le_of_end hHb
    (fun t ↦ hHs.comp (contDiff_const.prodMk contDiff_id)) (Jq := Je) (J := Jb)
    (Ks := fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hT2.trans hTs) (hJbe (s, t) ((le_max_left _ _).trans hTs)) rfl rfl
    (differentiableAt_preglueComposition_positiveEndChart (R := R) (ζ := (s, t)) hx₁ hxp hu hu'
      (by linarith [abs_nonneg s₁, abs_nonneg s₂]) (by dsimp only; linarith)
      (by dsimp only; linarith [abs_nonneg s₁, abs_nonneg s₂]))
  rw [hq1] at hEw
  replace hEw := hEw.trans (hRE (s, t) hs₁R hs₂R ht)
  -- Compare with the end on the same side of the middle of the neck.
  rcases lt_or_ge s R with hsR | hsR
  · obtain ⟨hGu, hBU⟩ := hs₁ s (by linarith [le_abs_self s₁, abs_nonneg s₂]) t ht
    rw [floerConformalJetCoeff_comp_transferCoeff_eq ω hq hHb hHs hJbe hu huF t hTs] at hGu
    exact ω.norm_sub_le_of_close (w := preglueComposition q x u u' R ∘ positiveEndChart q)
      (w' := u ∘ positiveEndChart q) hε₁1 hε₁e hEw hGu
      (hBU.trans (by linarith [le_abs_self BU, abs_nonneg Bv])) ((hRcl s t).1 hsR)
  · obtain ⟨hGv, hBv⟩ := hs₂ (s - 2 * R) (by linarith [neg_abs_le s₂, abs_nonneg s₁]) t ht
    exact ω.norm_sub_le_of_close (w := preglueComposition q x u u' R ∘ positiveEndChart q)
      (w' := u' ∘ endChart inf) hε₁1 hε₁e hEw hGv
      (hBv.trans (by linarith [le_abs_self Bv, abs_nonneg BU])) ((hRcl s t).2 hsR)

/-- **All three maps on the long neck.** Between the heights `R / 2` and `3R / 2` of the end `q`,
the coefficient fields along `u`, along `u' ∘ ψ⁻¹` and along the pre-glued composition, read in the
end chart, are within `ε` of the end model of the orbit. -/
private theorem eventually_forall_norm_sub_endModelCoeff_le
    (ω : SymplecticForm V) (hq : q ≠ inf) (hab : Hb q = Ha inf) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHs : ContDiff ℝ 2 (uncurry (Hb q))) {Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1)
    {T : ℝ} (hJbe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2)
    (hJae : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T → Ja (endChart inf ζ) = Je ζ.2)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb q t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z = 0)
    (hu'F : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
        u' z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u' (endChart inf (s, t)) - x t‖ ≤ C * Real.exp (κ * s))
    (hdu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u' ∘ endChart inf) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      R / 2 ≤ (positiveEndCoord q z).1 → (positiveEndCoord q z).1 ≤ 3 * R / 2 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueComposition q x u u' R) z).comp
              ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1)
                (endBandCoord q z)) -
          endModelCoeff q (fun t ↦ Je t (x t))
            (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (Hb q t)) (x t))
              (0, Int.fract (positiveEndCoord q z).2)‖ ≤ ε ∧
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
            u z).comp
              ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1)
                (endBandCoord q z)) -
          endModelCoeff q (fun t ↦ Je t (x t))
            (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (Hb q t)) (x t))
              (0, Int.fract (positiveEndCoord q z).2)‖ ≤ ε ∧
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
            (u' ∘ realChart fun w ↦ (w - q.endCenter) / q.plumbingFactor (2 * R)) z).comp
              ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1)
                (endBandCoord q z)) -
          endModelCoeff q (fun t ↦ Je t (x t))
            (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (Hb q t)) (x t))
              (0, Int.fract (positiveEndCoord q z).2)‖ ≤ ε := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  obtain ⟨hU, hdU, hv, hdv⟩ := ω.tendstoUniformly_atTop_and_atBot_of_exp_bounds
    (U := u ∘ positiveEndChart q) (v := u' ∘ endChart inf) (hHb q) hxp
    (fun s t ↦ by
      rw [positiveEndChart_of_endSign_eq_one (endSign_eq_one hq)]
      exact periodic_comp_endChart q u s t)
    (periodic_comp_endChart inf u') hκ hux hdux hu'x hdu'x
  obtain ⟨s₁, _, hs₁⟩ := ω.exists_forall_ge_norm_sub_endModelCoeff_le_and_norm_le hq hHb hHs hJe
    hJep hJbe hx hxp hu huF hU hdU hε
  obtain ⟨s₂, _, hs₂⟩ := ω.exists_forall_le_norm_sub_endModelCoeff_le_and_norm_le hq hHb hHs hJe
    hJep hxc hxp hv hdv hε
  filter_upwards [eventually_forall_norm_preglueComposition_sub_endModelCoeff_le ω hq hab
    hHb hHs hJe hJep hJbe hJae hx hxp hu hu' huF hu'F hκ hux hdux hu'x hdu'x hε,
    eventually_gt_atTop (2 * (max T 2 + |s₁| + |s₂| + 2))] with R hR hR2 z hz h₁ h₂
  have hT2 := le_max_right T 2
  have hs₁₀ := abs_nonneg s₁
  have hs₂₀ := abs_nonneg s₂
  set h := (positiveEndCoord q z).1
  set t := Int.fract (positiveEndCoord q z).2
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hb : endBandCoord q z = (h, t) := endBandCoord_apply q z
  have hzt : positiveEndChart q (h, t) = z := hb ▸ positiveEndChart_endBandCoord q hz
  rw [hb]
  have hu₁ := (hs₁ h (by linarith [le_abs_self s₁]) t ht).1
  have hu₂ := (hs₂ (h - 2 * R) (by linarith [neg_abs_le s₂]) t ht).1
  rw [← ω.floerConformalJetCoeff_comp_realChart_comp_transferCoeff_eq hq hab hHb hHs hJbe hJae hu'
    hu'F (R := R) (s := h) t (by linarith) (by linarith)] at hu₂
  have hw := hR h t
  rw [hzt] at hu₁ hu₂ hw
  refine ⟨?_, hu₁, hu₂⟩
  -- Off the band `R - 1 ≤ s ≤ R + 1` the pre-glued composition is one of the two other maps.
  rcases lt_or_ge h (R - 1) with h₃ | h₃
  · rwa [ω.floerConformalJetCoeff_congr_of_eventuallyEq _ _ _ _
      (preglueComposition_eventuallyEq_of_lt hz h₃)]
  rcases lt_or_ge (R + 1) h with h₄ | h₄
  · rwa [ω.floerConformalJetCoeff_congr_of_eventuallyEq _ _ _ _
      (preglueComposition_eventuallyEq_of_add_one_lt hq (by linarith) hz h₄)]
  · exact hw h₃ h₄ ht

/-- **The coefficient field along the pre-glued composition is close to those of the pieces.** Let
`u` and `u'` be `C¹` Floer pairs of pants for the pair-of-pants data of period-one Hamiltonians
`H_b` and `H_a` and structures `J_b` and `J_a`, such that the input `q` of `u` and the output of
`u'` carry the same `C²` Hamiltonian `H_b(q) = H_a(∞)` and converge in `C¹` to the same orbit `x` at
an exponential rate, with `J_b` and `J_a` equal to a `C¹` period-one family `J_e(t)` far out on
these ends. Then for every `ε > 0` and every large `R`, at every point `z ≠ c_q`, the coefficient
field of the linearized operator of the data of the receiving pair of pants along the pre-glued
composition `w_R = preglueComposition q x u u' R`, on the conformal jets of the cylindrical weight,
is within `ε` of that along `u` if the height of `z` on the end `q` is at most `3R / 2`, and of that
along `u' ∘ ψ⁻¹` if it is at least `R / 2`, where `ψ⁻¹(w) = (w - c_q) / f` is the inverse of the
plumbing map of neck length `2R`. -/
theorem eventually_forall_norm_floerConformalJetCoeff_preglueComposition_sub_le
    (ω : SymplecticForm V) (hq : q ≠ inf) (hab : Hb q = Ha inf) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHs : ContDiff ℝ 2 (uncurry (Hb q))) {Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1)
    {T : ℝ} (hJbe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2)
    (hJae : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T → Ja (endChart inf ζ) = Je ζ.2)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb q t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z = 0)
    (hu'F : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
        u' z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u' (endChart inf (s, t)) - x t‖ ≤ C * Real.exp (κ * s))
    (hdu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u' ∘ endChart inf) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      ((positiveEndCoord q z).1 ≤ 3 * R / 2 →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueComposition q x u u' R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
            u z‖ ≤ ε) ∧
      (R / 2 ≤ (positiveEndCoord q z).1 →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueComposition q x u u' R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
            (u' ∘ realChart fun w ↦ (w - q.endCenter) / q.plumbingFactor (2 * R)) z‖ ≤ ε) := by
  filter_upwards [eventually_forall_norm_sub_endModelCoeff_le ω hq hab hHb hHs hJe hJep hJbe hJae
    hx hxp hu hu' huF hu'F hκ hux hdux hu'x hdu'x (by positivity : 0 < ε / 4),
    eventually_ge_atTop 2] with R hR hR2 z hz
  -- Two coefficient fields close to that of the orbit in the end chart are close to each other.
  have key {A B G : V × V × V →L[ℝ] V}
      (hA : ‖A.comp ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1)
        (endBandCoord q z)) - G‖ ≤ ε / 4)
      (hB : ‖B.comp ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1)
        (endBandCoord q z)) - G‖ ≤ ε / 4) : ‖A - B‖ ≤ ε := by
    refine ((positiveEndBandChart q).norm_le_two_mul_norm_comp_transferCoeff_one
      (ρ := cylindricalWeight) (ζ := endBandCoord q z)
      ((by linarith [Real.two_le_pi] : (1 : ℝ) ≤ 2 * Real.pi).trans
        (two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q _)) _).trans ?_
    rw [sub_comp, ← sub_sub_sub_cancel_right _ _ G]
    linarith [norm_sub_le (A.comp ((positiveEndBandChart q).transferCoeff cylindricalWeight
      (fun _ ↦ 1) (endBandCoord q z)) - G) (B.comp ((positiveEndBandChart q).transferCoeff
        cylindricalWeight (fun _ ↦ 1) (endBandCoord q z)) - G)]
  refine ⟨fun h₂ ↦ ?_, fun h₁ ↦ ?_⟩
  · rcases lt_or_ge (positiveEndCoord q z).1 (R - 1) with h₁ | h₁
    · rw [ω.floerConformalJetCoeff_congr_of_eventuallyEq _ _ _ _
        (preglueComposition_eventuallyEq_of_lt hz h₁), sub_self, norm_zero]
      exact hε.le
    · obtain ⟨hw, hu₁, -⟩ := hR z hz (by linarith) h₂
      exact key hw hu₁
  · rcases lt_or_ge (R + 1) (positiveEndCoord q z).1 with h₂ | h₂
    · rw [ω.floerConformalJetCoeff_congr_of_eventuallyEq _ _ _ _
        (preglueComposition_eventuallyEq_of_add_one_lt hq (by linarith) hz h₂), sub_self,
        norm_zero]
      exact hε.le
    · obtain ⟨hw, -, hu₂⟩ := hR z hz h₁ (by linarith)
      exact key hw hu₂

end TauCeti.SymplecticForm
