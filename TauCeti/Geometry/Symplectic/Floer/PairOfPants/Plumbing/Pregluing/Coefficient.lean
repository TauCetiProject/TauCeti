/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Error
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Coefficient
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Restriction
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.FloerOperator
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction

/-!
# The linearized operator along the neck of the pre-glued composition

Composing two pair-of-pants products glues a Floer pair of pants `u'` on `S' = ℂ ∖ {0, 1}`, whose
output converges to an orbit `x`, into the input `q` of a pair of pants `u` on `S`, which converges
to the same orbit. Gluing starts from the pre-glued composition `w_R = preglueComposition q x u u'
R` (`TauCeti.Floer.preglueComposition`) on the plumbed four-punctured sphere of neck length `2R`: it
is `u` below the height `R - 1` of the end `q`, and `u' ∘ ψ⁻¹` beyond the height `R + 1`, for the
plumbing map `ψ`. To patch right inverses of the linearized operator along `w_R` from those along
`u` and `u'` by cutoffs which vary over the long neck, between the heights `R / 2` and `3R / 2` of
the end `q`, as in `TauCeti.Analysis.Sobolev.Conformal.Patching`, the linearized operator along
`w_R` has to be close to that along `u` up to the height `3R / 2`, and to that along `u' ∘ ψ⁻¹` from
the height `R / 2` on. This file proves both for solutions `u` and `u'` of the Floer equation, for
the coefficient field on conformal jets of the cylindrical weight of `S`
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
* along `w_R`, on the band `R - 1 ≤ s ≤ R + 1` where it is neither `u` nor `u' ∘ ψ⁻¹`, it is close
  to those along the two ends, since `w_R` is the map `u` pre-glued with the output end `u' ∘ φ_∞`
  of `u'`, which solves the Floer equation far down that end (in the namespace
  `TauCeti.SymplecticForm`, `eventually_forall_norm_floerConformalJetCoeff_preglueEnd_comp_sub_le`).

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

/-- **The end of the receiving pair of pants converges to the orbit.** Far out on the end `q`, the
coefficient field of the linearized operator along `u`, read in the end chart, is within `ε` of the
end model of the orbit. -/
private theorem exists_forall_ge_norm_sub_endModelCoeff_le
    (ω : SymplecticForm V) (hq : q ≠ inf) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHs : ContDiff ℝ 2 (uncurry (Hb q))) {Jb : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {T : ℝ} (hJbe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb q t) (x t)) t)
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
    ∃ S : ℝ, ∀ s ≥ S, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (positiveEndChart q (s, t))).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)) -
          endModelCoeff q (fun t ↦ Je t (x t))
          (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (Hb q t)) (x t)) (0, t)‖ ≤ ε := by
  have hq1 : positiveEndHamiltonian Hb q = Hb q :=
    positiveEndHamiltonian_of_endSign_eq_one Hb (endSign_eq_one hq)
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
  obtain ⟨S, hS⟩ := eventually_atTop.1 (hGu ε hε)
  refine ⟨S, fun s hs t ht ↦ ?_⟩
  have h := hS s hs t ht
  rw [dist_comm, dist_eq_norm] at h
  exact h.le

/-- **The output end of the inserted pair of pants converges to the orbit.** Far down the end at
`∞`, the coefficient field of the cylindrical datum along `u' ∘ φ_∞`, followed by the rotation of
the end chart of `q`, is within `ε` of the end model of the orbit. -/
private theorem exists_forall_le_norm_sub_endModelCoeff_le
    (ω : SymplecticForm V) (hq : q ≠ inf) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHs : ContDiff ℝ 2 (uncurry (Hb q))) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) (hxc : Continuous x) (hxp : Periodic x 1)
    (hv : TendstoUniformly (fun s t ↦ (u' ∘ endChart inf) (s, t)) x atBot)
    (hdv : TendstoUniformly (fun s t ↦ fderiv ℝ (u' ∘ endChart inf) (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))) atBot)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, ∀ s ≤ S, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(endModelRotation q (fun t' ↦ Je t' ((u' ∘ endChart inf) (s, t'))) (s, t)).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ Hb q p.2) (u' ∘ endChart inf) (s, t)) -
          endModelCoeff q (fun t ↦ Je t (x t))
          (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (Hb q t)) (x t)) (0, t)‖ ≤ ε := by
  have hq1 : positiveEndHamiltonian Hb q = Hb q :=
    positiveEndHamiltonian_of_endSign_eq_one Hb (endSign_eq_one hq)
  have hGv := ω.tendstoUniformlyOn_endModelRotation_comp_floerJetCoeff (q := q) hHb hHs hJe hJep
    hxc hxp hv (by rw [hq1]; exact hdv)
  rw [hq1, Metric.tendstoUniformlyOn_iff] at hGv
  obtain ⟨S, hS⟩ := eventually_atBot.1 (hGv ε hε)
  refine ⟨S, fun s hs t ht ↦ ?_⟩
  have h := hS s hs t ht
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
  have h := ω.norm_floerConformalJetCoeff_comp_sub_le_of_end (hHb _)
    (fun t ↦ hHs.comp (contDiff_const.prodMk contDiff_id)) (Jq := Je) (J := Jb)
    (Ks := fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hT2.trans hTs) (Real.sqrt_pos.1 (sqrt_cylindricalWeight_positiveEndChart_pos _ _))
    (hJbe (s, t) ((le_max_left _ _).trans hTs)) rfl rfl hgd
  -- The end of the inserted pair of pants solves the cylindrical Floer equation.
  have hF := floerOperator_comp_sub ω (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
    (Hb q) (u' ∘ endChart inf) (2 * R) (s, t)
  rw [hab, floerOperator_comp_endChart_inf_eq_zero_of_le_neg_max ω (hab ▸ hHb q) (hab ▸ hHs) hJae
    hu' hu'F (by rw [Prod.fst_sub]; dsimp only; linarith), ← hab] at hF
  have hC := ω.floerJetCoeff_comp_sub_eq
    (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) (Hb q) (u' ∘ endChart inf) (2 * R) s t
  have hr (t' : ℝ) : (u' ∘ g) (positiveEndChart q (s, t')) =
      (u' ∘ endChart inf) (s - 2 * R, t') := by
    simpa using congrFun hgv (s, t')
  rw [hq1, hgv, hF, norm_zero, mul_zero, hC] at h
  simp only [hr] at h
  rw [sub_eq_zero.1 (norm_le_zero_iff.1 h)]
  rw [endModelRotation_eq_of_snd_eq q _ (show (s, t).2 = (s - 2 * R, t).2 from rfl)]

/-- **The pre-glued composition on the neck.** For every `ε > 0` and every large `R`, at every point
`(s, t)` with `R - 1 ≤ s ≤ R + 1` and `t ∈ [0, 1]`, the coefficient field of the linearized operator
along the pre-glued composition, read in the end chart of `q`, is within `ε` of the end model of the
orbit. -/
private theorem eventually_forall_norm_preglueComposition_sub_endModelCoeff_le
    (ω : SymplecticForm V) (hq : q ≠ inf) (hab : Hb q = Ha inf) (hHb : ∀ p, Periodic (Hb p) 1)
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
  have hJep : Periodic Je 1 := periodic_of_forall_positiveEndChart_eq q hJbe
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  have hT2 := le_max_right T 2
  -- The two ends converge to the orbit in `C¹`, uniformly in `t`.
  obtain ⟨hU, hdU, hv, hdv⟩ := ω.tendstoUniformly_atTop_and_atBot_of_exp_bounds
    (U := u ∘ positiveEndChart q) (v := u' ∘ endChart inf) (hHb q) hxp
    (fun s t ↦ by
      rw [positiveEndChart_of_endSign_eq_one (endSign_eq_one hq)]
      exact periodic_comp_endChart q u s t)
    (periodic_comp_endChart inf u') hκ hux hdux hu'x hdu'x
  obtain ⟨s₁, hs₁⟩ := ω.exists_forall_ge_norm_sub_endModelCoeff_le hq hHb hHs hJe hJbe hx hu huF
    hU hdU (half_pos hε)
  obtain ⟨s₂, hs₂⟩ := ω.exists_forall_le_norm_sub_endModelCoeff_le hq hHb hHs hJe hJep hxc hxp
    hv hdv (half_pos hε)
  -- On the neck the coefficient field is close to that of the end on the same side of its middle.
  have hneck := ω.eventually_forall_norm_floerConformalJetCoeff_preglueEnd_comp_sub_le (q := q)
    (J := Jb) (u := u) (v := u' ∘ endChart inf) (S₀ := -max T 2 - 1) hHb hHs hJe hJep hT2
    (fun ζ hζ ↦ hJbe ζ ((le_max_left _ _).trans hζ)) (fun _ _ ↦ ⟨rfl, rfl⟩)
    (by rw [hq1]; exact hx) hxp
    (fun ζ hζ ↦ contDiffAt_positiveEndChart_of_contDiffOn hu (by linarith))
    (fun ζ hζ ↦ (ω.floerOperator_eq_zero_iff Jb _ _ u _).1 (huF _
      (positiveEndChart_mem_thricePuncturedSphereReal (by linarith))))
    (fun ζ hζ ↦ (hu'.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds
      (endChart_mem_thricePuncturedSphereReal (by rw [endSign_inf]; linarith)))).comp ζ
        (contDiff_endChart inf 1).contDiffAt)
    (periodic_comp_endChart inf u')
    (fun ζ hζ ↦ by
      rw [hq1, hab]
      exact floerOperator_comp_endChart_inf_eq_zero_of_le_neg_max ω (hab ▸ hHb q) (hab ▸ hHs) hJae
        hu' hu'F (by linarith))
    hU (by rw [hq1]; exact hdU) hv (by rw [hq1]; exact hdv) hκ hux (by rw [hq1]; exact hdux) hu'x
    (by rw [hq1]; exact hdu'x) (half_pos hε)
  rw [hq1] at hneck
  filter_upwards [hneck, eventually_ge_atTop (1 + |s₁| + |s₂|)] with R hR hRs s t hs₁R hs₂R ht
  rw [preglueComposition_def]
  rcases lt_or_ge s R with hsR | hsR
  · have h := hs₁ s (by linarith [le_abs_self s₁, abs_nonneg s₂]) t ht
    linarith [norm_sub_le_norm_sub_add_norm_sub _ _ _ |>.trans
      (add_le_add ((hR (s, t) hs₁R hs₂R ht).1 hsR) h)]
  · have h := hs₂ (s - 2 * R) (by linarith [neg_abs_le s₂, abs_nonneg s₁]) t ht
    linarith [norm_sub_le_norm_sub_add_norm_sub _ _ _ |>.trans
      (add_le_add ((hR (s, t) hs₁R hs₂R ht).2 hsR) h)]

/-- **All three maps on the long neck.** Between the heights `R / 2` and `3R / 2` of the end `q`,
the coefficient fields along `u`, along `u' ∘ ψ⁻¹` and along the pre-glued composition, read in the
end chart, are within `ε` of the end model of the orbit. -/
private theorem eventually_forall_norm_sub_endModelCoeff_le
    (ω : SymplecticForm V) (hq : q ≠ inf) (hab : Hb q = Ha inf) (hHb : ∀ p, Periodic (Hb p) 1)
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
  obtain ⟨s₁, hs₁⟩ := ω.exists_forall_ge_norm_sub_endModelCoeff_le hq hHb hHs hJe hJbe hx hu huF
    hU hdU hε
  obtain ⟨s₂, hs₂⟩ := ω.exists_forall_le_norm_sub_endModelCoeff_le hq hHb hHs hJe
    (periodic_of_forall_positiveEndChart_eq q hJbe) hxc hxp hv hdv hε
  filter_upwards [eventually_forall_norm_preglueComposition_sub_endModelCoeff_le ω hq hab
    hHb hHs hJe hJbe hJae hx hxp hu hu' huF hu'F hκ hux hdux hu'x hdu'x hε,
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
  have hu₁ := hs₁ h (by linarith [le_abs_self s₁]) t ht
  have hu₂ := hs₂ (h - 2 * R) (by linarith [neg_abs_le s₂]) t ht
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
an exponential rate, with `J_b` and `J_a` equal to a `C¹` family `J_e(t)` far out on these ends.
Then for every `ε > 0` and every large `R`, at every point `z ≠ c_q`, the coefficient field of the
linearized operator of the data of the receiving pair of pants along the pre-glued composition
`w_R = preglueComposition q x u u' R`, on the conformal jets of the cylindrical weight, is within
`ε` of that along `u` if the height of `z` on the end `q` is at most `3R / 2`, and of that along
`u' ∘ ψ⁻¹` if it is at least `R / 2`, where `ψ⁻¹(w) = (w - c_q) / f` is the inverse of the plumbing
map of neck length `2R`. -/
theorem eventually_forall_norm_floerConformalJetCoeff_preglueComposition_sub_le
    (ω : SymplecticForm V) (hq : q ≠ inf) (hab : Hb q = Ha inf) (hHb : ∀ p, Periodic (Hb p) 1)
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
  filter_upwards [eventually_forall_norm_sub_endModelCoeff_le ω hq hab hHb hHs hJe hJbe hJae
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
