/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Error
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.Chart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.FloerOperator
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# The pre-gluing error of the pre-glued composition in `L²`

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}`, for the pair-of-pants perturbation `K_b` of
Hamiltonians `H_b` and structures `J_b`, and `u'` one for `K_a` and `J_a`, in the real coordinates
`ℝ × ℝ ≃ ℂ`. Suppose that the input `q` of `u` and the output of `u'` carry the same Hamiltonian
`H_b(q) = H_a(∞)` and converge to the same orbit `x`, in `C¹` at an exponential rate `κ`. Gluing
`u'` into the input `q` of `u` starts from the pre-glued composition
`w_R = preglueComposition q x u u' R` (`TauCeti.Floer.preglueComposition`), a map on the plumbed
four-punctured sphere `ℂ ∖ {0, 1, ψ(1)}` of neck length `2R`. The Newton iteration that corrects
`w_R` to a solution of the Floer equation of the plumbed perturbation
`TauCeti.Floer.plumbedPerturbation H_a H_b q (2R)` takes as input the defect `ρ_R^(-1/2) F_R(w_R)`
of the Floer operator `F_R(w_R)` in `Lᵖ` of the metric `ρ_R ds dt` of the plumbed sphere, for its
cylindrical weight `ρ_R`; the module
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Metric` bounds that defect.

This file proves a coordinate estimate: `F_R(w_R)` is exponentially small in `L²` for the Lebesgue
measure of the coordinates
(`TauCeti.SymplecticForm.exists_eventually_memLp_and_eLpNorm_floerOperator_preglueComposition_le`):
for every large `R`, `F_R(w_R)` lies in `L²(S)` with `‖F_R(w_R)‖_{L²(S)} ≤ C' e^{-κ R}`. The
fourth puncture `ψ(1)` is a single point, so this is also the `L²` norm on the four-punctured
sphere. The almost complex structures `J_R` of the four-punctured sphere are any family which is
`J_b` on the receiving part `s_q ≤ 2R - 2` and pulls back to `J_a` along the plumbing map on the
inserted part `s_∞ ≥ 2 - 2R`, as the plumbed structure `TauCeti.Floer.plumbedAlmostComplex` does
(`TauCeti.Floer.plumbedAlmostComplex_of_re_endCoord_le`,
`TauCeti.Floer.plumbedAlmostComplex_plumbingMap`).

The proof reads `F_R(w_R)` in the band coordinates of the end `q`
(`TauCeti.Floer.endBandCoord`), which cover `S` up to a null set.

* **Below the neck `F_R(w_R)` vanishes.** Where `s_q < R - 1` the pre-glued composition is `u`
  near the point and the plumbed data are those of the receiving pair of pants
  (`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_preglueComposition_of_lt`).
* **Beyond the neck `F_R(w_R)` vanishes.** Where `s_q > R + 1`, away from `ψ(1)`, the pre-glued
  composition is `u'` composed with the inverse of the plumbing map near the point, and the plumbed
  data are the pushforwards of those of the inserted pair of pants
  (`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_preglueComposition_realChart`).
* **On the neck it is small.** On `[R - 1, R + 1] × [0, 1]` the plumbed data are the cylindrical
  end data, so the conformal scale `λ` times `F_R(w_R)` is the scaled end error
  (`TauCeti.SymplecticForm.positiveEndChartScale_smul_eq_scaledEndError`) of the cylindrical Floer
  operator `F'` along `w_R ∘ φ'_q`. Since the ends of `u` and `u'` solve the cylindrical equation of
  `(J_e, H_q(t) dt)`, `F'` is at most `C e^{-κ R}` there
  (`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglueComposition_comp_le`), and
  so is the scaled end error, which is continuous on the neck; the `L²` estimate here and the
  weighted `Lᵖ` estimate of the defect share this neck bound (`TauCeti.SymplecticForm.`
  `exists_eventually_continuousOn_and_norm_scaledEndError_preglueComposition_le`).
* **Changing variables.** Read back on `S`, a function supported in the neck of area `2` has `L²`
  norm at most twice its bound (`TauCeti.Floer.memLp_and_eLpNorm_le_of_ae_eq_inv_smul_indicator`).

The end `q` of the receiving pair of pants is a Floer cylinder in its positive end chart
(`TauCeti.SymplecticForm.floerOperator_comp_positiveEndChart_eq_zero_of_le`), and the output end of
the inserted pair of pants in its end chart `φ_∞`
(`TauCeti.SymplecticForm.floerOperator_comp_endChart_eq_zero`).

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of pairs of pants along a common orbit.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the pre-gluing construction and its error estimate.
-/

public section

open Filter Set Topology Function MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart equivRealProdCLM_symm_realChart)

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {q : Puncture} {Ha Hb : Puncture → ℝ → V → ℝ} {x : ℝ → V} {u u' : ℝ × ℝ → V}

/-- The output end of the inserted pair of pants is a Floer cylinder below the height `-max T 2`:
`u' ∘ φ_∞` solves there the cylindrical Floer equation of `(J_e, H_∞(t) dt)`, and
`H_∞ = H_b(q)`. -/
private theorem floerOperator_comp_endChart_inf_eq_zero_of_lt_neg_max (ω : SymplecticForm V)
    (hab : Hb q = Ha inf) (hHa : Periodic (Ha inf) 1) (hHs : ContDiff ℝ 2 (uncurry (Hb q)))
    {Ja : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {T : ℝ}
    (hJae : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T → Ja (endChart inf ζ) = Je ζ.2)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (hu'F : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
        u' z = 0)
    {ζ : ℝ × ℝ} (hζ : ζ.1 < -max T 2) :
    ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ Hb q p.2) (u' ∘ endChart inf) ζ = 0 := by
  have h2 : 2 ≤ inf.endSign * ζ.1 := by rw [endSign_inf]; linarith [le_max_right T 2]
  have hS : endChart inf ζ ∈ thricePuncturedSphereReal :=
    endChart_mem_thricePuncturedSphereReal (by linarith)
  rw [hab]
  exact floerOperator_comp_endChart_eq_zero ω hHa (hab ▸ hHs) h2
    (hJae ζ (by linarith [le_max_left T 2]))
    ((hu'.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hS)).differentiableAt one_ne_zero)
    (hu'F _ hS)

/-- **On the neck the plumbed Floer operator is the scaled end error.** At a point `ζ` of the neck
`max T 2 ≤ s ≤ 2R - 2` of the end `q`, off `ψ(1)`, the plumbed data are the cylindrical end data
and the structure is `J_e(t)`, so the conformal scale `λ` of `φ'_q` times the plumbed Floer
operator of the pre-glued composition `w_R` at `φ'_q ζ` is the scaled end error of the
cylindrical Floer operator along `w_R ∘ φ'_q` at `ζ`. -/
private theorem positiveEndChartScale_smul_floerOperator_preglueComposition (ω : SymplecticForm V)
    (hq : q ≠ inf) (hab : Hb q = Ha inf) (hHb : Periodic (Hb q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (Hb q))) {J Jb : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V} {T R : ℝ}
    (hJb : ∀ z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J z = Jb z)
    (hJbe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2)
    (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal) (hR : 1 ≤ R) {ζ : ℝ × ℝ}
    (h₁ : max T 2 ≤ ζ.1) (h₂ : ζ.1 ≤ 2 * R - 2)
    (hζ1 : Complex.equivRealProdCLM.symm (positiveEndChart q ζ) ≠ q.plumbingMap (2 * R) 1) :
    positiveEndChartScale q ζ • ω.floerOperator
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        (preglueComposition q x u u' R) (positiveEndChart q ζ) =
      scaledEndError ω q (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) (Hb q)
        (preglueComposition q x u u' R ∘ positiveEndChart q) ζ := by
  have h2 : 2 ≤ ζ.1 := (le_max_right T 2).trans h₁
  have hS := positiveEndChart_mem_thricePuncturedSphereReal (q := q) (by linarith : (0 : ℝ) < ζ.1)
  have hre : (q.endCoord (Complex.equivRealProdCLM.symm (positiveEndChart q ζ))).re = ζ.1 := by
    rw [← fst_positiveEndCoord_positiveEndChart q ζ, fst_positiveEndCoord, endSign_eq_one hq,
      one_mul]
  have hJζ : J (positiveEndChart q ζ) = Je ζ.2 := by
    rw [hJb _ (by rwa [hre]), hJbe ζ ((le_max_left T 2).trans h₁)]
  have hwd : DifferentiableAt ℝ (preglueComposition q x u u' R) (positiveEndChart q ζ) :=
    ((contDiffOn_preglueComposition hq hx hxp hu hu' hR).contDiffAt
      ((isOpen_plumbedSphere q (2 * R)).mem_nhds ⟨hS, hζ1⟩)).differentiableAt one_ne_zero
  have h := ω.floerOperator_comp_of_chart hHs
    ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ)
    (isComplexLinearMap_fderiv_positiveEndChart q ζ) (fderiv_positiveEndChart_ne_zero q ζ) hJζ
    (funext (perturbationPullback_positiveEndChart_plumbedPerturbation_stdComplexLineReal
      (Ha := Ha) hq hab h2 h₂))
    (funext (perturbationPullback_positiveEndChart_plumbedPerturbation_stdComplexLineImag
      (Ha := Ha) hq hab hHb h2 h₂)) hwd
  rw [stdComplexLineReal_eq, hJζ] at h
  exact positiveEndChartScale_smul_eq_scaledEndError ω q h

/-- **Below the neck the plumbed pre-gluing error vanishes.** At a point `z` of `S` with
`s_q < R - 1`, the pre-glued composition is `u` near `z`, the plumbed data are those of the
receiving pair of pants, and the structure is `J_b`; so the plumbed Floer operator of the
pre-glued composition vanishes at `z`. -/
private theorem floerOperator_preglueComposition_eq_zero_of_lt (ω : SymplecticForm V)
    (hq : q ≠ inf) (hab : Hb q = Ha inf) {J Jb : ℝ × ℝ → V → AlmostComplexStructure V} {R : ℝ}
    (hR : 1 ≤ R)
    (hJb : ∀ z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J z = Jb z)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z = 0)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (h : (q.endCoord (Complex.equivRealProdCLM.symm z)).re < R - 1) :
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
        Complex.I)
      (preglueComposition q x u u' R) z = 0 := by
  rw [floerOperator_eq_zero_iff, preglueComposition_of_le
      (by rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul]; exact h.le),
    hJb z (by linarith)]
  exact ω.isComplexLinearMap_perturbedFDeriv_preglueComposition_of_lt hq hab hR
    (Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q) h
    ((ω.floerOperator_eq_zero_iff _ _ _ u z).1 (huF z hz))

/-- **Beyond the neck the plumbed pre-gluing error vanishes.** At a point `z = ψ(w)` of `S` other
than `ψ(1)`, with `s_q > R + 1`, the pre-glued composition is `u'` composed with the inverse of
the plumbing map near `z`, the plumbed data are the pushforwards of those of the inserted pair of
pants, and the structure pulls back to `J_a`; so the plumbed Floer operator of the pre-glued
composition vanishes at `z`. -/
private theorem floerOperator_preglueComposition_eq_zero_of_add_one_lt (ω : SymplecticForm V)
    (hq : q ≠ inf) (hab : Hb q = Ha inf) (hHa : ∀ r, Periodic (Ha r) 1)
    (hHas : ∀ r, ContDiff ℝ 1 (uncurry (Ha r))) {J Ja : ℝ × ℝ → V → AlmostComplexStructure V}
    {R : ℝ} (hR : 1 < R)
    (hJa : ∀ w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J (realChart (q.plumbingMap (2 * R)) w) = Ja w)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (hu'F : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
        u' z = 0)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (hz1 : Complex.equivRealProdCLM.symm z ≠ q.plumbingMap (2 * R) 1)
    (h : R + 1 < (q.endCoord (Complex.equivRealProdCLM.symm z)).re) :
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
        Complex.I)
      (preglueComposition q x u u' R) z = 0 := by
  have hzS := mem_thricePuncturedSphereReal_iff.1 hz
  -- The point `w = ψ⁻¹(z)` of the inserted pair of pants, at the height `s_q - 2R` of its end `∞`.
  set w := realChart (fun ζ ↦ (ζ - q.endCenter) / q.plumbingFactor (2 * R)) z
  have hzw : realChart (q.plumbingMap (2 * R)) w = z := rightInverse_realChart_plumbingMap q _ z
  have hwS : w ∈ thricePuncturedSphereReal := by
    rw [mem_thricePuncturedSphereReal_iff, equivRealProdCLM_symm_realChart]
    exact sub_endCenter_div_plumbingFactor_ne_zero_and_ne_one q _ ⟨hzS, hz1⟩
  have hws : (inf.endCoord (Complex.equivRealProdCLM.symm w)).re =
      (q.endCoord (Complex.equivRealProdCLM.symm z)).re - 2 * R := by
    rw [equivRealProdCLM_symm_realChart,
      re_endCoord_inf_sub_endCenter_div q _ (Puncture.ne_endCenter hzS q)]
  rw [← hzw, floerOperator_eq_zero_iff,
    preglueComposition_realChart_plumbingMap hq (by linarith) hwS.1 (by linarith),
    hJa w hwS.1 (by linarith)]
  exact ω.isComplexLinearMap_perturbedFDeriv_preglueComposition_realChart hq hab hHa hHas hR hwS
    (by linarith)
    ((hu'.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hwS)).differentiableAt one_ne_zero)
    ((ω.floerOperator_eq_zero_iff _ _ _ u' w).1 (hu'F w hwS))

/-- **The pre-gluing error of the composition, read in the band coordinates.** For
`R ≥ max T 2 + 2`, almost everywhere on `S` the plumbed Floer operator of the pre-glued composition
`w_R` is `λ⁻¹ 1_N Φ` read in the band coordinates of the end `q`, where
`N = [R - 1, R + 1] × [0, 1]` is the neck and `Φ` is the scaled end error of the cylindrical Floer
operator along `w_R ∘ φ'_q`.
The identity holds at every point of `S` other than `ψ(1)`. -/
theorem floerOperator_preglueComposition_ae_eq_inv_smul_indicator (ω : SymplecticForm V)
    (hq : q ≠ inf) (hab : Hb q = Ha inf) (hHa : ∀ r, Periodic (Ha r) 1)
    (hHas : ∀ r, ContDiff ℝ 1 (uncurry (Ha r))) (hHs : ContDiff ℝ 2 (uncurry (Hb q)))
    {J Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    {T R : ℝ}
    (hJb : ∀ z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J z = Jb z)
    (hJa : ∀ w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J (realChart (q.plumbingMap (2 * R)) w) = Ja w)
    (hJbe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2)
    (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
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
    (hRT : max T 2 + 2 ≤ R) :
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        (preglueComposition q x u u' R) =ᵐ[volume.restrict thricePuncturedSphereReal]
      fun z ↦ (positiveEndChartScale q (endBandCoord q z))⁻¹ •
        (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1).indicator
          (scaledEndError ω q (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) (Hb q)
            (preglueComposition q x u u' R ∘ positiveEndChart q))
          (endBandCoord q z) := by
  have hT₂ : 2 ≤ max T 2 := le_max_right T 2
  -- The point `ψ(1)` is a null set of the plane.
  have hp :
      (volume : Measure (ℝ × ℝ)) {Complex.equivRealProdCLM (q.plumbingMap (2 * R) 1)} = 0 := by
    rw [← Set.singleton_prod_singleton, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_singleton, zero_mul]
  filter_upwards [ae_restrict_mem isOpen_thricePuncturedSphereReal.measurableSet,
    ae_restrict_of_ae (compl_mem_ae_iff.2 hp)] with z hz hz1
  replace hz1 : Complex.equivRealProdCLM.symm z ≠ q.plumbingMap (2 * R) 1 := fun h ↦ hz1
    (mem_singleton_iff.2 ((Complex.equivRealProdCLM.apply_symm_apply z).symm.trans (congrArg _ h)))
  have hζ1 : (endBandCoord q z).1 = (q.endCoord (Complex.equivRealProdCLM.symm z)).re := by
    rw [endBandCoord_apply, fst_positiveEndCoord, endSign_eq_one hq, one_mul]
  have hφ : positiveEndChart q (endBandCoord q z) = z := positiveEndChart_endBandCoord q
    (Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q)
  set ζ := endBandCoord q z
  by_cases hζN : ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1
  · rw [indicator_of_mem hζN, eq_inv_smul_iff₀ (positiveEndChartScale_pos q _).ne', ← hφ]
    exact positiveEndChartScale_smul_floerOperator_preglueComposition ω hq hab (hab ▸ hHa inf) hHs
      hJb hJbe hx hxp hu hu' (by linarith) (by linarith [hζN.1.1]) (by linarith [hζN.1.2])
      (hφ ▸ hz1)
  rw [indicator_of_notMem hζN, smul_zero]
  rcases lt_or_ge ζ.1 (R - 1) with h | h
  · exact floerOperator_preglueComposition_eq_zero_of_lt ω hq hab (by linarith) hJb huF hz
      (hζ1 ▸ h)
  · refine floerOperator_preglueComposition_eq_zero_of_add_one_lt ω hq hab hHa hHas
      (by linarith) hJa hu' hu'F hz hz1 (hζ1 ▸ lt_of_not_ge fun h' ↦ hζN ⟨⟨h, h'⟩, ?_⟩)
    exact Ico_subset_Icc_self (endBandCoord_mem q z).2

/-- **The scaled end error of the pre-glued composition on the neck.** Under the hypotheses of
`exists_eventually_memLp_and_eLpNorm_floerOperator_preglueComposition_le` on the ends of `u` and
`u'`, for every large `R` the scaled end error `Φ_R` of the cylindrical Floer operator of
`(J_e, H_q(t) dt)` along the pre-glued composition read in the end chart, `w_R ∘ φ'_q`, is
continuous on the neck `N = [R - 1, R + 1] × [0, 1]` and at most `C' e^{-κ R}` there. Together with
`floerOperator_preglueComposition_ae_eq_inv_smul_indicator`, which reads the plumbed Floer operator
of `w_R` as `λ⁻¹ 1_N Φ_R`, this bounds the pre-gluing error in every norm read through the end
chart. -/
theorem exists_eventually_continuousOn_and_norm_scaledEndError_preglueComposition_le
    (ω : SymplecticForm V) (hq : q ≠ inf) (hab : Hb q = Ha inf) (hHa : Periodic (Ha inf) 1)
    (hHs : ContDiff ℝ 2 (uncurry (Hb q))) {Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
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
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u' (endChart inf (s, t)) - x t‖ ≤ C * Real.exp (κ * s))
    (hdu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u' ∘ endChart inf) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (κ * s)) :
    ∃ C', ∀ᶠ R in atTop,
      ContinuousOn (scaledEndError ω q (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) (Hb q)
          (preglueComposition q x u u' R ∘ positiveEndChart q))
        (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1,
        ‖scaledEndError ω q (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) (Hb q)
          (preglueComposition q x u u' R ∘ positiveEndChart q) ζ‖ ≤ C' * Real.exp (-(κ * R)) := by
  set Je' : ℝ → V → V →L[ℝ] V := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap
  have hx₁ : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHs.of_le (by norm_num)) hx
  have hT₂ : 2 ≤ max T 2 := le_max_right T 2
  -- The cylindrical Floer operator of `(J_e, H_q(t) dt)` along the pre-glued composition, read in
  -- the end chart, is at most `C' e^{-κ R}` on the neck, and the structures are bounded there.
  obtain ⟨C', hC'⟩ := ω.exists_eventually_norm_floerOperator_preglueComposition_comp_le q
    (J := Je') (T := max T 2) (T' := -max T 2) hHs hJe hx hxp hκ
    ((eventually_gt_atTop 0).mono fun s hs t _ ↦ ((contDiffAt_positiveEndChart_of_contDiffOn hu
      hs).comp _ (contDiff_positiveEndChart q 1).contDiffAt).differentiableAt one_ne_zero)
    hux hdux
    (fun ζ hζ ↦ by
      have h := floerOperator_comp_positiveEndChart_eq_zero_of_le ω (hab ▸ hHa) hHs hJbe
        (fun _ _ _ ↦ ⟨rfl, rfl⟩) hu huF hζ.1.le
      rwa [positiveEndHamiltonian_of_endSign_eq_one Hb (endSign_eq_one hq)] at h)
    ((eventually_lt_atBot 0).mono fun s hs t _ ↦ ((hu'.contDiffAt
      (isOpen_thricePuncturedSphereReal.mem_nhds (endChart_mem_thricePuncturedSphereReal
        (by rw [endSign_inf]; linarith)))).comp _
          (contDiff_endChart inf 1).contDiffAt).differentiableAt one_ne_zero)
    hu'x hdu'x
    (fun ζ hζ ↦ floerOperator_comp_endChart_inf_eq_zero_of_lt_neg_max ω hab hHa hHs hJae
      hu' hu'F hζ.1)
  obtain ⟨M, hM⟩ := exists_eventually_norm_le_preglueEnd_comp hJe hx₁.continuous hxp
    (periodic_comp_endChart inf u') hκ hux hu'x
  refine ⟨(1 + max M 0) * C', ?_⟩
  filter_upwards [hC', hM, eventually_ge_atTop (max T 2 + 2)] with R hR hMR hRT
  have hNU : Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ {ζ : ℝ × ℝ | 0 < ζ.1 ∧ ζ.1 < 2 * R} :=
    fun ζ hζ ↦ by
      have h₁ : R - 1 ≤ ζ.1 := hζ.1.1
      have h₂ : ζ.1 ≤ R + 1 := hζ.1.2
      exact ⟨by linarith, by linarith⟩
  refine ⟨(continuousOn_scaledEndError ω q hJe (hHs.of_le (by norm_num))
      ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst continuous_const))
      (contDiffOn_preglueComposition_comp_positiveEndChart hx₁ hxp hu hu' (by linarith))).mono hNU,
    fun ζ hζ ↦ ?_⟩
  exact (norm_scaledEndError_le ω q Je' _ _ ((by
      simpa only [preglueComposition_def] using hMR ζ hζ : ‖Je' ζ.2
        ((preglueComposition q x u u' R ∘ positiveEndChart q) ζ)‖ ≤ M).trans
          (le_max_left M 0))).trans
    ((mul_le_mul_of_nonneg_left (hR ζ ⟨⟨by linarith [hζ.1.1], by linarith [hζ.1.2]⟩, hζ.2⟩)
      (by positivity)).trans_eq (mul_assoc _ _ _).symm)

/-- **The pre-gluing error of the pre-glued composition in `L²`.** Let `u` be `C¹` on
`S = ℂ ∖ {0, 1}` and solve there the Floer equation of the pair-of-pants perturbation of `H_b` for
structures `J_b`, and let `u'` be `C¹` on `S` and solve the Floer equation of the pair-of-pants
perturbation of `H_a`, of period one and class `C¹`, for structures `J_a`. Let the input `q` of `u`
and the output of `u'` carry the same Hamiltonian `H_b(q) = H_a(∞)`, of class `C²`, let `J_b` and
`J_a` be a continuous family `J_e(t)` beyond the height `T` of these two ends, and let `x` be an
orbit of `H_b(q)` of period one. Suppose that `u ∘ φ'_q` converges to `x` in `C¹` at the exponential
rate `κ > 0` as `s → ∞`, and `u' ∘ φ_∞` as `s → -∞`. Let `J_R` be structures on the plumbed
four-punctured sphere of neck length `2R` which are `J_b` where `s_q ≤ 2R - 2` and pull back to
`J_a` along the plumbing map where `s_∞ ≥ 2 - 2R`. Then for every large `R` the Floer operator of
the plumbed perturbation of neck length `2R` and the structures `J_R`, applied to the pre-glued
composition `w_R = preglueComposition q x u u' R`, lies in `L²(S)` and has `L²` norm at most
`C' e^{-κ R}`. -/
theorem exists_eventually_memLp_and_eLpNorm_floerOperator_preglueComposition_le
    (ω : SymplecticForm V) (hq : q ≠ inf) (hab : Hb q = Ha inf) (hHa : ∀ r, Periodic (Ha r) 1)
    (hHas : ∀ r, ContDiff ℝ 1 (uncurry (Ha r))) (hHs : ContDiff ℝ 2 (uncurry (Hb q)))
    {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V}
    {Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJb : ∀ R z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J R z = Jb z)
    (hJa : ∀ R w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J R (realChart (q.plumbingMap (2 * R)) w) = Ja w)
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
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u' (endChart inf (s, t)) - x t‖ ≤ C * Real.exp (κ * s))
    (hdu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u' ∘ endChart inf) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (κ * s)) :
    ∃ C', ∀ᶠ R in atTop,
      MemLp (ω.floerOperator (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
            Complex.I) (preglueComposition q x u u' R))
        2 (volume.restrict thricePuncturedSphereReal) ∧
      (eLpNorm (ω.floerOperator (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
            Complex.I) (preglueComposition q x u u' R))
        2 (volume.restrict thricePuncturedSphereReal)).toReal ≤ C' * Real.exp (-(κ * R)) := by
  have hx₁ : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHs.of_le (by norm_num)) hx
  obtain ⟨C', hC'⟩ :=
    ω.exists_eventually_continuousOn_and_norm_scaledEndError_preglueComposition_le hq hab
      (hHa inf) hHs hJe hJbe hJae hx hxp hu hu' huF hu'F hκ hux hdux hu'x hdu'x
  refine ⟨2 * C', ?_⟩
  filter_upwards [hC', eventually_ge_atTop (max T 2 + 2)] with R ⟨hc, hR⟩ hRT
  -- Read back on `S`, the scaled end error on the neck has `L²` norm at most twice its bound.
  obtain ⟨h₁, h₂⟩ := memLp_and_eLpNorm_le_of_ae_eq_inv_smul_indicator q (R := R) hc hR
    (floerOperator_preglueComposition_ae_eq_inv_smul_indicator ω hq hab hHa hHas hHs (hJb R)
      (hJa R) hJbe hx₁ hxp hu hu' huF hu'F hRT)
  exact ⟨h₁, h₂.trans_eq (by ring)⟩

end TauCeti.SymplecticForm
