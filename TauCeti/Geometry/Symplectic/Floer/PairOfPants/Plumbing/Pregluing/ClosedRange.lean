/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.MovingEnds
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Topology.Separation.Basic

/-!
# The linearized operator along the pre-glued composition has closed range

Composing two pair-of-pants products counts the configurations at the ends of the one-dimensional
moduli spaces of Floer solutions on the plumbed four-punctured sphere: a pair of pants `u'` on
`S' = ℂ ∖ {0, 1}` whose output converges to an orbit `x`, and a pair of pants `u` on `S` whose
input `q` converges to the same orbit. Gluing them starts from the pre-glued composition
`w_R = preglueComposition q x u u' R` (`TauCeti.Floer.preglueComposition`), a map on the plumbed
sphere `ℂ ∖ {c_q, ψ(1), c_r}` of neck length `2R`, for the plumbing map `ψ` and the other input `r`
of the receiving pair of pants. The Newton iteration that corrects `w_R` to a solution of the Floer
equation of the plumbed perturbation `K_R = TauCeti.Floer.plumbedPerturbation Ha Hb q (2R)` needs
right inverses of the linearized operator `D_{w_R}` along `w_R`, and these come from its
surjectivity, for which the range must first be closed. This file proves that for every `R > 2`
the realization `D_{w_R} : W^{1,2}_0 → L²` on the plumbed sphere, for its cylindrical weight
`TauCeti.Floer.movingEndsWeight`, has an essentially bounded coefficient field and, when the four
free ends of the two pairs of pants converge to nondegenerate orbits, closed range.

The plumbed sphere is a sphere with the three moving input ends of centers `c_q`, `ψ(1)`, `c_r`
(`TauCeti.Floer.plumbedCenters`) and scales `f`, `-f`, `2 b_r` (`TauCeti.Floer.plumbedScales`), for
the plumbing factor `f` and the scale `b_r` of the end `r`
(`TauCeti.Floer.plumbedScales_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le`), and the
Fredholm theory of such spheres applies
(`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_of_movingEnds`,
`TauCeti.SymplecticForm.isClosed_range_floerConformalSobolevOperator_of_movingEnds`). Its inputs on
the four ends are read off the two pairs of pants:

* **the input ends of the inserted pair of pants.** The input ends at `c_q` and `ψ(1)` are the
  images under `ψ` of the input ends at `0` and `1` of `S'`, since `c_q + f φ₀ = ψ ∘ φ₀` and
  `ψ(1) - f φ₀ = ψ ∘ φ₁` for the end lifts `φ₀`, `φ₁`. There the pre-glued composition is
  `u' ∘ ψ⁻¹` (`TauCeti.Floer.preglueComposition_comp_realChart_plumbingMap_eventuallyEq`), and it
  solves the plumbed Floer equation where `u'` solves its own (in the namespace
  `TauCeti.SymplecticForm`,
  `isComplexLinearMap_perturbedFDeriv_preglueComposition_realChart_endChart`);
* **the other input and the output of the receiving pair of pants.** The input end at `c_r` is the
  end of `S` at `r`, and the output end is that of `S`. There the pre-glued composition is `u`
  (`TauCeti.Floer.preglueComposition_eventuallyEq_of_lt`), and it solves the plumbed Floer equation
  where `u` solves its own
  (`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_preglueComposition_positiveEndChart`);
* **the datum.** On the end discs and off the disc `‖w‖ < 2 exp (2π)`, the plumbed perturbation of
  the composition is the datum `TauCeti.Floer.puncturedSpherePerturbation` of the moving input
  ends (`TauCeti.Floer.plumbedPerturbation_eq_puncturedSpherePerturbation_of_norm_sub_lt`,
  `TauCeti.Floer.plumbedPerturbation_eq_puncturedSpherePerturbation_of_le_norm`).

So the loops of `w_R` along the ends converge to the end orbits of `u'` at its inputs and of `u`
at its other input and output, and the end Hamiltonians are `Ha 0`, `Ha 1`, `Hb r` and `Hb ∞`. The
structures `J` of the plumbed sphere are those of `u` on the receiving part and pull back to those
of `u'` on the inserted part, as in the gluing theorem of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Gluing`, so the end structures are
compatible with `ω` where `J` is (`TauCeti.SymplecticForm.compatible_of_movingEnds_eq`).

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `isComplexLinearMap_perturbedFDeriv_preglueComposition_positiveEndChart` and
  `isComplexLinearMap_perturbedFDeriv_preglueComposition_realChart_endChart`: far out on the ends
  of the receiving pair of pants, and on the images under the plumbing map of the input ends of the
  inserted one, the pre-glued composition solves the plumbed Floer equation where the two pairs of
  pants solve their own.
* `memLp_floerConformalJetCoeff_preglueComposition`: the coefficient field of the linearized
  operator along the pre-glued composition is essentially bounded.
* `isClosed_range_floerConformalSobolevOperator_preglueComposition`: the linearized operator along
  the pre-glued composition has closed range on `W^{1,2}`.

The target is a symplectic vector space. The surjectivity of `D_{w_R}` for long necks and the
bound on its right inverses that is uniform in `R` are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of pairs of pants along a common orbit.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the linearized operator along a pre-glued curve.
-/

public section

open Filter Set Function MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Manifold Topology
open TauCeti.Complex (realChart realChart_apply equivRealProdCLM_symm_realChart)

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {p q r : Puncture} {x : ℝ → V} {u u' : ℝ × ℝ → V} {R : ℝ} {ζ : ℝ × ℝ}

/-! ### The ends of the plumbed sphere -/

/-- The input end at `c_q` of the plumbed sphere is the image under the plumbing map of the input
end at `0` of the inserted pair of pants. -/
private theorem realChart_endCenter_add_plumbingFactor_mul (q : Puncture) (L : ℝ) :
    realChart (fun z ↦ q.endCenter + q.plumbingFactor L * zero.cylindricalEndLift z) =
      realChart (q.plumbingMap L) ∘ endChart zero := by
  funext ζ
  simp only [comp_apply, endChart_eq_realChart, realChart_apply,
    ContinuousLinearEquiv.symm_apply_apply, plumbingMap_apply]

/-- The input end at `ψ(1)` of the plumbed sphere is the image under the plumbing map of the input
end at `1` of the inserted pair of pants. -/
private theorem realChart_plumbingMap_one_add_neg_plumbingFactor_mul (q : Puncture) (L : ℝ) :
    realChart (fun z ↦ q.plumbingMap L 1 + -q.plumbingFactor L * zero.cylindricalEndLift z) =
      realChart (q.plumbingMap L) ∘ endChart one := by
  funext ζ
  simp only [comp_apply, endChart_eq_realChart, realChart_apply,
    ContinuousLinearEquiv.symm_apply_apply, plumbingMap_cylindricalEndLift_one]

/-- The input end at `c_r` of the plumbed sphere is the end at `r` of the receiving pair of
pants. -/
private theorem realChart_endCenter_add_two_mul_endScale_mul (hr : r ≠ inf) :
    realChart (fun z ↦ r.endCenter + 2 * r.endScale * zero.cylindricalEndLift z) =
      positiveEndChart r := by
  rw [positiveEndChart_of_endSign_eq_one (endSign_eq_one hr), endChart_eq_realChart]
  congr 1
  funext z
  exact (cylindricalEndLift_eq_add_mul_cylindricalEndLift_zero r z).symm

/-- A point of the part `s ≥ 0` of an input end of the inserted pair of pants is not `0`, and its
longitudinal coordinate on the end at `∞` is nonnegative. -/
private theorem ne_zero_and_re_endCoord_inf_nonneg (hp : p ≠ inf) (hζ : 0 ≤ ζ.1) :
    Complex.equivRealProdCLM.symm (endChart p ζ) ≠ 0 ∧
      0 ≤ (inf.endCoord (Complex.equivRealProdCLM.symm (endChart p ζ))).re := by
  have h := fst_positiveEndCoord_endChart_nonpos_of_ne (r := inf) hp.symm
    (by rw [endSign_eq_one hp, one_mul]; exact hζ)
  rw [fst_positiveEndCoord, endSign_inf, neg_one_mul, neg_nonpos] at h
  exact ⟨(endChart_mem_thricePuncturedSphereReal_of_nonneg hp hζ ζ.2).1, h⟩

/-- A point of the part `s > 0` of an end `p ≠ q` of the receiving pair of pants lies in the pair
of pants, at a nonpositive height of the end `q`. -/
private theorem positiveEndChart_mem_and_fst_positiveEndCoord_nonpos (hpq : p ≠ q)
    (hζ : 0 < ζ.1) :
    positiveEndChart p ζ ∈ thricePuncturedSphereReal ∧
      (positiveEndCoord q (positiveEndChart p ζ)).1 ≤ 0 :=
  ⟨positiveEndChart_mem_thricePuncturedSphereReal hζ, by
    rw [positiveEndChart_apply]
    exact fst_positiveEndCoord_endChart_nonpos_of_ne hpq.symm (by simpa [← mul_assoc] using hζ.le)⟩

/-- On the part `s > 0` of an end `p ≠ q` of the receiving pair of pants, the pre-glued composition
is `u`, for `R > 1`. -/
private theorem preglueComposition_eventuallyEq_positiveEndChart (hpq : p ≠ q) (hR : 1 < R)
    (hζ : 0 < ζ.1) : preglueComposition q x u u' R =ᶠ[𝓝 (positiveEndChart p ζ)] u := by
  obtain ⟨hS, hc⟩ := positiveEndChart_mem_and_fst_positiveEndCoord_nonpos hpq hζ
  exact preglueComposition_eventuallyEq_of_lt
    (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hS) q) (by linarith)

/-- On the part `s ≥ 0` of an input end of the inserted pair of pants, the pre-glued composition
composed with the plumbing map is `u'`, for `R > 1`. -/
private theorem preglueComposition_comp_realChart_plumbingMap_eventuallyEq_endChart (hq : q ≠ inf)
    (hp : p ≠ inf) (hR : 1 < R) (hζ : 0 ≤ ζ.1) :
    preglueComposition q x u u' R ∘ realChart (q.plumbingMap (2 * R)) =ᶠ[𝓝 (endChart p ζ)] u' := by
  obtain ⟨h₀, hre⟩ := ne_zero_and_re_endCoord_inf_nonneg hp hζ
  exact preglueComposition_comp_realChart_plumbingMap_eventuallyEq hq (by linarith) h₀
    (by linarith)

/-- On the part `s > 0` of an end `p ≠ q` of the receiving pair of pants, the structures `J` of the
plumbed sphere along the pre-glued composition are the structures `Jb` of the receiving pair of
pants along `u`, for `R > 1`. -/
private theorem apply_positiveEndChart_preglueComposition_eq
    {Jb J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJb : ∀ z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J z = Jb z)
    (hq : q ≠ inf) (hpq : p ≠ q) (hR : 1 < R) (hζ : 0 < ζ.1) :
    J (positiveEndChart p ζ) (preglueComposition q x u u' R (positiveEndChart p ζ)) =
      Jb (positiveEndChart p ζ) (u (positiveEndChart p ζ)) := by
  obtain ⟨-, hc⟩ := positiveEndChart_mem_and_fst_positiveEndCoord_nonpos hpq hζ
  rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul] at hc
  rw [(preglueComposition_eventuallyEq_positiveEndChart hpq hR hζ).eq_of_nhds, hJb _ (by linarith)]

/-- On the image under the plumbing map of the part `s ≥ 0` of an input end of the inserted pair of
pants, the structures `J` of the plumbed sphere along the pre-glued composition are the structures
`Ja` of the inserted pair of pants along `u'`, for `R > 1`. -/
private theorem apply_realChart_endChart_preglueComposition_eq
    {Ja J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJa : ∀ w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J (realChart (q.plumbingMap (2 * R)) w) = Ja w)
    (hq : q ≠ inf) (hp : p ≠ inf) (hR : 1 < R) (hζ : 0 ≤ ζ.1) :
    J (realChart (q.plumbingMap (2 * R)) (endChart p ζ))
        (preglueComposition q x u u' R (realChart (q.plumbingMap (2 * R)) (endChart p ζ))) =
      Ja (endChart p ζ) (u' (endChart p ζ)) := by
  obtain ⟨h₀, hre⟩ := ne_zero_and_re_endCoord_inf_nonneg hp hζ
  rw [preglueComposition_realChart_plumbingMap hq (by linarith) h₀ (by linarith),
    hJa _ h₀ (by linarith)]

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p q r : Puncture} {Ha Hb : Puncture → ℝ → V → ℝ} {x : ℝ → V} {u u' : ℝ × ℝ → V} {R T : ℝ}
  {ζ : ℝ × ℝ}

/-! ### The Floer equation on the ends of the plumbed sphere -/

/-- **On the ends of the receiving pair of pants the pre-glued composition solves the plumbed
Floer equation.** Let `q ≠ ∞` be the input of the receiving pair of pants into which the other is
plumbed, let the Hamiltonians match on the neck, `Hb q = Ha ∞`, and let `R > 1`. At a point
`φ'_p(ζ)` of the part `s > 0` of an end `p ≠ q` of the receiving pair of pants where `u` solves the
Floer equation of the pair-of-pants datum of `Hb` for an almost complex structure `J`, the
pre-glued composition solves the Floer equation of the plumbed perturbation of neck length `2R`
for `J`. -/
theorem isComplexLinearMap_perturbedFDeriv_preglueComposition_positiveEndChart
    (ω : SymplecticForm V) (hq : q ≠ inf) (hab : Hb q = Ha inf) (hpq : p ≠ q) (hR : 1 < R)
    (hζ : 0 < ζ.1) {J : AlmostComplexStructure V}
    (huF : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
        u (positiveEndChart p ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        (preglueComposition q x u u' R) (positiveEndChart p ζ) : ℝ × ℝ →ₗ[ℝ] V) := by
  obtain ⟨hS, hc⟩ := positiveEndChart_mem_and_fst_positiveEndCoord_nonpos hpq hζ
  rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul] at hc
  exact ω.isComplexLinearMap_perturbedFDeriv_preglueComposition_of_lt hq hab hR.le
    (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hS) q) (by linarith) huF

/-- **On the input ends of the inserted pair of pants the pre-glued composition solves the plumbed
Floer equation.** Let `q ≠ ∞` be the input of the receiving pair of pants into which the other is
plumbed, let the Hamiltonians match on the neck, `Hb q = Ha ∞`, with `Ha` of period one and `C¹`,
and let `R > 1`. At the image `ψ(φ_p(ζ))` under the plumbing map `ψ` of a point of the part
`s ≥ 0` of an input end `p` of the inserted pair of pants where `u'` is differentiable and solves
the Floer equation of the pair-of-pants datum of `Ha` for an almost complex structure `J`, the
pre-glued composition solves the Floer equation of the plumbed perturbation of neck length `2R`
for `J`. -/
theorem isComplexLinearMap_perturbedFDeriv_preglueComposition_realChart_endChart
    (ω : SymplecticForm V) (hq : q ≠ inf) (hab : Hb q = Ha inf) (hHa : ∀ p, Periodic (Ha p) 1)
    (hHas : ∀ p, ContDiff ℝ 1 (uncurry (Ha p))) (hp : p ≠ inf) (hR : 1 < R) (hζ : 0 ≤ ζ.1)
    (hu' : DifferentiableAt ℝ u' (endChart p ζ)) {J : AlmostComplexStructure V}
    (hu'F : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
        u' (endChart p ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        (preglueComposition q x u u' R) (realChart (q.plumbingMap (2 * R)) (endChart p ζ)) :
        ℝ × ℝ →ₗ[ℝ] V) := by
  obtain ⟨-, hre⟩ := ne_zero_and_re_endCoord_inf_nonneg hp hζ
  exact ω.isComplexLinearMap_perturbedFDeriv_preglueComposition_realChart hq hab hHa hHas hR
    (endChart_mem_thricePuncturedSphereReal_of_nonneg hp hζ ζ.2) (by linarith) hu' hu'F

/-! ### The end hypotheses of the Fredholm theory of spheres with moving input ends

The Fredholm theory of spheres with moving input ends reads the ends of the plumbed sphere in the
charts `c_i + a_i φ₀`, for its centers `c = (c_q, ψ(1), c_r)` and scales `a = (f, -f, 2 b_r)`. The
following lemmas translate the end behaviour of the two pairs of pants into these charts. -/

/-- The Floer equation far out on the four ends of the plumbed sphere, read in the charts of the
moving input ends. -/
private theorem isComplexLinearMap_perturbedFDeriv_preglueComposition_movingEnds
    (ω : SymplecticForm V) (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) (hab : Hb q = Ha inf)
    {c a : Fin 3 → ℂ} (hc : c = plumbedCenters q r (2 * R))
    (ha : a = plumbedScales q r (2 * R))
    (hHa : ∀ p, Periodic (Ha p) 1) (hHas : ∀ p, ContDiff ℝ 1 (uncurry (Ha p)))
    {Ja Jb J : ℝ × ℝ → V → AlmostComplexStructure V} (hR : 1 < R) {R₁ : ℝ} (hTR₁ : T ≤ R₁)
    (hR₁ : 0 ≤ R₁)
    (hJb : ∀ z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J z = Jb z)
    (hJa : ∀ w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J (realChart (q.plumbingMap (2 * R)) w) = Ja w)
    (hu' : DifferentiableOn ℝ u' thricePuncturedSphereReal)
    (huF : ∀ p, p ≠ q → ∀ ζ : ℝ × ℝ, T < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jb (positiveEndChart p ζ) (u (positiveEndChart p ζ)))
        (ω.perturbedFDeriv
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (positiveEndChart p ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hu'F : ∀ p, p ≠ inf → ∀ ζ : ℝ × ℝ, T < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Ja (endChart p ζ) (u' (endChart p ζ)))
        (ω.perturbedFDeriv
          (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
          u' (endChart p ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    (∀ i (ζ : ℝ × ℝ), R₁ < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
          (preglueComposition q x u u' R
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
        (ω.perturbedFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          (preglueComposition q x u u' R)
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V)) ∧
    ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (preglueComposition q x u u' R (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        (preglueComposition q x u u' R) (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V) := by
  subst hc ha
  refine ⟨fun i ζ hζ ↦ ?_, fun ζ hζ ↦ ?_⟩
  · -- Along `w_R` the structures are `Ja` along `u'` on the inserted ends and `Jb` along `u` on
    -- the receiving end.
    have hins (p : Puncture) (hp : p ≠ inf) := hu'.differentiableAt
      (isOpen_thricePuncturedSphereReal.mem_nhds
        (endChart_mem_thricePuncturedSphereReal_of_nonneg hp (hR₁.trans hζ.le) ζ.2))
    match i with
    | 0 =>
      simp only [plumbedCenters_zero, plumbedScales_zero]
      rw [realChart_endCenter_add_plumbingFactor_mul, comp_apply,
        apply_realChart_endChart_preglueComposition_eq hJa hq (by decide) hR (hR₁.trans hζ.le)]
      exact isComplexLinearMap_perturbedFDeriv_preglueComposition_realChart_endChart ω hq hab hHa
        hHas (by decide) hR (hR₁.trans hζ.le) (hins zero (by decide))
        (hu'F zero (by decide) ζ (hTR₁.trans_lt hζ))
    | 1 =>
      simp only [plumbedCenters_one, plumbedScales_one]
      rw [realChart_plumbingMap_one_add_neg_plumbingFactor_mul, comp_apply,
        apply_realChart_endChart_preglueComposition_eq hJa hq (by decide) hR (hR₁.trans hζ.le)]
      exact isComplexLinearMap_perturbedFDeriv_preglueComposition_realChart_endChart ω hq hab hHa
        hHas (by decide) hR (hR₁.trans hζ.le) (hins one (by decide))
        (hu'F one (by decide) ζ (hTR₁.trans_lt hζ))
    | 2 =>
      simp only [plumbedCenters_two, plumbedScales_two]
      rw [realChart_endCenter_add_two_mul_endScale_mul hr,
        apply_positiveEndChart_preglueComposition_eq hJb hq hrq hR (hR₁.trans_lt hζ)]
      exact isComplexLinearMap_perturbedFDeriv_preglueComposition_positiveEndChart ω hq hab hrq hR
        (hR₁.trans_lt hζ) (huF r hrq ζ (hTR₁.trans_lt hζ))
  · rw [apply_positiveEndChart_preglueComposition_eq hJb hq hq.symm hR (hR₁.trans_lt hζ)]
    exact isComplexLinearMap_perturbedFDeriv_preglueComposition_positiveEndChart ω hq hab hq.symm
      hR (hR₁.trans_lt hζ) (huF inf hq.symm ζ (hTR₁.trans_lt hζ))

omit [FiniteDimensional ℝ V] in
/-- The loops of the pre-glued composition along the four ends of the plumbed sphere converge to
the end orbits of `u'` at its inputs and of `u` at its other ends, for `R > 1`. -/
private theorem tendstoUniformlyOn_preglueComposition_movingEnds (hq : q ≠ inf) (hrq : r ≠ q)
    (hr : r ≠ inf) {c a : Fin 3 → ℂ}
    (hc : c = plumbedCenters q r (2 * R))
    (ha : a = plumbedScales q r (2 * R))
    (hR : 1 < R) {xa xb : Puncture → ℝ → V}
    (hux : ∀ p, p ≠ q →
      TendstoUniformlyOn (fun s t ↦ u (positiveEndChart p (s, t))) (xb p) atTop (Icc 0 1))
    (hu'x : ∀ p, p ≠ inf →
      TendstoUniformlyOn (fun s t ↦ u' (endChart p (s, t))) (xa p) atTop (Icc 0 1)) :
    (∀ i, TendstoUniformlyOn (fun s t ↦ preglueComposition q x u u' R
      (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t)))
      (![xa zero, xa one, xb r] i) atTop (Icc 0 1)) ∧
    TendstoUniformlyOn (fun s t ↦ preglueComposition q x u u' R (positiveEndChart inf (s, t)))
      (xb inf) atTop (Icc 0 1) := by
  subst hc ha
  -- On the receiving ends `w_R = u`, on the inserted ends `w_R ∘ ψ = u'`.
  have hrec (p : Puncture) (hpq : p ≠ q) : TendstoUniformlyOn
      (fun s t ↦ preglueComposition q x u u' R (positiveEndChart p (s, t))) (xb p) atTop
      (Icc 0 1) :=
    (hux p hpq).congr ((eventually_gt_atTop 0).mono fun s hs t _ ↦
      ((preglueComposition_eventuallyEq_positiveEndChart (ζ := (s, t)) hpq hR hs).eq_of_nhds).symm)
  have hins (p : Puncture) (hp : p ≠ inf) : TendstoUniformlyOn
      (fun s t ↦ preglueComposition q x u u' R
        (realChart (q.plumbingMap (2 * R)) (endChart p (s, t)))) (xa p) atTop (Icc 0 1) :=
    (hu'x p hp).congr ((eventually_gt_atTop 0).mono fun s hs t _ ↦
      ((preglueComposition_comp_realChart_plumbingMap_eventuallyEq_endChart (ζ := (s, t)) hq hp hR
        hs.le).eq_of_nhds).symm)
  refine ⟨fun i ↦ ?_, hrec inf hq.symm⟩
  match i with
  | 0 =>
    simp only [plumbedCenters_zero, plumbedScales_zero, Matrix.cons_val_zero]
    rw [realChart_endCenter_add_plumbingFactor_mul]
    exact hins zero (by decide)
  | 1 =>
    simp only [plumbedCenters_one, plumbedScales_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [realChart_plumbingMap_one_add_neg_plumbingFactor_mul]
    exact hins one (by decide)
  | 2 =>
    simp only [plumbedCenters_two, plumbedScales_two, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [realChart_endCenter_add_two_mul_endScale_mul hr]
    exact hrec r hrq

/-- The slice defects of the pre-glued composition along the four ends of the plumbed sphere, for
the end Hamiltonians `Ha 0`, `Ha 1`, `Hb r` and `Hb ∞`, tend to zero where those of `u'` and `u`
do, for `R > 1`. -/
private theorem tendstoUniformlyOn_sliceDefect_preglueComposition_movingEnds
    (ω : SymplecticForm V) (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) {c a : Fin 3 → ℂ}
    (hc : c = plumbedCenters q r (2 * R))
    (ha : a = plumbedScales q r (2 * R))
    (hR : 1 < R)
    (hδ : ∀ p, p ≠ q → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb p t))
      (u ∘ positiveEndChart p) (s, t)) 0 atTop (Icc 0 1))
    (hδ' : ∀ p, p ≠ inf → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (Ha p t)) (u' ∘ endChart p) (s, t)) 0 atTop (Icc 0 1)) :
    (∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (![Ha zero, Ha one, Hb r] i t))
      (preglueComposition q x u u' R ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z)
      (s, t)) 0 atTop (Icc 0 1)) ∧
    TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ -Hb inf (-t) y)
      (preglueComposition q x u u' R ∘ positiveEndChart inf) (s, t)) 0 atTop (Icc 0 1) := by
  subst hc ha
  have hrec (p : Puncture) (hpq : p ≠ q) : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb p t))
      (preglueComposition q x u u' R ∘ positiveEndChart p) (s, t)) 0 atTop (Icc 0 1) :=
    tendstoUniformlyOn_sliceDefect_comp_of_eventuallyEq (a := 0)
      (contDiff_positiveEndChart p 0).continuous
      (fun _ hζ ↦ preglueComposition_eventuallyEq_positiveEndChart hpq hR hζ) (hδ p hpq)
  have hins (p : Puncture) (hp : p ≠ inf) : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (Ha p t))
      ((preglueComposition q x u u' R ∘ realChart (q.plumbingMap (2 * R))) ∘ endChart p) (s, t))
      0 atTop (Icc 0 1) :=
    tendstoUniformlyOn_sliceDefect_comp_of_eventuallyEq (a := 0) (contDiff_endChart p 0).continuous
      (fun _ hζ ↦ preglueComposition_comp_realChart_plumbingMap_eventuallyEq_endChart hq hp hR
        hζ.le) (hδ' p hp)
  refine ⟨fun i ↦ ?_, by
    simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one Hb endSign_inf] using hrec inf hq.symm⟩
  match i with
  | 0 =>
    simp only [plumbedCenters_zero, plumbedScales_zero, Matrix.cons_val_zero]
    rw [realChart_endCenter_add_plumbingFactor_mul]
    exact hins zero (by decide)
  | 1 =>
    simp only [plumbedCenters_one, plumbedScales_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [realChart_plumbingMap_one_add_neg_plumbingFactor_mul]
    exact hins one (by decide)
  | 2 =>
    simp only [plumbedCenters_two, plumbedScales_two, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [realChart_endCenter_add_two_mul_endScale_mul hr]
    simpa only [positiveEndHamiltonian_of_endSign_eq_one Hb (endSign_eq_one hr)] using hrec r hrq

omit [FiniteDimensional ℝ V] in
/-- The structures of the plumbed sphere beyond a height `R₁ ≥ max T 0` of its four ends are the
end structures of `u'` on its input ends and of `u` on its other ends, for `R > 1`. -/
private theorem structure_movingEnds_eq {Ja Jb J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Jae Jbe : Puncture → ℝ → V → AlmostComplexStructure V} (hq : q ≠ inf) (hrq : r ≠ q)
    (hr : r ≠ inf) {c a : Fin 3 → ℂ}
    (hc : c = plumbedCenters q r (2 * R))
    (ha : a = plumbedScales q r (2 * R))
    (hR : 1 < R) {R₁ : ℝ} (hTR₁ : T ≤ R₁) (hR₁ : 0 ≤ R₁)
    (hJb : ∀ z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J z = Jb z)
    (hJa : ∀ w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J (realChart (q.plumbingMap (2 * R)) w) = Ja w)
    (hJbe : ∀ p, p ≠ q → ∀ ζ : ℝ × ℝ, T < ζ.1 → Jb (positiveEndChart p ζ) = Jbe p ζ.2)
    (hJae : ∀ p, p ≠ inf → ∀ ζ : ℝ × ℝ, T < ζ.1 → Ja (endChart p ζ) = Jae p ζ.2) :
    (∀ i (ζ : ℝ × ℝ), R₁ < ζ.1 → J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) =
      ![Jae zero, Jae one, Jbe r] i ζ.2) ∧
    ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → J (positiveEndChart inf ζ) = Jbe inf ζ.2 := by
  subst hc ha
  have hrec (p : Puncture) (hpq : p ≠ q) (ζ : ℝ × ℝ) (hζ : R₁ < ζ.1) :
      J (positiveEndChart p ζ) = Jbe p ζ.2 := by
    obtain ⟨-, hc⟩ := positiveEndChart_mem_and_fst_positiveEndCoord_nonpos hpq (hR₁.trans_lt hζ)
    rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul] at hc
    rw [hJb _ (by linarith), hJbe p hpq ζ (hTR₁.trans_lt hζ)]
  have hins (p : Puncture) (hp : p ≠ inf) (ζ : ℝ × ℝ) (hζ : R₁ < ζ.1) :
      J (realChart (q.plumbingMap (2 * R)) (endChart p ζ)) = Jae p ζ.2 := by
    obtain ⟨h₀, hre⟩ := ne_zero_and_re_endCoord_inf_nonneg hp (hR₁.trans hζ.le)
    rw [hJa _ h₀ (by linarith), hJae p hp ζ (hTR₁.trans_lt hζ)]
  refine ⟨fun i ζ hζ ↦ ?_, hrec inf hq.symm⟩
  match i with
  | 0 =>
    simp only [plumbedCenters_zero, plumbedScales_zero, Matrix.cons_val_zero]
    rw [realChart_endCenter_add_plumbingFactor_mul, comp_apply]
    exact hins zero (by decide) ζ hζ
  | 1 =>
    simp only [plumbedCenters_one, plumbedScales_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [realChart_plumbingMap_one_add_neg_plumbingFactor_mul, comp_apply]
    exact hins one (by decide) ζ hζ
  | 2 =>
    simp only [plumbedCenters_two, plumbedScales_two, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [realChart_endCenter_add_two_mul_endScale_mul hr]
    exact hrec r hrq ζ hζ

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Beyond a height `R₁ ≥ 1` of the four ends of the plumbed sphere, the components of the
plumbed perturbation of the composition are those of the datum of the sphere with the moving input
ends `c_q`, `ψ(1)`, `c_r`, for `R > 1`. -/
private theorem plumbedPerturbation_movingEnds (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf)
    (hab : Hb q = Ha inf) {c a : Fin 3 → ℂ}
    (hc : c = plumbedCenters q r (2 * R))
    (ha : a = plumbedScales q r (2 * R))
    (hR : 1 < R) {R₁ : ℝ} (hR₁ : 1 ≤ R₁) :
    (∀ i (ζ : ℝ × ℝ), R₁ < ζ.1 →
      (fun y ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) =
        (fun y ↦ puncturedSpherePerturbation c a ![Ha zero, Ha one, Hb r] (Hb inf)
          (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
      (fun y ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I) =
        fun y ↦ puncturedSpherePerturbation c a ![Ha zero, Ha one, Hb r] (Hb inf)
          (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I) ∧
    ∀ ζ : ℝ × ℝ, R₁ < ζ.1 →
      (fun y ↦ plumbedPerturbation Ha Hb q (2 * R)
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) =
        (fun y ↦ puncturedSpherePerturbation c a ![Ha zero, Ha one, Hb r] (Hb inf)
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      (fun y ↦ plumbedPerturbation Ha Hb q (2 * R)
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I) =
        fun y ↦ puncturedSpherePerturbation c a ![Ha zero, Ha one, Hb r] (Hb inf)
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I := by
  refine ⟨fun i ζ hζ ↦ ?_, fun ζ hζ ↦ ?_⟩
  · have hK : plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) =
        puncturedSpherePerturbation c a ![Ha zero, Ha one, Hb r] (Hb inf)
          (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) := by
      subst hc ha
      refine plumbedPerturbation_eq_puncturedSpherePerturbation_of_norm_sub_lt hq hrq hr hab
        (i := i) (by linarith) ?_
      rw [equivRealProdCLM_symm_realChart, add_sub_cancel_left]
      simpa only [mul_zero, neg_zero, Real.exp_zero, mul_one] using
        norm_mul_cylindricalEndLift_zero_lt (R := 0)
          ((plumbedScales_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le hq hrq hr
            (L := 2 * R) (by linarith)).1 i)
          (by rw [Complex.equivRealProdCLM_symm_apply_re]; linarith)
    exact ⟨by simp only [hK], by simp only [hK]⟩
  · have hK : plumbedPerturbation Ha Hb q (2 * R)
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) =
        puncturedSpherePerturbation c a ![Ha zero, Ha one, Hb r] (Hb inf)
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) := by
      subst hc ha
      refine plumbedPerturbation_eq_puncturedSpherePerturbation_of_le_norm hq hrq hr hab
        (by linarith) ?_
      obtain ⟨s, t⟩ := ζ
      have hs : (1 : ℝ) ≤ s := hR₁.trans hζ.le
      rw [norm_equivRealProdCLM_symm_positiveEndChart_inf]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [pi_pos, hs]))
        zero_le_two
    exact ⟨by simp only [hK], by simp only [hK]⟩

omit [FiniteDimensional ℝ V] in
/-- For `R > 2` the pre-glued composition is `C¹` and the components of the plumbed perturbation are
`C²` on the plumbed sphere. -/
private theorem contDiffAt_preglueComposition_and_plumbedPerturbation (hq : q ≠ inf)
    (hrq : r ≠ q) (hr : r ≠ inf) (hab : Hb q = Ha inf) (hHa : ∀ p, Periodic (Ha p) 1)
    (hHas : ∀ p, ContDiff ℝ 2 (uncurry (Ha p))) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHbs : ∀ p, ContDiff ℝ 2 (uncurry (Hb p))) (hR : 2 < R) (hx : ContDiff ℝ 1 x)
    (hxp : Periodic x 1) (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal) {c : Fin 3 → ℂ}
    (hc : c = plumbedCenters q r (2 * R)) :
    (∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 1 (preglueComposition q x u u' R) z) ∧
    ∀ (v : ℂ) (z : ℝ × ℝ), (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ∀ y : V,
      ContDiffAt ℝ 2 (uncurry fun z x ↦
        plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x v) (z, y) := by
  subst hc
  have hU' := setOf_forall_ne_endCenter_plumbingMap_endCenter hq hrq hr (2 * R)
  rw [← plumbedCenters_def] at hU'
  have hw : ContDiffOn ℝ 1 (preglueComposition q x u u' R)
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        plumbedCenters q r (2 * R) i} := by
    rw [hU']
    exact contDiffOn_preglueComposition hq hx hxp hu hu' (by linarith)
  exact ⟨fun z hz ↦ hw.contDiffAt
    ((isOpen_forall_ne (ι := Fin 3) Complex.equivRealProdCLM.symm.continuous).mem_nhds hz),
    fun v z hz y ↦ contDiffAt_uncurry_plumbedPerturbation hq hHa hHb hHas hHbs hab (by linarith)
      ((Set.ext_iff.1 hU' z).1 hz) y v⟩

/-- A Lipschitz suspension and a nondegenerate time-one map of a Hamiltonian transfer along an
equality of Hamiltonians. -/
private theorem exists_lipschitzWith_and_isNondegenerateFixedPt_of_eq (ω : SymplecticForm V)
    {G G' : ℝ → V → ℝ} (h : G = G') {Λ : ℝ≥0}
    (hX : LipschitzWith Λ (ω.timeDependentHamiltonianSuspension G)) {y : V}
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow G hX 0 1) y) :
    ∃ hX' : LipschitzWith Λ (ω.timeDependentHamiltonianSuspension G'),
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow G' hX' 0 1) y := by
  subst h
  exact ⟨hX, hnd⟩

/-- The end orbits of `u'` at its inputs and of `u` at its other input `r` and its output, written
with the end Hamiltonians `Ha 0`, `Ha 1`, `Hb r` of the input ends of the plumbed sphere and the
reversed Hamiltonian `(t, y) ↦ -Hb ∞ (-t, y)` of its output end. -/
private theorem endOrbits_movingEnds (ω : SymplecticForm V) (hq : q ≠ inf) (hrq : r ≠ q)
    (hr : r ≠ inf) {Λa Λb : Puncture → ℝ≥0}
    (hXa : ∀ p, p ≠ inf → LipschitzWith (Λa p) (ω.timeDependentHamiltonianSuspension (Ha p)))
    (hXb : ∀ p, p ≠ q →
      LipschitzWith (Λb p) (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian Hb p)))
    {xa xb : Puncture → ℝ → V}
    (hxa : ∀ p, p ≠ inf → ∀ t, HasDerivAt (xa p) (ω.hamiltonianVectorField (Ha p t) (xa p t)) t)
    (hnda : ∀ p (hp : p ≠ inf), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (Ha p) (hXa p hp) 0 1) (xa p 0))
    (hxb : ∀ p, p ≠ q → ∀ t,
      HasDerivAt (xb p) (ω.hamiltonianVectorField (positiveEndHamiltonian Hb p t) (xb p t)) t)
    (hndb : ∀ p (hp : p ≠ q), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian Hb p) (hXb p hp) 0 1) (xb p 0)) :
    (∃ hX : ∀ i, LipschitzWith (![Λa zero, Λa one, Λb r] i)
        (ω.timeDependentHamiltonianSuspension (![Ha zero, Ha one, Hb r] i)),
      ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (![Ha zero, Ha one, Hb r] i) (hX i) 0 1)
        (![xa zero, xa one, xb r] i 0)) ∧
    (∀ i t, HasDerivAt (![xa zero, xa one, xb r] i)
      (ω.hamiltonianVectorField (![Ha zero, Ha one, Hb r] i t) (![xa zero, xa one, xb r] i t)) t) ∧
    (∃ hXout : LipschitzWith (Λb inf)
        (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hb inf (-t) y),
      IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hb inf (-t) y) hXout 0 1) (xb inf 0)) ∧
    ∀ t, HasDerivAt (xb inf) (ω.hamiltonianVectorField (fun y ↦ -Hb inf (-t) y) (xb inf t)) t := by
  have hb := positiveEndHamiltonian_of_endSign_eq_one Hb (endSign_eq_one hr)
  have hinf := positiveEndHamiltonian_of_endSign_eq_neg_one Hb endSign_inf
  obtain ⟨hXr, hndr⟩ :=
    exists_lipschitzWith_and_isNondegenerateFixedPt_of_eq ω hb (hXb r hrq) (hndb r hrq)
  refine ⟨⟨fun | 0 => hXa zero (by decide) | 1 => hXa one (by decide) | 2 => hXr,
    fun | 0 => hnda zero (by decide) | 1 => hnda one (by decide) | 2 => hndr⟩,
    fun | 0 => hxa zero (by decide) | 1 => hxa one (by decide)
        | 2 => fun t ↦ by
          have h := hxb r hrq t
          rw [hb] at h
          exact h,
    exists_lipschitzWith_and_isNondegenerateFixedPt_of_eq ω hinf (hXb inf hq.symm)
      (hndb inf hq.symm), fun t ↦ by
      have h := hxb inf hq.symm t
      rw [hinf] at h
      exact h⟩

/-- The end hypotheses of the Fredholm theory of spheres with moving input ends for the pre-glued
composition on the plumbed sphere of neck length `2R`, beyond the height `max T 1` of its four ends,
for `R > 2`: the end discs, the regularity off the centers, the Floer equation, the convergence of
the loops and of the slice defects, the end structures and the end datum. -/
private theorem movingEnds_hypotheses_preglueComposition (ω : SymplecticForm V) (hq : q ≠ inf)
    (hrq : r ≠ q) (hr : r ≠ inf) (hab : Hb q = Ha inf)
    (hHa : ∀ p, Periodic (Ha p) 1) (hHas : ∀ p, ContDiff ℝ 2 (uncurry (Ha p)))
    (hHb : ∀ p, Periodic (Hb p) 1) (hHbs : ∀ p, ContDiff ℝ 2 (uncurry (Hb p))) {c a : Fin 3 → ℂ}
    (hc : c = plumbedCenters q r (2 * R)) (ha : a = plumbedScales q r (2 * R))
    {xa xb : Puncture → ℝ → V} {Ja Jb J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Jae Jbe : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJae : ∀ p, p ≠ inf → ∀ ζ : ℝ × ℝ, T < ζ.1 → Ja (endChart p ζ) = Jae p ζ.2)
    (hJbe : ∀ p, p ≠ q → ∀ ζ : ℝ × ℝ, T < ζ.1 → Jb (positiveEndChart p ζ) = Jbe p ζ.2)
    (hR : 2 < R)
    (hJb : ∀ z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J z = Jb z)
    (hJa : ∀ w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J (realChart (q.plumbingMap (2 * R)) w) = Ja w)
    (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (huF : ∀ p, p ≠ q → ∀ ζ : ℝ × ℝ, T < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jb (positiveEndChart p ζ) (u (positiveEndChart p ζ)))
        (ω.perturbedFDeriv
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (positiveEndChart p ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hu'F : ∀ p, p ≠ inf → ∀ ζ : ℝ × ℝ, T < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Ja (endChart p ζ) (u' (endChart p ζ)))
        (ω.perturbedFDeriv
          (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
          u' (endChart p ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ p, p ≠ q →
      TendstoUniformlyOn (fun s t ↦ u (positiveEndChart p (s, t))) (xb p) atTop (Icc 0 1))
    (hδ : ∀ p, p ≠ q → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb p t))
      (u ∘ positiveEndChart p) (s, t)) 0 atTop (Icc 0 1))
    (hu'x : ∀ p, p ≠ inf →
      TendstoUniformlyOn (fun s t ↦ u' (endChart p (s, t))) (xa p) atTop (Icc 0 1))
    (hδ' : ∀ p, p ≠ inf → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (Ha p t)) (u' ∘ endChart p) (s, t)) 0 atTop (Icc 0 1)) :
    ((∀ i, a i ≠ 0) ∧ (Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) ∧
      ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) ∧
    ((∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 1 (preglueComposition q x u u' R) z) ∧
      ∀ (v : ℂ) (z : ℝ × ℝ), (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ∀ y : V,
        ContDiffAt ℝ 2 (uncurry fun z x ↦
          plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x v) (z, y)) ∧
    ((∀ i (ζ : ℝ × ℝ), max T 1 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
          (preglueComposition q x u u' R
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
        (ω.perturbedFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          (preglueComposition q x u u' R)
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∀ ζ : ℝ × ℝ, max T 1 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (positiveEndChart inf ζ) (preglueComposition q x u u' R (positiveEndChart inf ζ)))
        (ω.perturbedFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          (preglueComposition q x u u' R) (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V)) ∧
    ((∀ i, TendstoUniformlyOn (fun s t ↦ preglueComposition q x u u' R
      (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t)))
      (![xa zero, xa one, xb r] i) atTop (Icc 0 1)) ∧
      TendstoUniformlyOn (fun s t ↦ preglueComposition q x u u' R (positiveEndChart inf (s, t)))
        (xb inf) atTop (Icc 0 1)) ∧
    ((∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (![Ha zero, Ha one, Hb r] i t))
      (preglueComposition q x u u' R ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z)
      (s, t)) 0 atTop (Icc 0 1)) ∧
      TendstoUniformlyOn (fun s t ↦ sliceDefect
        (fun t ↦ ω.hamiltonianVectorField fun y ↦ -Hb inf (-t) y)
        (preglueComposition q x u u' R ∘ positiveEndChart inf) (s, t)) 0 atTop (Icc 0 1)) ∧
    ((∀ i (ζ : ℝ × ℝ), max T 1 < ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) =
        ![Jae zero, Jae one, Jbe r] i ζ.2) ∧
      ∀ ζ : ℝ × ℝ, max T 1 < ζ.1 → J (positiveEndChart inf ζ) = Jbe inf ζ.2) ∧
    (∀ i (ζ : ℝ × ℝ), max T 1 < ζ.1 →
      (fun y ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) =
        (fun y ↦ puncturedSpherePerturbation c a ![Ha zero, Ha one, Hb r] (Hb inf)
          (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
      (fun y ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I) =
        fun y ↦ puncturedSpherePerturbation c a ![Ha zero, Ha one, Hb r] (Hb inf)
          (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I) ∧
    ∀ ζ : ℝ × ℝ, max T 1 < ζ.1 →
      (fun y ↦ plumbedPerturbation Ha Hb q (2 * R)
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) =
        (fun y ↦ puncturedSpherePerturbation c a ![Ha zero, Ha one, Hb r] (Hb inf)
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      (fun y ↦ plumbedPerturbation Ha Hb q (2 * R)
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I) =
        fun y ↦ puncturedSpherePerturbation c a ![Ha zero, Ha one, Hb r] (Hb inf)
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I := by
  have hR₁ : 1 ≤ max T 1 := le_max_right T 1
  subst hc ha
  exact ⟨plumbedScales_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le hq hrq hr
      (by linarith),
    contDiffAt_preglueComposition_and_plumbedPerturbation hq hrq hr hab hHa hHas hHb hHbs hR hx
      hxp hu hu' rfl,
    isComplexLinearMap_perturbedFDeriv_preglueComposition_movingEnds ω hq hrq hr hab rfl rfl hHa
      (fun p ↦ (hHas p).of_le one_le_two) (by linarith) (le_max_left T 1)
      (zero_le_one.trans hR₁) hJb hJa (hu'.differentiableOn one_ne_zero) huF hu'F,
    tendstoUniformlyOn_preglueComposition_movingEnds hq hrq hr rfl rfl (by linarith) hux hu'x,
    tendstoUniformlyOn_sliceDefect_preglueComposition_movingEnds ω hq hrq hr rfl rfl (by linarith)
      hδ hδ',
    structure_movingEnds_eq hq hrq hr rfl rfl (by linarith) (le_max_left T 1)
      (zero_le_one.trans hR₁) hJb hJa hJbe hJae,
    plumbedPerturbation_movingEnds hq hrq hr hab rfl rfl (by linarith) hR₁⟩

/-! ### The linearized operator along the pre-glued composition -/

/-- **The coefficient field along the pre-glued composition is essentially bounded.** Let `q` and
`r` be the two inputs of the receiving pair of pants, and let the Hamiltonians `Ha` and `Hb` be
jointly `C²` of period one and match on the neck, `Hb q = Ha ∞`. Let `R > 2`, and let the
structures `J` of the plumbed sphere of neck length `2R` be equal to `Jb` on its receiving part and
pull back along the plumbing map to `Ja` on its inserted part, where `Ja` and `Jb` are the `C¹`
families `Jae p (t)` and `Jbe p (t)` beyond the height `T` of the ends of the two pairs of pants.
Let the `C¹` loop `x` have period one, let `u` and `u'` be `C¹` on the pair of pants, and let `J`
be `C¹`, jointly with the target point, along the pre-glued composition off the punctures. Let `u`
and `u'` solve the Floer equations of their pair-of-pants data beyond the height `T` of
their free ends: the ends `p ≠ q` of `u`, read in the positive end charts, and the input ends of
`u'`. Suppose that their loops there converge uniformly to loops `xb p` and `xa p` continuous on
`[0, 1]`, with slice defects tending uniformly to zero. Then the coefficient field of the
linearized Floer operator of the plumbed perturbation `K_R`, on the conformal jets of the
cylindrical weight of the plumbed sphere, along the pre-glued composition
`w_R = preglueComposition q x u u' R`, is essentially bounded on the plumbed sphere. -/
theorem memLp_floerConformalJetCoeff_preglueComposition
    (ω : SymplecticForm V) (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) (hab : Hb q = Ha inf)
    (hHa : ∀ p, Periodic (Ha p) 1) (hHas : ∀ p, ContDiff ℝ 2 (uncurry (Ha p)))
    (hHb : ∀ p, Periodic (Hb p) 1) (hHbs : ∀ p, ContDiff ℝ 2 (uncurry (Hb p)))
    {xa xb : Puncture → ℝ → V} (hxa : ∀ p, p ≠ inf → ContinuousOn (xa p) (Icc 0 1))
    (hxb : ∀ p, p ≠ q → ContinuousOn (xb p) (Icc 0 1))
    {Ja Jb J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Jae Jbe : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJaeC : ∀ p, p ≠ inf →
      ContDiff ℝ 1 fun y : ℝ × V ↦ (Jae p y.1 y.2).toLinearMap.toContinuousLinearMap)
    (hJbeC : ∀ p, p ≠ q →
      ContDiff ℝ 1 fun y : ℝ × V ↦ (Jbe p y.1 y.2).toLinearMap.toContinuousLinearMap)
    (hJae : ∀ p, p ≠ inf → ∀ ζ : ℝ × ℝ, T < ζ.1 → Ja (endChart p ζ) = Jae p ζ.2)
    (hJbe : ∀ p, p ≠ q → ∀ ζ : ℝ × ℝ, T < ζ.1 → Jb (positiveEndChart p ζ) = Jbe p ζ.2)
    (hR : 2 < R)
    (hJb : ∀ z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J z = Jb z)
    (hJa : ∀ w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J (realChart (q.plumbingMap (2 * R)) w) = Ja w)
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
      plumbedCenters q r (2 * R) i) →
        ContDiffAt ℝ 1 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
          (z, preglueComposition q x u u' R z))
    (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (huF : ∀ p, p ≠ q → ∀ ζ : ℝ × ℝ, T < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jb (positiveEndChart p ζ) (u (positiveEndChart p ζ)))
        (ω.perturbedFDeriv
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (positiveEndChart p ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hu'F : ∀ p, p ≠ inf → ∀ ζ : ℝ × ℝ, T < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Ja (endChart p ζ) (u' (endChart p ζ)))
        (ω.perturbedFDeriv
          (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
          u' (endChart p ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ p, p ≠ q →
      TendstoUniformlyOn (fun s t ↦ u (positiveEndChart p (s, t))) (xb p) atTop (Icc 0 1))
    (hδ : ∀ p, p ≠ q → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb p t))
      (u ∘ positiveEndChart p) (s, t)) 0 atTop (Icc 0 1))
    (hu'x : ∀ p, p ≠ inf →
      TendstoUniformlyOn (fun s t ↦ u' (endChart p (s, t))) (xa p) atTop (Icc 0 1))
    (hδ' : ∀ p, p ≠ inf → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (Ha p t)) (u' ∘ endChart p) (s, t)) 0 atTop (Icc 0 1)) :
    MemLp (ω.floerConformalJetCoeff
        (movingEndsWeight (plumbedCenters q r (2 * R)))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        (preglueComposition q x u u' R)) ∞
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        plumbedCenters q r (2 * R) i}) := by
  -- Far out on the ends, `w_R` solves the Floer equation, its loops converge to the end orbits of
  -- `u'` and `u`, the structures are the end structures and the datum is that of the moving ends.
  obtain ⟨⟨ha, hsep, hout⟩, ⟨hw, hKC⟩, ⟨hF, hFout⟩, ⟨huxw, huxout⟩, ⟨hδw, hδout⟩, ⟨hJeq, hJout⟩,
    ⟨hK, hKout⟩⟩ := movingEnds_hypotheses_preglueComposition ω hq hrq hr hab hHa hHas hHb hHbs rfl
      rfl hJae hJbe hR hJb hJa hx hxp hu hu' huF hu'F hux hδ hu'x hδ'
  exact ω.memLp_floerConformalJetCoeff_of_movingEnds (H := ![Ha zero, Ha one, Hb r])
    (fun | 0 => hHa zero | 1 => hHa one | 2 => hHb r)
    (fun | 0 => hHas zero | 1 => hHas one | 2 => hHbs r) (hHb inf) (hHbs inf) ha hsep hout
    (fun | 0 => hxa zero (by decide) | 1 => hxa one (by decide) | 2 => hxb r hrq)
    (fun | 0 => hJaeC zero (by decide) | 1 => hJaeC one (by decide) | 2 => hJbeC r hrq)
    (hxb inf hq.symm) (hJbeC inf hq.symm) hJeq hJout hK hKout hJ
    (fun z hz ↦ hKC 1 z hz _) (fun z hz ↦ hKC Complex.I z hz _) hw hF hFout huxw hδw huxout hδout

/-- **The linearized operator along the pre-glued composition has closed range.** Under the
hypotheses of `TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_preglueComposition`, let the
structures `J` of the plumbed sphere be compatible with `ω` off the punctures, and let the loops
`xa p` of `u'` at its inputs and `xb p` of `u` at its ends `p ≠ q` be orbits of the end Hamiltonians
`Ha p` and `positiveEndHamiltonian Hb p`, starting at nondegenerate fixed points of their time-one
maps, for Hamiltonians whose suspended vector fields are globally Lipschitz. Then for `R > 2` the
realization `D_{w_R} : W^{1,2}_0 → L²` of the linearized Floer operator of the plumbed
perturbation `K_R` along the pre-glued composition `w_R = preglueComposition q x u u' R`, on the
plumbed sphere with its cylindrical weight, has closed range. -/
theorem isClosed_range_floerConformalSobolevOperator_preglueComposition
    (ω : SymplecticForm V) (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) (hab : Hb q = Ha inf)
    (hHa : ∀ p, Periodic (Ha p) 1) (hHas : ∀ p, ContDiff ℝ 2 (uncurry (Ha p)))
    (hHb : ∀ p, Periodic (Hb p) 1) (hHbs : ∀ p, ContDiff ℝ 2 (uncurry (Hb p)))
    {Λa Λb : Puncture → ℝ≥0}
    (hXa : ∀ p, p ≠ inf → LipschitzWith (Λa p) (ω.timeDependentHamiltonianSuspension (Ha p)))
    (hXb : ∀ p, p ≠ q →
      LipschitzWith (Λb p) (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian Hb p)))
    {xa xb : Puncture → ℝ → V}
    (hxa : ∀ p, p ≠ inf → ∀ t, HasDerivAt (xa p) (ω.hamiltonianVectorField (Ha p t) (xa p t)) t)
    (hnda : ∀ p (hp : p ≠ inf), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (Ha p) (hXa p hp) 0 1) (xa p 0))
    (hxb : ∀ p, p ≠ q → ∀ t,
      HasDerivAt (xb p) (ω.hamiltonianVectorField (positiveEndHamiltonian Hb p t) (xb p t)) t)
    (hndb : ∀ p (hp : p ≠ q), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian Hb p) (hXb p hp) 0 1) (xb p 0))
    {Ja Jb J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Jae Jbe : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJaeC : ∀ p, p ≠ inf →
      ContDiff ℝ 1 fun y : ℝ × V ↦ (Jae p y.1 y.2).toLinearMap.toContinuousLinearMap)
    (hJbeC : ∀ p, p ≠ q →
      ContDiff ℝ 1 fun y : ℝ × V ↦ (Jbe p y.1 y.2).toLinearMap.toContinuousLinearMap)
    (hJae : ∀ p, p ≠ inf → ∀ ζ : ℝ × ℝ, T < ζ.1 → Ja (endChart p ζ) = Jae p ζ.2)
    (hJbe : ∀ p, p ≠ q → ∀ ζ : ℝ × ℝ, T < ζ.1 → Jb (positiveEndChart p ζ) = Jbe p ζ.2)
    (hR : 2 < R)
    (hJb : ∀ z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J z = Jb z)
    (hJa : ∀ w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J (realChart (q.plumbingMap (2 * R)) w) = Ja w)
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
      plumbedCenters q r (2 * R) i) →
        ContDiffAt ℝ 1 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
          (z, preglueComposition q x u u' R z))
    (hJc : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
      plumbedCenters q r (2 * R) i) → ∀ y, ω.Compatible (J z y))
    (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (huF : ∀ p, p ≠ q → ∀ ζ : ℝ × ℝ, T < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jb (positiveEndChart p ζ) (u (positiveEndChart p ζ)))
        (ω.perturbedFDeriv
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (positiveEndChart p ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hu'F : ∀ p, p ≠ inf → ∀ ζ : ℝ × ℝ, T < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Ja (endChart p ζ) (u' (endChart p ζ)))
        (ω.perturbedFDeriv
          (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
          u' (endChart p ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ p, p ≠ q →
      TendstoUniformlyOn (fun s t ↦ u (positiveEndChart p (s, t))) (xb p) atTop (Icc 0 1))
    (hδ : ∀ p, p ≠ q → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb p t))
      (u ∘ positiveEndChart p) (s, t)) 0 atTop (Icc 0 1))
    (hu'x : ∀ p, p ≠ inf →
      TendstoUniformlyOn (fun s t ↦ u' (endChart p (s, t))) (xa p) atTop (Icc 0 1))
    (hδ' : ∀ p, p ≠ inf → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (Ha p t)) (u' ∘ endChart p) (s, t)) 0 atTop (Icc 0 1)) :
    IsClosed ((ω.floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        plumbedCenters q r (2 * R) i}
      (movingEndsWeight (plumbedCenters q r (2 * R)))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
        Complex.I) (preglueComposition q x u u' R)).range :
      Set (Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        plumbedCenters q r (2 * R) i}))) := by
  -- Far out on the ends, `w_R` solves the Floer equation, its loops converge to the end orbits of
  -- `u'` and `u`, the structures are the end structures and the datum is that of the moving ends.
  obtain ⟨⟨ha, hsep, hout⟩, ⟨hw, hKC⟩, ⟨hF, hFout⟩, ⟨huxw, huxout⟩, ⟨hδw, hδout⟩, ⟨hJeq, hJout⟩,
    ⟨hK, hKout⟩⟩ := movingEnds_hypotheses_preglueComposition ω hq hrq hr hab hHa hHas hHb hHbs rfl
      rfl hJae hJbe hR hJb hJa hx hxp hu hu' huF hu'F hux hδ hu'x hδ'
  obtain ⟨hJex, hJoutx⟩ := ω.compatible_of_movingEnds_eq ha hsep hout hJc hJeq hJout
  obtain ⟨⟨hX, hnd⟩, hxin, ⟨hXout, hndout⟩, hxout⟩ :=
    endOrbits_movingEnds ω hq hrq hr hXa hXb hxa hnda hxb hndb
  exact ω.isClosed_range_floerConformalSobolevOperator_of_movingEnds
    (fun | 0 => hHa zero | 1 => hHa one | 2 => hHb r)
    (fun | 0 => hHas zero | 1 => hHas one | 2 => hHbs r) (hHb inf) (hHbs inf) ha hsep hout hX
    hxin hnd (fun | 0 => hJaeC zero (by decide) | 1 => hJaeC one (by decide) | 2 => hJbeC r hrq)
    (fun i t ↦ hJex i t _) hXout hxout hndout (hJbeC inf hq.symm) (fun t ↦ hJoutx t _) hJeq hJout
    hK hKout hJ (fun z hz ↦ hKC 1 z hz _) (fun z hz ↦ hKC Complex.I z hz _)
    hw (fun z hz ↦ hJc z hz _) hF hFout huxw hδw huxout hδout

end TauCeti.SymplecticForm
