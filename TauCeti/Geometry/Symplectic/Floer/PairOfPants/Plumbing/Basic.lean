/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Family
public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Floer.Pullback
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Plumbing pair-of-pants perturbation data along a neck

Composing two pair-of-pants products plugs the output of one pair of pants `S'` into an input
`q ∈ {0, 1}` of another `S`. On the domain this is the plumbing map
`ψ = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L` of neck length `L`, which glues the
part `Re z > -L` of `S'`, in the end coordinate at `∞`, to the part `Re z < L` of `S`, in the end
coordinate of `q`, into the four-punctured sphere `ℂ ∖ {0, 1, ψ(1)}`
(`TauCeti.ThricePuncturedSphere.Puncture.plumbingMap_image_union`).

This file glues the Hamiltonian perturbations of the two pairs of pants
(`TauCeti.Floer.pairOfPantsPerturbation`) along the same neck. If the Hamiltonian `Ha ∞` on the
output end of `S'` is the Hamiltonian `Hb q` on the input end of `S`, then on the part of the
neck where both perturbations are cylindrical, the pushforward of the perturbation of `S'` along
`ψ` is the perturbation of `S`: both are `H(t) dt`, and `ψ` is the translation `z ↦ z + L` in end
coordinates (`TauCeti.Floer.pairOfPantsPerturbation_plumbingMap`). The glued datum
`TauCeti.Floer.plumbedPerturbation` uses the pushforward on the half `Re z > L/2` of the end `q`
and the perturbation of `S` elsewhere. It restricts to each of the two given perturbations away
from a collar of width `2` at the end of each piece. For `L > 4`, when these two regions overlap
in an open neck, and for period-one Hamiltonians of class `C^n` (smooth ones, taking `n = ∞`), it
is of class `C^n` on the four-punctured sphere. Its four ends therefore carry
the two input Hamiltonians of `S'` at `c_q` and `ψ(1)`, and the remaining input and output
Hamiltonians of `S`.

The energy identity turns a bound on the integrated curvature `∫ |R_K|` of the perturbation into
an energy bound, so the curvature of the plumbed datum must stay bounded as the neck grows. For
Hamiltonians on any manifold with a two-form, such as a closed symplectic manifold, it does. Off
the half `Re z > L/2` of the end `q` the plumbed datum is the perturbation of `S`, and on that half
its pullback along the affine map `ψ` is the perturbation of `S'`. Since the absolute curvature
integral is invariant under changes of coordinates
(`TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_image`), the integrated curvature of
the plumbed datum is at most the sum of the bounds for `S` and `S'` given by
`TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_pairOfPantsPerturbation_le`, which
does not depend on `L`. The curvature of the neck itself vanishes, as the datum is `H(t) dt` there.

## Main definitions

* `TauCeti.Floer.plumbedPerturbation Ha Hb q L`: the perturbation on the plumbed four-punctured
  sphere.

## Main results

* `TauCeti.Floer.forall_ne_endCenter_plumbingMap_endCenter_iff`,
  `TauCeti.Floer.realChart_sub_endCenter_div_mem_thricePuncturedSphereReal_iff`: in the real
  coordinates, the points of the plumbed sphere are those of the receiving pair of pants other than
  `ψ(1)`, and the points which `ψ⁻¹` sends to the inserted pair of pants are those other than `c_q`
  and `ψ(1)`.
* `TauCeti.Floer.pairOfPantsPerturbation_plumbingMap`: the two perturbations match on the neck.
* `TauCeti.Floer.plumbedPerturbation_of_re_endCoord_le`: off the collar `Re z > L - 2` of the end
  `q`, the glued datum is the perturbation of the receiving pair of pants.
* `TauCeti.Floer.plumbedPerturbation_plumbingMap`: off the collar `Re z < 2 - L` of the end at
  `∞`, the pullback of the glued datum along `ψ` is the perturbation of the inserted pair of pants.
* `TauCeti.Floer.contMDiffAt_plumbedPerturbation`: for `L > 4` and period-one Hamiltonians of
  class `C^n`, the glued datum is of class `C^n` on the four-punctured sphere; smooth Hamiltonians
  give a smooth datum.
* `TauCeti.SmoothTwoForm.hamiltonianCurvature_plumbedPerturbation_of_re_endCoord_lt`,
  `TauCeti.SmoothTwoForm.hamiltonianCurvature_perturbationPullback_plumbedPerturbation`: away
  from the collars where the two data are glued, the curvature of the glued datum, or of its
  pullback along the plumbing chart, is the curvature of the corresponding pair-of-pants datum.
* `TauCeti.SmoothTwoForm.hamiltonianCurvature_plumbedPerturbation_add`: for `L ≥ 2` the glued
  datum vanishes on the core of the receiving pair of pants
  (`TauCeti.Floer.plumbedPerturbation_symm_eq_zero_of_forall_le`), so adding a perturbation
  supported there adds its curvature, with no Poisson-bracket cross term.
* `TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_le`: for
  `L > 4`, the integrated curvature of the glued datum along any map into a manifold is at most
  the sum of bounds for the six end Hamiltonians of the two pairs of pants, uniformly in `L`;
  `TauCeti.SymplecticForm.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_le` is the
  case of a symplectic vector space.
* `TauCeti.SmoothTwoForm.abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_le`,
  `TauCeti.SymplecticForm.abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_le`: the same
  bound for the integral of the curvature over any region.
* `TauCeti.SymplecticForm.exists_forall_abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_le`:
  for a symplectic vector space and maps into a compact set, the integral of the curvature over any
  region is bounded uniformly in `L`, also for unbounded Hamiltonians.
* `TauCeti.Floer.differentiableAt_plumbedPerturbation_domain`,
  `TauCeti.Floer.mdifferentiableAt_plumbedPerturbation_target`: for `C¹` Hamiltonians, the
  components of the glued datum are differentiable in the domain point and in the target point
  at the points of the four-punctured sphere.
* `TauCeti.Floer.contDiffAt_plumbedPerturbation_prod`,
  `TauCeti.Floer.contDiffAt_uncurry_plumbedPerturbation`,
  `TauCeti.Floer.contDiffOn_uncurry_plumbedPerturbation`: for a vector space target, `L > 4` and
  period-one Hamiltonians of class `C^n`, the glued datum is `C^n` jointly in the domain and
  target points, also in the real coordinates.
* `TauCeti.Floer.perturbationPullback_plumbedPerturbation_of_mem_truncation`: for `L ≥ R + 2`,
  the pullback of the glued datum along `ψ` on the truncation `S_R` of the inserted pair of pants
  is its pair-of-pants datum.
* `TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_realChart_plumbingMap`: for
  `L > 4`, if `u` solves the Floer equation of the glued datum at `ψ(w)` with `Re z_∞(w) > 2 - L`,
  for instance with `w ∈ S_R` and `L > R + 2`, then `u ∘ ψ` solves the Floer equation of the
  inserted pair of pants at `w`.
* `TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_realChart_plumbingMap`,
  `TauCeti.SmoothTwoForm.floerEnergyDensity_comp_realChart_plumbingMap`: for a manifold target
  and `L > 4`, off the collar `s_∞ < 2 - L` of the inserted pair of pants, `u ∘ ψ` solves the
  Floer equation of the inserted pair of pants where `u` solves that of the glued datum, and its
  energy density is the Jacobian of `ψ` times that of `u`.
* `TauCeti.SmoothTwoForm.perturbedMFDeriv_plumbedPerturbation_of_mem_truncation`,
  `TauCeti.SmoothTwoForm.setIntegral_floerEnergyDensity_pairOfPantsPerturbation_le`: for a manifold
  target and `L ≥ R + 2`, on the truncation `S_R` of the receiving pair of pants the Floer equation
  of the glued datum is that of the receiving pair of pants, and the energy over a region of `S_R`
  for the receiving datum is at most the energy for the glued datum.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing perturbation data for compositions of pair-of-pants products.
* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, EMS (2008), Section 9, on gluing
  perturbation data along strip-like ends.
-/

public noncomputable section

open Set Real Manifold Topology Function
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart realChart_apply contDiff_realChart realChart_injective
  equivRealProdCLM_symm_realChart)

namespace TauCeti.Floer

variable {M : Type*} {Ha Hb : Puncture → ℝ → M → ℝ} {q : Puncture} {L : ℝ}

/-- A point of the plumbed sphere, the plane minus the centers `c_q`, `ψ(1)` and `c_r` of its three
input ends, is a point of the receiving pair of pants other than `ψ(1)`. -/
theorem forall_ne_endCenter_plumbingMap_endCenter_iff {r : Puncture} (hq : q ≠ inf) (hrq : r ≠ q)
    (hr : r ≠ inf) {z : ℝ × ℝ} :
    (∀ i, Complex.equivRealProdCLM.symm z ≠
      ![q.endCenter, q.plumbingMap L 1, r.endCenter] i) ↔
      z ∈ thricePuncturedSphereReal ∧ Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1 := by
  rw [mem_thricePuncturedSphereReal_iff, ← plumbedCenters_def]
  exact Set.ext_iff.1 (setOf_forall_ne_endCenter_plumbingMap_endCenter hq hrq hr L) z

/-- The inverse plumbing map `ψ⁻¹(w) = (w - c_q) / f` sends a point to the inserted pair of pants
exactly when the point is neither `c_q` nor `ψ(1)`. -/
theorem realChart_sub_endCenter_div_mem_thricePuncturedSphereReal_iff (q : Puncture) (L : ℝ)
    (z : ℝ × ℝ) :
    realChart (fun w ↦ (w - q.endCenter) / q.plumbingFactor L) z ∈ thricePuncturedSphereReal ↔
      Complex.equivRealProdCLM.symm z ≠ q.endCenter ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1 := by
  rw [mem_thricePuncturedSphereReal_iff, equivRealProdCLM_symm_realChart]
  refine and_congr ?_ (not_congr (sub_endCenter_div_plumbingFactor_eq_one_iff q L))
  simp [q.plumbingFactor_ne_zero, sub_eq_zero]

/-- **The components of the plumbed perturbation vanish on the core.** For a plumbing into an end
`q ≠ ∞` with neck length `L ≥ 2`, at a point `z` in the real coordinates of the receiving pair of
pants whose signed longitudinal coordinate is at most `1` on every end, each component of the
plumbed perturbation is the zero function of the target point. -/
theorem plumbedPerturbation_symm_eq_zero_of_forall_le (hq : q ≠ inf) (hL : 2 ≤ L) {z : ℝ × ℝ}
    (hz : ∀ r : Puncture, (positiveEndCoord r z).1 ≤ 1) (v : ℂ) :
    (fun x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x v) = 0 := by
  funext x
  simp [plumbedPerturbation_eq_zero_of_forall_le hq hL
    (fun r ↦ (fst_positiveEndCoord r z).symm.trans_le (hz r)) x]

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]

/-- **The plumbed perturbation is smooth.** For Hamiltonians of period one which are `C^n` on
`ℝ × M`, with matching Hamiltonians on the glued ends and neck length `L > 4`, the plumbed
perturbation is `C^n` on `S₄ × M`, where `S₄ = ℂ ∖ {0, 1, ψ(1)}` is the plumbed four-punctured
sphere. -/
theorem contMDiffAt_plumbedPerturbation {n : ℕ∞} (hq : q ≠ inf)
    (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (Hb r)))
    (hab : Hb q = Ha inf) (hL : 4 < L) {w : ℂ} (hw : (w ≠ 0 ∧ w ≠ 1) ∧ w ≠ q.plumbingMap L 1)
    (x : M) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : ℂ × M => plumbedPerturbation Ha Hb q L p.1 p.2) (w, x) := by
  exact (contMDiffAt_plumbedPerturbation_family hq hHa hHb hHas hHbs hab hL hw x).comp
    (w, x) (contMDiffAt_const.prodMk contMDiffAt_id)

/-- At points other than the four punctures, the components of the plumbed perturbation of `C¹`
Hamiltonians are differentiable in the domain point. -/
theorem differentiableAt_plumbedPerturbation_domain (hq : q ≠ inf)
    (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r)))
    (hab : Hb q = Ha inf) (hL : 4 < L) {z : ℝ × ℝ}
    (hz : (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1) (x : M) (v : ℂ) :
    DifferentiableAt ℝ
      (fun z' ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z') x v) z := by
  have hK : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1 (fun w ↦ plumbedPerturbation Ha Hb q L w x)
      (Complex.equivRealProdCLM.symm z) :=
    (contMDiffAt_plumbedPerturbation hq hHa hHb hHas hHbs hab hL hz x).comp
      (f := fun w : ℂ ↦ (w, x)) _ (contMDiffAt_id.prodMk contMDiffAt_const)
  exact ((hK.contDiffAt.differentiableAt one_ne_zero).comp z
    Complex.equivRealProdCLM.symm.differentiableAt).clm_apply (differentiableAt_const v)

/-- At points other than the four punctures, the components of the plumbed perturbation of `C¹`
Hamiltonians are differentiable in the target point. -/
theorem mdifferentiableAt_plumbedPerturbation_target (hq : q ≠ inf)
    (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r)))
    (hab : Hb q = Ha inf) (hL : 4 < L) {w : ℂ} (hw : (w ≠ 0 ∧ w ≠ 1) ∧ w ≠ q.plumbingMap L 1)
    (x : M) (v : ℂ) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ plumbedPerturbation Ha Hb q L w y v) x :=
  (((contMDiffAt_plumbedPerturbation hq hHa hHb hHas hHbs hab hL hw x).comp
    (f := fun y : M ↦ (w, y)) x (contMDiffAt_const.prodMk contMDiffAt_id)).clm_apply
    contMDiffAt_const).mdifferentiableAt one_ne_zero

/-- In the real coordinates, the components of the plumbed perturbation of Hamiltonians of class
`C^n` are `C^n` on the plumbed four-punctured sphere times the target manifold. -/
theorem contMDiffOn_uncurry_plumbedPerturbation {n : ℕ∞} (hq : q ≠ inf)
    (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (Hb r)))
    (hab : Hb q = Ha inf) (hL : 4 < L) (v : ℂ) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n
      (uncurry fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x v)
      ({z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} ×ˢ univ) := by
  rintro ⟨z, x⟩ ⟨hz, -⟩
  have hφ : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (𝓘(ℝ, ℂ).prod I) n
      (fun p : (ℝ × ℝ) × M ↦ (Complex.equivRealProdCLM.symm p.1, p.2)) (z, x) :=
    (Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt.comp _ contMDiffAt_fst).prodMk
      contMDiffAt_snd
  exact (((contMDiffAt_plumbedPerturbation hq hHa hHb hHas hHbs hab hL hz x).comp (z, x)
    hφ).clm_apply contMDiffAt_const).contMDiffWithinAt

omit [TopologicalSpace M] [ChartedSpace G M] in
/-- Near a point off the collar `Re z ≥ L - 2` of the end `q`, the plumbed perturbation is the
perturbation of the receiving pair of pants. -/
private theorem eventually_plumbedPerturbation_eq (hq : q ≠ inf) (hab : Hb q = Ha inf) {w : ℂ}
    (hw : w ≠ q.endCenter) (h : (q.endCoord w).re < L - 2) :
    ∀ᶠ w' in 𝓝 w, plumbedPerturbation Ha Hb q L w' = pairOfPantsPerturbation Hb w' := by
  filter_upwards [((q.contDiffAt_re_endCoord hw (n := 0)).continuousAt).eventually
    (gt_mem_nhds h)] with w' hw'
  exact funext fun x => plumbedPerturbation_of_re_endCoord_le hq hab hw'.le x

omit [TopologicalSpace M] [ChartedSpace G M] in
/-- Near a point off the collar `Re z ≤ 2 - L` of the end at `∞` of the inserted pair of pants,
the pullback of the plumbed perturbation along the plumbing map is the perturbation of the
inserted pair of pants. -/
private theorem eventually_plumbedPerturbation_plumbingMap (hq : q ≠ inf) (hab : Hb q = Ha inf)
    {w : ℂ} (hw : w ≠ 0) (h : 2 - L < (inf.endCoord w).re) :
    ∀ᶠ w' in 𝓝 w, ∀ x v, plumbedPerturbation Ha Hb q L (q.plumbingMap L w') x
      (q.plumbingFactor L * v) = pairOfPantsPerturbation Ha w' x v := by
  have hc : ContinuousAt (fun w => (inf.endCoord w).re) w :=
    (inf.contDiffAt_re_endCoord (by simpa using hw) (n := 0)).continuousAt
  filter_upwards [eventually_ne_nhds hw, hc.eventually (lt_mem_nhds h)] with w' hw' h' x v
  exact plumbedPerturbation_plumbingMap hq hab hw' h'.le x v

omit [TopologicalSpace M] [ChartedSpace G M] in
/-- **The plumbed datum on the inserted truncation.** For neck length `L ≥ R + 2`, the pullback of
the plumbed perturbation along the plumbing map `ψ_L`, at a point of the truncation `S_R` of the
inserted pair of pants and in the real coordinates, is its pair-of-pants perturbation. -/
theorem perturbationPullback_plumbedPerturbation_of_mem_truncation (hq : q ≠ inf)
    (hab : Hb q = Ha inf) {R : ℝ} (hRL : R + 2 ≤ L) {w : ℝ × ℝ}
    (hw : Complex.equivRealProdCLM.symm w ∈ truncation R) (v : ℝ × ℝ) (x : M) :
    perturbationPullback (realChart (q.plumbingMap L))
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
        v w x =
      pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm w) x
        (Complex.equivRealProdCLM.symm v) := by
  have h := (mem_truncation.1 hw).2.2 inf
  rw [endSign_inf, neg_one_mul] at h
  rw [perturbationPullback_realChart _ (q.hasDerivAt_plumbingMap L _),
    plumbedPerturbation_plumbingMap hq hab (mem_truncation.1 hw).1 (by linarith)]

omit [TopologicalSpace M] [ChartedSpace G M] in
/-- Off the collar `s_∞ < 2 - L` of the inserted pair of pants, the pullback of the plumbed
perturbation along the plumbing chart is the perturbation of the inserted pair of pants. -/
theorem perturbationPullback_realChart_plumbedPerturbation (hq : q ≠ inf)
    (hab : Hb q = Ha inf) {w : ℝ × ℝ} (hw₀ : Complex.equivRealProdCLM.symm w ≠ 0)
    (hwL : inf.endSign * (inf.endCoord (Complex.equivRealProdCLM.symm w)).re ≤ L - 2) (x : M)
    (v : ℝ × ℝ) :
    perturbationPullback (realChart (q.plumbingMap L))
      (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
      v w x =
        pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm w) x
          (Complex.equivRealProdCLM.symm v) := by
  rw [perturbationPullback_realChart _ (q.hasDerivAt_plumbingMap L _)]
  refine plumbedPerturbation_plumbingMap hq hab hw₀ ?_ x _
  rw [endSign_inf, neg_one_mul] at hwL
  linarith

omit [TopologicalSpace M] [ChartedSpace G M] in
/-- Off the collar `s_∞ < 2 - L` of the inserted pair of pants, the components along `∂_s` and
`∂_t` of the pullback of the plumbed perturbation along the plumbing chart are those of the
perturbation of the inserted pair of pants. -/
private theorem perturbationPullback_realChart_plumbedPerturbation_stdComplexLine (hq : q ≠ inf)
    (hab : Hb q = Ha inf) {w : ℝ × ℝ} (hw₀ : Complex.equivRealProdCLM.symm w ≠ 0)
    (hwL : inf.endSign * (inf.endCoord (Complex.equivRealProdCLM.symm w)).re ≤ L - 2) :
    perturbationPullback (realChart (q.plumbingMap L))
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
        stdComplexLineReal w =
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1) w ∧
      perturbationPullback (realChart (q.plumbingMap L))
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
        stdComplexLineImag w =
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I) w := by
  have h (v : ℝ × ℝ) := funext fun x ↦ perturbationPullback_realChart_plumbedPerturbation hq hab
    hw₀ hwL x v
  exact ⟨(h stdComplexLineReal).trans (by rw [equivRealProdCLM_symm_stdComplexLineReal]),
    (h stdComplexLineImag).trans (by rw [equivRealProdCLM_symm_stdComplexLineImag])⟩

omit [TopologicalSpace M] [ChartedSpace G M] in
/-- The plumbing chart carries the points of the inserted pair of pants off the collar
`s_∞ < 2 - L` into the plumbed four-punctured sphere. -/
private theorem realChart_plumbingMap_mem_plumbedSphere_of_le_sub_two (hq : q ≠ inf) {w : ℝ × ℝ}
    (hw : Complex.equivRealProdCLM.symm w ≠ 0 ∧ Complex.equivRealProdCLM.symm w ≠ 1)
    (hwL : inf.endSign * (inf.endCoord (Complex.equivRealProdCLM.symm w)).re ≤ L - 2) :
    (Complex.equivRealProdCLM.symm (realChart (q.plumbingMap L) w) ≠ 0 ∧
      Complex.equivRealProdCLM.symm (realChart (q.plumbingMap L) w) ≠ 1) ∧
      Complex.equivRealProdCLM.symm (realChart (q.plumbingMap L) w) ≠ q.plumbingMap L 1 := by
  rw [endSign_inf, neg_one_mul] at hwL
  rw [equivRealProdCLM_symm_realChart]
  exact mapsTo_plumbingMap hq ⟨hw, by linarith⟩

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open Floer _root_.MeasureTheory

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  {Ha Hb : Puncture → ℝ → M → ℝ} {q : Puncture} {L : ℝ}

variable [IsManifold I (⊤ : ℕ∞) M]

/-- Off the collar `Re z ≥ L - 2` of the end `q`, the curvature of the plumbed perturbation is
the curvature of the perturbation of the receiving pair of pants. -/
theorem hamiltonianCurvature_plumbedPerturbation_of_re_endCoord_lt (ω : SmoothTwoForm I M)
    (hq : q ≠ inf) (hab : Hb q = Ha inf) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter)
    (hre : (q.endCoord (Complex.equivRealProdCLM.symm z)).re < L - 2) :
    ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
        z =
      ω.hamiltonianCurvature
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
        z := by
  have hP := (Complex.equivRealProdCLM.symm.continuous.tendsto z).eventually
    (eventually_plumbedPerturbation_eq (L := L) hq hab hz hre)
  exact ω.hamiltonianCurvature_congr_of_eventuallyEq
    (hP.mono fun z' hz' ↦ funext fun x ↦ by simp only [hz'])
    (hP.mono fun z' hz' ↦ funext fun x ↦ by simp only [hz'])

/-- **The curvature of a core-perturbed plumbed datum splits.** For a plumbing into an end `q ≠ ∞`
with neck length `L ≥ 2`, if the components of `δ` vanish off a closed set `D` contained in an open
set `U` on which the signed longitudinal coordinate of every end of the receiving pair of pants is
at most `1`, then the curvature of the plumbed datum plus `δ` is the curvature of the plumbed datum
plus that of `δ`: the two data have disjoint supports in the domain, so their Poisson bracket
vanishes. -/
theorem hamiltonianCurvature_plumbedPerturbation_add (ω : SmoothTwoForm I M) (hq : q ≠ inf)
    (hL : 2 ≤ L) {δs δt : ℝ × ℝ → M → ℝ} {D U : Set (ℝ × ℝ)} (hD : IsClosed D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ r : Puncture, (positiveEndCoord r z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) (z : ℝ × ℝ) (x : M) :
    ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I +
          δt z x) z x =
      ω.hamiltonianCurvature
          (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
          z x +
        ω.hamiltonianCurvature δs δt z x :=
  ω.hamiltonianCurvature_add_of_eq_zero_on hD hU hDU
    (fun z hz ↦ plumbedPerturbation_symm_eq_zero_of_forall_le hq hL (hcore z hz) 1)
    (fun z hz ↦ plumbedPerturbation_symm_eq_zero_of_forall_le hq hL (hcore z hz) Complex.I)
    hs ht z x

/-- Off the collar `Re z ≤ 2 - L` of the end at `∞` of the inserted pair of pants, the curvature of
the pullback of the plumbed perturbation along the plumbing chart is the curvature of the
perturbation of the inserted pair of pants. -/
theorem hamiltonianCurvature_perturbationPullback_plumbedPerturbation
    (ω : SmoothTwoForm I M) (hq : q ≠ inf) (hab : Hb q = Ha inf) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ 0)
    (hre : 2 - L < (inf.endCoord (Complex.equivRealProdCLM.symm z)).re) :
    ω.hamiltonianCurvature
        (perturbationPullback (realChart (q.plumbingMap L))
          (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x
            Complex.I) stdComplexLineReal)
        (perturbationPullback (realChart (q.plumbingMap L))
          (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x
            Complex.I) stdComplexLineImag) z =
      ω.hamiltonianCurvature
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
        z := by
  have hP := (Complex.equivRealProdCLM.symm.continuous.tendsto z).eventually
    (eventually_plumbedPerturbation_plumbingMap (L := L) hq hab hz hre)
  have h₁ : Complex.equivRealProdCLM.symm stdComplexLineReal = 1 := by
    apply Complex.ext <;> simp [stdComplexLineReal_eq]
  have hI : Complex.equivRealProdCLM.symm stdComplexLineImag = Complex.I := by
    apply Complex.ext <;> simp [stdComplexLineImag_eq]
  exact ω.hamiltonianCurvature_congr_of_eventuallyEq
    (hP.mono fun z' hz' ↦ funext fun x ↦ by
      rw [perturbationPullback_realChart _ (q.hasDerivAt_plumbingMap L _), h₁, hz'])
    (hP.mono fun z' hz' ↦ funext fun x ↦ by
      rw [perturbationPullback_realChart _ (q.hasDerivAt_plumbingMap L _), hI, hz'])

/-- On the part `A` of the plane off the collar `Re z > L/2` of the end `q`, the integrated
curvature of the plumbed perturbation is that of the receiving pair of pants, and so is at most
the sum of bounds for its end Hamiltonians. -/
private theorem setLIntegral_enorm_hamiltonianCurvature_plumbedPerturbation_le_receiving
    (ω : SmoothTwoForm I M) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r)))
    (hab : Hb q = Ha inf) (hL : 4 < L)
    {Bb : Puncture → ℝ} (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) (u : ℝ × ℝ → M) :
    ∫⁻ z in {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ q.endCenter ∧
        (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L / 2},
      ‖ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ∑ r, ENNReal.ofReal (Bb r) := by
  have hAm : MeasurableSet {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ q.endCenter ∧
      (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L / 2} :=
    ((measurableSet_singleton q.endCenter).compl.preimage
      Complex.equivRealProdCLM.symm.continuous.measurable).inter
      (measurableSet_le (measurable_re_endCoord q) measurable_const)
  calc _ ≤ ∫⁻ z in {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ q.endCenter ∧
          (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L / 2},
        ‖ω.hamiltonianCurvature
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (u z)‖ₑ :=
        setLIntegral_mono' hAm fun z hz ↦ by
          rw [hamiltonianCurvature_plumbedPerturbation_of_re_endCoord_lt ω hq hab hz.1
            (by linarith [hz.2])]
    _ ≤ _ := setLIntegral_le_lintegral _ _
    _ ≤ _ := lintegral_enorm_hamiltonianCurvature_pairOfPantsPerturbation_le ω hHb hHbs hBb u

/-- On the image under the plumbing chart of the part `S` of the inserted pair of pants off the
collar `Re z < -L/2` of its end at `∞`, the integrated curvature of the plumbed perturbation is
that of the inserted pair of pants, and so is at most the sum of bounds for its end
Hamiltonians. -/
private theorem setLIntegral_enorm_hamiltonianCurvature_plumbedPerturbation_le_inserted
    (ω : SmoothTwoForm I M) (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r)))
    (hab : Hb q = Ha inf) (hL : 4 < L)
    {Ba : Puncture → ℝ} (hBa : ∀ r t x, |Ha r t x| ≤ Ba r) (u : ℝ × ℝ → M) :
    ∫⁻ z in realChart (q.plumbingMap L) '' {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1 ∧
        -(L / 2) < (inf.endCoord (Complex.equivRealProdCLM.symm z)).re},
      ‖ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ∑ r, ENNReal.ofReal (Ba r) := by
  set S := {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
    Complex.equivRealProdCLM.symm z ≠ 1 ∧
    -(L / 2) < (inf.endCoord (Complex.equivRealProdCLM.symm z)).re}
  have hSm : MeasurableSet S :=
    ((measurableSet_singleton 0).compl.preimage
      Complex.equivRealProdCLM.symm.continuous.measurable).inter
      (((measurableSet_singleton 1).compl.preimage
        Complex.equivRealProdCLM.symm.continuous.measurable).inter
        (measurableSet_lt measurable_const (measurable_re_endCoord inf)))
  -- The plumbing chart maps `S` into the plumbed four-punctured sphere, where the plumbed
  -- perturbation is differentiable.
  have hS₄ {w : ℝ × ℝ} (hw : w ∈ S) :
      (Complex.equivRealProdCLM.symm (realChart (q.plumbingMap L) w) ≠ 0 ∧
        Complex.equivRealProdCLM.symm (realChart (q.plumbingMap L) w) ≠ 1) ∧
      Complex.equivRealProdCLM.symm (realChart (q.plumbingMap L) w) ≠ q.plumbingMap L 1 := by
    rw [realChart_apply, ContinuousLinearEquiv.symm_apply_apply]
    refine ⟨q.ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos ?_,
      fun h ↦ hw.2.1 (q.plumbingMap_injective L h)⟩
    rw [endSign_eq_one hq, one_mul, re_endCoord_plumbingMap q L hw.1]
    linarith [hw.2.2]
  have hdom {w : ℝ × ℝ} (hw : w ∈ S) (y : M) (v : ℂ) :=
    differentiableAt_plumbedPerturbation_domain hq hHa hHb hHas hHbs hab hL (hS₄ hw) y v
  have htgt {w : ℝ × ℝ} (hw : w ∈ S) (y : M) (v : ℂ) :=
    mdifferentiableAt_plumbedPerturbation_target hq hHa hHb hHas hHbs hab hL (hS₄ hw) y v
  rw [ω.lintegral_enorm_hamiltonianCurvature_image hSm
    (realChart_injective (q.plumbingMap_injective L)).injOn
    (fun w _ ↦ (contDiff_realChart_plumbingMap q L).contDiffAt)
    (fun w hw ↦ hdom hw _ 1) (fun w hw ↦ hdom hw _ Complex.I)
    (fun w hw ↦ htgt hw _ 1) (fun w hw ↦ htgt hw _ Complex.I)]
  calc _ = ∫⁻ w in S, ‖ω.hamiltonianCurvature
          (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
          w ((u ∘ realChart (q.plumbingMap L)) w)‖ₑ :=
        setLIntegral_congr_fun hSm fun w hw ↦ by
          rw [hamiltonianCurvature_perturbationPullback_plumbedPerturbation ω hq hab hw.1
            (by linarith [hw.2.2]), comp_apply]
    _ ≤ _ := setLIntegral_le_lintegral _ _
    _ ≤ _ := lintegral_enorm_hamiltonianCurvature_pairOfPantsPerturbation_le ω hHa hHas hBa _

/-- **The integrated curvature of the plumbed perturbation is bounded uniformly in the neck
length.** Plumb the output end of a pair of pants with period-one `C¹` Hamiltonians `Ha` into the
input end `q` of one with period-one `C¹` Hamiltonians `Hb`, along a neck of length `L > 4`,
where `Hb q = Ha ∞`, and write the components of the plumbed perturbation
`TauCeti.Floer.plumbedPerturbation` in the global coordinate `z = s + i t` of `ℂ` as
`K_s(z) = K(z)(1)` and `K_t(z) = K(z)(i)`. If `|Ha r| ≤ Ba r` and `|Hb r| ≤ Bb r`, then for every
map `u` into the target the integral of `|R_K(z, u(z))|` over the plane is at most
`∑ r, Ba r + ∑ r, Bb r`. The bound does not depend on `L`. -/
theorem lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_le (ω : SmoothTwoForm I M)
    (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r)))
    (hab : Hb q = Ha inf) (hL : 4 < L) {Ba Bb : Puncture → ℝ}
    (hBa : ∀ r t x, |Ha r t x| ≤ Ba r) (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ∑ r, ENNReal.ofReal (Ba r) + ∑ r, ENNReal.ofReal (Bb r) := by
  -- The plane is covered, up to two points, by the part `A` where the plumbed datum is the
  -- datum of the receiving pair of pants, and the image under the plumbing chart of a part `S`
  -- of the inserted pair of pants where its pullback is the datum of the inserted one.
  set A := {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ q.endCenter ∧
    (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L / 2}
  set S := {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
    Complex.equivRealProdCLM.symm z ≠ 1 ∧
    -(L / 2) < (inf.endCoord (Complex.equivRealProdCLM.symm z)).re}
  set N : Set (ℝ × ℝ) :=
    {Complex.equivRealProdCLM q.endCenter, Complex.equivRealProdCLM (q.plumbingMap L 1)}
  have hcover : univ ⊆ (A ∪ realChart (q.plumbingMap L) '' S) ∪ N := by
    intro z _
    by_cases h₀ : Complex.equivRealProdCLM.symm z = q.endCenter
    · exact Or.inr (by simp [N, ← h₀])
    by_cases h₁ : Complex.equivRealProdCLM.symm z = q.plumbingMap L 1
    · exact Or.inr (by simp [N, ← h₁])
    by_cases hle : (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L / 2
    · exact Or.inl (Or.inl ⟨h₀, hle⟩)
    refine Or.inl (Or.inr ⟨realChart (fun ζ ↦ (ζ - q.endCenter) / q.plumbingFactor L) z, ?_, ?_⟩)
    · refine ⟨?_, ?_, ?_⟩ <;> rw [realChart_apply, ContinuousLinearEquiv.symm_apply_apply]
      · exact q.sub_endCenter_div_plumbingFactor_ne_zero L h₀
      · intro h
        exact h₁ (by rw [← h, plumbingMap_sub_endCenter_div])
      · rw [re_endCoord_inf_sub_endCenter_div q L h₀]
        linarith
    · exact rightInverse_realChart_plumbingMap q L z
  have hN : volume N = 0 := by
    rw [Measure.volume_eq_prod]
    exact (Set.toFinite N).measure_zero _
  calc _ = ∫⁻ z in univ, ‖ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ := (setLIntegral_univ _).symm
    _ ≤ _ := lintegral_mono_set hcover
    _ ≤ _ := lintegral_union_le _ _ _
    _ = _ := by rw [setLIntegral_measure_zero _ _ hN, add_zero]
    _ ≤ _ := lintegral_union_le _ _ _
    _ ≤ ∑ r, ENNReal.ofReal (Bb r) + ∑ r, ENNReal.ofReal (Ba r) :=
        add_le_add
          (setLIntegral_enorm_hamiltonianCurvature_plumbedPerturbation_le_receiving ω hq hHb hHbs
            hab hL hBb u)
          (setLIntegral_enorm_hamiltonianCurvature_plumbedPerturbation_le_inserted ω hq hHa hHb
            hHas hHbs hab hL hBa u)
    _ = _ := add_comm _ _

/-- **The integrated curvature of the plumbed perturbation over any region.** For period-one `C¹`
Hamiltonians on a manifold with `|Ha r| ≤ Ba r` and `|Hb r| ≤ Bb r`, every map `u` into it and
every set `s` of the plane, the integral of the curvature `R_K(z, u(z))` of the plumbed
perturbation over `s` is at most `∑ r, Ba r + ∑ r, Bb r` in absolute value, for every neck length
`L > 4`. -/
theorem abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_le (ω : SmoothTwoForm I M)
    (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r)))
    (hab : Hb q = Ha inf) (hL : 4 < L) {Ba Bb : Puncture → ℝ}
    (hBa : ∀ r t x, |Ha r t x| ≤ Ba r) (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) (u : ℝ × ℝ → M)
    (s : Set (ℝ × ℝ)) :
    |∫ z in s, ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)| ≤ ∑ r, Ba r + ∑ r, Bb r := by
  have hBa₀ (r : Puncture) : 0 ≤ Ba r := (abs_nonneg _).trans (hBa r 0 (u 0))
  have hBb₀ (r : Puncture) : 0 ≤ Bb r := (abs_nonneg _).trans (hBb r 0 (u 0))
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (Finset.sum_nonneg fun r _ ↦ hBa₀ r)
      (Finset.sum_nonneg fun r _ ↦ hBb₀ r)), ← Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_add (Finset.sum_nonneg fun r _ ↦ hBa₀ r) (Finset.sum_nonneg fun r _ ↦ hBb₀ r),
    ENNReal.ofReal_sum_of_nonneg fun r _ ↦ hBa₀ r, ENNReal.ofReal_sum_of_nonneg fun r _ ↦ hBb₀ r]
  exact (eNorm_integral_le_lintegral_eNorm _).trans ((setLIntegral_le_lintegral _ _).trans
    (ω.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_le hq hHa hHb hHas hHbs hab hL hBa
      hBb u))

/-- On the truncation `S_R` of the receiving pair of pants, `L ≥ R + 2`, the perturbed derivative
`du - X_K` for the plumbed perturbation `K` is the one for the perturbation of the receiving pair
of pants. In particular `u` solves the Floer equation of one datum there exactly when it solves
that of the other. -/
theorem perturbedMFDeriv_plumbedPerturbation_of_mem_truncation (ω : SmoothTwoForm I M)
    (hq : q ≠ inf) (hab : Hb q = Ha inf) {R : ℝ} (hRL : R + 2 ≤ L) (u : ℝ × ℝ → M) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ∈ truncation R) :
    ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z =
      ω.perturbedMFDeriv
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z :=
  ω.perturbedMFDeriv_congr_perturbation u
    (funext fun x ↦ DFunLike.congr_fun
      (plumbedPerturbation_eq_pairOfPantsPerturbation_of_mem_truncation hq hab hRL hz x) 1)
    (funext fun x ↦ DFunLike.congr_fun
      (plumbedPerturbation_eq_pairOfPantsPerturbation_of_mem_truncation hq hab hRL hz x) Complex.I)

/-- On a measurable subset `Ω` of the truncation `S_R` of the receiving pair of pants,
`L ≥ R + 2`, the Floer energy of `u` over `Ω` for the perturbation of the receiving pair of pants
is at most the Floer energy of `u` for the plumbed perturbation. -/
theorem setIntegral_floerEnergyDensity_pairOfPantsPerturbation_le (ω : SmoothTwoForm I M)
    (hq : q ≠ inf) (hab : Hb q = Ha inf) {R : ℝ} (hRL : R + 2 ≤ L) {u : ℝ × ℝ → M}
    {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    (hΩT : Ω ⊆ Complex.equivRealProdCLM.symm ⁻¹' truncation R) {E : NNReal}
    (hE : ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
      u z) ≤ E) :
    ∫ z in Ω, ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
      u z ≤ E := by
  refine (setIntegral_congr_fun hΩ fun z hz ↦ ?_).trans_le
    (MeasureTheory.setIntegral_le_of_lintegral_ofReal_le hE Ω)
  rw [floerEnergyDensity_def, floerEnergyDensity_def,
    ω.perturbedMFDeriv_plumbedPerturbation_of_mem_truncation hq hab hRL u (hΩT hz)]

end TauCeti.SmoothTwoForm

namespace TauCeti.SymplecticForm

open Floer _root_.MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ha Hb : Puncture → ℝ → V → ℝ} {q : Puncture} {L : ℝ} {B : Set V}

/-- **The integrated curvature of the plumbed perturbation is bounded uniformly in the neck
length.** This is the vector-space case of
`TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_le`: for
period-one `C¹` Hamiltonians on a symplectic vector space with `|Ha r| ≤ Ba r` and
`|Hb r| ≤ Bb r`, and every map `u` into it, the integral of `|R_K(z, u(z))|` over the plane is at
most `∑ r, Ba r + ∑ r, Bb r`, for every neck length `L > 4`. -/
theorem lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_le (ω : SymplecticForm V)
    (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContDiff ℝ 1 (uncurry (Ha r))) (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r)))
    (hab : Hb q = Ha inf) (hL : 4 < L) {Ba Bb : Puncture → ℝ}
    (hBa : ∀ r t x, |Ha r t x| ≤ Ba r) (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) (u : ℝ × ℝ → V) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ∑ r, ENNReal.ofReal (Ba r) + ∑ r, ENNReal.ofReal (Bb r) := by
  simpa using ω.constSmooth.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_le hq hHa hHb
    (fun r ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHas r).contMDiff)
    (fun r ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHbs r).contMDiff) hab hL hBa hBb u

/-- **The integrated curvature of the plumbed perturbation over any region.** This is the
vector-space case of
`TauCeti.SmoothTwoForm.abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_le`: for
period-one `C¹` Hamiltonians on a symplectic vector space with `|Ha r| ≤ Ba r` and
`|Hb r| ≤ Bb r`, every map `u` into it and every set `s` of the plane, the integral of the
curvature `R_K(z, u(z))` of the plumbed perturbation over `s` is at most `∑ r, Ba r + ∑ r, Bb r`
in absolute value, for every neck length `L > 4`. -/
theorem abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_le (ω : SymplecticForm V)
    (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContDiff ℝ 1 (uncurry (Ha r))) (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r)))
    (hab : Hb q = Ha inf) (hL : 4 < L) {Ba Bb : Puncture → ℝ}
    (hBa : ∀ r t x, |Ha r t x| ≤ Ba r) (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) (u : ℝ × ℝ → V)
    (s : Set (ℝ × ℝ)) :
    |∫ z in s, ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)| ≤ ∑ r, Ba r + ∑ r, Bb r := by
  simpa using ω.constSmooth.abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_le hq hHa hHb
    (fun r ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHas r).contMDiff)
    (fun r ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHbs r).contMDiff) hab hL hBa hBb u s

/-- **Cutting off Hamiltonians.** For a compact set `B` there is a `C¹` function `σ` on `V`, equal
to one near `B`, such that `σ H_r` is bounded for all `C¹` one-periodic Hamiltonians `H_r`. -/
private theorem exists_contDiff_eventually_eq_one_and_forall_abs_mul_le (hB : IsCompact B) :
    ∃ σ : V → ℝ, ContDiff ℝ 1 σ ∧ (∀ᶠ y in 𝓝ˢ B, σ y = 1) ∧
      ∀ H : Puncture → ℝ → V → ℝ, (∀ r, Periodic (H r) 1) → (∀ r, ContDiff ℝ 1 (uncurry (H r))) →
        ∃ C : Puncture → ℝ, ∀ r t y, |σ y * H r t y| ≤ C r := by
  obtain ⟨σ, hσ, hσ₁, hσc, -, hσI⟩ :=
    hB.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, V) isOpen_univ (subset_univ B)
  refine ⟨σ, hσ.contDiff.of_le (by simp), hσ₁, fun H hH hHs ↦ ?_⟩
  have h (r : Puncture) : ∃ C, ∀ t y, |σ y * H r t y| ≤ C := by
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      hσc.isCompact).exists_bound_of_continuousOn (hHs r).continuous.continuousOn
    refine ⟨max C 0, fun t y ↦ ?_⟩
    by_cases hy : y ∈ tsupport σ
    · obtain ⟨t', ht', htt'⟩ := (hH r).exists_mem_Ico₀ one_pos t
      rw [htt', abs_mul, abs_of_nonneg (hσI y).1]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hσI y).2).trans (le_max_of_le_left ?_)
      exact hC (t', y) ⟨Ico_subset_Icc_self ht', hy⟩
    · simp [image_eq_zero_of_notMem_tsupport hy]
  exact ⟨fun r ↦ (h r).choose, fun r ↦ (h r).choose_spec⟩

/-- **The integrated curvature of the plumbed perturbations is bounded over a compact set.** Let
`Ha` and `Hb` be `C¹` one-periodic Hamiltonians with `Hb q = Ha ∞`, for `q ≠ ∞`, and let `B` be
compact. Then the integral of the curvature `R_K(z, u(z))` of the plumbed perturbation is bounded,
uniformly in the neck length `L > 4`, in the measurable region of integration, and in the map `u`
with values in `B` on that region. Unlike in
`TauCeti.SymplecticForm.abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_le`, the
Hamiltonians need not be bounded: cutting them off outside a neighbourhood of `B` does not change
the curvature along maps into `B`. -/
theorem exists_forall_abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_le
    (ω : SymplecticForm V) (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1)
    (hHb : ∀ r, Periodic (Hb r) 1) (hHas : ∀ r, ContDiff ℝ 1 (uncurry (Ha r)))
    (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r))) (hab : Hb q = Ha inf) (hB : IsCompact B) :
    ∃ C, ∀ L, 4 < L → ∀ (s : Set (ℝ × ℝ)) (u : ℝ × ℝ → V), MeasurableSet s → MapsTo u s B →
      |∫ z in s, ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)| ≤ C := by
  obtain ⟨σ, hσ, hσ₁, hσH⟩ := exists_contDiff_eventually_eq_one_and_forall_abs_mul_le hB
  obtain ⟨Ca, hCa⟩ := hσH Ha hHa hHas
  obtain ⟨Cb, hCb⟩ := hσH Hb hHb hHbs
  refine ⟨∑ r, Ca r + ∑ r, Cb r, fun L hL s u hs hu ↦ ?_⟩
  -- Near `B` the cut-off Hamiltonians are the original ones, so the curvatures agree there.
  have hσK (w : ℂ) (y : V) (v : ℂ) : plumbedPerturbation (fun r t y ↦ σ y * Ha r t y)
      (fun r t y ↦ σ y * Hb r t y) q L w y v = σ y * plumbedPerturbation Ha Hb q L w y v := by
    simp only [plumbedPerturbation_def, pairOfPantsPerturbation_def]
    split_ifs <;> simp [Finset.mul_sum, mul_assoc, mul_left_comm (σ y)]
  have hKσ {y : V} (hy : y ∈ B) (w v : ℂ) :
      (fun y ↦ plumbedPerturbation (fun r t y ↦ σ y * Ha r t y) (fun r t y ↦ σ y * Hb r t y) q L w y
        v) =ᶠ[𝓝 y] fun y ↦ plumbedPerturbation Ha Hb q L w y v :=
    (hσ₁.filter_mono (nhds_le_nhdsSet hy)).mono fun y' hy' ↦ by simp only [hσK, hy', one_mul]
  have h := ω.abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_le (L := L) hq
    (Ha := fun r t y ↦ σ y * Ha r t y) (Hb := fun r t y ↦ σ y * Hb r t y)
    (fun r t ↦ funext fun y ↦ by simp only [hHa r t])
    (fun r t ↦ funext fun y ↦ by simp only [hHb r t])
    (fun r ↦ (hσ.comp contDiff_snd).mul (hHas r)) (fun r ↦ (hσ.comp contDiff_snd).mul (hHbs r))
    (by simp only [hab]) hL hCa hCb u s
  rwa [setIntegral_congr_fun hs fun z hz ↦ ?_] at h
  have hz := hu hz
  have hσz : σ (u z) = 1 := hσ₁.self_of_nhdsSet _ hz
  rw [hamiltonianCurvature_def, hamiltonianCurvature_def, poissonBracket_def, poissonBracket_def,
    ω.hamiltonianVectorField_congr_of_eventuallyEq (hKσ hz _ 1),
    ω.hamiltonianVectorField_congr_of_eventuallyEq (hKσ hz _ Complex.I)]
  simp only [hσK, hσz, one_mul]

end TauCeti.SymplecticForm

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Ha Hb : Puncture → ℝ → V → ℝ}
  {q : Puncture} {L : ℝ}

/-- At points other than the four punctures, the plumbed perturbation of Hamiltonians of class
`C^n` is `C^n` jointly in the domain and target points. -/
theorem contDiffAt_plumbedPerturbation_prod {n : ℕ∞} (hq : q ≠ inf)
    (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContDiff ℝ n (uncurry (Ha r))) (hHbs : ∀ r, ContDiff ℝ n (uncurry (Hb r)))
    (hab : Hb q = Ha inf) (hL : 4 < L) {w : ℂ} (hw : (w ≠ 0 ∧ w ≠ 1) ∧ w ≠ q.plumbingMap L 1)
    (x : V) :
    ContDiffAt ℝ n (fun p : ℂ × V ↦ plumbedPerturbation Ha Hb q L p.1 p.2) (w, x) :=
  (contMDiffAt_prod_modelWithCornersSelf_iff.1 (contMDiffAt_plumbedPerturbation (n := n) hq hHa
    hHb (fun r ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHas r).contMDiff)
    (fun r ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHbs r).contMDiff) hab hL hw x)).contDiffAt

/-- In the real coordinates, the plumbed perturbation of Hamiltonians of class `C^n` is `C^n` at
the points of the four-punctured sphere. -/
theorem contDiffAt_uncurry_plumbedPerturbation {n : ℕ∞} (hq : q ≠ inf)
    (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContDiff ℝ n (uncurry (Ha r))) (hHbs : ∀ r, ContDiff ℝ n (uncurry (Hb r)))
    (hab : Hb q = Ha inf) (hL : 4 < L) {z : ℝ × ℝ}
    (hz : (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1) (x : V) (v : ℂ) :
    ContDiffAt ℝ n
      (uncurry fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x v)
      (z, x) :=
  ((contDiffAt_plumbedPerturbation_prod hq hHa hHb hHas hHbs hab hL hz x).comp
    (f := fun p : (ℝ × ℝ) × V ↦ (Complex.equivRealProdCLM.symm p.1, p.2)) (z, x)
    ((Complex.equivRealProdCLM.symm.contDiff.comp contDiff_fst).prodMk
      contDiff_snd).contDiffAt).clm_apply contDiffAt_const

/-- In the real coordinates, the components of the plumbed perturbation of Hamiltonians of class
`C^n` are `C^n` on the plumbed four-punctured sphere times the target. -/
theorem contDiffOn_uncurry_plumbedPerturbation {n : ℕ∞} (hq : q ≠ inf)
    (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContDiff ℝ n (uncurry (Ha r))) (hHbs : ∀ r, ContDiff ℝ n (uncurry (Hb r)))
    (hab : Hb q = Ha inf) (hL : 4 < L) (v : ℂ) :
    ContDiffOn ℝ n
      (uncurry fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x v)
      ({z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} ×ˢ univ) := by
  rintro ⟨z, x⟩ ⟨hz, -⟩
  exact (contDiffAt_uncurry_plumbedPerturbation hq hHa hHb hHas hHbs hab hL hz x
    v).contDiffWithinAt

/-- The plumbing chart maps the part `Re z > 2 - L` of the inserted thrice-punctured sphere into
the four-punctured sphere, where the plumbed datum is `C¹`. -/
theorem differentiableAt_uncurry_plumbedPerturbation_realChart_plumbingMap
    (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContDiff ℝ 1 (uncurry (Ha r))) (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r)))
    (hab : Hb q = Ha inf) (hL : 4 < L) {w : ℝ × ℝ}
    (hw : (Complex.equivRealProdCLM.symm w ≠ 0 ∧ Complex.equivRealProdCLM.symm w ≠ 1) ∧
      2 - L < (inf.endCoord (Complex.equivRealProdCLM.symm w)).re) (y : V) (v : ℂ) :
    DifferentiableAt ℝ
      (uncurry fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x v)
      (realChart (q.plumbingMap L) w, y) :=
  (contDiffAt_uncurry_plumbedPerturbation hq hHa hHb hHas hHbs hab hL
    (by
      rw [equivRealProdCLM_symm_realChart]
      exact mapsTo_plumbingMap hq ⟨hw.1, by linarith [hw.2]⟩) y v).differentiableAt
    one_ne_zero

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ha Hb : Puncture → ℝ → V → ℝ} {q : Puncture} {R L : ℝ}

/-- **The inserted pair of pants solves its Floer equation.** Let `u` solve the Floer equation
`(du - X_K)^{0,1} = 0` of the plumbed perturbation `K` at the image `ψ_L(w)` of a point `w` of the
inserted pair of pants beyond the collar `Re z ≤ 2 - L` of its end at `∞`, with neck length
`L > 4`; for instance a point of the truncation `S_R` with `L > R + 2`. Then `u ∘ ψ_L` solves the
Floer equation of the inserted pair-of-pants perturbation at `w`, for the same almost complex
structure, because the plumbing map is holomorphic. -/
theorem isComplexLinearMap_perturbedFDeriv_comp_realChart_plumbingMap (ω : SymplecticForm V)
    (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContDiff ℝ 1 (uncurry (Ha r))) (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r)))
    (hab : Hb q = Ha inf) (hL : 4 < L) {w : ℝ × ℝ}
    (hw : (Complex.equivRealProdCLM.symm w ≠ 0 ∧ Complex.equivRealProdCLM.symm w ≠ 1) ∧
      2 - L < (inf.endCoord (Complex.equivRealProdCLM.symm w)).re) {u : ℝ × ℝ → V}
    (hu : DifferentiableAt ℝ u (realChart (q.plumbingMap L) w)) {J : AlmostComplexStructure V}
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J (ω.perturbedFDeriv
      (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
      u (realChart (q.plumbingMap L) w) : ℝ × ℝ →ₗ[ℝ] V)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J (ω.perturbedFDeriv
      (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
      (u ∘ realChart (q.plumbingMap L)) w : ℝ × ℝ →ₗ[ℝ] V) := by
  have htgt (v : ℂ) :=
    (differentiableAt_uncurry_plumbedPerturbation_realChart_plumbingMap hq hHa hHb hHas hHbs hab
      hL hw (u (realChart (q.plumbingMap L) w)) v).comp
      (f := fun y : V ↦ (realChart (q.plumbingMap L) w, y)) _
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have h' := ω.isComplexLinearMap_perturbedFDeriv_perturbationPullback
    ((contDiff_realChart_plumbingMap q L (n := 1)).differentiable one_ne_zero w) hu (htgt 1)
    (htgt Complex.I) (isComplexLinearMap_fderiv_realChart (q.hasDerivAt_plumbingMap L _)) h
  -- The pulled-back datum is the datum of the inserted pair of pants.
  obtain ⟨hs, ht⟩ := perturbationPullback_realChart_plumbedPerturbation_stdComplexLine (L := L) hq
    hab hw.1.1 (by rw [endSign_inf, neg_one_mul]; linarith [hw.2])
  rwa [ω.perturbedFDeriv_congr (Ks' := fun z x ↦
      pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I) _
    hs ht] at h'

end TauCeti.SymplecticForm

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {Ha Hb : Puncture → ℝ → M → ℝ} {q : Puncture} {L : ℝ}

/-- **The inserted pair of pants solves the Floer equation in the plumbing chart.** Off the collar
`s_∞ < 2 - L` of the inserted pair of pants, such as on a truncation `S_R` with `R + 2 ≤ L`, if
`u` solves the Floer equation `(du - X_K)^{0,1} = 0` for the plumbed perturbation `K` at the image
`ψ(w)` of `w` under the plumbing chart, then `u ∘ ψ` solves the Floer equation for the
perturbation of the inserted pair of pants at `w`, because the plumbing map is holomorphic. For a
symplectic vector space target this is
`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_realChart_plumbingMap`. -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_realChart_plumbingMap (ω : SmoothTwoForm I M)
    (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hab : Hb q = Ha inf)
    (hL : 4 < L) {u : ℝ × ℝ → M} {w : ℝ × ℝ}
    (hw : Complex.equivRealProdCLM.symm w ≠ 0 ∧ Complex.equivRealProdCLM.symm w ≠ 1)
    (hwL : inf.endSign * (inf.endCoord (Complex.equivRealProdCLM.symm w)).re ≤ L - 2)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart (q.plumbingMap L) w))
    {J : AlmostComplexStructure (TangentSpace I (u (realChart (q.plumbingMap L) w)))}
    (hfloer : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
        u (realChart (q.plumbingMap L) w)).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
        (u ∘ realChart (q.plumbingMap L)) w).toLinearMap := by
  have hP := realChart_plumbingMap_mem_plumbedSphere_of_le_sub_two hq hw hwL
  obtain ⟨hs, ht⟩ := perturbationPullback_realChart_plumbedPerturbation_stdComplexLine hq hab
    hw.1 hwL
  rw [← ω.perturbedMFDeriv_congr_perturbation _ hs ht]
  exact ω.isComplexLinearMap_perturbedMFDeriv_perturbationPullback
    ((contDiff_realChart_plumbingMap q L (n := 1)).differentiable one_ne_zero w) hu
    (mdifferentiableAt_plumbedPerturbation_target hq hHa hHb hHas hHbs hab hL hP _ 1)
    (mdifferentiableAt_plumbedPerturbation_target hq hHa hHb hHas hHbs hab hL hP _ Complex.I)
    (isComplexLinearMap_fderiv_realChart (q.hasDerivAt_plumbingMap L _)) hfloer

/-- **The energy density of the inserted pair of pants in the plumbing chart.** Off the collar
`s_∞ < 2 - L` of the inserted pair of pants, the Floer energy density of `u ∘ ψ` for the
perturbation of the inserted pair of pants at `w` is the Jacobian of the plumbing chart `ψ` times
the energy density of `u` for the plumbed perturbation at `ψ(w)`. -/
theorem floerEnergyDensity_comp_realChart_plumbingMap (ω : SmoothTwoForm I M) (hq : q ≠ inf)
    (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hab : Hb q = Ha inf)
    (hL : 4 < L) {u : ℝ × ℝ → M} {w : ℝ × ℝ}
    (hw : Complex.equivRealProdCLM.symm w ≠ 0 ∧ Complex.equivRealProdCLM.symm w ≠ 1)
    (hwL : inf.endSign * (inf.endCoord (Complex.equivRealProdCLM.symm w)).re ≤ L - 2)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart (q.plumbingMap L) w)) :
    ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
        (u ∘ realChart (q.plumbingMap L)) w =
      (fderiv ℝ (realChart (q.plumbingMap L)) w).det * ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
        u (realChart (q.plumbingMap L) w) := by
  have hP := realChart_plumbingMap_mem_plumbedSphere_of_le_sub_two hq hw hwL
  obtain ⟨hs, ht⟩ := perturbationPullback_realChart_plumbedPerturbation_stdComplexLine hq hab
    hw.1 hwL
  rw [← ω.floerEnergyDensity_congr_perturbation _ hs ht]
  exact ω.floerEnergyDensity_perturbationPullback
    ((contDiff_realChart_plumbingMap q L (n := 1)).differentiable one_ne_zero w) hu
    (mdifferentiableAt_plumbedPerturbation_target hq hHa hHb hHas hHbs hab hL hP _ 1)
    (mdifferentiableAt_plumbedPerturbation_target hq hHa hHb hHas hHbs hab hL hP _ Complex.I)

end TauCeti.SmoothTwoForm
