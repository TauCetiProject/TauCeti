/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation
public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.EndLift
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing.Index
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Restriction
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Topology.UniformSpace.UniformConvergence.Translate

/-!
# Index additivity for a continuation cylinder glued into the end of a PSS plane

The index of the linearized operator along a PSS plane depends only on the Hamiltonian of its end
and on the asymptotic orbit, and changing the Hamiltonian changes it by the index of a continuation
cylinder. This file proves the analytic step of that statement: gluing the operator of a
continuation cylinder into the end of the operator of a PSS plane along a long neck adds the
indices. It is the plane counterpart of the same step for an end of the pair of pants
(`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_continuation`, in the
namespace `TauCeti.SymplecticForm`).

**The perturbation with a continuation neck.** For period-one Hamiltonians `G` (inner) and `H`
(outer) and a neck position `L`, the perturbation `TauCeti.Floer.PSSPlane.continuationPerturbation`
of a PSS plane is `β(ε s - 1) C(ε s - L, t) dt` in the end coordinates `(s, t)` of the plane,
where `ε` is the sign of its end, `β` is the smooth transition from `0` to `1` and
`C = TauCeti.Floer.continuationHomotopy G H` is the continuation homotopy from `G` to `H`. At each
point it is the perturbation of the plane (`TauCeti.Floer.PSSPlane.perturbation`) given by the
Hamiltonian `t ↦ C(ε s - L, t)` frozen at the height of that point
(`TauCeti.Floer.PSSPlane.continuationPerturbation_eq_perturbation`). So it is the perturbation of
`G` below the neck, where `ε s ≤ L`
(`TauCeti.Floer.PSSPlane.continuationPerturbation_of_le`), and the perturbation of `H` beyond it,
where `ε s ≥ L + 1` (`TauCeti.Floer.PSSPlane.continuationPerturbation_of_add_one_le`). It is smooth
on the whole plane, across the pole, where it vanishes
(`TauCeti.Floer.PSSPlane.contDiff_uncurry_continuationPerturbation`). As the neck position tends to
infinity, the plane with this datum breaks into the plane of `G` and the continuation cylinder from
`G` to `H`.

**Index additivity.** Let `u` be a map of the positive plane with `u ∘ φ = x` beyond a height `T₀`
of the end lift `φ(s, t) = exp (2π (s + i t))`, and `v` a map of the cylinder with `v = x` for
`s ≤ 0`, for a common loop `x`. The pre-glued plane
`w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R` is then exactly `u` below the height `2R`
(`TauCeti.Floer.PSSPlane.preglueEnd_eq_of_fst_endLiftCoord_le`) and exactly the translate
`v(s - 2R, t)` beyond `T₀` (`TauCeti.Floer.PSSPlane.preglueEnd_realChart_of_le`). If beyond `T₀`
the structures are a loop `J_e(t)` that does not depend on the target point, the coefficient field
on conformal jets of the linearized operator `D_{w_R}` of the datum with the continuation neck at
`2R` along `w_R` is

* below the height `2R`, that of the operator `D_u` of the perturbation of `G` along `u`
  (`TauCeti.Floer.PSSPlane.floerConformalJetCoeff_continuationPerturbation_preglueEnd_eq`);
* read in the end lift beyond `T₀`, the coefficient field of the continuation cylinder from `G` to
  `H` along `v`, at `(s - 2R, t)`, followed by the rotation `cos (2π t) + sin (2π t) J_e(t)` of the
  end lift (`TauCeti.Floer.PSSPlane.endRotation`) (in the namespace `TauCeti.Floer.PSSPlane`,
  `floerConformalJetCoeff_continuationPerturbation_preglueEnd_comp_transferCoeff`). At each point
  this is the reading of the operator of a plane in its end lift (in the namespace
  `TauCeti.SymplecticForm`, `norm_floerConformalJetCoeff_endLift_comp_transferCoeff_sub_le`) for
  the frozen Hamiltonian, whose error term vanishes because `J_e` has no target derivative, so no
  Floer equation is needed.

These are, with no error term, the hypotheses of the additivity of the index under gluing a
cylinder operator into the end of the operator of a plane,
`TauCeti.Floer.PSSPlane.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`; both
fields read in the end lift are eventually the same stationary field, as `s → ∞` and as `s → -∞`
(`TauCeti.tendstoUniformlyOn_of_eq_translate`). The rotation is invertible, so it changes neither
the Fredholm property nor the index of the continuation cylinder. Hence if `D_u` and the operator
`D_v` of the continuation cylinder are Fredholm, then for every large `R` so is `D_{w_R}`, and
`ind D_{w_R} = ind D_u + ind D_v` (in the namespace `TauCeti.Floer.PSSPlane`,
`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_continuation`).

Far out on the end the datum with the continuation neck is the perturbation of `H`, and the index
of the operator of a plane does not see the perturbation over a disc
(`isFredholm_floerConformalSobolevOperator_and_index_eq_of_pssPlane_perturbation`, in the namespace
`TauCeti.SymplecticForm`), while the index of a continuation cylinder is a difference of
Conley–Zehnder indices (in the namespace `TauCeti.SymplecticForm`,
`index_floerSobolevOperator_continuationHomotopy_eq_orbitConleyZehnderIndex_sub`). This is the
step that compares the indices of PSS planes with different end Hamiltonians, from the reference
value of the quadratic model plane
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_positive_div_two_mul_norm_sq`).

The end lift is that of the positive plane. For the negative plane given by a Hamiltonian `H`,
whose datum read in this end lift is the datum of the positive plane for `-H(-t)`
(`TauCeti.Floer.PSSPlane.perturbation_negative`), the results apply to that reversed Hamiltonian.

## Main definitions

* `TauCeti.Floer.PSSPlane.continuationPerturbation`: the perturbation of a PSS plane with a
  continuation neck from `G` to `H` at the height `L`.

## Main results

* `TauCeti.Floer.PSSPlane.continuationPerturbation_of_le`,
  `TauCeti.Floer.PSSPlane.continuationPerturbation_of_add_one_le`: it is the perturbation of `G`
  below the neck and of `H` beyond it.
* `TauCeti.Floer.PSSPlane.contDiff_uncurry_continuationPerturbation`: it is smooth.
* `eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_continuation`, in the
  namespace `TauCeti.Floer.PSSPlane`: for every large `R` the operator along the pre-glued plane
  with the continuation neck at `2R` is Fredholm, of index `ind D_u + ind D_v`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  PSS planes, their Fredholm theory and the gluing of cylinders to their ends.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing continuation cylinders to the ends of punctured spheres and the
  additivity of the index.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Chapter 10, on the index of glued Cauchy–Riemann operators.
-/

public section

noncomputable section

open Set Function Filter Topology MeasureTheory Real
open TauCeti.Complex (realChart contDiff_realChart)
open scoped ENNReal

namespace TauCeti.Floer.PSSPlane

/-! ### The perturbation with a continuation neck -/

section Perturbation

variable {M : Type*}

/-- The **perturbation of a PSS plane with a continuation neck** from the inner Hamiltonian `G` to
the outer Hamiltonian `H` at the height `L`. At `w ∈ ℂ` and `x ∈ M` it is the covector
`β(ε s - 1) C(ε s - L, t, x) dt`, where `(s, t)` are the end coordinates of `w`, `ε` is the sign of
the end, `β` is the smooth transition and `C = TauCeti.Floer.continuationHomotopy G H` is the
continuation homotopy from `G` to `H`. -/
def continuationPerturbation (p : PSSPlane) (G H : ℝ → M → ℝ) (L : ℝ) (w : ℂ) (x : M) :
    ℂ →L[ℝ] ℝ :=
  (smoothTransition (p.endSign * (p.endCoord w).re - 1) *
      continuationHomotopy G H (p.endSign * (p.endCoord w).re - L, (p.endCoord w).im) x) •
    p.endAngularForm w

theorem continuationPerturbation_def (p : PSSPlane) (G H : ℝ → M → ℝ) (L : ℝ) (w : ℂ) (x : M) :
    p.continuationPerturbation G H L w x =
      (smoothTransition (p.endSign * (p.endCoord w).re - 1) *
          continuationHomotopy G H (p.endSign * (p.endCoord w).re - L, (p.endCoord w).im) x) •
        p.endAngularForm w :=
  (rfl)

/-- **The datum at a point is that of a frozen Hamiltonian.** At `w`, the perturbation with a
continuation neck is the perturbation of the plane given by the Hamiltonian
`t ↦ C(ε s - L, t)`, the continuation homotopy frozen at the height `ε s` of `w`. -/
theorem continuationPerturbation_eq_perturbation (p : PSSPlane) (G H : ℝ → M → ℝ) (L : ℝ)
    (w : ℂ) :
    p.continuationPerturbation G H L w =
      p.perturbation (fun t x ↦ continuationHomotopy G H (p.endSign * (p.endCoord w).re - L, t) x)
        w := by
  funext x
  rw [continuationPerturbation_def, perturbation_def]

variable {p : PSSPlane} {G H : ℝ → M → ℝ} {L : ℝ}

/-- **Below the neck the datum is the perturbation of `G`.** At a point whose signed longitudinal
coordinate is at most the neck position `L`, the perturbation with a continuation neck is the
perturbation of the plane given by `G`. -/
theorem continuationPerturbation_of_le {w : ℂ} (hw : p.endSign * (p.endCoord w).re ≤ L) (x : M) :
    p.continuationPerturbation G H L w x = p.perturbation G w x := by
  rw [continuationPerturbation_def, perturbation_def,
    continuationHomotopy_of_nonpos (by dsimp only; linarith)]

/-- **Beyond the neck the datum is the perturbation of `H`.** At a point whose signed longitudinal
coordinate is at least `L + 1`, the perturbation with a continuation neck is the perturbation of
the plane given by `H`. -/
theorem continuationPerturbation_of_add_one_le {w : ℂ}
    (hw : L + 1 ≤ p.endSign * (p.endCoord w).re) (x : M) :
    p.continuationPerturbation G H L w x = p.perturbation H w x := by
  rw [continuationPerturbation_def, perturbation_def,
    continuationHomotopy_of_one_le (by dsimp only; linarith)]

/-- Without a change of Hamiltonian the datum is the perturbation of the plane. -/
@[simp]
theorem continuationPerturbation_self (H : ℝ → M → ℝ) (L : ℝ) :
    p.continuationPerturbation H H L = p.perturbation H := by
  funext w x
  rw [continuationPerturbation_def, perturbation_def, continuationHomotopy_self]

/-- **The datum with a continuation neck is smooth.** For period-one Hamiltonians `G`, `H` which
are `C^n` on `ℝ × V`, the component of the perturbation with a continuation neck along a tangent
vector `v`, in the real coordinates `ℝ × ℝ ≃ ℂ` of the plane, is `C^n` jointly in the domain point
and the target point, including across the pole, near which it vanishes. -/
theorem contDiff_uncurry_continuationPerturbation {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {n : ℕ∞} {G H : ℝ → V → ℝ} (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ n (uncurry G)) (hHs : ContDiff ℝ n (uncurry H)) (L : ℝ) (v : ℂ) :
    ContDiff ℝ n (uncurry fun z x ↦
      p.continuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x v) := by
  -- The height is carried along as a coordinate of the target point: at `w`, the datum is the
  -- perturbation of the plane given by `K t (σ, x) = C(σ - L, t, x)`, read at `(ε s(w), x)`.
  set K : ℝ → ℝ × V → ℝ := fun t y ↦ continuationHomotopy G H (y.1 - L, t) y.2
  have hK : Periodic K 1 := fun t ↦ funext fun y ↦
    congrFun (continuationHomotopy_add_one hG hH (y.1 - L) t) y.2
  have hKs : ContDiff ℝ n (uncurry K) :=
    (contDiff_uncurry_continuationHomotopy hGs hHs).comp
      (((contDiff_snd.fst.sub contDiff_const).prodMk contDiff_fst).prodMk contDiff_snd.snd)
  have hP := p.contDiff_uncurry_perturbation hK hKs v
  have heq (z : ℝ × ℝ) (x : V) : p.continuationPerturbation G H L
      (Complex.equivRealProdCLM.symm z) x v = p.perturbation K (Complex.equivRealProdCLM.symm z)
        (p.endSign * (p.endCoord (Complex.equivRealProdCLM.symm z)).re, x) v := by
    rw [continuationPerturbation_def, perturbation_def]
  refine contDiff_iff_contDiffAt.2 fun ⟨z, x⟩ ↦ ?_
  by_cases hz : ‖Complex.equivRealProdCLM.symm z‖ < Real.exp (2 * π)
  · -- Near the pole the datum vanishes identically.
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun q : (ℝ × ℝ) × V ↦ ‖Complex.equivRealProdCLM.symm q.1‖) (z, x) :=
      by fun_prop
    filter_upwards [hc.eventually_lt continuousAt_const hz] with ⟨z', x'⟩ hq
    rw [uncurry_apply_pair, continuationPerturbation_eq_perturbation,
      perturbation_eq_zero_of_norm_le hq.le, zero_apply]
  · have hw₀ : Complex.equivRealProdCLM.symm z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz
      exact hz (Real.exp_pos _)
    have hre : ContDiffAt ℝ n (fun q : (ℝ × ℝ) × V ↦
        (p.endCoord (Complex.equivRealProdCLM.symm q.1)).re) (z, x) :=
      (p.contDiffAt_re_endCoord hw₀).comp (z, x) (f := fun q : (ℝ × ℝ) × V ↦
        Complex.equivRealProdCLM.symm q.1)
        (Complex.equivRealProdCLM.symm.contDiff.comp contDiff_fst).contDiffAt
    have hσ : ContDiffAt ℝ n (fun q : (ℝ × ℝ) × V ↦
        (q.1, (p.endSign * (p.endCoord (Complex.equivRealProdCLM.symm q.1)).re, q.2))) (z, x) :=
      contDiffAt_fst.prodMk ((contDiffAt_const.mul hre).prodMk contDiffAt_snd)
    exact (hP.contDiffAt.comp _ hσ).congr_of_eventuallyEq
      (.of_forall fun ⟨z', x'⟩ ↦ by simp only [comp_apply, uncurry_apply_pair, heq])

end Perturbation

/-! ### The pre-glued plane through a common stationary piece -/

section Preglue

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : ℝ → V} {u v : ℝ × ℝ → V}
  {R T₀ : ℝ}

/-- **Pre-gluing through a common stationary piece, below the height `2R`.** Suppose that
`u ∘ φ` is the loop `x` beyond the height `T₀ ≥ 0` of the end lift `φ` of the positive plane and
that `v` is `x` for `s ≤ 0`. For `R ≥ T₀ + 1`, the pre-glued plane is `u` at every point of height
at most `2R`: on the neck both pieces are `x`. -/
theorem preglueEnd_eq_of_fst_endLiftCoord_le (hT₀ : 0 ≤ T₀)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (realChart positive.cylindricalEndLift ζ) = x ζ.2)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2) (hR : T₀ + 1 ≤ R) {z : ℝ × ℝ}
    (h : (endLiftCoord z).1 ≤ 2 * R) : preglueEnd x u v R z = u z := by
  rw [preglueEnd_eq_preglueEndChart]
  exact preglueEndChart_of_le_two_mul isEndChart_realChart_positive hT₀ hux hvx hR
    (by rwa [endLiftCoord_apply] at h)

/-- **Pre-gluing through a common stationary piece, beyond the height `T₀`.** Suppose `T₀ > 0`,
that `u ∘ φ` is the loop `x` beyond the height `T₀` of the end lift `φ` of the positive plane, and
that `v` has period one in `t` and is `x` for `s ≤ 0`. For `R ≥ T₀ + 1`, the pre-glued plane read
in the end lift is the translate `v(s - 2R, t)` at every point `(s, t)` with `s ≥ T₀`. -/
theorem preglueEnd_realChart_of_le (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hT₀ : 0 < T₀)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (realChart positive.cylindricalEndLift ζ) = x ζ.2)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2) (hR : T₀ + 1 ≤ R) {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) :
    preglueEnd x u v R (realChart positive.cylindricalEndLift ζ) = v (ζ.1 - 2 * R, ζ.2) := by
  rw [preglueEnd_eq_preglueEndChart]
  exact preglueEndChart_chart_of_le isEndChart_realChart_positive hvp hT₀ hux hvx hR hζ

end Preglue

end TauCeti.Floer.PSSPlane

/-! ### The linearized operator along the pre-glued plane with a continuation neck -/

namespace TauCeti.Floer.PSSPlane

open SymplecticForm ContinuousLinearMap
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G H : ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → AlmostComplexStructure V}
  {x : ℝ → V} {u v : ℝ × ℝ → V} {T₀ R : ℝ}

/-- **Below the neck the glued operator is the operator of the plane of `G`.** Let `u ∘ φ` be the
loop `x` beyond the height `T₀ ≥ 0` of the end lift `φ` of the positive plane, and let `v` be `x`
for `s ≤ 0`. For `R ≥ T₀ + 1`, at every point of height less than `2R`, the coefficient field on
conformal jets of the datum with the continuation neck at `2R` along the pre-glued plane
`preglueEnd x u v R` is that of the perturbation of `G` along `u`. -/
theorem floerConformalJetCoeff_continuationPerturbation_preglueEnd_eq (ω : SymplecticForm V)
    (hT₀ : 0 ≤ T₀)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (realChart positive.cylindricalEndLift ζ) = x ζ.2)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2) (hR : T₀ + 1 ≤ R) {z : ℝ × ℝ}
    (h : (endLiftCoord z).1 < 2 * R) :
    ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd x u v R) z =
      ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u z := by
  have hev : preglueEnd x u v R =ᶠ[𝓝 z] u := by
    by_cases hz : Complex.equivRealProdCLM.symm z = 0
    · obtain rfl : z = 0 := by simpa using hz
      exact preglueEnd_eventuallyEq_nhds_zero (by linarith)
    · have hc : ContinuousAt (fun w : ℝ × ℝ ↦ (endLiftCoord w).1) z := by
        simp only [endLiftCoord_apply]
        exact (positive.contDiffAt_re_endCoord hz (n := 0)).continuousAt.comp
          Complex.equivRealProdCLM.symm.continuous.continuousAt
      filter_upwards [hc.eventually_lt continuousAt_const h] with w hw
      exact preglueEnd_eq_of_fst_endLiftCoord_le hT₀ hux hvx hR hw.le
  have hσ : positive.endSign * (positive.endCoord (Complex.equivRealProdCLM.symm z)).re ≤
      2 * R := by
    rw [endSign_positive, one_mul]
    exact (by simpa only [endLiftCoord_apply] using h.le)
  rw [ω.floerConformalJetCoeff_congr_of_eventuallyEq _ _ _ _ hev]
  exact ω.floerConformalJetCoeff_congr_data _ u rfl
    (funext fun y ↦ by rw [continuationPerturbation_of_le hσ])
    (funext fun y ↦ by rw [continuationPerturbation_of_le hσ])

/-- **Beyond the height `T₀` the glued operator is the translated continuation cylinder.** Let
`u ∘ φ` be the loop `x` beyond the height `T₀ ≥ 2` of the end lift `φ` of the positive plane, let
`v` be `x` for `s ≤ 0`, of period one in `t`, and let the structures beyond `T₀` be the
target-independent loop `J_e(t)`. For `R ≥ T₀ + 1` and `ζ = (s, t)` with `s > T₀`, the
coefficient field on conformal jets of the datum with the continuation neck at `2R` along the
pre-glued plane `w_R = preglueEnd x u v R`, at `φ(ζ)` and composed with the jet coefficient of the
transfer, is the rotation `cos (2π t) + sin (2π t) J_e(t)` of the end lift
(`TauCeti.Floer.PSSPlane.endRotation`) composed with the coefficient field on jets of the
continuation cylinder from `G` to `H` along `v`, at `(s - 2R, t)`. No Floer equation is needed:
`J_e` does not depend on the target point. -/
theorem floerConformalJetCoeff_continuationPerturbation_preglueEnd_comp_transferCoeff
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H)) (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = fun _ ↦ Je ζ.2)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (realChart positive.cylindricalEndLift ζ) = x ζ.2)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2) (hR : T₀ + 1 ≤ R) {ζ : ℝ × ℝ} (hζ : T₀ < ζ.1)
    (hw : DifferentiableAt ℝ (preglueEnd x u v R) (realChart positive.cylindricalEndLift ζ)) :
    (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd x u v R) (realChart positive.cylindricalEndLift ζ)).comp
          (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) =
      (endRotation (Je ζ.2) ζ.2).comp
        (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy G H) v (ζ.1 - 2 * R, ζ.2)) := by
  -- At `φ(ζ)` the datum is the perturbation of the Hamiltonian frozen at the height `ζ.1`.
  set Hf : ℝ → V → ℝ := fun t y ↦ continuationHomotopy G H (ζ.1 - 2 * R, t) y
  have hHf : Periodic Hf 1 := fun t ↦ funext fun y ↦
    congrFun (continuationHomotopy_add_one hG hH (ζ.1 - 2 * R) t) y
  have hHfs : ContDiff ℝ 2 (uncurry Hf) :=
    (contDiff_uncurry_continuationHomotopy hGs hHs).comp
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have hσ : positive.endSign * (positive.endCoord
      (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ))).re = ζ.1 := by
    rw [endSign_positive, one_mul, re_endCoord_realChart_cylindricalEndLift]
  have hdata (w : ℂ) : (fun y ↦ positive.continuationPerturbation G H (2 * R)
      (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y w) =
      fun y ↦ positive.perturbation Hf
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y w := by
    rw [continuationPerturbation_eq_perturbation, hσ]
  rw [ω.floerConformalJetCoeff_congr_data _ _
    (Ks' := fun z y ↦ positive.perturbation Hf (Complex.equivRealProdCLM.symm z) y 1)
    (Kt' := fun z y ↦ positive.perturbation Hf (Complex.equivRealProdCLM.symm z) y Complex.I)
    rfl (hdata 1) (hdata Complex.I)]
  -- Read in the end lift, the operator of the plane is the rotated operator of the end datum,
  -- with no error term since `J_e` does not depend on the target point.
  have key := ω.norm_floerConformalJetCoeff_endLift_comp_transferCoeff_sub_le hHf hHfs
    (Je := fun t _ ↦ Je t) (by linarith) (hJeq ζ hζ.le) hw
  simp only [fderiv_const_apply, norm_zero, mul_zero, zero_mul] at key
  rw [sub_eq_zero.1 (norm_le_zero_iff.1 key)]
  congr 1
  -- Beyond `T₀` the map `w_R ∘ φ` is the translate `v(s - 2R, t)`.
  have hv : preglueEnd x u v R ∘ realChart positive.cylindricalEndLift =ᶠ[𝓝 ζ]
      fun ζ' ↦ v (ζ'.1 - 2 * R, ζ'.2) :=
    (continuousAt_const.eventually_lt continuous_fst.continuousAt hζ).mono fun ζ' hζ' ↦
      preglueEnd_realChart_of_le hvp (by linarith) hux hvx hR (le_of_lt hζ')
  have hadd (w : ℝ × ℝ) : w + (-(2 * R), 0) = (w.1 - 2 * R, w.2) :=
    Prod.ext (by simp [sub_eq_add_neg]) (by simp)
  rw [← hadd, ← ω.floerJetCoeff_comp_add_right, floerJetCoeff_def, floerJetCoeff_def,
    ω.floerLinearizationCoeff_congr_of_eventuallyEq _ _ _ hv]
  simp only [hadd]
  -- The frozen Hamiltonian is the continuation homotopy at `ζ`.
  exact congrArg _ (ω.floerLinearizationCoeff_congr_data _ rfl rfl rfl)

/-- **The rotated continuation cylinder.** Along a `C¹` map `v` of the cylinder along which the
coefficient field on jets of the continuation cylinder from `G` to `H`, with the structures
`J_e(t)`, is bounded by `B_v`, the rotation `cos (2π t) + sin (2π t) J_e(t)` of the end lift, its
inverse, the rotation of `-J_e(t)`, and that coefficient field are essentially bounded on the
cylinder. -/
private theorem memLp_endRotation_and_floerJetCoeff_continuationHomotopy (ω : SymplecticForm V)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJe : ContDiff ℝ 1 fun t ↦ (Je t).toLinearMap.toContinuousLinearMap) (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v ζ‖ ≤ Bv) :
    MemLp (fun ζ : ℝ × ℝ ↦ endRotation (Je ζ.2) ζ.2) ∞ stripMeasure ∧
      MemLp (fun ζ : ℝ × ℝ ↦ endRotation (-Je ζ.2) ζ.2) ∞ stripMeasure ∧
      MemLp (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (continuationHomotopy G H) v) ∞ stripMeasure := by
  have hFc : Continuous (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v) :=
    ω.continuous_floerJetCoeff (fun _ ↦ (hJe.comp contDiff_fst.snd).contDiffAt)
      (fun _ ↦ contDiffAt_const)
      (fun _ ↦ (contDiff_uncurry_continuationHomotopy hGs hHs).contDiffAt) hv
  -- The structure `J_e(t)` is the leading coefficient of the field, so it is bounded by `B_v`.
  have hJb (ζ : ℝ × ℝ) : ‖(Je ζ.2).toLinearMap.toContinuousLinearMap‖ ≤ Bv :=
    (norm_le_norm_firstOrderJetCoeff_left _ _).trans (ω.floerJetCoeff_def _ _ _ v ζ ▸ hvB ζ)
  have hc : Continuous fun ζ : ℝ × ℝ ↦ (Real.cos (2 * π * ζ.2), Real.sin (2 * π * ζ.2)) := by
    fun_prop
  have hrot {K : ℝ × ℝ → AlmostComplexStructure V}
      (hK : Continuous fun ζ ↦ (K ζ).toLinearMap.toContinuousLinearMap)
      (hKb : ∀ ζ, ‖(K ζ).toLinearMap.toContinuousLinearMap‖ ≤ Bv) :
      MemLp (fun ζ ↦ endRotation (K ζ) ζ.2) ∞ stripMeasure := by
    simp only [endRotation_def]
    exact memLp_top_of_bound (AlmostComplexStructure.continuous_rotation hK hc).aestronglyMeasurable
      (1 + Bv) (.of_forall fun ζ ↦ ((K ζ).norm_rotation_le (Real.cos_sq_add_sin_sq _)).trans
        (by linarith [hKb ζ]))
  have hJc : Continuous fun ζ : ℝ × ℝ ↦ (Je ζ.2).toLinearMap.toContinuousLinearMap :=
    hJe.continuous.comp continuous_snd
  refine ⟨hrot hJc hJb, hrot ?_ ?_, memLp_top_of_bound hFc.aestronglyMeasurable Bv
    (.of_forall hvB)⟩ <;>
    simp only [AlmostComplexStructure.neg_toLinearMap, map_neg, norm_neg]
  exacts [hJc.neg, hJb]

/-- **The rotated continuation cylinder is Fredholm of the same index.** The rotation of the end
lift is invertible, with inverse the rotation of `-J_e(t)`, so composing the coefficient field of
the continuation cylinder with it changes neither the Fredholm property nor the index. -/
theorem isFredholm_and_index_jetOperator_endRotation_comp
    {N : ℝ × ℝ → V × V × V →L[ℝ] V}
    (hR : MemLp (fun ζ : ℝ × ℝ ↦ endRotation (Je ζ.2) ζ.2) ∞ stripMeasure)
    (hR' : MemLp (fun ζ : ℝ × ℝ ↦ endRotation (-Je ζ.2) ζ.2) ∞ stripMeasure)
    (hN : MemLp N ∞ stripMeasure)
    (h : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).IsFredholm) :
    ((jetOperator 2 stripMeasure fun ζ ↦ (endRotation (Je ζ.2) ζ.2).comp (N ζ)).comp
        (CylinderSobolev.H1 V).subtypeL).IsFredholm ∧
      ((jetOperator 2 stripMeasure fun ζ ↦ (endRotation (Je ζ.2) ζ.2).comp (N ζ)).comp
        (CylinderSobolev.H1 V).subtypeL).index =
        ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).index := by
  have h₁ : ∀ᵐ ζ ∂stripMeasure, (endRotation (Je ζ.2) ζ.2).comp (endRotation (-Je ζ.2) ζ.2) =
      ContinuousLinearMap.id ℝ V :=
    .of_forall fun ζ ↦ by
      simp only [endRotation_def]
      exact (Je ζ.2).rotation_comp_rotation_neg (Real.cos_sq_add_sin_sq _)
  have h₂ : ∀ᵐ ζ ∂stripMeasure, (endRotation (-Je ζ.2) ζ.2).comp (endRotation (Je ζ.2) ζ.2) =
      ContinuousLinearMap.id ℝ V :=
    .of_forall fun ζ ↦ by
      simp only [endRotation_def]
      exact (Je ζ.2).rotation_neg_comp_rotation (Real.cos_sq_add_sin_sq _)
  exact ⟨isFredholm_jetOperator_comp_comp hR hR' hN h₁ h₂ h,
    index_jetOperator_comp_comp hR hR' hN h₁ h₂ _⟩

/-- **The coefficient field along the pre-glued plane is essentially bounded.** Let `G`, `H` be
period-one, jointly `C²` Hamiltonians, let the structures `J` be `C¹` and, beyond the height
`T₀ ≥ 2` of the end lift `φ`, the target-independent loop `J_e(t)`, let `u ∘ φ` be the loop `x`
beyond `T₀`, and let `v`, of period one in `t`, be `x` for `s ≤ 0`, with the coefficient field of
the continuation cylinder along `v` bounded by `B_v`. If the coefficient field of `D_u` is
essentially bounded by `B_M`, then for `R ≥ T₀ + 1`, with `w_R = preglueEnd x u v R` of class `C¹`,
the coefficient field of the datum with the continuation neck at `2R` along `w_R` is essentially
bounded by `max B_M (2 (1 + B_v) B_v)`. -/
private theorem memLp_and_ae_norm_floerConformalJetCoeff_preglueEnd_continuation_le
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = fun _ ↦ Je ζ.2)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (realChart positive.cylindricalEndLift ζ) = x ζ.2)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v ζ‖ ≤ Bv)
    {BM : ℝ} (hMae : ∀ᵐ z ∂volume.restrict (univ : Set (ℝ × ℝ)),
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u z‖ ≤
        BM)
    (hR : T₀ + 1 ≤ R) (hw : ContDiff ℝ 1 (preglueEnd x u v R)) :
    MemLp (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd x u v R)) ∞ (volume.restrict (univ : Set (ℝ × ℝ))) ∧
    ∀ᵐ z ∂volume.restrict (univ : Set (ℝ × ℝ)),
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd x u v R) z‖ ≤ max BM (2 * ((1 + Bv) * Bv)) := by
  -- The rotated field of the continuation cylinder is bounded by `(1 + B_v) B_v`.
  have hNB (ζ : ℝ × ℝ) : ‖(endRotation (Je ζ.2) ζ.2).comp
      (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (continuationHomotopy G H) v ζ)‖ ≤ (1 + Bv) * Bv := by
    have hBv : 0 ≤ Bv := (norm_nonneg _).trans (hvB 0)
    have hJb : ‖(Je ζ.2).toLinearMap.toContinuousLinearMap‖ ≤ Bv :=
      (norm_le_norm_firstOrderJetCoeff_left _ _).trans (ω.floerJetCoeff_def _ _ _ v ζ ▸ hvB ζ)
    refine (opNorm_comp_le _ _).trans (mul_le_mul ?_ (hvB ζ) (norm_nonneg _) (by positivity))
    rw [endRotation_def]
    exact ((Je ζ.2).norm_rotation_le (Real.cos_sq_add_sin_sq _)).trans (by linarith)
  have hK (w : ℂ) := contDiff_uncurry_continuationPerturbation (p := positive) hG hH hGs hHs
    (2 * R) w
  have hc := ω.continuousOn_floerConformalJetCoeff isWeight_cylindricalWeight
    (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ hJ.contDiffAt)
    (fun _ _ ↦ (hK 1).contDiffAt) (fun _ _ ↦ (hK Complex.I).contDiffAt) hw.contDiffOn
  refine (fun hB ↦ ⟨memLp_top_of_bound (hc.aestronglyMeasurable MeasurableSet.univ) _ hB, hB⟩) ?_
  filter_upwards [hMae] with z hMz
  -- Below the height `R` the field is that of `D_u`; beyond it, read in the end lift, it is the
  -- rotated field of the continuation cylinder.
  rcases lt_or_ge (endLiftCoord z).1 R with h | h
  · rw [floerConformalJetCoeff_continuationPerturbation_preglueEnd_eq ω (by linarith) hux hvx hR
      (by linarith)]
    exact le_max_of_le_left hMz
  · have hz : Complex.equivRealProdCLM.symm z ≠ 0 := fun h₀ ↦ by
      rw [endLiftCoord_apply, h₀, endCoord_zero, Complex.zero_re] at h
      linarith
    have hζ : (endBandCoord z).1 = (endLiftCoord z).1 := by rw [endBandCoord_apply]
    rw [← realChart_positive_endBandCoord hz]
    refine (endLiftBandChart.norm_le_two_mul_norm_comp_transferCoeff_one
      (one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight (by linarith)) _).trans ?_
    rw [floerConformalJetCoeff_continuationPerturbation_preglueEnd_comp_transferCoeff ω hG hH hGs
      hHs hT₀ hJeq hvp hux hvx hR (by linarith)
      ((hw.differentiable one_ne_zero) _)]
    exact le_max_of_le_right (by linarith [hNB ((endBandCoord z).1 - 2 * R, (endBandCoord z).2)])

/-- **The linearized operator along the pre-glued plane with a continuation neck is glued.** Under
the hypotheses of
`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_continuation`, without its
Fredholm assumptions, let `N` be the coefficient field of the continuation cylinder from `G` to `H`
along `v` followed by the rotation `cos (2π t) + sin (2π t) J_e(t)` of the end lift
(`TauCeti.Floer.PSSPlane.endRotation`). Then `N` is essentially bounded, the coefficient field of
`D_u` read in the end lift as `s → ∞` and `N` as `s → -∞` both converge uniformly to the field
`N(-T₀ - 2, ·)`, and there is a bound `B` such that for every large `R` the coefficient field of
the datum with the continuation neck at `2R` along `w_R = preglueEnd x u v R` is essentially
bounded by `B`, equals that of `D_u` below the height `R`, and, read in the end lift, equals the
translate `N(s - 2R, t)` beyond it: the hypotheses of the linear gluing theorems at the end of the
plane, with no error term. -/
theorem exists_eventually_floerConformalJetCoeff_preglueEnd_continuation_glued
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJe : ContDiff ℝ 1 fun t ↦ (Je t).toLinearMap.toContinuousLinearMap) (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = fun _ ↦ Je ζ.2)
    (hu : ContDiff ℝ 1 u)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (realChart positive.cylindricalEndLift ζ) = x ζ.2)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ)))) :
    MemLp (fun ζ : ℝ × ℝ ↦ (endRotation (Je ζ.2) ζ.2).comp
        (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy G H) v ζ)) ∞ stripMeasure ∧
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (realChart positive.cylindricalEndLift (s, t))).comp
          (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      (fun t ↦ (endRotation (Je t) t).comp
        (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy G H) v (-T₀ - 2, t))) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (Function.curry fun ζ ↦ (endRotation (Je ζ.2) ζ.2).comp
        (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy G H) v ζ))
      (fun t ↦ (endRotation (Je t) t).comp
        (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy G H) v (-T₀ - 2, t))) atBot (Icc 0 1) ∧
    ∃ B, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd x u v R)) ∞ (volume.restrict (univ : Set (ℝ × ℝ))) ∧
      (∀ᵐ z ∂volume.restrict (univ : Set (ℝ × ℝ)),
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd x u v R) z‖ ≤ B) ∧
      (∀ z : ℝ × ℝ, (endLiftCoord z).1 < R →
        ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd x u v R) z =
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I)
            u z) ∧
      ∀ ζ : ℝ × ℝ, R ≤ ζ.1 →
        (ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd x u v R) (realChart positive.cylindricalEndLift ζ)).comp
              (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) =
          (endRotation (Je ζ.2) ζ.2).comp
            (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
              (continuationHomotopy G H) v (ζ.1 - 2 * R, ζ.2)) := by
  -- The loop `x = v(0, ·)` is `C¹` and of period one, so the pre-glued planes are `C¹`.
  have hxv : x = fun t ↦ v (0, t) := funext fun t ↦ (hvx (0, t) le_rfl).symm
  have hw (R : ℝ) (hR : T₀ + 1 ≤ R) : ContDiff ℝ 1 (preglueEnd x u v R) :=
    contDiff_preglueEnd (hxv ▸ hv.comp (contDiff_prodMk_right 0)) (hxv ▸ hvp 0) hu hv hvp
      (by linarith)
  obtain ⟨hRot, -, hFv⟩ :=
    memLp_endRotation_and_floerJetCoeff_continuationHomotopy ω hGs hHs hJe hv hvB
  have hchart (R : ℝ) (hR : T₀ + 1 ≤ R) (ζ : ℝ × ℝ) (hζ : T₀ < ζ.1) :=
    floerConformalJetCoeff_continuationPerturbation_preglueEnd_comp_transferCoeff ω hG hH hGs hHs
      hT₀ hJeq hvp hux hvx hR hζ ((hw R hR).differentiable one_ne_zero _)
  -- Read in the end lift, the coefficient field of `D_u` between `T₀` and `2R` is that of the
  -- continuation cylinder at `s - 2R`, for every `R ≥ T₀ + 1`.
  have hMN (R : ℝ) (hR : T₀ + 1 ≤ R) (ζ : ℝ × ℝ) (hζ : T₀ < ζ.1) (hζR : ζ.1 < 2 * R) :
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (realChart positive.cylindricalEndLift ζ)).comp
          (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) =
        (endRotation (Je ζ.2) ζ.2).comp
          (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (continuationHomotopy G H) v (ζ.1 - 2 * R, ζ.2)) := by
    rw [← floerConformalJetCoeff_continuationPerturbation_preglueEnd_eq ω (by linarith) hux hvx hR
      (by rwa [endLiftCoord_apply, re_endCoord_realChart_cylindricalEndLift])]
    exact hchart R hR ζ hζ
  -- Both fields are eventually the stationary end field `N(-T₀ - 2, t)`.
  obtain ⟨hMG, hNG⟩ := tendstoUniformlyOn_of_eq_translate
    (M := fun ζ ↦ (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u
      (realChart positive.cylindricalEndLift ζ)).comp
        (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ))
    (N := fun ζ ↦ (endRotation (Je ζ.2) ζ.2).comp
      (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (continuationHomotopy G H) v ζ)) (by linarith) hMN
  obtain ⟨BM, hMae⟩ : ∃ BM, ∀ᵐ z ∂volume.restrict (univ : Set (ℝ × ℝ)),
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u z‖ ≤
        BM :=
    ⟨_, ae_le_lpNorm_exponent_top hM⟩
  refine ⟨hRot.clm_comp ∞ hFv, hMG, hNG, max BM (2 * ((1 + Bv) * Bv)), ?_⟩
  filter_upwards [eventually_ge_atTop (T₀ + 1)] with R hR
  obtain ⟨hM', hM'B⟩ := memLp_and_ae_norm_floerConformalJetCoeff_preglueEnd_continuation_le ω hG
    hH hGs hHs hJ hT₀ hJeq hux hvp hvx hvB hMae hR (hw R hR)
  exact ⟨hM', hM'B, fun z h ↦
    floerConformalJetCoeff_continuationPerturbation_preglueEnd_eq ω (by linarith) hux hvx hR
      (by linarith), fun ζ hζ ↦ hchart R hR ζ (by linarith)⟩

/-- **Index additivity for a continuation cylinder glued into the end of a PSS plane.** Let `G`
and `H` be period-one, jointly `C²` Hamiltonians. Let `J` be a `C¹` family of almost complex
structures on the positive PSS plane which beyond the height `T₀ ≥ 2` of the end lift
`φ(s, t) = exp (2π (s + i t))` is a `C¹` loop `J_e(t)` not depending on the target point. Let `u`
be a `C¹` map of the plane with `u ∘ φ = x` beyond the height `T₀`, for a loop `x`, and `v` a `C¹`
map of the cylinder, of period one in `t`, with `v = x` for `s ≤ 0`, along which the coefficient
field of the continuation cylinder from `G` to `H` with the structures `J_e(t)` is bounded. If the
realization `D_u : W^{1,2}(ℂ) → L²(ℂ)` of the linearized operator of the perturbation of the plane
given by `G`, whose coefficients are essentially bounded, and the realization
`D_v : W^{1,2}(ℝ × S¹) → L²` of the linearized operator of the continuation cylinder are Fredholm,
then for every large `R` the realization of the linearized operator of the datum with the
continuation neck at `2R` (`TauCeti.Floer.PSSPlane.continuationPerturbation`) along the pre-glued
plane `preglueEnd x u v R` is Fredholm, of index `ind D_u + ind D_v`. -/
theorem eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_continuation
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJe : ContDiff ℝ 1 fun t ↦ (Je t).toLinearMap.toContinuousLinearMap) (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = fun _ ↦ Je ζ.2)
    (hu : ContDiff ℝ 1 u)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (realChart positive.cylindricalEndLift ζ) = x ζ.2)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    (hDu : (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I)
      u).IsFredholm)
    (hDv : (ω.floerSobolevOperator 2 (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v).IsFredholm) :
    ∀ᶠ R in atTop,
      (ω.floerConformalSobolevOperator univ cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd x u v R)).IsFredholm ∧
        (ω.floerConformalSobolevOperator univ cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd x u v R)).index =
          (ω.floerConformalSobolevOperator univ cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I)
            u).index +
          (ω.floerSobolevOperator 2 (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (continuationHomotopy G H) v).index := by
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    exists_eventually_floerConformalJetCoeff_preglueEnd_continuation_glued ω hG hH hGs hHs hJ hJe
      hT₀ hJeq hu hux hv hvp hvx hvB hM
  obtain ⟨hRot, hRot', hFv⟩ :=
    memLp_endRotation_and_floerJetCoeff_continuationHomotopy ω hGs hHs hJe hv hvB
  rw [floerConformalSobolevOperator_def] at hDu
  rw [floerSobolevOperator_def] at hDv
  -- The rotation of the end lift is invertible, so rotating `D_v` keeps it Fredholm of the same
  -- index.
  obtain ⟨hDv', hindv⟩ := isFredholm_and_index_jetOperator_endRotation_comp hRot hRot' hFv hDv
  -- The index additivity of the linear gluing at the end of the plane, with no error term.
  obtain ⟨δ, hδ, R₀, hglue⟩ :=
    exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq hM hN hMG hNG hDu hDv' B
  filter_upwards [hglued, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  obtain ⟨hF, hind⟩ := hglue R hR _ hM' hM'B
    (.of_forall fun z hzR ↦ by
      rw [hcore z hzR, sub_self, norm_zero]
      exact hδ.le)
    (.of_forall fun ζ hζR ↦ by
      rw [hend ζ hζR, sub_self, norm_zero]
      exact hδ.le)
  rw [hindv] at hind
  simp only [floerConformalSobolevOperator_def, floerSobolevOperator_def]
  exact ⟨hF, hind⟩

end TauCeti.Floer.PSSPlane
