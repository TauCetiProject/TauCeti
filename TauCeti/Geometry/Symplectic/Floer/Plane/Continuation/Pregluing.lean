/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Continuation
public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Linearization

/-!
# Uniformly bounded right inverses along a PSS plane glued to a continuation cylinder

PSS planes for two Hamiltonians `G` and `H` at the end are compared through the planes with a
continuation neck (`TauCeti.Floer.PSSPlane.continuationPerturbation`): the perturbation of the
plane given by `G` below the height `L` of the end lift `φ(s, t) = exp (2π (s + i t))` and by `H`
beyond it. As the neck moves out to `2R`, `R → ∞`, these planes break into a PSS plane `u` of `G`
and a continuation cylinder `v` from `G` to `H`, a solution of the Floer equation of the datum
`C(s, t) dt` of the continuation homotopy `C = TauCeti.Floer.continuationHomotopy G H`, meeting at
an orbit `x` of `G`. Gluing them back starts from the pre-glued plane
`w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R`, which is `u` up to the height `R - 1` of the end
and the translate `v(s - 2R, t)` beyond `R + 1`. The Newton iteration that corrects `w_R` to a
solution of the Floer equation of the datum with its neck at `2R` needs right inverses of the
linearized operator along `w_R` whose norms do not depend on `R`. This file supplies them, in the
namespace `TauCeti.Floer.PSSPlane`, on a symplectic vector space target.

* **The datum with its neck at `2R` is glued.** Below the height `2R` it is the perturbation of
  the plane given by `G` (`TauCeti.Floer.PSSPlane.continuationPerturbation_of_le`). At each point it
  is the perturbation of the plane given by the continuation homotopy frozen at the height of that
  point (`TauCeti.Floer.PSSPlane.continuationPerturbation_eq_perturbation`), so read in the end
  lift its coefficient field on conformal jets is the rotation of `J_e(t)` composed with the
  coefficient field on jets of the translated cylinder datum `C(s - 2R, t) dt`, up to the Floer
  operator of that datum
  (`TauCeti.SymplecticForm.norm_floerConformalJetCoeff_endLift_comp_transferCoeff_sub_le`, whose
  Floer operator and coefficient field at a point only see the datum there). These are the
  hypotheses of the gluing estimate for data moving with the neck
  (`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_translate` in the
  namespace `TauCeti.Floer.PSSPlane`), with `C` as the `s`-dependent cylinder Hamiltonian, equal
  to `G` for `s ≤ 0` (`TauCeti.Floer.continuationHomotopy_of_nonpos`).
* **Uniformly bounded right inverses.** If `D_u : W^{1,2}(ℂ) → L²(ℂ)`, for the perturbation of
  the plane given by `G` and the cylindrical weight of the plane, and the linearized operator
  `D_v : W^{1,2}(ℝ × S¹) → L²` of the continuation datum along `v` have bounded right inverses,
  then for every large `R` so does the linearized operator `D_{w_R}` of the datum with its neck at
  `2R` along `w_R`, with a bound independent of `R`
  (`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_continuation`).
  The same holds on `W^{1,p}`, `2 ≤ p < ∞`, for the realizations into `Lᵖ(ℂ, ρ ds dt)`
  (`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_continuation`); for
  `p > 2` these are the right inverses that the Newton iteration of gluing takes as its
  hypothesis. Both are instances of the right inverses for glued coefficient fields
  (`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_of_glued` and
  `exists_eventually_exists_rightInverse_floerConformalW1pOperator_of_glued`, in the namespace
  `TauCeti.Floer.PSSPlane`).

Unlike the index additivity of
`TauCeti.Geometry.Symplectic.Floer.Plane.Continuation.Index`, which takes `u ∘ φ` and `v` equal to
a common loop near the neck and structures `J_e(t)` independent of the target point, here `u` and
`v` are solutions converging to the orbit `x` exponentially in `C¹`, and `J_e(t)` may depend on the
target point. This is the plane counterpart of the continuation necks on the ends of a pair of
pants, `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Pregluing`.

The end lift is that of the positive plane. For the negative plane given by a Hamiltonian `H`,
whose datum read in this end lift is the datum of the positive plane for `-H(-t)`
(`TauCeti.Floer.PSSPlane.perturbation_negative`), the results apply to that reversed Hamiltonian.

## Main results

* `norm_floerConformalJetCoeff_continuationPerturbation_comp_transferCoeff_sub_le`, in the namespace
  `TauCeti.Floer.PSSPlane`: read in the end lift, the coefficient field of the datum with the
  continuation neck at `2R` is the rotated coefficient field of the translated continuation datum,
  up to its Floer operator.
* `exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_continuation_glued_of_solution`,
  in the namespace `TauCeti.Floer.PSSPlane`: along a PSS plane glued to a continuation cylinder,
  the coefficient field of the datum with the continuation neck at `2R` is glued.
* `exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_continuation`,
  in the namespace `TauCeti.Floer.PSSPlane`: uniformly bounded right inverses on `W^{1,2}` along a
  PSS plane glued to a continuation cylinder.
* `exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_continuation`, in
  the namespace `TauCeti.Floer.PSSPlane`: the same on `W^{1,p}`, `2 ≤ p < ∞`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  PSS maps and their compatibility with continuation.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing continuation cylinders to the ends of punctured spheres.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
-/

public section

noncomputable section

open Set Function Filter Topology MeasureTheory
open TauCeti.Complex (realChart)
open scoped ENNReal

namespace TauCeti.Floer.PSSPlane

open SymplecticForm ContinuousLinearMap
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G H : ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V}

/-- **The datum with a continuation neck read in the end lift.** Let `G`, `H` be period-one,
jointly `C²` Hamiltonians, and let the structures at `φ(ζ)`, for the end lift `φ` and `ζ.1 ≥ 2`,
be `J_e(ζ.2)`. Then at `φ(ζ)` the coefficient field on conformal jets of the datum with the
continuation neck at `2R` along a map `f` differentiable there, composed with the jet coefficient
of the transfer, differs from the rotation of `J_e(t, f)` composed with the coefficient field on
jets of the translated continuation datum `C(s - 2R, t) dt` along `f ∘ φ` by at most
`(1 + ‖J_e‖)² ‖dJ_e‖` times the Floer operator of that datum. -/
theorem norm_floerConformalJetCoeff_continuationPerturbation_comp_transferCoeff_sub_le
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H)) (R : ℝ) {f : ℝ × ℝ → V}
    {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1) (hJ : J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hf : DifferentiableAt ℝ f (realChart positive.cylindricalEndLift ζ)) :
    ‖(ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I) f
          (realChart positive.cylindricalEndLift ζ)).comp
            (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
        (endRotation (Je ζ.2 (f (realChart positive.cylindricalEndLift ζ))) ζ.2).comp
          (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ continuationHomotopy G H (p.1 - 2 * R, p.2))
            (f ∘ realChart positive.cylindricalEndLift) ζ)‖ ≤
      (1 + ‖(Je ζ.2
        (f (realChart positive.cylindricalEndLift ζ))).toLinearMap.toContinuousLinearMap‖) ^ 2 *
        ‖fderiv ℝ (fun y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap)
          (f (realChart positive.cylindricalEndLift ζ))‖ *
        ‖ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ continuationHomotopy G H (p.1 - 2 * R, p.2))
          (f ∘ realChart positive.cylindricalEndLift) ζ‖ := by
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
  -- At `ζ` the cylinder datum frozen at the height `ζ.1` is the translated continuation datum.
  rw [ω.floerJetCoeff_congr_data _ (Kt' := fun p ↦ Hf p.2) rfl rfl rfl,
    ω.floerOperator_congr_data _ (Kt' := fun p ↦ Hf p.2) rfl rfl rfl]
  exact ω.norm_floerConformalJetCoeff_endLift_comp_transferCoeff_sub_le hHf hHfs hζ hJ hf

/-- **The linearized operator along a PSS plane glued to a continuation cylinder is glued.** Let
`G`, `H` be period-one, jointly `C²` Hamiltonians, and let `J` be `C¹` structures on the positive
PSS plane which beyond the height `T₀ ≥ 2` of the end lift `φ` are a `C¹` family `J_e(t)`. Let `u`
be a `C¹` map of the plane solving beyond `T₀` the Floer equation of the perturbation given by
`G`, with an essentially bounded coefficient field `M`, let `v` be a `C¹` continuation cylinder
from `G` to `H` for the structures `J_e(t)`, of period one in `t`, with bounded coefficients, and
let `u ∘ φ` and `v` converge to an orbit `x` of `G` in `C¹` at an exponential rate as `s → ∞` and
`s → -∞`. Then the coefficient fields of `D_u` and of the rotated operator `N` of `D_v` are
essentially bounded and converge to the same field along the end, and the coefficient field of the
datum with the continuation neck at `2R` along `w_R = preglueEnd x u v R` is glued from them, as
in `exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_translate`. -/
theorem
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_continuation_glued_of_solution
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (G t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart positive.cylindricalEndLift ζ) (u (realChart positive.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (realChart positive.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (G t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (G t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    :
    MemLp (fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy G H) v ζ)) ∞ stripMeasure ∧
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (realChart positive.cylindricalEndLift (s, t))).comp
          (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      (fun t ↦ (endRotation (Je t (x t)) t).comp (stationaryJetCoeff (fun t ↦ Je t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (G t)) (x t)) (0, t))) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (Function.curry fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy G H) v ζ))
      (fun t ↦ (endRotation (Je t (x t)) t).comp (stationaryJetCoeff (fun t ↦ Je t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (G t)) (x t)) (0, t))) atBot (Icc 0 1) ∧
    ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd x u v R)) ∞ (volume.restrict (univ : Set (ℝ × ℝ))) ∧
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd x u v R) z‖ ≤ B) ∧
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), (endLiftCoord z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd x u v R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u
            z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd x u v R) (realChart positive.cylindricalEndLift ζ)).comp
              (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endRotation (Je ζ.2 (v (ζ.1 - 2 * R, ζ.2))) ζ.2).comp
            (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (continuationHomotopy G H) v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ) := by
  refine exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_translate ω hG hGs
    hJe hJ hT₀ hJeq
    (fun R ↦ contDiff_uncurry_continuationPerturbation (p := positive) hG hH hGs hHs (2 * R) 1)
    (fun R ↦ contDiff_uncurry_continuationPerturbation (p := positive) hG hH hGs hHs (2 * R)
      Complex.I) (fun R z hz ↦ ?_) (contDiff_uncurry_continuationHomotopy hGs hHs)
    (fun p hp ↦ funext fun y ↦ continuationHomotopy_of_nonpos hp y)
    (fun R f ζ hζ hf ↦
      norm_floerConformalJetCoeff_continuationPerturbation_comp_transferCoeff_sub_le ω hG hH hGs hHs
        R (hT₀.trans hζ) (hJeq ζ hζ) hf)
    hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  -- Below the height `2R` the datum with its neck at `2R` is the perturbation given by `G`.
  have hσ : positive.endSign * (positive.endCoord (Complex.equivRealProdCLM.symm z)).re ≤
      2 * R := by
    rw [endSign_positive, one_mul]
    exact (by simpa only [endLiftCoord_apply] using hz.le)
  exact ⟨funext fun y ↦ by rw [continuationPerturbation_of_le hσ],
    funext fun y ↦ by rw [continuationPerturbation_of_le hσ]⟩

/-- **Uniformly bounded right inverses along a PSS plane glued to a continuation cylinder.** Let
`G`, `H` be period-one, jointly `C²` Hamiltonians, and let `J` be `C¹` structures on the positive
PSS plane which beyond the height `T₀ ≥ 2` of the end lift `φ(s, t) = exp (2π (s + i t))` are a
`C¹` family `J_e(t)`. Let `x` be a one-periodic orbit of `G`, let `u` be a `C¹` map of the plane
which beyond the height `T₀` solves the Floer equation of the perturbation of the plane given by
`G`, and let `v` be a `C¹` continuation cylinder from `G` to `H`, a solution of the Floer equation
of `C(s, t) dt` for the continuation homotopy `C` and the structures `J_e(t)`, of period one in
`t`, with bounded coefficients. Suppose that `u ∘ φ` converges to `x` in `C¹` at the exponential
rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`. If the linearized operators
`D_u : W^{1,2}(ℂ) → L²(ℂ)` of the cylindrical weight of the plane, for the perturbation given by
`G` and with an essentially bounded coefficient field, and `D_v : W^{1,2}(ℝ × S¹) → L²` of the
continuation datum have bounded right inverses, then there is a constant `C₁` such that for every
large gluing parameter `R` the linearized operator of the datum with the continuation neck at `2R`
(`TauCeti.Floer.PSSPlane.continuationPerturbation`) along the pre-glued plane
`w_R = preglueEnd x u v R` has a right inverse of norm at most `C₁`. -/
theorem exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_continuation
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (G t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart positive.cylindricalEndLift ζ) (u (realChart positive.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (realChart positive.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (G t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (G t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    {Qu : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
        ConformalSobolev.H1 V univ cylindricalWeight,
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨-, hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_continuation_glued_of_solution
      ω hG hH hGs hHs hJe hJ hT₀ hJeq hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  exact exists_eventually_exists_rightInverse_floerConformalSobolevOperator_of_glued ω hJe
    (contDiff_uncurry_continuationHomotopy hGs hHs) hv hvB hM hMG hNG hglued hQu hQv

/-- **Uniformly bounded right inverses on `W^{1,p}` along a PSS plane glued to a continuation
cylinder.** Let `2 ≤ p < ∞`. Under the hypotheses on the data of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_continuation`, if
the linearized operators `D_u : W^{1,p}(ℂ) → Lᵖ(ℂ, ρ ds dt)` of the cylindrical metric of the
plane, for the perturbation given by `G`, and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` of the continuation
datum have bounded right inverses, then there is a constant `C₁` such that for every large gluing
parameter `R` the linearized operator `W^{1,p}(ℂ) → Lᵖ(ℂ, ρ ds dt)` of the datum with the
continuation neck at `2R` along the pre-glued plane `w_R = preglueEnd x u v R` has a right inverse
of norm at most `C₁`. For `p > 2` these are the right inverses that the Newton iteration of gluing
takes as its hypothesis. -/
theorem exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_continuation
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (G t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart positive.cylindricalEndLift ζ) (u (realChart positive.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (realChart positive.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (G t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (G t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {Qu : Lp V p (ConformalSobolev.areaMeasure univ cylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V univ cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V p (ConformalSobolev.areaMeasure univ cylindricalWeight) →L[ℝ]
        ConformalSobolev.W1p V univ cylindricalWeight p,
      (ω.floerConformalW1pOperator univ cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨-, hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_continuation_glued_of_solution
      ω hG hH hGs hHs hJe hJ hT₀ hJeq hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  exact exists_eventually_exists_rightInverse_floerConformalW1pOperator_of_glued ω hJe
    (contDiff_uncurry_continuationHomotopy hGs hHs) hv hvB hM hMG hNG hglued hp hpt hQu hQv

end TauCeti.Floer.PSSPlane
