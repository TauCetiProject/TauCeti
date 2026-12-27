/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Coefficient
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p.Convergence
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous

/-!
# The linearized operator along the pre-glued PSS plane

Let `u` be a map of the positive PSS plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, whose end,
read in the end lift `φ(s, t) = exp (2π (s + i t))`, converges exponentially to a one-periodic orbit
`x` of a Hamiltonian `H`, and let `v` be a Floer cylinder breaking off that end at `x`. Gluing the
broken plane `(u, v)` starts from the pre-glued plane
`w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R`, which is `u` up to the height `R - 1` of the end
and the translate `v(s - 2R, t)` beyond `R + 1`. The Newton iteration that corrects `w_R` to a
solution needs a right inverse of the linearized operator `D_{w_R} : W^{1,2}(ℂ) → L²(ℂ)` of the
cylindrical weight of the plane (`TauCeti.SymplecticForm.floerConformalSobolevOperator`) whose norm
does not depend on `R`.

This file proves that if `D_u` and the linearized operator `D_v : W^{1,2}(ℝ × S¹) → L²` of the end
datum `H(t) dt` along `v` (`TauCeti.SymplecticForm.floerSobolevOperator`) have bounded right
inverses, as they do for regular `u` and `v`, then so does `D_{w_R}` for every large `R`, with a
bound independent of `R` (in the namespace `TauCeti.Floer.PSSPlane`,
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`).
This is the linear gluing estimate at the end of a plane,
`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`, applied to the
coefficient fields of these operators, whose hypotheses are checked in
`TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Coefficient`
(`TauCeti.Floer.PSSPlane.exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`).
The rotated operator of `D_v` has the right inverse of `D_v` preceded by multiplication by the
inverse rotation.

The estimate is proved once for any family of data `(J, K'_s(R), K'_t(R))` and maps `w_R` whose
coefficient fields are glued from those of `D_u` and of the rotated operator of `D_v`, for any
jointly `C²` cylinder Hamiltonian `H_{(s, t)}` (in the namespace `TauCeti.Floer.PSSPlane`,
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_of_glued`); the pre-glued
plane is an instance, and so is the plane with a continuation neck moving out with `R`
(`TauCeti.Geometry.Symplectic.Floer.Plane.Continuation.Pregluing`).

**On `W^{1,p}`.** The Newton iteration itself runs on `W^{1,p}(ℂ)`, `p > 2`, of the cylindrical
metric `ρ |dw|²`, where `D_{w_R}` is realized into `Lᵖ(ℂ, ρ ds dt)`
(`TauCeti.SymplecticForm.floerConformalW1pOperator`). The same conclusion holds there, for every
`2 ≤ p < ∞`: if `D_u : W^{1,p}(ℂ) → Lᵖ(ℂ, ρ ds dt)` and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded
right inverses, then so does `D_{w_R}` for every large `R`, with a bound independent of `R` (in the
namespace `TauCeti.Floer.PSSPlane`,
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd`, and for glued
coefficient fields `exists_eventually_exists_rightInverse_floerConformalW1pOperator_of_glued`).
These are the right inverses taken as a hypothesis by the gluing theorem of
`TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Gluing`. The proof applies the linear gluing
estimate on `W^{1,p}`,
`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_jetOperator_endGluing_w1p`, to the
same coefficient fields. Its ends are compared through the `W^{1,p}` jet coefficient of the
transfer, which is `(r √ρ)^(2/p - 1)` times the jet coefficient of the transfer
(`TauCeti.ConformalBandChart.areaTransferCoeff_def`). Far out on the end this factor tends to
`k = (2π)^(2/p - 1)`, since `r √ρ` tends to `2π`
(`TauCeti.Floer.PSSPlane.tendsto_endLiftBandChart_scale_mul_sqrt_cylindricalWeight`). So the
comparison on `W^{1,2}` gives the comparison on `W^{1,p}` with `k` times the rotated operator of
`D_v` (`TauCeti.ConformalBandChart.exists_pos_smul_glued_areaTransferCoeff`), which has the right
inverse of `D_v` preceded by multiplication by `k⁻¹` times the inverse rotation.

The end lift `φ` is that of the positive plane. For the negative plane given by a Hamiltonian
`H`, whose datum read in `φ` is the datum of the positive plane for `-H(-t)`
(`TauCeti.Floer.PSSPlane.perturbation_negative`), the results apply to that reversed Hamiltonian.
The target is a symplectic vector space. The index and the kernel of `D_{w_R}` are treated in
`TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Kernel`.

This is the plane counterpart of the pre-gluing estimates along a pair of pants pre-glued at an end,
in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Linearization` (in the namespace
`TauCeti.SymplecticForm`,
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`), adapted to the
end lift of the plane.

## Main results

* `exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`, in the namespace
  `TauCeti.Floer.PSSPlane`: for every large `R` the linearized operator along the pre-glued plane
  has a right inverse of norm at most a constant independent of `R`.
* `exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd`, in the namespace
  `TauCeti.Floer.PSSPlane`: the same uniformly bounded right inverses on `W^{1,p}`, `2 ≤ p < ∞`.
* `exists_eventually_exists_rightInverse_floerConformalSobolevOperator_of_glued` and
  `exists_eventually_exists_rightInverse_floerConformalW1pOperator_of_glued`, in the namespace
  `TauCeti.Floer.PSSPlane`: both for any glued coefficient field.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
-/

public section

noncomputable section

open Set Function Filter Topology MeasureTheory Real
open TauCeti.Complex (realChart)
open scoped ENNReal NNReal

/-! ### Uniformly bounded right inverses along the pre-glued plane -/

namespace TauCeti.Floer.PSSPlane

open SymplecticForm ContinuousLinearMap
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Uniformly bounded right inverses for a glued coefficient field.** Let `v` be a `C¹` map of
the cylinder along which the coefficient field `F_v` on jets of the Floer data
`(J_e(t), 0, H_{(s, t)})` is bounded, for a jointly `C²` Hamiltonian `H_{(s, t)}`, and let
`N = P ∘ F_v` for the rotation `P` of `J_e(t, v)` (`TauCeti.Floer.PSSPlane.endRotation`). Let the
coefficient field `M` of the data `(J, K_s, K_t)` along `u` on the plane be essentially bounded,
and suppose that, read in the end lift, `M` converges as `s → ∞` and `N` as `s → -∞`, uniformly in
`t ∈ [0, 1]`, to the same field. Let `(J, K'_s(R), K'_t(R))` and `w_R` be families of data and maps
whose coefficient fields are glued from `M` and `N` at the end, as
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_translate` provides: for
every `δ > 0` and every large `R`, essentially bounded by a common `B`, within `δ` of `M` below the
height `R`, and, read in the end lift, within `δ` of `N(s - 2R, t)` beyond it. If the linearized
operators `D_u : W^{1,2}(ℂ) → L²(ℂ)` of the cylindrical weight and
`D_v : W^{1,2}(ℝ × S¹) → L²` have bounded right inverses, then there is a constant `C₁` such that
for every large `R` the linearized operator of `(J, K'_s(R), K'_t(R))` along `w_R` has a right
inverse of norm at most `C₁`. -/
theorem exists_eventually_exists_rightInverse_floerConformalSobolevOperator_of_glued
    (ω : SymplecticForm V) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv)) {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    {G : ℝ → V × V × V →L[ℝ] V}
    (hMG : TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (realChart positive.cylindricalEndLift (s, t))).comp
          (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)) G atBot (Icc 0 1))
    {Ks' Kt' : ℝ → ℝ × ℝ → V → ℝ} {w : ℝ → ℝ × ℝ → V}
    (hglued : ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))) ∧
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z‖ ≤ B) ∧
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), (endLiftCoord z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)
            (realChart positive.cylindricalEndLift ζ)).comp
              (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endRotation (Je ζ.2 (v (ζ.1 - 2 * R, ζ.2))) ζ.2).comp
            (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) Hv v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ))
    {Qu : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
        ConformalSobolev.H1 V univ cylindricalWeight,
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨B, hglued⟩ := hglued
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endRotation_and_floerJetCoeff ω hHv hJe hv hvB
  -- The linear gluing estimate, with the right inverse of `D_v` after the inverse rotation.
  obtain ⟨δ, hδ, R₀, Cg, hglue⟩ := exists_forall_ge_exists_rightInverse_jetOperator_endGluing
    hM (hRot.clm_comp ∞ hFv) hMG hNG (Q₁ := Qu)
    (by rwa [floerConformalSobolevOperator_def] at hQu)
    (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
      (.of_forall fun _ ↦ endRotation_comp_endRotation_neg _ _)
      (by rwa [floerSobolevOperator_def] at hQv)) B
  refine ⟨Cg, ?_⟩
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  obtain ⟨Q, hQ, hQn⟩ := hglue R hR _ hM' hM'B hcore hend
  exact ⟨Q, by rwa [floerConformalSobolevOperator_def], hQn⟩

/-- **Uniformly bounded right inverses along the pre-glued plane.** Let `H` be a jointly `C²`
Hamiltonian of period one, and let `J` be `C¹` structures on the positive PSS plane which beyond the
height `T₀ ≥ 2` of the end lift `φ(s, t) = exp (2π (s + i t))` are a `C¹` family `J_e(t)`. Let `x`
be a one-periodic orbit of `H`, let `u` be a `C¹` map of the plane which beyond the height `T₀`
solves the Floer equation of the perturbation of the plane, and let `v` be a `C¹` Floer cylinder for
`J_e(t)` and `H(t) dt`, of period one in `t`, with bounded coefficients. Suppose that `u ∘ φ`
converges to `x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`. If the
linearized operators `D_u : W^{1,2}(ℂ) → L²(ℂ)` of the cylindrical weight of the plane, with an
essentially bounded coefficient field, and `D_v : W^{1,2}(ℝ × S¹) → L²` have bounded right inverses,
then there is a constant `C₁` such that for every large gluing parameter `R` the linearized operator
along the pre-glued plane `w_R = preglueEnd x u v R` has a right inverse of norm at most `C₁`.

For the negative plane given by a Hamiltonian `H`, whose datum read in the end lift of the positive
plane is that of the positive plane for `-H(-t)`, this applies to that reversed Hamiltonian. -/
theorem exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart positive.cylindricalEndLift ζ) (u (realChart positive.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart positive.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    {Qu : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
        ConformalSobolev.H1 V univ cylindricalWeight,
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueEnd x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨-, hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH hHs hJe hJ hT₀ hJeq
      hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  exact exists_eventually_exists_rightInverse_floerConformalSobolevOperator_of_glued ω hJe
    (Hv := fun p ↦ H p.2) (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)) hv
    hvB hM hMG hNG hglued hQu hQv

/-! ### Uniformly bounded right inverses on `W^{1,p}` -/

section W1p

variable {p : ℝ≥0∞}

/-- The coefficient field of `D_v` on jets, rotated by the end lift
(`TauCeti.Floer.PSSPlane.endRotation`), is bounded by `(1 + B_v) B_v` when that of `D_v` is bounded
by `B_v`. -/
theorem norm_endRotation_comp_floerJetCoeff_le (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    {Je : ℝ → V → AlmostComplexStructure V} {v : ℝ × ℝ → V} {Bv : ℝ} {ζ : ℝ × ℝ}
    (hvB : ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv) :
    ‖(endRotation (Je ζ.2 (v ζ)) ζ.2).comp
      (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        Hv v ζ)‖ ≤ (1 + Bv) * Bv := by
  simpa only [endRotation_def] using
    ω.norm_rotation_comp_floerJetCoeff_le (Real.cos_sq_add_sin_sq _) hvB

/-- **The rotated cylinder operator multiplied by a constant has a right inverse.** If
`D_v : W^{1,p}(ℝ × S¹) → Lᵖ` has a bounded right inverse `Q_v`, then so does the operator whose
coefficient field is `k` times the rotation of `J_e(t, v)` (`TauCeti.Floer.PSSPlane.endRotation`)
composed with that of `D_v`, for `k ≠ 0`: `Q_v` preceded by multiplication by `k⁻¹` times the
inverse rotation. -/
theorem exists_jetOperator_smul_endRotation_comp_floerJetCoeff_comp_eq_id
    [Fact (1 ≤ p)] (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv) {k : ℝ} (hk : k ≠ 0)
    {Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ Q : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p,
      ((jetOperator p stripMeasure fun ζ ↦ (k • endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.W1p V p).subtypeL).comp Q =
        ContinuousLinearMap.id ℝ _ := by
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endRotation_and_floerJetCoeff ω hHv hJe hv hvB
  exact ⟨_, jetOperator_comp_comp_operatorMultiplication_eq_id (hRot.const_smul k)
    (hRot'.const_smul k⁻¹) hFv (.of_forall fun ζ ↦ by
      rw [Pi.smul_apply, Pi.smul_apply, smul_comp, comp_smul, smul_smul, mul_inv_cancel₀ hk,
        one_smul, endRotation_def, endRotation_def]
      exact (Je _ _).rotation_comp_rotation_neg (Real.cos_sq_add_sin_sq _))
    (by rwa [floerSobolevOperator_def] at hQv)⟩

/-- **Glued coefficient fields on the plane, read through the `W^{1,p}` transfer.** Let `M` be a
coefficient field on the plane and `v` a `C¹` map of the cylinder along which the coefficient field
`F_v` of `D_v` is bounded, and suppose that `M` and the rotated field of `D_v`
(`TauCeti.Floer.PSSPlane.endRotation`) match along the end of the plane when `M` is read through
the jet coefficient of the `W^{1,2}` transfer of the end lift, and that the fields `M'_R` are glued
from them. If `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` has a right inverse, then there is `k > 0` such that
`M` and `k` times the rotated field of `D_v` match in the same way, and the `M'_R` are glued from
them for the area measure, when fields on the plane are read through the `W^{1,p}` jet coefficient
(`TauCeti.ConformalBandChart.exists_pos_smul_glued_areaTransferCoeff`); and the operator of `k`
times the rotated field of `D_v` has a right inverse. -/
theorem exists_pos_smul_glued_areaTransferCoeff_and_rightInverse [Fact (1 ≤ p)]
    (ω : SymplecticForm V) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv)) {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {M : ℝ × ℝ → V × V × V →L[ℝ] V} {G : ℝ → V × V × V →L[ℝ] V}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (realChart positive.cylindricalEndLift (s, t))).comp
        (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)) G atBot (Icc 0 1))
    {M' : ℝ → ℝ × ℝ → V × V × V →L[ℝ] V} {B : ℝ}
    (hglued : ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (M' R) ∞ (volume.restrict (univ : Set (ℝ × ℝ))) ∧
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), ‖M' R z‖ ≤ B) ∧
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), (endLiftCoord z).1 < R →
        ‖M' R z - M z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' R (realChart positive.cylindricalEndLift ζ)).comp
            (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endRotation (Je ζ.2 (v (ζ.1 - 2 * R, ζ.2))) ζ.2).comp
            (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) Hv v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ))
    {Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ k > (0 : ℝ), ∃ G' : ℝ → V × V × V →L[ℝ] V,
      TendstoUniformlyOn (fun s t ↦ (M (realChart positive.cylindricalEndLift (s, t))).comp
        (endLiftBandChart.areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) (s, t))) G'
          atTop (Icc 0 1) ∧
      TendstoUniformlyOn (Function.curry fun ζ ↦ k • (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)) G' atBot (Icc 0 1) ∧
      (∀ δ > 0, ∀ᶠ R in atTop,
        MemLp (M' R) ∞ (ConformalSobolev.areaMeasure univ cylindricalWeight) ∧
        (∀ᵐ z ∂ConformalSobolev.areaMeasure univ cylindricalWeight, ‖M' R z‖ ≤ B) ∧
        (∀ᵐ z ∂ConformalSobolev.areaMeasure univ cylindricalWeight, (endLiftCoord z).1 < R →
          ‖M' R z - M z‖ ≤ δ) ∧
        (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
          ‖(M' R (realChart positive.cylindricalEndLift ζ)).comp
              (endLiftBandChart.areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) ζ) -
            k • (endRotation (Je ζ.2 (v (ζ.1 - 2 * R, ζ.2))) ζ.2).comp
              (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
                (fun _ _ ↦ 0) Hv v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ)) ∧
      ∃ Q : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p,
        ((jetOperator p stripMeasure fun ζ ↦ k • (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
          (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            Hv v ζ)).comp (CylinderSobolev.W1p V p).subtypeL).comp Q =
          ContinuousLinearMap.id ℝ _ := by
  obtain ⟨k, hk, G', hMG', hNG', hglued'⟩ :=
    endLiftBandChart.exists_pos_smul_glued_areaTransferCoeff p two_pi_pos
      tendsto_endLiftBandChart_scale_mul_sqrt_cylindricalWeight
      (fun ζ ↦ norm_endRotation_comp_floerJetCoeff_le ω (hvB ζ))
      (by simpa only [endLiftBandChart_chart] using hMG) hNG
      (by simpa only [endLiftBandChart_chart, endLiftBandChart_bandCoord, endBandCoord_apply]
        using hglued)
  obtain ⟨Q, hQ⟩ := exists_jetOperator_smul_endRotation_comp_floerJetCoeff_comp_eq_id ω hHv hJe
    hv hvB hk.ne' hQv
  simp only [endLiftBandChart_chart, endLiftBandChart_bandCoord, endBandCoord_apply]
    at hMG' hglued'
  simp only [smul_comp] at hQ
  exact ⟨k, hk, G', hMG', hNG', hglued', Q, hQ⟩

/-- **Uniformly bounded right inverses on `W^{1,p}` for a glued coefficient field.** Let
`2 ≤ p < ∞`. Under the hypotheses on the coefficient fields of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_of_glued`, if the linearized
operators `D_u : W^{1,p}(ℂ) → Lᵖ(ℂ, ρ ds dt)` of the cylindrical metric of the plane and
`D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses, then there is a constant `C₁` such that
for every large `R` the linearized operator `W^{1,p}(ℂ) → Lᵖ(ℂ, ρ ds dt)` of
`(J, K'_s(R), K'_t(R))` along `w_R` has a right inverse of norm at most `C₁`. -/
theorem exists_eventually_exists_rightInverse_floerConformalW1pOperator_of_glued
    (ω : SymplecticForm V) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv)) {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    {G : ℝ → V × V × V →L[ℝ] V}
    (hMG : TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (realChart positive.cylindricalEndLift (s, t))).comp
          (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)) G atBot (Icc 0 1))
    {Ks' Kt' : ℝ → ℝ × ℝ → V → ℝ} {w : ℝ → ℝ × ℝ → V}
    (hglued : ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))) ∧
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z‖ ≤ B) ∧
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), (endLiftCoord z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)
            (realChart positive.cylindricalEndLift ζ)).comp
              (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endRotation (Je ζ.2 (v (ζ.1 - 2 * R, ζ.2))) ζ.2).comp
            (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) Hv v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ))
    [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {Qu : Lp V p (ConformalSobolev.areaMeasure univ cylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V univ cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V p (ConformalSobolev.areaMeasure univ cylindricalWeight) →L[ℝ]
        ConformalSobolev.W1p V univ cylindricalWeight p,
      (ω.floerConformalW1pOperator univ cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨B, hglued⟩ := hglued
  obtain ⟨hRot, -, hFv⟩ := memLp_endRotation_and_floerJetCoeff ω hHv hJe hv hvB
  -- On `W^{1,p}` the cylinder piece is a positive multiple `k` of the rotated operator of `D_v`.
  obtain ⟨k, hk, G', hMG', hNG', hglued', Q₂, hQ₂⟩ :=
    exists_pos_smul_glued_areaTransferCoeff_and_rightInverse ω hJe hHv hv hvB hMG hNG hglued hQv
  obtain ⟨δ, hδ, R₀, Cg, hglue⟩ := exists_forall_ge_exists_rightInverse_jetOperator_endGluing_w1p
    hp hpt (hM.mono_ac_top ConformalSobolev.areaMeasure_absolutelyContinuous)
    ((hRot.clm_comp ∞ hFv).const_smul k) hMG' hNG'
    (by rwa [floerConformalW1pOperator_def] at hQu) hQ₂ B
  refine ⟨Cg, ?_⟩
  filter_upwards [hglued' δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  obtain ⟨Q, hQ, hQn⟩ := hglue R hR _ hM' hM'B hcore hend
  exact ⟨Q, by rwa [floerConformalW1pOperator_def], hQn⟩

/-- **Uniformly bounded right inverses on `W^{1,p}` along the pre-glued plane.** Let `2 ≤ p < ∞`.
Under the hypotheses on the data of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`, if the
linearized operators `D_u : W^{1,p}(ℂ) → Lᵖ(ℂ, ρ ds dt)` of the cylindrical metric of the plane
and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses, then there is a constant `C₁` such
that for every large gluing parameter `R` the linearized operator
`D_{w_R} : W^{1,p}(ℂ) → Lᵖ(ℂ, ρ ds dt)` along the pre-glued plane `w_R = preglueEnd x u v R` has a
right inverse of norm at most `C₁`. These are the right inverses that the Newton iteration gluing a
Floer cylinder to the end of a PSS plane takes as its hypothesis for `p > 2`
(`exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add`, in the namespace
`TauCeti.Floer.PSSPlane`). -/
theorem exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart positive.cylindricalEndLift ζ) (u (realChart positive.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart positive.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {Qu : Lp V p (ConformalSobolev.areaMeasure univ cylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V univ cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V p (ConformalSobolev.areaMeasure univ cylindricalWeight) →L[ℝ]
        ConformalSobolev.W1p V univ cylindricalWeight p,
      (ω.floerConformalW1pOperator univ cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueEnd x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨-, hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH hHs hJe hJ hT₀ hJeq
      hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  exact exists_eventually_exists_rightInverse_floerConformalW1pOperator_of_glued ω hJe
    (Hv := fun p ↦ H p.2) (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)) hv
    hvB hM hMG hNG hglued hp hpt hQu hQv

end W1p

end TauCeti.Floer.PSSPlane
