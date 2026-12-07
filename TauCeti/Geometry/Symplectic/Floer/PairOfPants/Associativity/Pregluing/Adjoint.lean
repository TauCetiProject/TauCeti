/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing
import TauCeti.Analysis.Complex.ThricePuncturedSphere.MovingEnds
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds
import TauCeti.Topology.Separation.Basic

/-!
# The estimate of the formal adjoint along the associativity family pre-glued at an end

The associativity family `K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` lives on
spheres with three input ends at the moving punctures `c_i = associativityCenter f τ i`, of scales
`a_i = associativityScale f τ i` for the plumbing factor `f = e^{-2πL} / 4`, and an output end at
`∞`. Let `u` solve the Floer equation of `K_τ`, converging along an end to an orbit `x`, and let
`v` be a Floer cylinder breaking off there. Gluing the broken configuration starts from the map
`w_R` pre-glued at that end: `TauCeti.Floer.preglueAffineEnd c_i a_i 0 x u v R` at the input end
`i`, `TauCeti.Floer.preglueEnd ∞ x u v R` at the output end. It is `u` up to the height `R - 1` of
the end and the translate of `v` beyond `R + 1`. The Newton iteration that corrects `w_R` to a
solution needs a right inverse of the linearized operator along `w_R` whose norm does not depend
on `R`, and for regular `u` and `v` it comes from an injectivity estimate for the formal adjoint
`D^*_{w_R}` (`TauCeti.SymplecticForm.floerLinearizationAdjoint`) with a constant independent of
`R`.

The energy of a covector field `η` is `TauCeti.SymplecticForm.adjointEnergy` for the end charts
`TauCeti.Floer.movingEndChart c a` beyond a height `T ≥ 1` and the truncation `Σ_T` as core, and
the adjoint is measured by `∫ ρ⁻¹ ‖D^* η‖²` for the cylindrical weight `ρ` of the sphere
(`TauCeti.Floer.movingEndsWeight`). The estimate along `w_R` is patched at a long neck of the end
(`adjointEnergy_movingEndChart_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq`) from

* **the near part**, where `w_R = u`, from the injectivity estimate for `D^*_u` on the whole
  sphere, which expresses that `u` is regular;
* **the far part** of the end, from the far-end estimates of the family
  (`eventually_le_mul_integral_floerLinearizationAdjoint_associativityPerturbation_preglueEnd` at
  the output end,
  `eventually_le_mul_integral_floerLinearizationAdjoint_associativityPerturbation_preglueAffineEnd`
  at an input end) against the weights `|z|²` and `|z - c_i|²`. Far out on the ends these are at
  most constant multiples of `ρ⁻¹`: `|z|² ≤ 13 ρ⁻¹` beyond the height `2` of the output end
  (`TauCeti.Floer.norm_sq_le_mul_inv_movingEndsWeight_of_two_lt_movingEndCoord_none`), and
  `|z - c_i|² ≤ (∑_j (|a_i| / |a_j|)² + |a_i|² / 4) ρ⁻¹` beyond the height `0` of the input end `i`
  (`TauCeti.Floer.norm_sub_sq_le_mul_inv_movingEndsWeight_of_pos_movingEndCoord_some`).

The cutoff neck is `[R / 2 + 1, R - 2]`, below the height `R - 1` up to which `w_R = u`.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `eventually_adjointEnergy_le_floerLinearizationAdjoint_associativityPerturbation_preglueEnd`:
  at the output end, for every large `R`, the injectivity estimates for `D^*_u` with constant `C₀`
  and for `D^*_v` with constant `Cv` give the injectivity estimate along `w_R` with the constant
  `8 (C₀ + 832 π² Cv)`, which does not depend on `R`.
* `exists_eventually_adjointEnergy_le_associativityPerturbation_preglueAffineEnd`: at the input end
  `i`, there is a constant, depending on `C₀`, `Cv` and the scales of the configuration but not on
  `R`, with which the injectivity estimate holds along `w_R` for every large `R`.

The target is a symplectic vector space. The Sobolev completion and the right inverse along `w_R`
are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
-/

public section

open Filter Set Function MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology
open TauCeti.Complex (realChart)

namespace TauCeti

namespace SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ} {L : ℝ}

/-- The plane minus the centers of the input ends of the configuration at `τ` is open. -/
private theorem isOpen_associativityDomain (L τ : ℝ) :
    IsOpen {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} :=
  isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous

/-- The inverse of the cylindrical weight of the configuration at `τ` is continuous on the plane
minus the centers. -/
private theorem continuousOn_inv_movingEndsWeight (c : Fin 3 → ℂ) :
    ContinuousOn (fun z ↦ (movingEndsWeight c z)⁻¹)
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} :=
  (isWeight_movingEndsWeight c).continuousOn.inv₀ fun z _ ↦ (movingEndsWeight_pos c z).ne'

/-- **Comparing weights along the associativity family.** For data `J` and the associativity
family `K_τ`, `L > 4`, along a map `w` that is `C¹` on the plane minus the centers, and a `C¹`
covector field `θ` with compact support there: if `0 ≤ g ≤ k ρ⁻¹` on the support of `θ` for the
cylindrical weight `ρ`, then `C ∫ g ‖D^*_w θ‖² ≤ max C 0 k ∫ ρ⁻¹ ‖D^*_w θ‖²`. -/
private theorem mul_integral_le_mul_integral_inv_movingEndsWeight_of_associativity
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {w : ℝ × ℝ → V} (hw : ContDiffOn ℝ 1 w {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {θ : ℝ × ℝ → V →L[ℝ] ℝ} (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ)
    (hθS : tsupport θ ⊆ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {g : ℝ × ℝ → ℝ} {k : ℝ} (hg : ∀ z, 0 ≤ g z)
    (hgk : ∀ z ∈ tsupport θ,
      g z ≤ k * (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z)⁻¹)
    (C : ℝ) :
    C * ∫ z, g z * ‖ω.floerLinearizationAdjoint
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦
            associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
            Complex.I) w θ z‖ ^ 2 ≤
      max C 0 * k *
        ∫ z, (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z)⁻¹ *
          ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦
            associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
            Complex.I) w θ z‖ ^ 2 :=
  have hD := isOpen_associativityDomain L τ
  ω.mul_integral_mul_norm_floerLinearizationAdjoint_sq_le hg hgk
    (ω.integrable_mul_norm_floerLinearizationAdjoint_sq hD
      (fun z hz ↦ by simpa only [uncurry_def] using hJ z hz _)
      (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
        hL hz _ 1)
      (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
        hL hz _ Complex.I)
      (fun z hz ↦ hw.contDiffAt (hD.mem_nhds hz))
      (continuousOn_inv_movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      hθ subset_rfl hθc hθS) C

/-- **Patching along the associativity family at the neck `[R / 2 + 1, R - 2]` of an end.** For
data `J` and the associativity family `K_τ`, `L > 4`, let `w` be `C¹` on the plane minus the
centers and agree with `u` near every point at height at most `R - 2` of the end `e`. If `D^*_u`
satisfies the injectivity estimate with constant `C₀` beyond the height `T ≥ 1`, `D^*_w` controls
with constant `C₁` the energy in the chart of `e` of covector fields supported beyond the height
`R / 2` of `e`, and `R` is large in terms of `T`, `C₀` and `C₁`, then `D^*_w` satisfies the
injectivity estimate with constant `8 (C₀ + C₁)`. -/
private theorem adjointEnergy_le_mul_integral_of_associativity
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {u w : ℝ × ℝ → V} (hw : ContDiffOn ℝ 1 w {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (e : Option (Fin 3)) {T R C₀ C₁ : ℝ} (hT : 1 ≤ T) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hR : max (max (2 * T) 8) (2 * (√(8 * (C₀ + C₁)) * ⨆ s, deriv Real.smoothTransition s) + 6) ≤
      R)
    (hwu : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      movingEndCoord (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) e z ≤ R - 2 → w =ᶠ[𝓝 z] u)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      adjointEnergy (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ))
        (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation
          (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) T)
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u T η ≤
      C₀ * ∫ z, (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z)⁻¹ *
        ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦
            associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
            Complex.I) u η z‖ ^ 2)
    (hfar : ∀ ⦃θ : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 θ → HasCompactSupport θ →
      tsupport θ ⊆ {z | (∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) ∧
        R / 2 < movingEndCoord (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) e z} →
      ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
            (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) e)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) w θ) ζ ≤
        C₁ * ∫ z, (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z)⁻¹ *
          ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦
            associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
            Complex.I) w θ z‖ ^ 2)
    ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄ (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hηS : tsupport η ⊆ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) :
    adjointEnergy (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ))
      (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation
        (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) T)
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) w T η ≤
      8 * (C₀ + C₁) *
        ∫ z, (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z)⁻¹ *
          ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦
            associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
            Complex.I) w η z‖ ^ 2 := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  have hD := isOpen_associativityDomain L τ
  set M := ⨆ s, deriv Real.smoothTransition s
  have hM : 0 ≤ M := Real.smoothTransition.iSup_deriv_nonneg
  have hRT : 2 * T ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hR8 : 8 ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hRM : 2 * (√(8 * (C₀ + C₁)) * M) + 6 ≤ R := (le_max_right _ _).trans hR
  -- The neck `[R / 2 + 1, R - 2]` of length `R / 2 - 3` is long enough.
  have hneck : 8 * (C₀ + C₁) * M ^ 2 ≤ (R - 2 - (R / 2 + 1)) ^ 2 :=
    calc 8 * (C₀ + C₁) * M ^ 2 = (√(8 * (C₀ + C₁)) * M) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ (R - 2 - (R / 2 + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  exact adjointEnergy_movingEndChart_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq ω
    ha hsep hout (fun z hz ↦ by simpa only [uncurry_def] using hJ z hz _)
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz _ 1)
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz _ Complex.I)
    (fun z hz ↦ hw.contDiffAt (hD.mem_nhds hz)) e hT (by linarith : T ≤ R / 2)
    (by linarith : R / 2 < R / 2 + 1) (by linarith) hC₀ hC₁ hneck hwu hest hfar hη hηc hηS

omit [FiniteDimensional ℝ V] in
/-- Near a point whose longitudinal coordinate on the output end is less than `R - 1`, for
`R ≥ 1`, the pre-glued pair of pants at the output end agrees with `u`, also near `0`, where the
coordinate is not continuous. -/
private theorem preglueEnd_inf_eventuallyEq_of_lt {x : ℝ → V} {u v : ℝ × ℝ → V} {R : ℝ}
    (hR : 1 ≤ R) {z : ℝ × ℝ} (hz : (positiveEndCoord inf z).1 < R - 1) :
    preglueEnd inf x u v R =ᶠ[𝓝 z] u := by
  by_cases hz0 : Complex.equivRealProdCLM.symm z = 0
  · have hz' : z = Complex.equivRealProdCLM 0 := by
      rw [← hz0, ContinuousLinearEquiv.apply_symm_apply]
    rw [hz', ← preglueAffineEnd_zero_one]
    exact preglueAffineEnd_inf_eventuallyEq one_ne_zero hR
  · exact preglueEnd_eventuallyEq_of_lt (by rwa [endCenter_inf]) hz

/-- **The estimate of the formal adjoint along the associativity family pre-glued at its output
end.** Let `L > 4`, let the Hamiltonians `H i`, `Hout`, `G` and `G'` be jointly `C²` of period
one, and write `c_i`, `a_i` for the centers and scales of the input ends of the configuration at
`τ`; the end Hamiltonian of the output end in its positive end chart `φ'_∞` is
`H'(t, y) = -Hout(-t, y)`. Let `J(z, y)` be structures, `C¹` on the plane minus the centers times
`V`, which are `J_e(t)` at the points `φ'_∞(ζ)` beyond the height `2`, for a `C²` family `J_e`. Let
`x` be a one-periodic orbit of `H'`, let `u` be `C¹` on the plane minus the centers, `C²` and a
solution of the Floer equation of `K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ`
at the points `φ'_∞(ζ)` beyond the height `2`, and let `v` be a `C²` Floer cylinder for `J_e(t)`
and `H'(t) dt`, of period one in `t`. Suppose that `u ∘ φ'_∞` converges to `x` in `C¹` at the
exponential rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`, and that

* `D^*_u` satisfies the injectivity estimate `E_u(η) ≤ C₀ ∫ ρ⁻¹ ‖D^*_u η‖²` for every `C²`
  covector field `η` with compact support in the plane minus the centers, where `E_u(η)` is the
  energy `TauCeti.SymplecticForm.adjointEnergy` of `η` read beyond the height `T ≥ 1` in the end
  charts `TauCeti.Floer.movingEndChart c a` plus its energy on the truncation `Σ_T`, and `ρ` is
  the cylindrical weight `TauCeti.Floer.movingEndsWeight c`;
* `D^*_v` satisfies the injectivity estimate `‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on `C²` covector
  fields of period one in `t` vanishing outside a strip.

Then for every large gluing parameter `R`, the formal adjoint `D^*_{w_R}` of the linearized Floer
operator of `K_τ` along the pre-glued pair of pants `w_R = TauCeti.Floer.preglueEnd ∞ x u v R`
satisfies the injectivity estimate

`E_{w_R}(η) ≤ 8 (C₀ + 832 π² Cv) ∫ ρ⁻¹ ‖D^*_{w_R} η‖²`

for every `C²` covector field `η` with compact support in the plane minus the centers. The
constant does not depend on `R`. -/
theorem eventually_adjointEnergy_le_floerLinearizationAdjoint_associativityPerturbation_preglueEnd
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hu₂ : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → ContDiffAt ℝ 2 u (positiveEndChart inf ζ))
    (hF : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤
        C * Real.exp (κ * s))
    {T C₀ Cv : ℝ} (hT : 1 ≤ T) (hC₀ : 0 ≤ C₀) (hCv : 0 ≤ Cv)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      adjointEnergy (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ))
        (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation
          (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) T)
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u T η ≤
      C₀ * ∫ z, (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z)⁻¹ *
        ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦
            associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
            Complex.I) u η z‖ ^ 2)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p y ↦ -Hout (-p.2) y) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      adjointEnergy (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ))
        (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation
          (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) T)
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (preglueEnd inf x u v R) T η ≤
      8 * (C₀ + 832 * π ^ 2 * Cv) *
        ∫ z, (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z)⁻¹ *
          ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
              y Complex.I) (preglueEnd inf x u v R) η z‖ ^ 2 := by
  obtain ⟨-, -, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  set c := associativityCenter (Real.exp (-(2 * π * L)) / 4) τ
  set a := associativityScale (Real.exp (-(2 * π * L)) / 4) τ
  have hc (j : Fin 3) : ‖c j‖ ≤ 2 * Real.exp (2 * π) := by linarith [hout j, norm_nonneg (a j)]
  have hHe : ContDiff ℝ 1 (uncurry fun t y ↦ -Hout (-t) y) :=
    (hHouts.comp ((contDiff_neg.comp contDiff_fst).prodMk contDiff_snd)).neg.of_le one_le_two
  have hx₁ : ContDiff ℝ 1 x := ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField hHe hx
  -- The far estimate against the weight `|z|²`, for covector fields beyond `R / 2`.
  have hfar :=
    eventually_le_mul_integral_floerLinearizationAdjoint_associativityPerturbation_preglueEnd
    ω hL τ hH hHs hHout hHouts hG hGs hG' hG's
    (fun ζ hζ y ↦ hJ _ (equivRealProdCLM_symm_positiveEndChart_inf_ne hc (by linarith)) y) hJe
    hJeq hx hxp hu₂ hF hv hvp hvF hκ hux hdux hvx hdvx hCv hestv
  filter_upwards [hfar, eventually_ge_atTop (max (max (2 * T) 8)
    (2 * (√(8 * (C₀ + 832 * π ^ 2 * Cv)) * ⨆ s, deriv Real.smoothTransition s) + 6))]
    with R hfarR hR η hη hηc hηS
  have hR8 : 8 ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hw : ContDiffOn ℝ 1 (preglueEnd inf x u v R)
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} := by
    have h := contDiffOn_preglueAffineEnd_inf (c := 0) one_ne_zero hx₁ hxp (hv.of_le one_le_two)
      hvp (by linarith : 1 ≤ R) (isOpen_associativityDomain L τ) hu
    rwa [preglueAffineEnd_zero_one] at h
  refine adjointEnergy_le_mul_integral_of_associativity ω hL τ hH hHs hHout hHouts hG hGs hG'
    hG's hJ hw none hT hC₀ (by positivity) hR (fun z _ hz ↦ ?_) hest (fun θ hθ hθc hθR ↦ ?_) hη
    hηc hηS
  · -- Up to the height `R - 2` of the output end, `w_R = u` near the point.
    rw [movingEndCoord_none] at hz
    exact preglueEnd_inf_eventuallyEq_of_lt (by linarith) (by linarith)
  · -- The far estimate; far out on the output end, `|z|² ≤ 13 ρ⁻¹`.
    rw [movingEndChart_none]
    refine (hfarR hθ hθc fun z hz ↦ mem_endRegion.2 ⟨?_, ?_⟩).trans ?_
    · rw [endCenter_inf]
      exact equivRealProdCLM_symm_ne_zero_of_pos_movingEndCoord_none (c := c) (a := a)
        (by linarith [(hθR hz).2])
    · simpa only [movingEndCoord_none] using (hθR hz).2
    refine (mul_integral_le_mul_integral_inv_movingEndsWeight_of_associativity ω hL τ hH hHs hHout
      hHouts hG hGs hG' hG's hJ hw (hθ.of_le one_le_two) hθc (fun z hz ↦ (hθR hz).1)
      (fun _ ↦ sq_nonneg _) (k := 13)
      (fun z hz ↦ ?_) _).trans_eq ?_
    · have h := norm_sq_le_mul_inv_movingEndsWeight_of_two_lt_movingEndCoord_none hc
        (a := a) (z := z) (by linarith [(hθR hz).2])
      rw [Fintype.card_fin] at h
      norm_num at h
      exact h
    · rw [max_eq_left (by positivity)]
      ring

/-- The longitudinal coordinate of the input end `i` of a sphere with moving input ends is the
positive end coordinate of the end `0` read through `w ↦ (w - c i) / a i`. -/
private theorem fst_positiveEndCoord_zero_realChart_sub_div {ι : Type*} (c a : ι → ℂ) (i : ι)
    (z : ℝ × ℝ) :
    (positiveEndCoord zero (realChart (fun w ↦ (w - c i) / a i) z)).1 =
      movingEndCoord c a (some i) z := by
  rw [fst_positiveEndCoord, endSign_zero, one_mul, TauCeti.Complex.equivRealProdCLM_symm_realChart,
    movingEndCoord_some]

/-- **The estimate of the formal adjoint along the associativity family pre-glued at an input
end.** Let `L > 4`, let the Hamiltonians `H i`, `Hout`, `G` and `G'` be jointly `C²` of period
one, and write `c_i`, `a_i` for the centers and scales of the input ends of the configuration at
`τ` and `ψ_i = realChart (z ↦ c_i + a_i φ₀(z))` for the chart of the input end `i`. Let `J(z, y)`
be structures, `C¹` on the plane minus the centers times `V`, which are `J_e(t)` at the points
`ψ_i(ζ)` beyond the height `2`, for a `C²` family `J_e`. Let `x` be a one-periodic orbit of `H_i`,
let `u` be `C¹` on the plane minus the centers, `C²` and a solution of the Floer equation of
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` at the points `ψ_i(ζ)` beyond the
height `2`, and let `v` be a `C²` Floer cylinder for `J_e(t)` and `H_i(t) dt`, of period one in
`t`. Suppose that `u ∘ ψ_i` converges to `x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`,
and `v` as `s → -∞`, and that

* `D^*_u` satisfies the injectivity estimate `E_u(η) ≤ C₀ ∫ ρ⁻¹ ‖D^*_u η‖²` for every `C²`
  covector field `η` with compact support in the plane minus the centers, where `E_u(η)` is the
  energy `TauCeti.SymplecticForm.adjointEnergy` of `η` read beyond the height `T ≥ 1` in the end
  charts `TauCeti.Floer.movingEndChart c a` plus its energy on the truncation `Σ_T`, and `ρ` is
  the cylindrical weight `TauCeti.Floer.movingEndsWeight c`;
* `D^*_v` satisfies the injectivity estimate `‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on `C²` covector
  fields of period one in `t` vanishing outside a strip.

Then there is a constant `C'`, which does not depend on the gluing parameter `R`, such that for
every large `R` the formal adjoint `D^*_{w_R}` of the linearized Floer operator of `K_τ` along the
map `w_R = TauCeti.Floer.preglueAffineEnd c_i a_i 0 x u v R` pre-glued at the input end satisfies
the injectivity estimate `E_{w_R}(η) ≤ C' ∫ ρ⁻¹ ‖D^*_{w_R} η‖²` for every `C²` covector field `η`
with compact support in the plane minus the centers. One may take
`C' = 8 (C₀ + 64 π² Cv (∑_j (|a_i| / |a_j|)² + |a_i|² / 4))`. -/
theorem exists_eventually_adjointEnergy_le_associativityPerturbation_preglueAffineEnd
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G')) (i : Fin 3)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) =
          Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H i t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hu₂ : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → ContDiffAt ℝ 2 u
      (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ))
    (hF : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ)
        (u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) :
        ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
          (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
          (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {T C₀ Cv : ℝ} (hT : 1 ≤ T) (hC₀ : 0 ≤ C₀) (hCv : 0 ≤ Cv)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      adjointEnergy (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ))
        (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation
          (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) T)
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u T η ≤
      C₀ * ∫ z, (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z)⁻¹ *
        ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦
            associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
            Complex.I) u η z‖ ^ 2)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ H i p.2) v η z‖ ^ 2) :
    ∃ C', ∀ᶠ R in atTop, ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      adjointEnergy (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ))
        (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation
          (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) T)
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
        (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R) T η ≤
      C' * ∫ z, (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z)⁻¹ *
          ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
              y Complex.I)
            (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
              (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R) η z‖ ^ 2 := by
  obtain ⟨ha, hsep, -⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  set c := associativityCenter (Real.exp (-(2 * π * L)) / 4) τ
  set a := associativityScale (Real.exp (-(2 * π * L)) / 4) τ
  have hx₁ : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField ((hHs i).of_le one_le_two) hx
  -- On the input end `i` the cylindrical weight times `|z - c_i|²` is at most `K`.
  set K := (∑ j, (‖a i‖ / ‖a j‖) ^ 2) + ‖a i‖ ^ 2 / 4
  have hC₁ : 0 ≤ 64 * π ^ 2 * Cv * K := by positivity
  refine ⟨8 * (C₀ + 64 * π ^ 2 * Cv * K), ?_⟩
  -- The far estimate against the weight `|z - c_i|²`, for covector fields beyond `R / 2`.
  have hfar :=
    eventually_le_mul_integral_floerLinearizationAdjoint_associativityPerturbation_preglueAffineEnd
    ω hL τ hH hHs hHout hHouts hG hGs hG' hG's i
    (fun ζ hζ y ↦ hJ _ (equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne hsep (ha i)
      (by linarith)) y) hJe hJeq hx hxp hu₂ hF hv hvp hvF hκ hux hdux hvx hdvx hCv hestv
  filter_upwards [hfar, eventually_ge_atTop (max (max (2 * T) 8)
    (2 * (√(8 * (C₀ + 64 * π ^ 2 * Cv * K)) * ⨆ s, deriv Real.smoothTransition s) + 6))]
    with R hfarR hR η hη hηc hηS
  have hR8 : 8 ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hw : ContDiffOn ℝ 1 (preglueAffineEnd (c i) (a i) zero x u v R)
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} :=
    contDiffOn_preglueAffineEnd (ha i) hx₁ hxp (hv.of_le one_le_two) hvp (by linarith)
      (isOpen_associativityDomain L τ)
      (fun z hz ↦ by rw [endCenter_zero, mul_zero, add_zero]; exact hz i) hu
  refine adjointEnergy_le_mul_integral_of_associativity ω hL τ hH hHs hHout hHouts hG hGs hG'
    hG's hJ hw (some i) hT hC₀ hC₁ hR (fun z hz hz' ↦ ?_) hest (fun θ hθ hθc hθR ↦ ?_) hη hηc
    hηS
  · -- Up to the height `R - 2` of the input end, `w_R = u` near the point.
    refine preglueAffineEnd_eventuallyEq_of_lt (ha i)
      (by rw [endCenter_zero, mul_zero, add_zero]; exact hz i) ?_
    rw [fst_positiveEndCoord_zero_realChart_sub_div]
    linarith
  · -- The far estimate; beyond the height `0` of the input end, `|z - c_i|² ≤ K ρ⁻¹`.
    rw [movingEndChart_some]
    refine (hfarR hθ hθc fun z hz ↦ mem_endRegion.2 ⟨?_, ?_⟩).trans ?_
    · rw [endCenter_zero, TauCeti.Complex.equivRealProdCLM_symm_realChart]
      exact div_ne_zero (sub_ne_zero.2 ((hθR hz).1 i)) (ha i)
    · rw [fst_positiveEndCoord_zero_realChart_sub_div]
      exact (hθR hz).2
    refine (mul_integral_le_mul_integral_inv_movingEndsWeight_of_associativity ω hL τ hH hHs hHout
      hHouts hG hGs hG' hG's hJ hw (hθ.of_le one_le_two) hθc (fun z hz ↦ (hθR hz).1)
      (fun _ ↦ sq_nonneg _)
      (fun z hz ↦ norm_sub_sq_le_mul_inv_movingEndsWeight_of_pos_movingEndCoord_some ha hsep
        (by linarith [(hθR hz).2])) _).trans_eq ?_
    rw [max_eq_left (by positivity)]

end SymplecticForm

end TauCeti
