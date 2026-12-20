/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Continuation.Gluing
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation.CompactSupport

/-!
# PSS planes with a continuation neck converging to a broken configuration are glued solutions

PSS planes for two end Hamiltonians `G` and `H` are compared through the one-dimensional moduli
spaces of PSS planes with a continuation neck. At an end of such a moduli space a continuation
cylinder breaks off the end of a plane. Let `u` solve, on the positive PSS plane `ℂ` in the real
coordinates `ℝ × ℝ ≃ ℂ`, the Floer equation of the perturbation of the plane given by `G`, with
`u ∘ φ` converging exponentially in `C¹` to a one-periodic orbit `x` of `G`, for the end lift
`φ(s, t) = exp (2π (s + i t))`, and let `v` be a continuation cylinder from `G` to `H` converging
to `x` as `s → -∞`, as in `TauCeti.Geometry.Symplectic.Floer.Plane.Continuation.Gluing`. For a
gluing parameter `R` the pre-glued plane `w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R` is an
approximate solution of the datum `K_R = TauCeti.Floer.PSSPlane.continuationPerturbation G H (2R)`
with the continuation neck at `2R`: its pre-gluing error is `O(e^{-κ R})` in `Lᵖ(ℂ, ρ ds dt)`
(`TauCeti.Floer.PSSPlane.`
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_continuation`).
Given right inverses of the linearized operators `D_{w_R} : W^{1,p}(ℂ) → Lᵖ(ℂ, ρ ds dt)` of `K_R`,
`2 < p < ∞`, of norm bounded independently of `R`, the solutions of the Floer equation of `K_R` near
`w_R` therefore form a graph over the kernel of `D_{w_R}`, uniformly in `R`. This file proves that a
sequence of PSS planes with a continuation neck converging to the broken configuration in
`W^{1,p}` enters that graph: it is eventually in the image of the gluing construction.

Let `w_k` be `C²` maps of the plane and `R_k → ∞` gluing parameters such that `w_k` solves the
Floer equation of `K_{R_k}`, and the orthonormal jets `(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` of the
differences `w_k - w_{R_k}` eventually lie in `Lᵖ(ℂ, ρ ds dt)` for the cylindrical weight `ρ` of
the plane, with `Lᵖ` norms tending to zero. Then for every `ε > 0` and every large `k`, the class
`ξ_k ∈ W^{1,p}(ℂ)` of the jet of `w_k - w_{R_k}` has norm at most `ε`, its kernel component has
norm at most `ε`, and `ξ_k` is the only solution of the Floer equation of `K_{R_k}` around
`w_{R_k}` in the ball of the gluing theorem with that kernel component
(`TauCeti.Floer.PSSPlane.`
`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_continuation`).
So, for `ε` at most half that radius, `w_k` is the solution which the gluing construction attaches
to a small kernel element.

This is the statement for planes without a continuation neck
(`TauCeti.Floer.PSSPlane.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd`) for the
datum `K_R`, which depends on the gluing parameter, and the plane counterpart of the statement for
pairs of pants with a continuation neck (in the namespace `TauCeti.SymplecticForm`,
`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_continuationNecks_preglueEnd`).
It is the surjectivity of gluing along a family of approximate solutions for data depending on the
gluing parameter (`TauCeti.SymplecticForm.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub`), applied on the whole
plane to the family `w_R` with the pre-gluing error estimate above. The continuity of the data and
of their derivatives in the target point, which that theorem assumes, follows here from the
regularity of `J` and of the Hamiltonians.

The convergence of the jets of `w_k - w_{R_k}` in `Lᵖ(ℂ, ρ ds dt)` is a hypothesis. It does not
involve the Floer data: it follows from the `C¹` convergence of the `w_k` to the broken
configuration with exponential bounds along the neck and the end
(`TauCeti.Floer.PSSPlane.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`). The
uniform right inverses on `W^{1,p}(ℂ)` are a hypothesis as well. The target is a symplectic vector
space.

## Main results

* `TauCeti.Floer.PSSPlane.`
  `exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_continuation`:
  PSS planes with a continuation neck converging to a broken configuration in `W^{1,p}` are
  eventually glued solutions.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  PSS planes and the gluing of cylinders to their ends.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing continuation cylinders to the ends of punctured spheres.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the surjectivity of the gluing map.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap Real TauCeti.ConformalSobolev
open TauCeti.Complex (realChart)
open scoped ENNReal NNReal

namespace TauCeti.Floer.PSSPlane

open SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G H : ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V} {r : ℝ}

/-- **PSS planes with a continuation neck converging to a broken configuration are glued
solutions.** Let `2 < p < ∞`. Let `G` and `H` be jointly `C²` Hamiltonians of period one, and let
the structures `J` on the positive PSS plane be of class `C¹`, equal beyond the height `r` of the
end lift `φ(s, t) = exp (2π (s + i t))` to a family `J_e(t)` of the end. Let `u` be a `C²` solution
of the Floer equation of the perturbation of the plane given by `G`, with `u ∘ φ` converging in
`C¹` at the exponential rate `κ > 0` to a one-periodic orbit `x` of `G`, and let `v` be a `C²`
continuation cylinder from `G` to `H` for the structures `J_e(t)`, of period one in `t`, converging
to `x` at the same rate as `s → -∞`; let the derivatives of `u` in the cylindrical metric
`ρ |dw|²` and of `v` be bounded. Let `J` be bounded, and the derivatives `J'` of `J` and `G'_R` of
the zeroth-order term `ρ^(-1/2) G_R` of the datum `K_R` with the continuation neck at `2R` in the
target point be bounded and Lipschitz in the target point, with constants independent of `R`.
Suppose that for every large `R` the linearized operator `D_{w_R} : W^{1,p}(ℂ) → Lᵖ(ℂ, ρ ds dt)`
of `K_R` along the pre-glued plane `w_R = preglueEnd x u v R` has a right inverse of norm at most
`C₁`. Let `w_k` be maps of class `C²` on the plane and `R_k → ∞` gluing parameters such that `w_k`
solves the Floer equation of `K_{R_k}`, and the orthonormal jets of `w_k - w_{R_k}` eventually lie
in `Lᵖ(ℂ, ρ ds dt)` for the cylindrical weight `ρ` of the plane, with `Lᵖ` norms tending to zero.

Then there is `r' > 0`, the radius of the gluing theorem, such that for every `ε > 0` and every
large `k` the following holds for some right inverse `Q` of `D_{w_{R_k}}` of norm at most `C₁`.
The class `ξ ∈ W^{1,p}(ℂ)` of the orthonormal jet of `w_k - w_{R_k}` has norm at most `ε`, its
kernel component `ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`, `w_{R_k} + ξ` solves the Floer
equation of `K_{R_k}` in the orthonormal frame, and `ξ` is the only such solution of norm at most
`r'` with that kernel component. For `ε ≤ r' / 2`, `w_k` is thus the solution that the gluing
construction attaches to a kernel element of norm at most `r' / 2`. -/
theorem
    exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_continuation
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJ1 : ContDiff ℝ 1 (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (G t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 2 u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (G t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (G t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    {CJ : ℝ} {KJ LG MJ NG : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ KJ) (hJ'L : ∀ z, LipschitzWith MJ (J' z))
    (hG' : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.continuationPerturbation G H (2 * R)
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.continuationPerturbation G H (2 * R)
        (Complex.equivRealProdCLM.symm z) y Complex.I) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ LG) (hG'L : ∀ R z, LipschitzWith NG (G' R z)) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ]
        W1p V univ cylindricalWeight p,
      (ω.floerConformalW1pOperator univ cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁)
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiff ℝ 2 (w k))
    (hwF : ∀ k z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.continuationPerturbation G H (2 * R k)
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.continuationPerturbation G H (2 * R k)
        (Complex.equivRealProdCLM.symm z) y Complex.I) (w k) z = 0)
    (hwj : ∀ᶠ k in l, MemLp (orthonormalJet cylindricalWeight (w k - preglueEnd x u v (R k))) p
      (areaMeasure univ cylindricalWeight))
    (hwlim : Tendsto (fun k ↦ eLpNorm
      (orthonormalJet cylindricalWeight (w k - preglueEnd x u v (R k))) p
      (areaMeasure univ cylindricalWeight)) l (𝓝 0)) :
    ∃ r' : ℝ, 0 < r' ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ] W1p V univ cylindricalWeight p,
        (ω.floerConformalW1pOperator univ cylindricalWeight p
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R k)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R k)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd x u v (R k))).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V univ cylindricalWeight p,
          (ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight))
              =ᵐ[areaMeasure univ cylindricalWeight]
            orthonormalJet cylindricalWeight (w k - preglueEnd x u v (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ positive.continuationPerturbation G H (2 * R k)
                (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ positive.continuationPerturbation G H (2 * R k)
                (Complex.equivRealProdCLM.symm z) y Complex.I)
              (preglueEnd x u v (R k)) ξ)‖ ≤ ε ∧
          (∀ᵐ z ∂(areaMeasure univ cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v (R k)) z (1, 0) +
                ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
              (J z (preglueEnd x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦ positive.continuationPerturbation G H (2 * R k)
                  (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ positive.continuationPerturbation G H (2 * R k)
                  (Complex.equivRealProdCLM.symm z) y Complex.I) z
                (preglueEnd x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) ∧
          ∀ η : W1p V univ cylindricalWeight p, ‖η‖ ≤ r' →
            (∀ᵐ z ∂(areaMeasure univ cylindricalWeight),
              (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v (R k)) z (1, 0) +
                  ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
                (J z (preglueEnd x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
                  ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
                ω.floerConformalZerothOrder cylindricalWeight
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z y ↦ positive.continuationPerturbation G H (2 * R k)
                    (Complex.equivRealProdCLM.symm z) y 1)
                  (fun z y ↦ positive.continuationPerturbation G H (2 * R k)
                    (Complex.equivRealProdCLM.symm z) y Complex.I) z
                  (preglueEnd x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
            η - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z y ↦ positive.continuationPerturbation G H (2 * R k)
                    (Complex.equivRealProdCLM.symm z) y 1)
                  (fun z y ↦ positive.continuationPerturbation G H (2 * R k)
                    (Complex.equivRealProdCLM.symm z) y Complex.I)
                  (preglueEnd x u v (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z y ↦ positive.continuationPerturbation G H (2 * R k)
                    (Complex.equivRealProdCLM.symm z) y 1)
                  (fun z y ↦ positive.continuationPerturbation G H (2 * R k)
                    (Complex.equivRealProdCLM.symm z) y Complex.I)
                  (preglueEnd x u v (R k)) ξ) →
            η = ξ := by
  -- For every position of the neck the datum is `C²` on the whole plane.
  have hK (R : ℝ) (e : ℂ) := contDiff_uncurry_continuationPerturbation (p := positive) hG hH hGs
    hHs (2 * R) e
  -- The continuity of the derivatives `J'` and `G'_R` in the target point follows from the
  -- regularity of the data.
  have hc (R : ℝ) := ω.continuous_fderiv_structure_and_floerConformalZerothOrder
    continuous_cylindricalWeight (fun z ↦ isWeight_cylindricalWeight.pos z (mem_univ _)) hJ1
    (hK R 1) (hK R Complex.I) hJ (hG' R)
  -- The orbit `x` is as regular as `G`, so the pre-glued planes `w_R` are `C²`.
  have hx2 : ContDiff ℝ 2 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) hGs hx
  -- The pre-glued planes have `ρ^(-1/2) ∂t w_R` bounded uniformly in `R`, and their pre-gluing
  -- error is `O(e^{-κ R})`.
  obtain ⟨B', hB'⟩ := exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le hx
    hxp (hu.differentiable two_ne_zero) (hv.differentiable two_ne_zero) hvp hκ.le huB hvB hux hdux
    hvx
  obtain ⟨CF, hCF⟩ :=
    exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_continuation ω hG
      hH hGs hHs hJeq (contDiff_uncurry_endStructure_of_eq hJeq hJ1).continuous hx hxp
      (hu.of_le one_le_two) huF (hv.of_le one_le_two) hvp hvF hκ hux hdux hvx hdvx hp.le hpt
  exact ω.exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub
    hasBoundedGeometry_cylindricalWeight (by simp) hp hpt
    (fun ξ hξ hj ↦ toLp_orthonormalJet_mem_W1p hpt (contDiffOn_univ.1 hξ) hj)
    (w := fun R ↦ preglueEnd x u v R) hκ
    ((eventually_ge_atTop 1).mono fun R hR ↦ (contDiff_preglueEnd hx2 hxp hu hv hvp hR).contDiffOn)
    (hB'.mono fun R hR z _ ↦ hR z) hCF hJ1.continuous.continuousOn
    (fun R ↦ ω.continuousOn_floerConformalZerothOrder continuous_cylindricalWeight.continuousOn
      (fun z hz ↦ isWeight_cylindricalWeight.pos z hz)
      (ω.contDiff_uncurry_floerZerothOrder hJ1 (hK R 1) (hK R Complex.I)).continuous.continuousOn)
    (hc 0).1.continuousOn (fun R ↦ (hc R).2.continuousOn) hJC hJ hJ'K hJ'L hG' hG'K hG'L
    (fun R z y ↦ ω.differentiable_hamiltonianVectorField_of_contDiff_uncurry (hK R 1) z y)
    (fun R z y ↦ ω.differentiable_hamiltonianVectorField_of_contDiff_uncurry (hK R Complex.I) z y)
    hQ hR (fun k ↦ (hw k).contDiffOn) (fun k z _ ↦ hwF k z) hwj hwlim

end TauCeti.Floer.PSSPlane
