/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Continuation.Gluing
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation.CompactSupport

/-!
# The glued PSS planes with a continuation neck are transversal, locally unique and exhaustive

PSS planes for two end Hamiltonians `G` and `H` are compared through the one-dimensional moduli
spaces of planes with a continuation neck, at whose end a continuation cylinder breaks off a PSS
plane. Let `u` solve, on the positive PSS plane `ℂ` in the real coordinates `ℝ × ℝ ≃ ℂ`, the Floer
equation of the perturbation of the plane given by `G`, with its end converging exponentially to an
orbit `x` of `G`, and let `v` be a continuation cylinder from `G` to `H` converging to `x` as
`s → -∞`, as in `TauCeti.Geometry.Symplectic.Floer.Plane.Continuation.Gluing`. For a gluing
parameter `R` the pre-glued plane `w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R` is an
approximate solution of the datum `K_R = TauCeti.Floer.PSSPlane.continuationPerturbation G H (2R)`
with its continuation neck at `2R`, a datum that depends on `R`. Suppose that for every large `R`
the linearized operator `D_{w_R} : W^{1,p}(ℂ) → Lᵖ(ℂ, ρ ds dt)` of `K_R` along `w_R`, `2 < p < ∞`,
has a right inverse of norm at most `C₁`, as it does when `u` and `v` are regular (in the namespace
`TauCeti.Floer.PSSPlane`,
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_continuation`). Then
the Newton iteration corrects `w_R` to a solution of the Floer equation of `K_R`
(`TauCeti.Floer.PSSPlane.exists_eventually_exists_floerOperator_eq_zero_preglueEnd_continuation`).
This file proves the three other properties of these glued solutions that the gluing theorem
needs, each uniformly in `R`, in the namespace `TauCeti.Floer.PSSPlane`:

* **Transversality.** There is `r > 0`, independent of `R`, such that the derivative of the
  conformal Floer section of `K_R` around `w_R` (`TauCeti.SymplecticForm.floerConformalSection`)
  has a right inverse of norm at most `2 C₁` at every `y` with `‖y‖ ≤ r`, and the glued correction
  lies in that ball
  (`exists_eventually_forall_norm_le_exists_rightInverse_fderiv_preglueEnd_continuation`).
* **Local surjectivity.** There is `r > 0`, independent of `R`, such that for every large `R` some
  right inverse `Q` of `D_{w_R}` of norm at most `C₁` parametrizes the solutions `w_R + ξ` with
  `‖ξ‖ ≤ r` by their kernel components `ξ - Q (D_{w_R} ξ) ∈ ker D_{w_R}`: a solution is determined
  by its kernel component, and every `k ∈ ker D_{w_R}` with `‖k‖ ≤ r / 2` is the kernel component
  of one
  (`exists_pos_eventually_exists_rightInverse_ae_preglueEnd_add_sub_apply_eq_continuation`).
* **Surjectivity of gluing.** Floer planes `w_k` for the data `K_(R_k)`, `R_k → ∞`, whose
  differences `w_k - w_(R_k)` have orthonormal jets tending to zero in `Lᵖ(ℂ, ρ ds dt)`, are
  eventually the solutions that the gluing construction attaches to small kernel elements
  (`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_continuation`).
  The jets of the differences lie in `W^{1,p}(ℂ)` although they need not be compactly supported
  (`TauCeti.Floer.PSSPlane.toLp_orthonormalJet_mem_W1p`).

These are the statements of `TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.GluedSolution` and
`TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Surjectivity` for the moving neck, and the
plane counterparts of the statements of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Pregluing.GluedSolution` and
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Pregluing.Surjectivity`. All three are
instances, on the whole plane with its cylindrical weight, of the Newton iteration along a family
of approximate solutions for data depending on the gluing parameter (in the namespace
`TauCeti.SymplecticForm`,
`exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerConformalSection`,
`exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq` and
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub`), whose inputs are the
pre-gluing error estimate of the datum with a continuation neck (in the namespace
`TauCeti.Floer.PSSPlane`,
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_continuation`) and
the bound on `ρ^(-1/2) ∂t w_R` uniform in `R`
(`TauCeti.Floer.PSSPlane.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le`).
The uniform right inverses on `W^{1,p}(ℂ)` and the `Lᵖ` convergence of the jets are hypotheses
here. The target is a symplectic vector space, and the end lift is that of the positive plane.

## Main results

In the namespace `TauCeti.Floer.PSSPlane`:

* `exists_eventually_forall_norm_le_exists_rightInverse_fderiv_preglueEnd_continuation`: the glued
  planes with a continuation neck are transversal, uniformly in `R`.
* `exists_pos_eventually_exists_rightInverse_ae_preglueEnd_add_sub_apply_eq_continuation`: near
  `w_R` the solutions form a graph over a ball in `ker D_{w_R}`, uniformly in `R`.
* `exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_continuation`:
  planes with a continuation neck whose differences from `w_(R_k)` have orthonormal jets tending to
  zero in `Lᵖ` are eventually glued solutions.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  PSS maps and their compatibility with continuation.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing continuation cylinders to the ends of punctured spheres.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on gluing by the Newton iteration near a pre-glued curve and on the surjectivity of the gluing
  map.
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

/-- The inputs of the Newton iteration along the pre-glued planes `w_R = preglueEnd x u v R` for the
data `K_R` with the continuation neck at `2R`, uniformly in `R`. There are constants `B'` and `CF`
such that for every large `R` the map `w_R` is continuous, `ρ^(-1/2) ∂t w_R` is bounded by `B'` and
the defect of `w_R` lies in `Lᵖ` with norm at most `CF e^{-κ R}`. For jointly `C²` Hamiltonians `G`
and `H` and `C¹` structures `J`, moreover the derivatives `J'` and `G'_R` of `J` and of the
zeroth-order term `ρ^(-1/2) G_R` in the target point are continuous, the zeroth-order term itself is
continuous, and the Hamiltonian vector fields of `K_R` are differentiable in the target point. -/
private theorem exists_eventually_norm_le_and_continuousOn_preglueEnd_continuation
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (G t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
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
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) {p : ℝ≥0∞} (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJ1 : ContDiff ℝ 1 (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap))
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hG' : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.continuationPerturbation G H (2 * R)
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.continuationPerturbation G H (2 * R)
        (Complex.equivRealProdCLM.symm z) y Complex.I) z) (G' R z y) y) :
    ∃ B' CF : ℝ, (∀ᶠ R in atTop, ContinuousOn (preglueEnd x u v R) univ) ∧
      (∀ᶠ R in atTop, ∀ z ∈ univ,
        ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1)‖ ≤ B') ∧
      (∀ᶠ R in atTop,
        MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
            ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ positive.continuationPerturbation G H (2 * R)
                (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ positive.continuationPerturbation G H (2 * R)
                (Complex.equivRealProdCLM.symm z) y Complex.I) (preglueEnd x u v R) z) p
            (areaMeasure univ cylindricalWeight) ∧
          (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
            ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ positive.continuationPerturbation G H (2 * R)
                (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ positive.continuationPerturbation G H (2 * R)
                (Complex.equivRealProdCLM.symm z) y Complex.I) (preglueEnd x u v R) z) p
            (areaMeasure univ cylindricalWeight)).toReal ≤ CF * exp (-(κ * R))) ∧
      (∀ R, ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I))) (univ ×ˢ univ)) ∧
      ContinuousOn (uncurry J') (univ ×ˢ univ) ∧
      (∀ R, ContinuousOn (uncurry (G' R)) (univ ×ˢ univ)) ∧
      (∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
        (fun y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)) y) ∧
      ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
        (fun y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I)) y := by
  obtain ⟨B', hB'⟩ := exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le hx
    hxp (hu.differentiable one_ne_zero) (hv.differentiable one_ne_zero) hvp hκ.le huB hvB hux hdux
    hvx
  obtain ⟨CF, hCF⟩ :=
    exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_continuation ω hG
      hH hGs hHs hJeq (contDiff_uncurry_endStructure_of_eq hJeq hJ1).continuous hx hxp
      hu huF hv hvp hvF hκ hux hdux hvx hdvx hp hpt
  -- For every position of the neck the datum is `C²` on the whole plane.
  have hK (R : ℝ) (e : ℂ) :=
    contDiff_uncurry_continuationPerturbation (p := positive) hG hH hGs hHs (2 * R) e
  have hc (R : ℝ) := ω.continuous_fderiv_structure_and_floerConformalZerothOrder
    continuous_cylindricalWeight (fun z ↦ isWeight_cylindricalWeight.pos z (mem_univ _)) hJ1
    (hK R 1) (hK R Complex.I) hJ (hG' R)
  refine ⟨B', CF, (eventually_ge_atTop 1).mono fun R hR ↦ (contDiff_preglueEnd
      ((ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) hGs hx).of_le one_le_two) hxp hu hv
      hvp hR).continuous.continuousOn, hB'.mono fun R hR z _ ↦ hR z, hCF, fun R ↦ ?_,
    (hc 0).1.continuousOn, fun R ↦ (hc R).2.continuousOn,
    fun R z y ↦ ω.differentiable_hamiltonianVectorField_of_contDiff_uncurry (hK R 1) z y,
    fun R z y ↦ ω.differentiable_hamiltonianVectorField_of_contDiff_uncurry (hK R Complex.I) z y⟩
  exact ω.continuousOn_floerConformalZerothOrder isWeight_cylindricalWeight.continuousOn
    isWeight_cylindricalWeight.pos
    (ω.contDiff_uncurry_floerZerothOrder hJ1 (hK R 1) (hK R Complex.I)).continuous.continuousOn

/-- **The glued PSS planes with a continuation neck are transversal.** Under the hypotheses of
`TauCeti.Floer.PSSPlane.exists_eventually_exists_floerOperator_eq_zero_preglueEnd_continuation`
with `ℓ = 1`, there are `C'` and `r > 0` such that for every large gluing parameter `R` the
following hold, for the conformal Floer section `S_R` of the datum `K_R` with the continuation neck
at `2R` around the pre-glued plane `w_R = preglueEnd x u v R`
(`TauCeti.SymplecticForm.floerConformalSection`):

* at every `y ∈ W^{1,p}(ℂ)` with `‖y‖ ≤ r`, the derivative of `S_R` has a bounded linear right
  inverse of norm at most `2 C₁`, so it is onto;
* some `ξ ∈ W^{1,p}(ℂ)` with `‖ξ‖ ≤ C' e^{-κ R}` and `‖ξ‖ ≤ r` makes `w_R + ξ` a solution of the
  Floer equation of `K_R` in jet form.

So the glued plane is a transversal zero, and so is every zero within `r` of `w_R`; the radius `r`
and the bound on the right inverses do not depend on `R`. -/
theorem exists_eventually_forall_norm_le_exists_rightInverse_fderiv_preglueEnd_continuation
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (G t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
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
    (hJ1 : ContDiff ℝ 1 (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap))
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
        (preglueEnd x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      (∀ y : W1p V univ cylindricalWeight p, ‖y‖ ≤ r →
        ∃ Q : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ] W1p V univ cylindricalWeight p,
          (fderiv ℝ (ω.floerConformalSection cylindricalWeight
              (continuousValue p hasBoundedGeometry_cylindricalWeight)
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ positive.continuationPerturbation G H (2 * R)
                (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ positive.continuationPerturbation G H (2 * R)
                (Complex.equivRealProdCLM.symm z) y Complex.I)
              (preglueEnd x u v R)) y).comp Q = ContinuousLinearMap.id ℝ _ ∧
            ‖Q‖ ≤ 2 * C₁) ∧
      ∃ ξ : W1p V univ cylindricalWeight p, ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
        ∀ᵐ z ∂(areaMeasure univ cylindricalWeight),
          (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (1, 0) +
              ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
            (J z (preglueEnd x u v R z +
                continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
              ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1) +
                ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
            ω.floerConformalZerothOrder cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ positive.continuationPerturbation G H (2 * R)
                (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ positive.continuationPerturbation G H (2 * R)
                (Complex.equivRealProdCLM.symm z) y Complex.I) z
              (preglueEnd x u v R z +
                continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0 := by
  obtain ⟨B', CF, hwc, hB', hCF, hGc, hJ'c, hG'c, hKs, hKt⟩ :=
    exists_eventually_norm_le_and_continuousOn_preglueEnd_continuation ω hG hH hGs hHs hJeq hx hxp
      hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB hp.le hpt hJ1 hJ hG'
  exact ω.exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerConformalSection
    hasBoundedGeometry_cylindricalWeight (by simp) hκ hwc hB' hp hpt hCF
    hJ1.continuous.continuousOn hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG' hG'K hG'L hKs hKt hQ

/-- **Near the PSS plane pre-glued to a continuation cylinder, the solutions form a graph over the
kernel.** Under the hypotheses of
`TauCeti.Floer.PSSPlane.exists_eventually_exists_floerOperator_eq_zero_preglueEnd_continuation`
with `ℓ = 1`, there is `r > 0` such that for every large gluing parameter `R` the linearized
operator `D_{w_R}` of the datum `K_R` with the continuation neck at `2R` along the pre-glued plane
`w_R = preglueEnd x u v R` has a right inverse `Q` of norm at most `C₁` for which the solutions
`w_R + ξ` of the Floer equation of `K_R` in jet form with `‖ξ‖ ≤ r` are parametrized by their kernel
components `ξ - Q (D_{w_R} ξ) ∈ ker D_{w_R}`:

* two such solutions `w_R + ξ` and `w_R + η` satisfy
  `‖ξ - η‖ ≤ 2 ‖(ξ - Q (D_{w_R} ξ)) - (η - Q (D_{w_R} η))‖`, so a solution is determined by its
  kernel component;
* every `k ∈ ker D_{w_R}` with `‖k‖ ≤ r / 2` is the kernel component of such a solution.

The radius `r` does not depend on `R`. -/
theorem exists_pos_eventually_exists_rightInverse_ae_preglueEnd_add_sub_apply_eq_continuation
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (G t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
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
    (hJ1 : ContDiff ℝ 1 (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap))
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
        (preglueEnd x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      ∃ Q : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ] W1p V univ cylindricalWeight p,
        (ω.floerConformalW1pOperator univ cylindricalWeight p
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        (∀ ξ η : W1p V univ cylindricalWeight p, ‖ξ‖ ≤ r → ‖η‖ ≤ r →
          (∀ᵐ z ∂(areaMeasure univ cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (1, 0) +
                ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
              (J z (preglueEnd x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1) +
                  ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦ positive.continuationPerturbation G H (2 * R)
                  (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ positive.continuationPerturbation G H (2 * R)
                  (Complex.equivRealProdCLM.symm z) y Complex.I) z
                (preglueEnd x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) →
          (∀ᵐ z ∂(areaMeasure univ cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (1, 0) +
                ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
              (J z (preglueEnd x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1) +
                  ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦ positive.continuationPerturbation G H (2 * R)
                  (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ positive.continuationPerturbation G H (2 * R)
                  (Complex.equivRealProdCLM.symm z) y Complex.I) z
                (preglueEnd x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
          ‖ξ - η‖ ≤ 2 * ‖
            (ξ - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ positive.continuationPerturbation G H (2 * R)
                (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ positive.continuationPerturbation G H (2 * R)
                (Complex.equivRealProdCLM.symm z) y Complex.I)
              (preglueEnd x u v R) ξ)) -
            (η - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ positive.continuationPerturbation G H (2 * R)
                (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ positive.continuationPerturbation G H (2 * R)
                (Complex.equivRealProdCLM.symm z) y Complex.I)
              (preglueEnd x u v R) η))‖) ∧
        ∀ k : W1p V univ cylindricalWeight p,
          ω.floerConformalW1pOperator univ cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd x u v R) k = 0 →
          ‖k‖ ≤ r / 2 →
          ∃ ξ : W1p V univ cylindricalWeight p, ‖ξ‖ ≤ r ∧
            (∀ᵐ z ∂(areaMeasure univ cylindricalWeight),
              (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (1, 0) +
                  ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
                (J z (preglueEnd x u v R z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                  ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1) +
                    ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
                ω.floerConformalZerothOrder cylindricalWeight
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z y ↦ positive.continuationPerturbation G H (2 * R)
                    (Complex.equivRealProdCLM.symm z) y 1)
                  (fun z y ↦ positive.continuationPerturbation G H (2 * R)
                    (Complex.equivRealProdCLM.symm z) y Complex.I) z
                  (preglueEnd x u v R z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) ∧
            ξ - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ positive.continuationPerturbation G H (2 * R)
                (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ positive.continuationPerturbation G H (2 * R)
                (Complex.equivRealProdCLM.symm z) y Complex.I)
              (preglueEnd x u v R) ξ) = k := by
  obtain ⟨B', CF, hwc, hB', hCF, hGc, hJ'c, hG'c, hKs, hKt⟩ :=
    exists_eventually_norm_le_and_continuousOn_preglueEnd_continuation ω hG hH hGs hHs hJeq hx hxp
      hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB hp.le hpt hJ1 hJ hG'
  exact ω.exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq
    hasBoundedGeometry_cylindricalWeight (by simp) hκ hwc hB' hp hpt hCF
    hJ1.continuous.continuousOn hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG' hG'K hG'L hKs hKt hQ

/-- **PSS planes with a continuation neck whose jets converge in `Lᵖ` to the pre-glued planes are
glued solutions.** Let `2 < p < ∞`. Under the hypotheses of
`TauCeti.Floer.PSSPlane.exists_eventually_exists_floerOperator_eq_zero_preglueEnd_continuation`
with `ℓ = 1`, and with `u` and `v` of class `C²`, let `w_k` be maps of class `C²` on the plane and
`R_k → ∞` gluing parameters such that `w_k` solves the Floer equation of the datum `K_(R_k)` with
the continuation neck at `2 R_k`, and the orthonormal jets of `w_k - w_(R_k)`, for the pre-glued
planes `w_(R_k) = preglueEnd x u v R_k`, eventually lie in `Lᵖ(ℂ, ρ ds dt)` for the cylindrical
weight `ρ` of the plane, with `Lᵖ` norms tending to zero.

Then there is `δ > 0`, the radius of the gluing theorem, such that for every `ε > 0` and every large
`k` the following holds for some right inverse `Q` of the linearized operator `D_(w_(R_k))` of
`K_(R_k)` along the pre-glued plane, of norm at most `C₁`. The class `ξ ∈ W^{1,p}(ℂ)` of the
orthonormal jet of `w_k - w_(R_k)` has norm at most `ε`, its kernel component
`ξ - Q (D_(w_(R_k)) ξ)` has norm at most `ε`, `w_(R_k) + ξ` solves the Floer equation of `K_(R_k)`
in the orthonormal frame, and `ξ` is the only such solution of norm at most `δ` with that kernel
component. For `ε ≤ δ / 2`, `w_k` is thus the solution that the gluing construction attaches to a
kernel element of norm at most `δ / 2`. -/
theorem
    exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_continuation
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H))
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
    (hJ1 : ContDiff ℝ 1 (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap))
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
      (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
        (Complex.equivRealProdCLM.symm z) y Complex.I) (w k) z = 0)
    (hwj : ∀ᶠ k in l, MemLp (orthonormalJet cylindricalWeight (w k - preglueEnd x u v (R k))) p
      (areaMeasure univ cylindricalWeight))
    (hwlim : Tendsto (fun k ↦ eLpNorm
      (orthonormalJet cylindricalWeight (w k - preglueEnd x u v (R k))) p
      (areaMeasure univ cylindricalWeight)) l (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ] W1p V univ cylindricalWeight p,
        (ω.floerConformalW1pOperator univ cylindricalWeight p
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd x u v (R k))).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V univ cylindricalWeight p,
          (ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight))
              =ᵐ[(areaMeasure univ cylindricalWeight)]
            orthonormalJet cylindricalWeight (w k - preglueEnd x u v (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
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
                (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                  (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                  (Complex.equivRealProdCLM.symm z) y Complex.I) z
                (preglueEnd x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) ∧
          ∀ η : W1p V univ cylindricalWeight p, ‖η‖ ≤ δ →
            (∀ᵐ z ∂(areaMeasure univ cylindricalWeight),
              (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v (R k)) z (1, 0) +
                  ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
                (J z (preglueEnd x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
                  ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
                ω.floerConformalZerothOrder cylindricalWeight
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                    (Complex.equivRealProdCLM.symm z) y 1)
                  (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                    (Complex.equivRealProdCLM.symm z) y Complex.I) z
                  (preglueEnd x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
            η - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                (Complex.equivRealProdCLM.symm z) y Complex.I)
              (preglueEnd x u v (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                  (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                  (Complex.equivRealProdCLM.symm z) y Complex.I)
                (preglueEnd x u v (R k)) ξ) →
            η = ξ := by
  obtain ⟨B', CF, -, hB', hCF, hGc, hJ'c, hG'c, hKs, hKt⟩ :=
    exists_eventually_norm_le_and_continuousOn_preglueEnd_continuation ω hG hH hGs hHs hJeq hx hxp
      (hu.of_le one_le_two) huF (hv.of_le one_le_two) hvp hvF hκ hux hdux hvx hdvx huB hvB hp.le hpt
      hJ1 hJ hG'
  exact ω.exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub
    hasBoundedGeometry_cylindricalWeight (by simp) hp hpt
    (fun ξ hξ hj ↦ toLp_orthonormalJet_mem_W1p hpt (contDiffOn_univ.1 hξ) hj) hκ
    ((eventually_ge_atTop 1).mono fun R hR ↦ (contDiff_preglueEnd
      (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) hGs hx) hxp hu hv hvp
      hR).contDiffOn)
    hB' hCF hJ1.continuous.continuousOn hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG' hG'K hG'L hKs hKt hQ hR
    (fun k ↦ (hw k).contDiffOn) (fun k z _ ↦ hwF k z) hwj hwlim

end TauCeti.Floer.PSSPlane
