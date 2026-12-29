/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.ConleyZehnder.Exp
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Along
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.CauchyRiemann

/-!
# The index on spheres with moving input ends on `W^{1,p}`

Transversality and gluing for the associativity of the pair-of-pants product solve a nonlinear
equation on increments that must be continuous, so they use the Sobolev spaces `W^{1,p}` with
`p > 2`. This file computes the Fredholm index there. Let `U = ℂ ∖ {c i}` be a sphere with moving
input ends, with the cylindrical weight `TauCeti.Floer.movingEndsWeight`, and `F` a
finite-dimensional complex inner product space of complex dimension `n`. For `2 ≤ p < ∞`, for data
`(J, K_s, K_t)` that are cylindrical beyond the height `2` of every end, with any compatible end
structures, and along a map `u` that solves the Floer equation there and converges exponentially to
nondegenerate orbits `y i` and `y_∞`, the linearized Floer operator
`D_u : W^{1,p}_0(U, F) → Lᵖ(U, F)` is Fredholm of index

`∑ i, CZ(H i, y i) + CZ(-Hout(-·), y_∞) - (|ι| - 1) n`

(`isFredholm_floerConformalW1pOperator_and_index_eq_sum_of_movingEnds_of_exp`, in the namespace
`TauCeti.SymplecticForm`, like the results below).
On `W^{1,2}` this is
`isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_of_movingEnds_of_endStructure_of_exp`, and the
index does not depend on the exponent
(`isFredholm_floerConformalW1pOperator_and_index_eq_of_movingEnds`).

With the complex structure `i`, the same index formula holds on `W^{1,p}` along maps whose loops
only converge uniformly to the orbits, with slice defects tending uniformly to zero
(`isFredholm_floerConformalW1pOperator_and_index_eq_sum_of_movingEnds_of_tendsto`), as it does on
`W^{1,2}` (`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_of_movingEnds_of_tendsto`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix C, on the Fredholm index of real linear Cauchy–Riemann operators on `W^{1,p}`.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of the operators of punctured spheres in terms of the
  Conley–Zehnder indices of their ends.
-/

public section

noncomputable section

open Complex Real Function Set Filter MeasureTheory
open scoped Topology NNReal ENNReal Manifold
open TauCeti.Complex (realChart)

namespace TauCeti.SymplecticForm

open Floer ThricePuncturedSphere ThricePuncturedSphere.Puncture

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ι : Type*} [Fintype ι] {c a : ι → ℂ}

/-- **The linearized operator on a sphere with moving input ends is Fredholm on `W^{1,p}`, with the
expected index.** Let the ends, the Hamiltonians, their orbits, the data `(J, K_s, K_t)` and the map
`u` be as in
`isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_of_movingEnds_of_endStructure_of_exp`: beyond
the height `2` of every end the data are cylindrical, with any compatible structures, and `u` solves
the Floer equation there and converges exponentially in `C¹` to nondegenerate orbits `y i` and
`y_∞`. Then for `2 ≤ p < ∞` the realization `D_u : W^{1,p}_0(U, F) → Lᵖ(U, F)` of the linearized
Floer operator along `u`, for the norms of the cylindrical metric of `movingEndsWeight c`, is
Fredholm of index `∑ i, CZ(H i, y i) + CZ(-Hout(-·), y_∞) - (|ι| - 1) n`. -/
theorem isFredholm_floerConformalW1pOperator_and_index_eq_sum_of_movingEnds_of_exp
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {H : ι → ℝ → F → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 3 (uncurry (H i))) {Λ : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (Λ i) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (H i)))
    {y : ι → ℝ → F}
    (hy : ∀ i t, HasDerivAt (y i) ((imInnerSymplecticForm F).hamiltonianVectorField (H i t)
      (y i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (H i) (hX i) 0 1) (y i 0))
    {Hout : ℝ → F → ℝ} (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 3 (uncurry Hout))
    {Λout : ℝ≥0}
    (hXout : LipschitzWith Λout
      ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {yout : ℝ → F}
    (hyout : ∀ t, HasDerivAt yout
      ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1)
        (yout 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ι → ℝ → F → AlmostComplexStructure F}
    {Jout : ℝ → F → AlmostComplexStructure F} {u : ℝ × ℝ → F} {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) → ∀ x, ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, x))
    (hJt : ∀ z x, (imInnerSymplecticForm F).Tames (J z x))
    (hJe : ∀ i, ContDiff ℝ 2 fun p : ℝ × F ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJec : ∀ i t x, (imInnerSymplecticForm F).Compatible (Je i t x))
    (hJout : ContDiff ℝ 2 fun p : ℝ × F ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutc : ∀ t x, (imInnerSymplecticForm F).Compatible (Jout t x))
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    (hJc : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ContDiffOn ℝ 3 u {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i})
    (hKs : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) → ∀ x,
      ContDiffAt ℝ 4 (uncurry Ks) (z, x))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) → ∀ x,
      ContDiffAt ℝ 4 (uncurry Kt) (z, x))
    (hK : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y I)
    (hKout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y I)
    (hF : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
        (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
      ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt u
        (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] F))
    (hFout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) :
        ℝ × ℝ →ₗ[ℝ] F))
    {C κ : ι → ℝ} (hκ : ∀ i, 0 < κ i)
    (hux : ∀ i, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t) - y i t‖ ≤
        C i * Real.exp (-(κ i * s)))
    (hdux : ∀ i, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          ((imInnerSymplecticForm F).hamiltonianVectorField (H i t) (y i t))‖ ≤
        C i * Real.exp (-(κ i * s)))
    {Cout κout : ℝ} (hκout : 0 < κout)
    (huxout : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - yout t‖ ≤ Cout * Real.exp (-(κout * s)))
    (hduxout : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t))‖ ≤
        Cout * Real.exp (-(κout * s))) :
    ((imInnerSymplecticForm F).floerConformalW1pOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c) p
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    (((imInnerSymplecticForm F).floerConformalW1pOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c) p
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u).index : ℝ) =
      ∑ i, (imInnerSymplecticForm F).orbitConleyZehnderIndex ((hHs i).of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hy i t).continuousAt) +
        (imInnerSymplecticForm F).orbitConleyZehnderIndex (H := fun t y ↦ -Hout (-t) y)
          (hHouts.uncurry_neg_comp_neg.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hyout t).continuousAt) -
        (Fintype.card ι - 1 : ℝ) * Module.finrank ℂ F := by
  have hyc (i : ι) : Continuous (y i) := continuous_iff_continuousAt.2 fun t ↦ (hy i t).continuousAt
  have hyoutc : Continuous yout := continuous_iff_continuousAt.2 fun t ↦ (hyout t).continuousAt
  -- Exponential convergence makes the loops converge uniformly, with slice defects tending to
  -- zero, on every end.
  have hend (i : ι) := (convergesExpAlong_iff.2
    ⟨C i, κ i, hκ i, hux i, hdux i⟩).tendstoUniformlyOn_and_sliceDefect
      ((imInnerSymplecticForm F).contDiff_hamiltonianVectorField_uncurry (n := 1)
        ((hHs i).of_le (by norm_num))).continuous (hy i)
  have hendout := (convergesExpAlong_iff.2
    ⟨Cout, κout, hκout, huxout, hduxout⟩).tendstoUniformlyOn_and_sliceDefect
      ((imInnerSymplecticForm F).contDiff_hamiltonianVectorField_uncurry (n := 1)
        (hHouts.uncurry_neg_comp_neg.of_le (by norm_num))).continuous hyout
  have hM := (imInnerSymplecticForm F).isCauchyRiemannField_floerConformalJetCoeff_of_movingEnds hH
    (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) ha hsep hout
    (fun i ↦ (hyc i).continuousOn) (fun i ↦ (hJe i).of_le one_le_two) hyoutc.continuousOn
    (hJout.of_le one_le_two) hJeq hJoutq hK hKout (fun z hz ↦ (hJ z hz (u z)).of_le (by norm_num))
    (fun z hz ↦ (hKs z hz (u z)).of_le (by norm_num))
    (fun z hz ↦ (hKt z hz (u z)).of_le (by norm_num))
    (fun z hz ↦ (hu.contDiffAt ((isOpen_movingEndsDomain c).mem_nhds hz)).of_le (by norm_num))
    hF hFout (fun i ↦ (hend i).1) (fun i ↦ (hend i).2) hendout.1 hendout.2
  obtain ⟨hD, hind⟩ :=
    isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_of_movingEnds_of_endStructure_of_exp ha hsep
      hout hH hHs hX hy hnd hHout hHouts hXout hyout hndout hJ hJt hJe hJec hJout hJoutc hJeq hJoutq
      hJc hu hKs hKt hK hKout hF hFout hκ hux hdux hκout huxout hduxout
  obtain ⟨hDp, hindp⟩ :=
    (imInnerSymplecticForm F).isFredholm_floerConformalW1pOperator_and_index_eq_of_movingEnds hM hp
      hpt hD
  exact ⟨hDp, by rw [hindp, hind]⟩

/-- **The index formula on spheres with moving input ends on `W^{1,p}`, for ends converging to
the orbits.** Let `F`, the ends `(c, a)`, the Hamiltonians `H i` and `Hout`, their nondegenerate
orbits `y i` and `y_∞`, the data `(K_s, K_t)` and the map `u` be as in
`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_of_movingEnds_of_tendsto`: beyond a
height `R` of every end the data are cylindrical and `u` solves the Floer equation of
`(i, K_s, K_t)` there, with loops converging uniformly to the orbits and slice defects tending
uniformly to zero. Then for `2 ≤ p < ∞` the realization `D_u : W^{1,p}_0(U, F) → Lᵖ(U, F)` of the
linearized Floer operator of `(K_s, K_t)` with the complex structure `i` along `u`, for the norms of
the cylindrical metric of `movingEndsWeight c`, is Fredholm of index
`∑ i, CZ(H i, y i) + CZ(-Hout(-·), y_∞) - (|ι| - 1) n`. -/
theorem isFredholm_floerConformalW1pOperator_and_index_eq_sum_of_movingEnds_of_tendsto
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {H : ι → ℝ → F → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 3 (uncurry (H i))) {Λ : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (Λ i) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (H i)))
    {y : ι → ℝ → F}
    (hy : ∀ i t, HasDerivAt (y i) ((imInnerSymplecticForm F).hamiltonianVectorField (H i t)
      (y i t)) t)
    (hyp : ∀ i, Periodic (y i) 1)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (H i) (hX i) 0 1) (y i 0))
    {Hout : ℝ → F → ℝ} (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 3 (uncurry Hout))
    {Λout : ℝ≥0}
    (hXout : LipschitzWith Λout
      ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {yout : ℝ → F}
    (hyout : ∀ t, HasDerivAt yout
      ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t)) t)
    (hyoutp : Periodic yout 1)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1)
        (yout 0))
    {u : ℝ × ℝ → F} (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i})
    {R : ℝ} {Ks Kt : ℝ × ℝ → F → ℝ}
    (hKs : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hK : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y I)
    (hKout : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y I)
    (hF : ∀ i (ζ : ℝ × ℝ), R < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.ofComplexModule F)
      ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt u
        (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] F))
    (hFout : ∀ ζ : ℝ × ℝ, R < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.ofComplexModule F)
      ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) :
        ℝ × ℝ →ₗ[ℝ] F))
    (hux : ∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t))) (y i) atTop
      (Icc 0 1))
    (hδ : ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField (H i t))
      (u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t)) 0
      atTop (Icc 0 1))
    (huxout : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) yout atTop
      (Icc 0 1))
    (hδout : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField fun y ↦ -Hout (-t) y)
        (u ∘ positiveEndChart inf) (s, t)) 0 atTop (Icc 0 1)) :
    ((imInnerSymplecticForm F).floerConformalW1pOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c) p
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      Ks Kt u).IsFredholm ∧
    (((imInnerSymplecticForm F).floerConformalW1pOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c) p
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      Ks Kt u).index : ℝ) =
      ∑ i, (imInnerSymplecticForm F).orbitConleyZehnderIndex ((hHs i).of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hy i t).continuousAt) +
        (imInnerSymplecticForm F).orbitConleyZehnderIndex (H := fun t y ↦ -Hout (-t) y)
          (hHouts.uncurry_neg_comp_neg.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hyout t).continuousAt) -
        (Fintype.card ι - 1 : ℝ) * Module.finrank ℂ F := by
  have hyc (i : ι) : Continuous (y i) := continuous_iff_continuousAt.2 fun t ↦ (hy i t).continuousAt
  have hyoutc : Continuous yout := continuous_iff_continuousAt.2 fun t ↦ (hyout t).continuousAt
  -- The coefficient field of `D_u` is a Cauchy–Riemann field of the constant structure `i`.
  have hM := (imInnerSymplecticForm F).isCauchyRiemannField_floerConformalJetCoeff_of_movingEnds hH
    (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) ha hsep hout
    (fun i ↦ (hyc i).continuousOn) (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (fun _ ↦ contDiff_const) hyoutc.continuousOn
    (Jout := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) contDiff_const (R₁ := R)
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) hK
    hKout (fun _ _ ↦ contDiffAt_const) hKs hKt
    (fun _ hz ↦ hu.contDiffAt ((isOpen_movingEndsDomain c).mem_nhds hz)) hF hFout hux hδ huxout
    hδout
  obtain ⟨hD, hind⟩ :=
    isFredholm_floerConformalSobolevOperator_and_index_eq_sum_of_movingEnds_of_tendsto ha hsep
      hout hH hHs hX hy hyp hnd hHout hHouts hXout hyout hyoutp hndout hu hKs hKt hK hKout hF hFout
      hux hδ huxout hδout
  obtain ⟨hDp, hindp⟩ :=
    (imInnerSymplecticForm F).isFredholm_floerConformalW1pOperator_and_index_eq_of_movingEnds hM hp
      hpt hD
  exact ⟨hDp, by rw [hindp, hind]⟩

end TauCeti.SymplecticForm
