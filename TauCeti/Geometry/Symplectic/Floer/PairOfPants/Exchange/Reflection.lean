/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Reflection
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange

/-!
# The linearized operator at the end of the input-exchange family

Graded commutativity of the pair-of-pants product compares the product with the product of the
exchanged inputs through the input-exchange family `K_c = TauCeti.Floer.exchangePerturbation H c`,
`0 ≤ c ≤ 1`, on the pair of pants `S = ℂ ∖ {0, 1}`. At `c = 1` the datum is the pullback
`w ↦ -K'(1 - w)` of the pair-of-pants datum `K'` with exchanged Hamiltonians
(`TauCeti.Floer.exchangePerturbation_one`) along the exchange `σ(w) = 1 - w` of the two inputs, so
`u ↦ u ∘ σ` carries solutions for `K'` to solutions for `K_1`
(`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_one_sub`). This file shows that it
also carries their linearized operators to each other, so that the end `c = 1` of the family is the
exchanged product at the level of Fredholm theory.

The exchange `σ`, in the real coordinates `z ↦ (1, 0) - z`, maps `S` onto itself
(`TauCeti.Floer.const_sub_mem_thricePuncturedSphereReal_iff`) and preserves the cylindrical weight
`ρ(w) = |w|⁻² + |w - 1|⁻²` (`TauCeti.Floer.cylindricalWeight_const_sub`). Hence, by the point
reflection of the conformal Sobolev space
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_comp_const_sub`), for data `P'` with
`P'(w) = -P(1 - w)`, whose components in real coordinates are minus the reflected components of
`P` (`TauCeti.Floer.component_eq_neg_comp_one_sub`), the realization
`D_{u ∘ σ} : W^{1,2}_0(S, V) → L²(S, V)` of the linearized operator of `(J ∘ σ, P')` is conjugate
to minus that of `(J, P)` along `u`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_comp_one_sub`). For the end of the
input-exchange family:

* `D_{u ∘ σ}` for `(J ∘ σ, K_1)` is Fredholm exactly when the pair-of-pants operator `D_u` for
  `(J, K')` is
  (`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_exchangePerturbation_one_iff`);
* the two have the same index
  (`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_exchangePerturbation_one`);
* one is onto exactly when the other is
  (`TauCeti.SymplecticForm.surjective_floerConformalSobolevOperator_exchangePerturbation_one_iff`),
  so `u ∘ σ` is a regular solution for `K_1` exactly when `u` is a regular pair of pants for `K'`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on graded commutativity of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1,
  on the linearized operator and its behaviour under reparametrizations of the domain.
-/

public section

noncomputable section

open MeasureTheory Function TauCeti.ConformalSobolev TauCeti.ThricePuncturedSphere

namespace TauCeti.Floer

/-- **Data pulled back along the exchange, in real coordinates.** If `P'(w) = -P(1 - w)`, then for
every direction `v` the component `z ↦ P'(z)(·)(v)` of `P'` in the real coordinates `ℝ × ℝ ≃ ℂ` is
minus the component of `P` at the exchanged point `(1, 0) - z`. -/
theorem component_eq_neg_comp_one_sub {X : Type*} {P P' : ℂ → X → ℂ →L[ℝ] ℝ}
    (hP : ∀ w x, P' w x = -P (1 - w) x) (v : ℂ) :
    (fun z x ↦ P' (Complex.equivRealProdCLM.symm z) x v) =
      fun z ↦ -fun x ↦ P (Complex.equivRealProdCLM.symm ((1, 0) - z)) x v := by
  funext z x
  simp [hP, Complex.equivRealProdCLM_symm_prodMk_zero_sub]

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable (ω : SymplecticForm V)

/-- **The linearized operator of the pair of pants under the exchange of the inputs.** Let data `P`
and `P'` on `ℂ` satisfy `P'(w) = -P(1 - w)`, so that `P'` is the pullback of `P` along the exchange
`σ(w) = 1 - w`. Then the realization `D_{u ∘ σ} : W^{1,2}_0(S, V) → L²(S, V)` of the linearized
operator of `(J ∘ σ, P')` along `u ∘ σ`, for the cylindrical weight, is `(-R) ∘ D_u ∘ R⁻¹`, where
`D_u` is that of `(J, P)` along `u` and `R` are the reflections along `σ` of `L²(S, V)` and of the
Sobolev space. -/
theorem floerConformalSobolevOperator_comp_one_sub {P P' : ℂ → V → ℂ →L[ℝ] ℝ}
    (hP : ∀ w x, P' w x = -P (1 - w) x) (J : ℝ × ℝ → V → V →L[ℝ] V) (u : ℝ × ℝ → V) :
    ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z ↦ J ((1, 0) - z)) (fun z x ↦ P' (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ P' (Complex.equivRealProdCLM.symm z) x Complex.I)
        (u ∘ fun z ↦ (1, 0) - z) =
      ((reflectionLp V (1, 0) 2
          const_sub_mem_thricePuncturedSphereReal_iff).toContinuousLinearEquiv.trans (.neg ℝ) :
          _ →L[ℝ] _).comp
        ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight J
          (fun z x ↦ P (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ P (Complex.equivRealProdCLM.symm z) x Complex.I) u).comp
            ((reflection V (1, 0) isWeight_cylindricalWeight
              const_sub_mem_thricePuncturedSphereReal_iff
              cylindricalWeight_const_sub).symm.toContinuousLinearEquiv : _ →L[ℝ] _)) := by
  rw [component_eq_neg_comp_one_sub hP, component_eq_neg_comp_one_sub hP]
  exact ω.floerConformalSobolevOperator_comp_const_sub (1, 0) isWeight_cylindricalWeight
    const_sub_mem_thricePuncturedSphereReal_iff cylindricalWeight_const_sub J
    (fun z x ↦ P (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ P (Complex.equivRealProdCLM.symm z) x Complex.I) u

variable {H : Puncture → ℝ → V → ℝ}

/-- **The end of the input-exchange family is Fredholm exactly when the exchanged product is.**
For the datum `K_1 = TauCeti.Floer.exchangePerturbation H 1` at the end of the input-exchange
family, almost complex structures `J ∘ σ` and the map `u ∘ σ`, where `σ(w) = 1 - w`, the
realization of the linearized operator is Fredholm exactly when that of the pair-of-pants datum
`K'` with exchanged Hamiltonians, for `J` along `u`, is. -/
theorem isFredholm_floerConformalSobolevOperator_exchangePerturbation_one_iff
    (hH : Periodic (H Puncture.inf) 1) (J : ℝ × ℝ → V → V →L[ℝ] V) (u : ℝ × ℝ → V) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z ↦ J ((1, 0) - z))
        (fun z x ↦ exchangePerturbation H 1 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H 1 (Complex.equivRealProdCLM.symm z) x Complex.I)
        (u ∘ fun z ↦ (1, 0) - z)).IsFredholm ↔
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight J
        (fun z x ↦ pairOfPantsPerturbation (exchangeEndData H) (Complex.equivRealProdCLM.symm z)
          x 1)
        (fun z x ↦ pairOfPantsPerturbation (exchangeEndData H) (Complex.equivRealProdCLM.symm z)
          x Complex.I) u).IsFredholm := by
  rw [component_eq_neg_comp_one_sub (exchangePerturbation_one hH),
    component_eq_neg_comp_one_sub (exchangePerturbation_one hH)]
  exact ω.isFredholm_floerConformalSobolevOperator_comp_const_sub_iff (1, 0)
    isWeight_cylindricalWeight const_sub_mem_thricePuncturedSphereReal_iff
    cylindricalWeight_const_sub J
    (fun z x ↦ pairOfPantsPerturbation (exchangeEndData H) (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ pairOfPantsPerturbation (exchangeEndData H) (Complex.equivRealProdCLM.symm z) x
      Complex.I) u

/-- **The index at the end of the input-exchange family is the exchanged pair-of-pants index.**
For the datum `K_1 = TauCeti.Floer.exchangePerturbation H 1` at the end of the input-exchange
family, almost complex structures `J ∘ σ` and the map `u ∘ σ`, where `σ(w) = 1 - w`, the
realization of the linearized operator has the index of the pair-of-pants operator of the datum
`K'` with exchanged Hamiltonians, for `J` along `u`. -/
theorem index_floerConformalSobolevOperator_exchangePerturbation_one
    (hH : Periodic (H Puncture.inf) 1) (J : ℝ × ℝ → V → V →L[ℝ] V) (u : ℝ × ℝ → V) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z ↦ J ((1, 0) - z))
        (fun z x ↦ exchangePerturbation H 1 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H 1 (Complex.equivRealProdCLM.symm z) x Complex.I)
        (u ∘ fun z ↦ (1, 0) - z)).index =
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight J
        (fun z x ↦ pairOfPantsPerturbation (exchangeEndData H) (Complex.equivRealProdCLM.symm z)
          x 1)
        (fun z x ↦ pairOfPantsPerturbation (exchangeEndData H) (Complex.equivRealProdCLM.symm z)
          x Complex.I) u).index := by
  rw [component_eq_neg_comp_one_sub (exchangePerturbation_one hH),
    component_eq_neg_comp_one_sub (exchangePerturbation_one hH)]
  exact ω.index_floerConformalSobolevOperator_comp_const_sub (1, 0)
    isWeight_cylindricalWeight const_sub_mem_thricePuncturedSphereReal_iff
    cylindricalWeight_const_sub J
    (fun z x ↦ pairOfPantsPerturbation (exchangeEndData H) (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ pairOfPantsPerturbation (exchangeEndData H) (Complex.equivRealProdCLM.symm z) x
      Complex.I) u

/-- **Regularity at the end of the input-exchange family is regularity of the exchanged product.**
For the datum `K_1 = TauCeti.Floer.exchangePerturbation H 1` at the end of the input-exchange
family, almost complex structures `J ∘ σ` and the map `u ∘ σ`, where `σ(w) = 1 - w`, the
realization of the linearized operator is onto exactly when that of the pair-of-pants datum `K'`
with exchanged Hamiltonians, for `J` along `u`, is. -/
theorem surjective_floerConformalSobolevOperator_exchangePerturbation_one_iff
    (hH : Periodic (H Puncture.inf) 1) (J : ℝ × ℝ → V → V →L[ℝ] V) (u : ℝ × ℝ → V) :
    Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z ↦ J ((1, 0) - z))
        (fun z x ↦ exchangePerturbation H 1 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H 1 (Complex.equivRealProdCLM.symm z) x Complex.I)
        (u ∘ fun z ↦ (1, 0) - z)) ↔
      Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight J
        (fun z x ↦ pairOfPantsPerturbation (exchangeEndData H) (Complex.equivRealProdCLM.symm z)
          x 1)
        (fun z x ↦ pairOfPantsPerturbation (exchangeEndData H) (Complex.equivRealProdCLM.symm z)
          x Complex.I) u) := by
  rw [component_eq_neg_comp_one_sub (exchangePerturbation_one hH),
    component_eq_neg_comp_one_sub (exchangePerturbation_one hH)]
  exact ω.surjective_floerConformalSobolevOperator_comp_const_sub_iff (1, 0)
    isWeight_cylindricalWeight const_sub_mem_thricePuncturedSphereReal_iff
    cylindricalWeight_const_sub J
    (fun z x ↦ pairOfPantsPerturbation (exchangeEndData H) (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ pairOfPantsPerturbation (exchangeEndData H) (Complex.equivRealProdCLM.symm z) x
      Complex.I) u

end TauCeti.SymplecticForm
