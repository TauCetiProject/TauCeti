/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.BaseChange.Completion
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Differential.Basic
import TauCeti.Algebra.Central.TensorProduct

/-!
# Continuous differentials and coefficient extension of the completed enveloping algebra

Let `Û` be the completed enveloping algebra of the residue central extension of the currents
`L((t))` over a commutative ring `R`, and let `S` be a commutative `R`-algebra. A continuous
differential `ξ = ∑ f_(i,j) dq_(i,j)` on the Laurent tuples and a continuous homomorphism `χ` from
their coordinate algebra to the center of `Û` give series `∑ (1 ⊗ χ (f_(i,j))) m_(i,j)` in the
completed enveloping algebra `Û_S` over `S`. For `S` finite over `R` this file shows that they
converge if the `m_(i,j)` tend to zero as `j → -∞`, uniformly in `i`. If `S` is also projective over
`R`, then `S ⊗[R] Û ≃ Û_S`, and for `m_(i,j)` in `S ⊗[R] Û` the sums are the values of a semilinear
map from the continuous differentials to `S ⊗[R] Û`.

## Main definitions

* `TauCeti.CurrentAlgebra.baseChangeCenterLift`: the semilinear map
  `∑ f_(i,j) dq_(i,j) ↦ ∑ (1 ⊗ χ (f_(i,j))) m_(i,j)`, with values in `S ⊗[R] Û`.

## Main results

* `TauCeti.CurrentAlgebra.summable_completedEnvelopingBaseChangeHom_coeff_mul`: the convergence of
  the series with coefficients in the center of `Û`.
* `TauCeti.CurrentAlgebra.hasSum_baseChangeCenterLift`,
  `TauCeti.CurrentAlgebra.baseChangeCenterLift_eq_of_hasSum`: the values of the semilinear map are
  characterized by the series.

## References

* E. Frenkel, D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §7.4.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open Filter LieAlgebra TauCeti.LaurentCoordinateAlgebra TensorProduct Topology

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

section Center

/-- The structure of an `R`-algebra on a completed enveloping algebra over `S` given by `R → S`. -/
private abbrev algebraOfAlgebra {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S] [LieRing M]
    [LieAlgebra S M] (Ψ : LinearMap.BilinForm S M) (hΨ : Ψ.lieInvariant M) (hΨs : Ψ.IsSymm)
    (b : S) : Algebra R (CompletedEnveloping Ψ hΨ hΨs b) :=
  Algebra.compHom _ (algebraMap R S)

-- The low priority keeps the given structure of an `R`-algebra on `Û`.
attribute [local instance 50] algebraOfAlgebra

variable {R L : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S] [LieRing L]
  [LieAlgebra R L] {Φ : LinearMap.BilinForm R L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : R}

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "ÛS" => CompletedEnveloping (Φ.baseChange S) (hΦ.baseChange S)
  (LinearMap.BilinForm.isSymm_baseChange S hΦs) (algebraMap R S a)
local notation "E" => completedEnvelopingBaseChangeHom S Φ hΦ hΦs a

-- The local notations refer to section variables, so they cannot be used in `variable`.
variable {ι : Type*}
  {χ : LaurentCoordinateAlgebra ι R →ₐ[R] Subalgebra.center R (CompletedEnveloping Φ hΦ hΦs a)}

variable (χ) in
/-- The homomorphism `f ↦ 1 ⊗ χ f` to the center of the completed enveloping algebra over `S`. The
images are central since the comparison is surjective. -/
private def centerHom [Module.Finite R S] :
    LaurentCoordinateAlgebra ι R →ₐ[R] Subalgebra.center R ÛS :=
  have : IsScalarTower R S ÛS := .of_algebraMap_eq fun _ ↦ rfl
  (((E).restrictScalars R).comp (Algebra.TensorProduct.includeRight.comp
    ((Subalgebra.center R _).val.comp χ))).codRestrict _ fun f ↦
      Subalgebra.map_center_le_center (f := (E).restrictScalars R)
        (completedEnvelopingBaseChangeHom_surjective S Φ hΦ hΦs a)
        ⟨_, Algebra.TensorProduct.tmul_mem_center (one_mem _) (χ f).property, rfl⟩

private theorem coe_centerHom [Module.Finite R S] (f : LaurentCoordinateAlgebra ι R) :
    (centerHom S χ f : ÛS) = E (1 ⊗ₜ (χ f : Û)) := by
  simp [centerHom]

private theorem continuous_centerHom [Module.Finite R S] (hχ : Continuous χ) :
    Continuous (centerHom S χ) := by
  rw [continuous_induced_rng]
  simpa only [Function.comp_def, coe_centerHom] using
    (continuous_completedEnvelopingBaseChangeHom_tmul S Φ hΦ hΦs a 1).comp
      (continuous_subtypeVal.comp hχ)

/-- **Series with coefficients in the center of `Û`.** Let `χ` be a continuous homomorphism from the
coordinate algebra of Laurent tuples to the center of `Û`, and let `ξ = ∑ f_(i,j) dq_(i,j)` be a
continuous differential. For a finite `R`-module `S`, the series `∑ (1 ⊗ χ (f_(i,j))) m_(i,j)`
converges in the completed enveloping algebra over `S` if the `m_(i,j)` tend to zero as `j → -∞`,
uniformly in `i`. -/
theorem summable_completedEnvelopingBaseChangeHom_coeff_mul [Module.Finite R S] (hχ : Continuous χ)
    {m : ι × ℤ → ÛS} (hm : Tendsto m (comap Prod.snd atBot) (𝓝 0))
    (ξ : CompletedDifferential ι R) :
    Summable fun p : ι × ℤ ↦ E (1 ⊗ₜ (χ (CompletedDifferential.coeff p ξ) : Û)) * m p := by
  simpa only [coe_centerHom] using
    (CompletedDifferential.hasSum_centerLift _ (continuous_centerHom S hχ) hm ξ).summable

section Lift

variable [Module.Finite R S] [Module.Projective R S] (hχ : Continuous χ)
  {m : ι × ℤ → S ⊗[R] CompletedEnveloping Φ hΦ hΦs a}
  (hm : Tendsto (fun p ↦ completedEnvelopingBaseChangeHom S Φ hΦ hΦs a (m p))
    (comap Prod.snd atBot) (𝓝 0))

/-- **Semilinear maps from the continuous differentials to `S ⊗[R] Û`.** Let `χ` be a continuous
homomorphism from the coordinate algebra of Laurent tuples to the center of `Û`, and let
`m (i,j)` be elements of `S ⊗[R] Û` whose images in the completed enveloping algebra over `S` tend
to zero as `j → -∞`, uniformly in `i`. This is the map
`∑ f_(i,j) dq_(i,j) ↦ ∑ (1 ⊗ χ (f_(i,j))) m (i,j)`, where the series converges in the completed
enveloping algebra over `S` (`TauCeti.CurrentAlgebra.hasSum_baseChangeCenterLift`). -/
def baseChangeCenterLift :
    CompletedDifferential ι R →ₛₗ[((Algebra.TensorProduct.includeRight : Û →ₐ[R] S ⊗[R] Û).comp
      ((Subalgebra.center R Û).val.comp χ) : LaurentCoordinateAlgebra ι R →+* S ⊗[R] Û)]
        S ⊗[R] Û where
  toFun ξ := (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).symm
    (CompletedDifferential.centerLift (centerHom S χ) (continuous_centerHom S hχ) _ hm ξ)
  map_add' ξ η := by rw [map_add, map_add]
  map_smul' f ξ := by
    rw [map_smulₛₗ, AlgEquiv.symm_apply_eq, smul_eq_mul, smul_eq_mul, map_mul,
      AlgEquiv.apply_symm_apply, completedEnvelopingBaseChangeEquiv_apply]
    simp only [RingHom.coe_coe, AlgHom.comp_apply, Subalgebra.val_apply, coe_centerHom,
      Algebra.TensorProduct.includeRight_apply]

/-- In the completed enveloping algebra over `S`, the lift is the semilinear map with central
coefficients. -/
private theorem completedEnvelopingBaseChangeHom_baseChangeCenterLift
    (ξ : CompletedDifferential ι R) :
    E (baseChangeCenterLift S hχ hm ξ) =
      CompletedDifferential.centerLift (centerHom S χ) (continuous_centerHom S hχ) _ hm ξ :=
  (completedEnvelopingBaseChangeEquiv_apply ..).symm.trans (AlgEquiv.apply_symm_apply _ _)

/-- The value of the lift is the sum of its series, in the completed enveloping algebra over `S`. -/
theorem hasSum_baseChangeCenterLift (ξ : CompletedDifferential ι R) :
    HasSum (fun p ↦ E (1 ⊗ₜ (χ (CompletedDifferential.coeff p ξ) : Û) * m p))
      (E (baseChangeCenterLift S hχ hm ξ)) := by
  simpa only [map_mul, coe_centerHom, completedEnvelopingBaseChangeHom_baseChangeCenterLift] using
    CompletedDifferential.hasSum_centerLift _ (continuous_centerHom S hχ) hm ξ

variable {S} in
/-- The value of the lift is the only element of `S ⊗[R] Û` whose image in the completed enveloping
algebra over `S` is the sum of the series. -/
theorem baseChangeCenterLift_eq_of_hasSum {ξ : CompletedDifferential ι R} {z : S ⊗[R] Û}
    (hz : HasSum (fun p ↦ E (1 ⊗ₜ (χ (CompletedDifferential.coeff p ξ) : Û) * m p)) (E z)) :
    baseChangeCenterLift S hχ hm ξ = z :=
  (completedEnvelopingBaseChangeHom_bijective S Φ hΦ hΦs a).1 <|
    (hasSum_baseChangeCenterLift S hχ hm ξ).unique hz

/-- The lift is continuous, as a map to the completed enveloping algebra over `S`. -/
theorem continuous_completedEnvelopingBaseChangeHom_baseChangeCenterLift :
    Continuous fun ξ ↦ E (baseChangeCenterLift S hχ hm ξ) := by
  simpa only [completedEnvelopingBaseChangeHom_baseChangeCenterLift] using
    CompletedDifferential.continuous_centerLift _ (continuous_centerHom S hχ) hm

/-- The lift takes the prescribed values on the differentials of the coordinates. -/
@[simp]
theorem baseChangeCenterLift_d_coord (i : ι) (j : ℤ) :
    baseChangeCenterLift S hχ hm (d ι R (coord i j)) = m (i, j) := by
  apply (completedEnvelopingBaseChangeHom_bijective S Φ hΦ hΦs a).1
  rw [completedEnvelopingBaseChangeHom_baseChangeCenterLift,
    CompletedDifferential.centerLift_d_coord]

end Lift

end Center

end TauCeti.CurrentAlgebra
