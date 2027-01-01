/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.BaseChange.Completion
public import TauCeti.Algebra.Lie.Current.Sugawara.CompletedDifferential
public import TauCeti.Algebra.Lie.Derivation.BaseChange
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

Convergent series of derivations of `Û`, with coefficients in `Û`, extend termwise to `S ⊗[R] Û`.

The main case is the following. Let `L` be a finite-dimensional Lie algebra over a field `K` with
nondegenerate Killing form `κ`, and let `Û` be the completed enveloping algebra at the critical
level `2 a Φ = κ`. The functions on `PGL₂`-opers map to the center of `Û`, by
`ψ q_j = (6 / dim L) S_{-j-2}` for the Segal--Sugawara modes `Sₙ`, and a continuous differential
`ξ = ∑ⱼ f_j dq_j` gives the derivation
`D_ξ = ∑ⱼ ψ (f_j) (6 / dim L) a⁻¹ t^{-j-1} d/dt` of `Û`
(`TauCeti.CurrentAlgebra.hasSum_completedLevelDividedDerivation_sugawaraOperLift`).

For every commutative `K`-algebra `S`, the extension of `D_ξ` to `S ⊗[K] Û` is given by the same
series, which converges in `Û_S`.

## Main definitions

* `TauCeti.CurrentAlgebra.baseChangeCenterLift`: the semilinear map
  `∑ f_(i,j) dq_(i,j) ↦ ∑ (1 ⊗ χ (f_(i,j))) m_(i,j)`, with values in `S ⊗[R] Û`.

## Main results

* `TauCeti.CurrentAlgebra.summable_completedEnvelopingBaseChangeHom_coeff_mul`: the convergence of
  the series with coefficients in the center of `Û`.
* `TauCeti.CurrentAlgebra.hasSum_baseChangeCenterLift`,
  `TauCeti.CurrentAlgebra.baseChangeCenterLift_eq_of_hasSum`: the values of the semilinear map are
  characterized by the series.
* `TauCeti.CurrentAlgebra.hasSum_completedEnvelopingBaseChangeHom_baseChange_derivation`: the
  extension of a convergent series of derivations.
* `hasSum_baseChange_completedLevelDividedDerivation_sugawaraOperLift`, in the namespace
  `TauCeti.CurrentAlgebra`: the extension of `D_ξ` as a convergent series.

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

variable {R L : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S] [LieRing L]
  [LieAlgebra R L] {Φ : LinearMap.BilinForm R L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : R}

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "ÛS" => CompletedEnveloping (Φ.baseChange S) (hΦ.baseChange S)
  (LinearMap.BilinForm.isSymm_baseChange S hΦs) (algebraMap R S a)
local notation "E" => completedEnvelopingBaseChangeHom S Φ hΦ hΦs a

/-- The elements `1 ⊗ χ f` give a continuous homomorphism to the center of the completed enveloping
algebra over `S`, for the structure of an `R`-algebra on it given by `R → S`. -/
private theorem exists_centerHom [Module.Finite R S] {ι : Type*}
    {χ : LaurentCoordinateAlgebra ι R →ₐ[R] Subalgebra.center R Û} (hχ : Continuous χ) :
    letI : Algebra R ÛS := Algebra.compHom _ (algebraMap R S)
    ∃ c : LaurentCoordinateAlgebra ι R →ₐ[R] Subalgebra.center R ÛS,
      Continuous c ∧ ∀ f, (c f : ÛS) = E (1 ⊗ₜ (χ f : Û)) := by
  let : Algebra R ÛS := Algebra.compHom _ (algebraMap R S)
  have : IsScalarTower R S ÛS := .of_algebraMap_eq fun _ ↦ rfl
  let g := (E).restrictScalars R
  -- The elements `1 ⊗ χ f` have central images, since the comparison is surjective.
  let c : LaurentCoordinateAlgebra ι R →ₐ[R] Subalgebra.center R ÛS :=
    (g.comp (Algebra.TensorProduct.includeRight.comp
      ((Subalgebra.center R _).val.comp χ))).codRestrict _ fun f ↦
        Subalgebra.map_center_le_center (f := g)
          (completedEnvelopingBaseChangeHom_surjective S Φ hΦ hΦs a)
          ⟨_, Algebra.TensorProduct.tmul_mem_center (one_mem _) (χ f).property, rfl⟩
  have hc_apply (f : LaurentCoordinateAlgebra ι R) :
      (c f : ÛS) = E (1 ⊗ₜ (χ f : Û)) := by
    simp [c, g]
  refine ⟨c, ?_, hc_apply⟩
  rw [continuous_induced_rng]
  simpa only [Function.comp_def, hc_apply] using
    (continuous_completedEnvelopingBaseChangeHom_tmul S Φ hΦ hΦs a 1).comp
      (continuous_subtypeVal.comp hχ)

/-- **Series with coefficients in the center of `Û`.** Let `χ` be a continuous homomorphism from the
coordinate algebra of Laurent tuples to the center of `Û`, and let `ξ = ∑ f_(i,j) dq_(i,j)` be a
continuous differential. For a finite `R`-module `S`, the series `∑ (1 ⊗ χ (f_(i,j))) m_(i,j)`
converges in the completed enveloping algebra over `S` if the `m_(i,j)` tend to zero as `j → -∞`,
uniformly in `i`. -/
theorem summable_completedEnvelopingBaseChangeHom_coeff_mul [Module.Finite R S] {ι : Type*}
    {χ : LaurentCoordinateAlgebra ι R →ₐ[R] Subalgebra.center R Û} (hχ : Continuous χ)
    {m : ι × ℤ → ÛS} (hm : Tendsto m (comap Prod.snd atBot) (𝓝 0))
    (ξ : CompletedDifferential ι R) :
    Summable fun p : ι × ℤ ↦ E (1 ⊗ₜ (χ (CompletedDifferential.coeff p ξ) : Û)) * m p := by
  let : Algebra R ÛS := Algebra.compHom _ (algebraMap R S)
  obtain ⟨c, hc, hc_apply⟩ := exists_centerHom S hχ
  simpa only [hc_apply] using (CompletedDifferential.hasSum_centerLift c hc hm ξ).summable

section Lift

variable [Module.Finite R S] [Module.Projective R S] {ι : Type*}
  {χ : LaurentCoordinateAlgebra ι R →ₐ[R] Subalgebra.center R (CompletedEnveloping Φ hΦ hΦs a)}
  (hχ : Continuous χ) {m : ι × ℤ → S ⊗[R] CompletedEnveloping Φ hΦ hΦs a}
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
    (∑' p, E (1 ⊗ₜ (χ (CompletedDifferential.coeff p ξ) : Û)) * E (m p))
  map_add' ξ η := by
    rw [← map_add, ← (summable_completedEnvelopingBaseChangeHom_coeff_mul S hχ hm ξ).tsum_add
      (summable_completedEnvelopingBaseChangeHom_coeff_mul S hχ hm η)]
    simp only [map_add, Subalgebra.coe_add, tmul_add, add_mul]
  map_smul' f ξ := by
    rw [AlgEquiv.symm_apply_eq, smul_eq_mul, map_mul, AlgEquiv.apply_symm_apply,
      completedEnvelopingBaseChangeEquiv_apply,
      ← (summable_completedEnvelopingBaseChangeHom_coeff_mul S hχ hm ξ).tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    have h : (1 : S) ⊗ₜ[R] (χ (CompletedDifferential.coeff p (f • ξ)) : Û) =
        1 ⊗ₜ (χ f : Û) * 1 ⊗ₜ (χ (CompletedDifferential.coeff p ξ) : Û) := by
      rw [map_smul, smul_eq_mul, map_mul χ, Subalgebra.coe_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [h, map_mul, mul_assoc]
    simp only [RingHom.coe_coe, AlgHom.comp_apply, Subalgebra.val_apply,
      Algebra.TensorProduct.includeRight_apply]

/-- The value of the lift is the sum of its series, in the completed enveloping algebra over `S`. -/
theorem hasSum_baseChangeCenterLift (ξ : CompletedDifferential ι R) :
    HasSum (fun p ↦ E (1 ⊗ₜ (χ (CompletedDifferential.coeff p ξ) : Û) * m p))
      (E (baseChangeCenterLift S hχ hm ξ)) := by
  have h : E (baseChangeCenterLift S hχ hm ξ) =
      ∑' p, E (1 ⊗ₜ (χ (CompletedDifferential.coeff p ξ) : Û)) * E (m p) :=
    (completedEnvelopingBaseChangeEquiv_apply ..).symm.trans (AlgEquiv.apply_symm_apply _ _)
  simpa only [map_mul, h] using
    (summable_completedEnvelopingBaseChangeHom_coeff_mul S hχ hm ξ).hasSum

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
  let : Algebra R ÛS := Algebra.compHom _ (algebraMap R S)
  obtain ⟨c, hc, hc_apply⟩ := exists_centerHom S hχ
  refine (CompletedDifferential.continuous_centerLift c hc hm).congr fun ξ ↦ ?_
  refine (CompletedDifferential.hasSum_centerLift c hc hm ξ).unique ?_
  simpa only [hc_apply, map_mul] using hasSum_baseChangeCenterLift S hχ hm ξ

/-- The lift takes the prescribed values on the differentials of the coordinates. -/
@[simp]
theorem baseChangeCenterLift_d_coord (i : ι) (j : ℤ) :
    baseChangeCenterLift S hχ hm (d ι R (coord i j)) = m (i, j) := by
  classical
  refine baseChangeCenterLift_eq_of_hasSum hχ hm ?_
  convert hasSum_single (i, j) fun p hp ↦ ?_ using 1
  · simp [← Algebra.TensorProduct.one_def]
  · simp [hp]

end Lift

/-- **The extension of a convergent series of derivations.** If the series `∑ zₚ δₚ` of derivations
of `Û`, with coefficients `zₚ` in `Û`, converges pointwise to the derivation `D`, then the series
`∑ (1 ⊗ zₚ) (S ⊗ δₚ)` converges pointwise to `S ⊗ D`, in the completed enveloping algebra over
`S`. -/
theorem hasSum_completedEnvelopingBaseChangeHom_baseChange_derivation {ι : Type*} {z : ι → Û}
    {δ : ι → derivationLieAlgebra R Û} {D : derivationLieAlgebra R Û}
    (h : ∀ x, HasSum (fun p ↦ z p * (δ p : Module.End R Û) x) ((D : Module.End R Û) x))
    (y : S ⊗[R] Û) :
    HasSum (fun p ↦ E (1 ⊗ₜ z p *
        (derivationLieAlgebra.baseChange S (δ p) : Module.End S (S ⊗[R] Û)) y))
      (E ((derivationLieAlgebra.baseChange S D : Module.End S (S ⊗[R] Û)) y)) := by
  induction y using TensorProduct.inductionOn with
  | add y w hy hw => simpa only [map_add, mul_add] using hy.add hw
  | tmul s x =>
    have := (h x).map
      ((E).toLinearMap.toAddMonoidHom.comp (TensorProduct.mk R S Û s).toAddMonoidHom)
      (continuous_completedEnvelopingBaseChangeHom_tmul S Φ hΦ hΦs a s)
    simpa only [derivationLieAlgebra.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      Function.comp_def, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      AlgHom.toLinearMap_apply, TensorProduct.mk_apply] using this

end Center

section Sugawara

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L] (S : Type*) [CommRing S] [Algebra K S]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}
  (h : (2 * a) • Φ = killingForm K L)

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "E" => completedEnvelopingBaseChangeHom S Φ hΦ hΦs a
local notation "ψ" => sugawaraOperHom hΦ hΦs h
local notation "λ₀" => (6 / Module.finrank K L * a⁻¹ : K)
local notation "D[" p "]" => vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a
  (HahnSeries.single (-Prod.snd p - 1) 1)
local notation "D₀" => completedLevelDividedDerivation (continuous_sugawaraOperHom hΦ hΦs h)
  (tendsto_sugawaraOperLift hΦ hΦs h)

/-- **The extension of `D_ξ` to `S ⊗[K] Û` as a convergent series**, in the completed enveloping
algebra over `S`. -/
theorem hasSum_baseChange_completedLevelDividedDerivation_sugawaraOperLift
    (ξ : CompletedDifferential Unit K) (z : S ⊗[K] Û) :
    HasSum (fun p : Unit × ℤ ↦ E (1 ⊗ₜ (ψ (CompletedDifferential.coeff p ξ) : Û) *
        (derivationLieAlgebra.baseChange S (λ₀ • D[p]) : Module.End S (S ⊗[K] Û)) z))
      (E ((derivationLieAlgebra.baseChange S (D₀ ξ : derivationLieAlgebra K Û) :
        Module.End S (S ⊗[K] Û)) z)) :=
  hasSum_completedEnvelopingBaseChangeHom_baseChange_derivation S
    (fun x ↦ by simpa using
      hasSum_completedLevelDividedDerivation_sugawaraOperLift hΦ hΦs h ξ x) z

end Sugawara

end TauCeti.CurrentAlgebra
