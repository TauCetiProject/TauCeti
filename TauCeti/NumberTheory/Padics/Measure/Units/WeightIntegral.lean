/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.CompactMonoid
public import TauCeti.NumberTheory.Padics.Basic
public import TauCeti.NumberTheory.Padics.Measure.CompletedGroupAlgebra.ContinuousLift
public import TauCeti.NumberTheory.Padics.Measure.ExtendCoefficients.Algebra
public import TauCeti.NumberTheory.Padics.Measure.Units.Moments
public import TauCeti.NumberTheory.Padics.WeightSpace.Basic
public import TauCeti.NumberTheory.Padics.WeightSpace.Specialization
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Units
import Mathlib.NumberTheory.Padics.Complex
import TauCeti.NumberTheory.Padics.Complex.PadicIntAlgebra
import TauCeti.NumberTheory.Padics.FractionField

/-!
# Integrating weights against measures on `ℤ_pˣ`

Let `K` be a complete ultrametric normed commutative `ℚ_p`-algebra, such as `ℂ_p`. Integrating a
weight `κ : ℤ_pˣ → Kˣ` against a measure `μ ∈ D(ℤ_pˣ, K)` gives the *measure pairing*

`TauCeti.measurePairing K μ κ = ∫ κ(x) dμ(x)`,

a `K`-algebra homomorphism from the convolution algebra of `K`-valued measures to the algebra of
`K`-valued functions on weights. The weights separate `K`-valued measures
(`TauCeti.measurePairing_injective`), at every prime `p`. The power weights `x ↦ x ^ k` already
suffice: their integrals are the positive moments of `μ`, and a measure on `ℤ_pˣ` whose positive
moments vanish is zero (`AbstractMeasure.units_eq_zero_of_positive_moments`), because its
pushforward to `ℤ_p` then has constant Amice transform.

For a complete normed field `K` over `ℚ_p`, an integral measure `ν ∈ D(ℤ_pˣ, ℤ_p)` extends to a
`K`-valued measure of norm at most one, and pairing it with weights gives the *measure function*

`TauCeti.measureFun K ν κ = ∫ κ(x) dν(x)`

(`TauCeti.measurePairing_extendCoefficients`). It is a bounded function on the set of `K`-valued
weights; this is how an integral measure on `ℤ_pˣ`, such as a `p`-adic `L`-function, is evaluated
at weights. No topology on the set of weights or on measures is involved.

A field-valued weight takes values of norm one, because `ℤ_pˣ` is compact, so
`|measureFun K ν κ|` is at most the norm of the extended measure, which is at most one
(`TauCeti.norm_measureFun_le`, `TauCeti.norm_measureFun_le_one`). Every Dirac measure attains this
bound. Integration against a character is multiplicative for convolution, so `measureFun K` is a
ring homomorphism from the convolution ring of integral measures to the ring of `K`-valued
functions on weights. Since coefficient extension is injective, the weights also separate integral
measures (`TauCeti.measureFun_injective`).

Through `AbstractMeasure.completedGroupAlgebraEquiv`, integral measures on `ℤ_pˣ` are the elements
of the completed group algebra `Λ = ℤ_p[[ℤ_pˣ]]`, and a weight `κ` has a specialisation
`TauCeti.WeightSpace.specialization κ : Λ →A[ℤ_p] K`, the unique continuous `ℤ_p`-algebra
homomorphism sending `[x]` to `κ(x)`. The measure function is this specialisation:

`TauCeti.measureFun K ν κ = TauCeti.WeightSpace.specialization κ ν`

(`TauCeti.measureFun_eq_specialization`), because integrating `κ` is itself a continuous algebra
homomorphism on `Λ` with the same values at the group elements. The same holds for weights with
values in any complete ultrametric normed commutative `ℤ_p`-algebra
(`TauCeti.WeightSpace.specialization_completedGroupAlgebraEquiv`). In particular the
specialisation of `Λ` at a field-valued weight takes values in the ring of integers of `K`
(`TauCeti.WeightSpace.norm_specialization_le_one`).

## Main definitions

* `TauCeti.measurePairing K`: the `K`-algebra homomorphism `μ ↦ (κ ↦ ∫ κ dμ)` on `K`-valued
  measures.
* `TauCeti.measureFun K`: the ring homomorphism `ν ↦ (κ ↦ ∫ κ dν)` on integral measures.

## Main results

* `TauCeti.measurePairing_dirac`: `measurePairing K δ_x κ = κ(x)`.
* `TauCeti.measurePairing_injective`: weights separate `K`-valued measures.
* `TauCeti.measurePairing_extendCoefficients`: the measure function is the measure pairing of the
  extended measure.
* `TauCeti.measureFun_dirac`: `measureFun K δ_x κ = κ(x)`.
* `TauCeti.measureFun_inclusion_pow`: the integral of the power weight `x ↦ x ^ k` is the
  image in `K` of the moment `ν(x ↦ x ^ k)`.
* `TauCeti.norm_measureFun_le`, `TauCeti.norm_measureFun_le_one`: the bound
  `|measureFun K ν κ| ≤ ‖ν_K‖ ≤ 1`, attained by Dirac measures (`TauCeti.norm_measureFun_dirac`).
* `TauCeti.measureFun_injective`: weights separate integral measures.
* `TauCeti.WeightSpace.specialization_completedGroupAlgebraEquiv`,
  `TauCeti.measureFun_eq_specialization`: the specialisation of `ℤ_p[[ℤ_pˣ]]` at a weight is
  integration of the weight.
* `TauCeti.WeightSpace.norm_specialization_le_one`: the specialisation at a field-valued weight
  takes values in the closed unit ball.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, §§3.6 and 4,
  Definition 3.34, Lemma 3.36, Proposition 3.16 and Remark 3.47.
-/

public section

open AbstractMeasure ContinuousMonoidHom TauCeti.completedGroupAlgebra
open scoped AbstractMeasure

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

section MeasurePairing

variable (K : Type*) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]

/-- The *measure pairing* of `K`-valued measures on `ℤ_pˣ` with `K`-valued weights: a measure
`μ ∈ D(ℤ_pˣ, K)` goes to the function `κ ↦ ∫ κ dμ` on weights. It is a `K`-algebra homomorphism
for the convolution product of measures. -/
noncomputable def measurePairing : D(ℤ_[p]ˣ, K) →ₐ[K] (WeightSpace p K → K) :=
  AlgHom.pi fun κ ↦ κ.unitsVal.characterIntegralAlgHom

variable {K}

/-- The measure pairing integrates the weight against the measure. -/
@[simp]
theorem measurePairing_apply (μ : D(ℤ_[p]ˣ, K)) (κ : WeightSpace p K) :
    measurePairing K μ κ = μ κ.unitsVal.toContinuousMap :=
  (AlgHom.pi_apply _ μ κ).trans (characterIntegralAlgHom_apply _ μ)

/-- The measure pairing of a Dirac measure is evaluation of the weight. -/
theorem measurePairing_dirac (x : ℤ_[p]ˣ) (κ : WeightSpace p K) :
    measurePairing K (dirac K x) κ = κ x := by
  simp

end MeasurePairing

section Separation

variable (K : Type*) [NormedCommRing K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]
  [CompleteSpace K]

/-- **Weights separate measures on `ℤ_pˣ`**: a measure on `ℤ_pˣ` with values in a complete
ultrametric normed commutative `ℚ_p`-algebra `K`, such as `ℂ_p`, is determined by its integrals
against the `K`-valued weights. The power weights `x ↦ x ^ k` already suffice. -/
theorem measurePairing_injective : Function.Injective (measurePairing (p := p) K) := by
  -- The `ℤ_p`-algebra structure of `K` through `ℚ_p`, and its absence of additive torsion.
  let : Algebra ℤ_[p] K := Algebra.compHom K (algebraMap ℤ_[p] ℚ_[p])
  have : IsBoundedSMul ℤ_[p] K := .of_norm_smul_le fun r x ↦ norm_smul_le (r : ℚ_[p]) x
  let : Module ℚ K := Module.compHom K (algebraMap ℚ ℚ_[p])
  have := HasUniqueDiv.of_module_rat (M := K)
  refine (injective_iff_map_eq_zero _).2 fun μ hμ ↦
    units_eq_zero_of_positive_moments μ fun k _ ↦ ?_
  have h := congrFun hμ (WeightSpace.inclusion K ^ k)
  rw [measurePairing_apply, Pi.zero_apply] at h
  convert h using 2
  ext u
  simp [Algebra.compHom_smul_def, Algebra.smul_def]

end Separation

section MeasureFun

variable (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]
  [CompleteSpace K]

/-- The *measure function* of integral measures on `ℤ_pˣ` with values in a complete normed
`ℚ_p`-algebra `K`: a measure `ν ∈ D(ℤ_pˣ, ℤ_p)` goes to the function `κ ↦ ∫ κ dν_K` on
`K`-valued weights, where `ν_K` is the coefficient extension of `ν` to `K`. It is a ring
homomorphism for the convolution product of measures. -/
noncomputable def measureFun : D(ℤ_[p]ˣ, ℤ_[p]) →+* (WeightSpace p K → K) :=
  RingHom.pi fun κ ↦
    κ.unitsVal.extendedCharacterRingHom (padicIntAlgebraMap p K)
      (norm_padicIntAlgebraMap_le_one norm_one.le)

variable {K}

/-- The measure function integrates the weight against the coefficient extension of the
measure. -/
theorem measureFun_apply (ν : D(ℤ_[p]ˣ, ℤ_[p])) (κ : WeightSpace p K) :
    measureFun K ν κ =
      extendCoefficients (padicIntAlgebraMap p K) (norm_padicIntAlgebraMap_le_one norm_one.le) ν
        κ.unitsVal.toContinuousMap :=
  extendedCharacterRingHom_apply _ _ _ ν

/-- The measure function of an integral measure is the measure pairing of its coefficient
extension. -/
theorem measurePairing_extendCoefficients (ν : D(ℤ_[p]ˣ, ℤ_[p])) :
    measurePairing K (extendCoefficients (padicIntAlgebraMap p K)
      (norm_padicIntAlgebraMap_le_one norm_one.le) ν) = measureFun K ν :=
  funext fun κ ↦ by rw [measurePairing_apply, measureFun_apply]

/-- The measure function of a Dirac measure is evaluation of the weight. -/
@[simp]
theorem measureFun_dirac (x : ℤ_[p]ˣ) (κ : WeightSpace p K) :
    measureFun K (dirac ℤ_[p] x) κ = κ x :=
  (extendedCharacterRingHom_dirac _ _ _ x).trans (κ.unitsVal_apply x)

/-- The integral of the power weight `x ↦ x ^ k` is the image in `K` of the moment
`ν(x ↦ x ^ k)`. -/
theorem measureFun_inclusion_pow (ν : D(ℤ_[p]ˣ, ℤ_[p])) (k : ℕ) :
    measureFun K ν (WeightSpace.inclusion K ^ k) =
      padicIntAlgebraMap p K (ν (PadicInt.unitsPowCharacter p k).toContinuousMap) := by
  rw [← characterIntegralAlgHom_apply]
  exact extendedCharacterRingHom_apply_eq_characterIntegralAlgHom _ _ _
    (continuous_padicIntAlgebraMap (continuous_algebraMap ℚ_[p] K)) _
    (fun x ↦ by simp [pow_apply]) ν

/-- Dirac measures attain the bound `norm_measureFun_le_one` at every weight. -/
theorem norm_measureFun_dirac (x : ℤ_[p]ˣ) (κ : WeightSpace p K) :
    ‖measureFun K (dirac ℤ_[p] x) κ‖ = 1 := by
  simpa using norm_apply_eq_one_of_compactSpace κ x

variable (K) in
/-- **Weights separate integral measures**: an integral measure on `ℤ_pˣ` is determined by its
integrals against the `K`-valued weights. The power weights `x ↦ x ^ k` already suffice. -/
theorem measureFun_injective : Function.Injective (measureFun (p := p) K) := fun ν ν' h ↦
  extendCoefficients_injective _ (norm_padicIntAlgebraMap_le_one norm_one.le)
    padicIntAlgebraMap_injective <| measurePairing_injective K <| by
    rw [measurePairing_extendCoefficients, measurePairing_extendCoefficients, h]

end MeasureFun

section Norm

variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]
  [CompleteSpace K]

/-- The measure function is bounded by the norm of the coefficient extension of the measure. -/
theorem norm_measureFun_le (ν : D(ℤ_[p]ˣ, ℤ_[p])) (κ : WeightSpace p K) :
    ‖measureFun K ν κ‖ ≤ ‖toCLMEquiv
      (extendCoefficients (padicIntAlgebraMap p K) (norm_padicIntAlgebraMap_le_one norm_one.le)
        ν)‖ := by
  -- The weight takes values of norm one, so its test function has norm at most one.
  have hκ : ‖κ.unitsVal.toContinuousMap‖ ≤ 1 :=
    (ContinuousMap.norm_le _ zero_le_one).2 fun x ↦ by
      simpa using (norm_apply_eq_one_of_compactSpace κ x).le
  rw [measureFun_apply, ← coe_toCLMEquiv]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hκ)

/-- The measure function of an integral measure takes values in the closed unit ball. -/
theorem norm_measureFun_le_one (ν : D(ℤ_[p]ˣ, ℤ_[p])) (κ : WeightSpace p K) :
    ‖measureFun K ν κ‖ ≤ 1 :=
  (norm_measureFun_le ν κ).trans
    (norm_toCLMEquiv_extendCoefficients_le _ (norm_padicIntAlgebraMap_le_one norm_one.le) ν)

end Norm

/-! ### Specialisation of the completed group algebra -/

namespace WeightSpace

variable {R : Type*} [NormedCommRing R] [CompleteSpace R] [IsUltrametricDist R]
  [Algebra ℤ_[p] R] [ContinuousSMul ℤ_[p] R] {B : ℝ}

/-- **Specialisation is integration.** For a weight `κ` with values in a complete ultrametric
normed commutative `ℤ_p`-algebra `R` with continuous scalar action, and an integral measure `ν` on
`ℤ_pˣ`, the specialisation at `κ` of the element of `ν` in `ℤ_p[[ℤ_pˣ]]` is the integral of `κ`
against the coefficient extension of `ν` to `R`. -/
theorem specialization_completedGroupAlgebraEquiv (κ : WeightSpace p R)
    (hj : ∀ a, ‖algebraMap ℤ_[p] R a‖ ≤ B) (ν : D(ℤ_[p]ˣ, ℤ_[p])) :
    κ.specialization (completedGroupAlgebraEquiv ν) =
      κ.unitsVal.extendedCharacterRingHom (algebraMap ℤ_[p] R) hj ν := by
  -- The continuous lift of `κ` is a continuous algebra homomorphism extending `κ`, hence the
  -- specialisation.
  have h := eq_specialization κ
    (φ := ⟨continuousLiftOfCompleteSpace (R := ℤ_[p]) (κ.unitsVal : ℤ_[p]ˣ →* R)
      κ.unitsVal.continuous, continuous_continuousLiftOfCompleteSpace _ _⟩) fun x ↦ by simp
  rw [extendedCharacterRingHom_eq_continuousLiftOfCompleteSpace, ← h, ContinuousAlgHom.coe_mk']

end WeightSpace

section FieldSpecialization

variable {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]
  [CompleteSpace K] [Algebra ℤ_[p] K] [ContinuousSMul ℤ_[p] K]

/-- **The measure function is the specialisation.** For an integral measure `ν` on `ℤ_pˣ` and a
weight `κ` with values in a complete normed field `K` over `ℚ_p`, such as `ℂ_p`, the measure
function `∫ κ dν` is the value at the element of `ν` in `ℤ_p[[ℤ_pˣ]]` of the specialisation at
`κ`, the unique continuous `ℤ_p`-algebra homomorphism `ℤ_p[[ℤ_pˣ]] → K` sending `[x]` to `κ(x)`. -/
theorem measureFun_eq_specialization (ν : D(ℤ_[p]ˣ, ℤ_[p])) (κ : WeightSpace p K) :
    measureFun K ν κ = κ.specialization (completedGroupAlgebraEquiv ν) := by
  -- A continuous `ℤ_p`-algebra structure on `K` is the one through `ℚ_p`: continuous ring
  -- homomorphisms out of `ℤ_p` agree.
  have halg : algebraMap ℤ_[p] K = padicIntAlgebraMap p K :=
    PadicInt.ringHom_ext_of_continuous (continuous_algebraMap ℤ_[p] K)
      (continuous_padicIntAlgebraMap (continuous_algebraMap ℚ_[p] K))
  have hj : ∀ a, ‖algebraMap ℤ_[p] K a‖ ≤ 1 :=
    halg ▸ norm_padicIntAlgebraMap_le_one norm_one.le
  -- The two coefficient extensions are along the same ring homomorphism.
  have hext : ∀ (j : ℤ_[p] →+* K) (hj' : ∀ a, ‖j a‖ ≤ 1), j = padicIntAlgebraMap p K →
      extendCoefficients j hj' ν = extendCoefficients (padicIntAlgebraMap p K)
        (norm_padicIntAlgebraMap_le_one norm_one.le) ν := by
    rintro _ _ rfl
    rfl
  rw [WeightSpace.specialization_completedGroupAlgebraEquiv κ hj, measureFun_apply,
    extendedCharacterRingHom_apply, hext _ hj halg]

/-- The specialisation of `ℤ_p[[ℤ_pˣ]]` at a weight with values in a complete normed field `K`
over `ℚ_p` takes values in the closed unit ball of `K`, its ring of integers. -/
theorem WeightSpace.norm_specialization_le_one (κ : WeightSpace p K)
    (x : completedGroupAlgebra ℤ_[p] ℤ_[p]ˣ) : ‖κ.specialization x‖ ≤ 1 := by
  -- `norm_measureFun_le_one` asks for a `NontriviallyNormedField`; the image of `p`, of norm
  -- `p⁻¹`, provides one. `ofNormNeOne` keeps the given `NormedField K`, so the measure function
  -- below is the same under both instances.
  have hp : ‖algebraMap ℚ_[p] K p‖ = (p : ℝ)⁻¹ := by rw [norm_algebraMap', Padic.norm_p]
  let : NontriviallyNormedField K := .ofNormNeOne ⟨algebraMap ℚ_[p] K p,
    (map_ne_zero _).2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero),
    hp ▸ inv_ne_one.2 ((Nat.cast_ne_one (R := ℝ)).2 (Fact.out : p.Prime).ne_one)⟩
  rw [← completedGroupAlgebraEquiv.apply_symm_apply x, ← measureFun_eq_specialization]
  exact norm_measureFun_le_one _ κ

end FieldSpecialization

/-! The measure function is additive on sums and multiplicative on convolutions of Dirac
measures, and `δ_a - δ_b` vanishes at the trivial weight but not at the weight `x ↦ x`. Over
`ℂ_p` the weights separate bounded measures at every prime. -/

section Examples

variable {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]
  [CompleteSpace K]

example (a b : ℤ_[p]ˣ) (κ : WeightSpace p K) :
    measureFun K (dirac ℤ_[p] a + dirac ℤ_[p] b) κ = κ a + κ b := by
  simp

example (a b : ℤ_[p]ˣ) (κ : WeightSpace p K) :
    measureFun K (dirac ℤ_[p] a * dirac ℤ_[p] b) κ = κ a * κ b := by
  simp [dirac_mul_dirac]

example (a b : ℤ_[p]ˣ) : measureFun K (dirac ℤ_[p] a - dirac ℤ_[p] b) 1 = 0 := by
  simp

example {a b : ℤ_[p]ˣ} (hab : a ≠ b) :
    measureFun K (dirac ℤ_[p] a - dirac ℤ_[p] b) (WeightSpace.inclusion K) ≠ 0 := by
  simpa [sub_eq_zero, PadicInt.coe_inj, Units.val_inj] using hab

/-- Over `ℂ_p`, at every prime `p`, a bounded measure on `ℤ_pˣ` is determined by its integrals
against the weights. -/
example : Function.Injective (measurePairing (p := p) ℂ_[p]) :=
  measurePairing_injective ℂ_[p]

/-- Over `ℂ_p`, the measure function of an integral measure is bounded by one. -/
example (ν : D(ℤ_[p]ˣ, ℤ_[p])) (κ : WeightSpace p ℂ_[p]) : ‖measureFun ℂ_[p] ν κ‖ ≤ 1 :=
  norm_measureFun_le_one ν κ

/-- Over `ℂ_p`, the measure function of an integral measure is its specialisation, which takes
values in the ring of integers. -/
example (ν : D(ℤ_[p]ˣ, ℤ_[p])) (κ : WeightSpace p ℂ_[p]) :
    measureFun ℂ_[p] ν κ = κ.specialization (completedGroupAlgebraEquiv ν) ∧
      ‖κ.specialization (completedGroupAlgebraEquiv ν)‖ ≤ 1 :=
  ⟨measureFun_eq_specialization ν κ, WeightSpace.norm_specialization_le_one κ _⟩

end Examples

end TauCeti
