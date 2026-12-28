/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.GroupLike
public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.Algebra.HopfAlgebra.Form.BaseChange
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.CoefficientRing.Laurent
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Coproduct
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.Specialization
import TauCeti.Algebra.HopfAlgebra.Form.LaurentPolynomial
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.BaseChange
import TauCeti.RingTheory.Flat.TorsionFree

/-!
# The Hopf algebra structure on the specialized integral form

Let `A = ℤ[v, v⁻¹]`, let `U_A` be Lusztig's integral form inside `U_v` over `ℚ(v) = Frac A`, and let
`U_R = R ⊗_A U_A` for a commutative `A`-algebra `R` (`IntegralFormBaseChange D R`). The coproduct of
`U_v` maps `U_A` into the image of `U_A ⊗_A U_A` in `U_v ⊗ U_v`
(`isStableUnderHopfOps_integralForm`). This file makes `U_R` a Hopf algebra over `R` under the
condition `IsIntegralFormTensorSeparated D R`: the kernel of
`U_A ⊗_A U_A ⊗_A U_A → U_v ⊗ U_v ⊗ U_v` vanishes after base change to `R`. The condition is a
proposition, so the Hopf structure does not depend on how it is verified. It holds in the following
cases, for every Cartan datum.

* `R` is a `ℚ`-algebra. So `U_k` is a Hopf algebra for every field `k` of characteristic zero, at
  every parameter, including all roots of unity. Here `ℚ[v, v⁻¹]` is a principal ideal domain, and
  `U_A` becomes flat over it because it is torsion-free.
* `R` is an algebra over a localization of `A` which is a Dedekind domain
  (`IsIntegralFormTensorSeparated.of_isDedekindDomain`,
  `IsIntegralFormTensorSeparated.of_isScalarTower`).
* In particular, `R` is the Serre coefficient ring or a field of any characteristic in which
  the Laurent parameter has infinite multiplicative order
  (`IsIntegralFormTensorSeparated.of_isGenericQuantumParameter`).
* `R` is arbitrary and `U_A` is flat over `A`. Flatness of `U_A` is not proved here.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegralFormTensorSeparated D R`: the condition on `R`.
* `TauCeti.QuantizedEnvelopingAlgebra.instHopfAlgebraBaseChange`: the Hopf algebra `U_R`.
* `TauCeti.QuantizedEnvelopingAlgebra.integralFormBaseChangeCancelBialgEquiv`:
  `R' ⊗[R] U_R ≃ U_(R')` as bialgebras.

## Main results

* `comul_specializedK`, `comul_specializedDividedE`, `comul_specializedDividedF`,
  `comul_specializedToralBinomial`, `comul_specializedSimpleToralBinomial`: the coproduct on the
  generators of `U_R`.
* `counit_specializedK`, `counit_specializedDividedE`, `counit_specializedDividedF`,
  `counit_specializedToralBinomial`, `counit_specializedSimpleToralBinomial`: the counit on the
  generators of `U_R`.
* `isGroupLikeElem_specializedK`: `K_y` is group-like in `U_R`.
* `antipode_specializedK`, `antipode_specializedDividedE`, `antipode_specializedDividedF`,
  `antipode_specializedToralBinomial`: the antipode on generators of `U_R`.
* `antipode_specializedToralBinomialPow`, `antipode_specializedSimpleToralBinomial`: the antipode on
  the toral binomials in `v^d`, and on `[Kᵢ; 0 choose m]`.
* `counit_integralFormBaseChange_tmul`, `antipode_integralFormBaseChange_tmul`: the counit and the
  antipode are the base changes of those of `U_A`.
* `antipode_antipode_specializedDividedE`, `antipode_antipode_specializedDividedF`: the square of
  the antipode multiplies `Eᵢ^(n)` and `Fᵢ^(n)` by powers of `v`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open LaurentPolynomial Finset
open scoped TensorProduct nonZeroDivisors

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] (D : CartanDatum ι X Y)
  (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-- The condition on `R` under which the Hopf operations of `U_v` descend to `U_R = R ⊗_A U_A`: the
kernel of `U_A ⊗_A (U_A ⊗_A U_A) → U_v ⊗ (U_v ⊗ U_v)` vanishes after base change to `R`. -/
abbrev IsIntegralFormTensorSeparated : Prop :=
  (integralForm D (FractionRing ℤ[T;T⁻¹])).IsTensorSeparated (FractionRing ℤ[T;T⁻¹]) R

/-- `U_A` spans `U_v` over the field of fractions of `ℤ[v, v⁻¹]`. -/
theorem span_integralForm_fractionRing_eq_top :
    Submodule.span (FractionRing ℤ[T;T⁻¹]) (integralForm D (FractionRing ℤ[T;T⁻¹]) :
      Set (QuantizedEnvelopingAlgebra D (laurentParameter (FractionRing ℤ[T;T⁻¹])))) = ⊤ :=
  span_integralForm_eq_top D _ fun i =>
    ((isGenericQuantumParameter_laurentParameter _).pow (D.symmetrizer_pos i)).sub_inv_ne_zero

variable {R} in
/-- The condition passes from `R` to every `R`-algebra. -/
theorem IsIntegralFormTensorSeparated.of_isScalarTower (R' : Type*) [CommRing R']
    [Algebra ℤ[T;T⁻¹] R'] [Algebra R R'] [IsScalarTower ℤ[T;T⁻¹] R R']
    [IsIntegralFormTensorSeparated D R] :
    IsIntegralFormTensorSeparated D R' :=
  Subalgebra.IsTensorSeparated.of_isScalarTower (S := R) R'

/-- The condition holds if `U_R` is flat over `R` and `ℤ[v, v⁻¹] → R` maps nonzero elements to
nonzerodivisors. -/
theorem IsIntegralFormTensorSeparated.of_flat [Module.Flat R (IntegralFormBaseChange D R)]
    (hR : ℤ[T;T⁻¹]⁰ ≤ R⁰.comap (algebraMap ℤ[T;T⁻¹] R)) : IsIntegralFormTensorSeparated D R :=
  Subalgebra.IsTensorSeparated.of_flat ℤ[T;T⁻¹]⁰ (span_integralForm_fractionRing_eq_top D) hR

/-- The condition holds for every localization of `ℤ[v, v⁻¹]` which is a Dedekind domain, because
`U_A` is torsion-free. -/
theorem IsIntegralFormTensorSeparated.of_isDedekindDomain (N : Submonoid ℤ[T;T⁻¹])
    [IsLocalization N R] [IsDedekindDomain R] : IsIntegralFormTensorSeparated D R := by
  have : Module.IsTorsionFree ℤ[T;T⁻¹]
      (QuantizedEnvelopingAlgebra D (laurentParameter (FractionRing ℤ[T;T⁻¹]))) :=
    .trans_faithfulSMul _ (FractionRing ℤ[T;T⁻¹]) _
  exact Subalgebra.IsTensorSeparated.of_isDedekindDomain ℤ[T;T⁻¹]⁰ le_rfl
    (span_integralForm_fractionRing_eq_top D) N

/-- If `U_A` is flat over `ℤ[v, v⁻¹]`, the condition holds for every `R`. -/
instance [Module.Flat ℤ[T;T⁻¹] (integralForm D (FractionRing ℤ[T;T⁻¹]))] :
    IsIntegralFormTensorSeparated D R :=
  have : IsIntegralFormTensorSeparated D ℤ[T;T⁻¹] := .of_flat D _ le_rfl
  .of_isScalarTower (R := ℤ[T;T⁻¹]) D R

/-- The condition holds for every `ℚ`-algebra `R`, and every Cartan datum. The map `ℤ[v, v⁻¹] → R`
factors through the principal ideal domain `ℚ[v, v⁻¹]`. -/
instance [Algebra ℚ R] : IsIntegralFormTensorSeparated D R :=
  .of_rat_algebra (span_integralForm_fractionRing_eq_top D) R

/-- The Serre coefficient ring is a principal ideal domain obtained by localization. -/
instance : IsIntegralFormTensorSeparated D SerreCoefficientRing :=
  .of_isDedekindDomain D _ (Algebra.algebraMapSubmonoid ℤ[T;T⁻¹] serreCoefficientDenominators)

open SerreCoefficientRing in
/-- At a generic parameter the Hopf operations descend to the specialized integral form
by base change from the Serre coefficient ring. -/
theorem IsIntegralFormTensorSeparated.of_isGenericQuantumParameter
    (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K]
    (h : IsGenericQuantumParameter (laurentParameter K)) : IsIntegralFormTensorSeparated D K := by
  let := laurentAlgebra K h
  have := isScalarTower_laurentAlgebra K h
  exact .of_isScalarTower (R := SerreCoefficientRing) D K

variable [IsIntegralFormTensorSeparated D R]

/-- **The Hopf algebra `U_R = R ⊗_A U_A`** over `R`, with the operations induced from `U_v`, under
the condition `IsIntegralFormTensorSeparated D R`. -/
noncomputable instance instHopfAlgebraBaseChange : HopfAlgebra R (IntegralFormBaseChange D R) :=
  isStableUnderHopfOps_integralForm.baseChangeHopfAlgebra R

/-- The comultiplication of `U_R` is the one induced from `U_v`. -/
private theorem comul_integralFormBaseChange (x : IntegralFormBaseChange D R) :
    Coalgebra.comul (R := R) x = isStableUnderHopfOps_integralForm.baseChangeComul R x :=
  isStableUnderHopfOps_integralForm.comul_baseChangeBialgebra R x

/-- The counit of `U_R` is the one induced from `U_v`. -/
private theorem counit_integralFormBaseChange (x : IntegralFormBaseChange D R) :
    Coalgebra.counit (R := R) x = isStableUnderHopfOps_integralForm.baseChangeCounit R x :=
  isStableUnderHopfOps_integralForm.counit_baseChangeBialgebra R x

/-- The antipode of `U_R` is the one induced from `U_v`. -/
private theorem antipode_integralFormBaseChange :
    HopfAlgebra.antipode R (A := IntegralFormBaseChange D R) =
      isStableUnderHopfOps_integralForm.antipode.baseChange R :=
  isStableUnderHopfOps_integralForm.antipode_baseChangeHopfAlgebra R

/-- The coproduct of `1 ⊗ x` in `U_R` is the image of any lift of `Δ(x)` to `U_A ⊗_A U_A`. -/
theorem comul_integralFormBaseChange_one_tmul (x : integralForm D (FractionRing ℤ[T;T⁻¹]))
    (t : integralForm D (FractionRing ℤ[T;T⁻¹]) ⊗[ℤ[T;T⁻¹]]
      integralForm D (FractionRing ℤ[T;T⁻¹]))
    (h : Subalgebra.tensorSquareMap (FractionRing ℤ[T;T⁻¹]) (integralForm D _) t =
      comulAlgHom D _
        (x : QuantizedEnvelopingAlgebra D (laurentParameter (FractionRing ℤ[T;T⁻¹])))) :
    Coalgebra.comul (R := R) (1 ⊗ₜ x : IntegralFormBaseChange D R) =
      Algebra.TensorProduct.baseChangeSquare ℤ[T;T⁻¹] R
        (integralForm D (FractionRing ℤ[T;T⁻¹])) t := by
  rw [comul_integralFormBaseChange]
  exact isStableUnderHopfOps_integralForm.baseChangeComul_one_tmul R x t
    (by rw [h, bialgebra_comul, AlgHom.toLinearMap_apply])

/-- The counit of `U_R` is the base change of the counit of `U_A`. -/
@[simp] theorem counit_integralFormBaseChange_tmul (r : R)
    (x : integralForm D (FractionRing ℤ[T;T⁻¹])) :
    Coalgebra.counit (R := R) (r ⊗ₜ x : IntegralFormBaseChange D R) =
      integralFormCounit D (FractionRing ℤ[T;T⁻¹]) x • r := by
  rw [counit_integralFormBaseChange, Subalgebra.IsStableUnderHopfOps.baseChangeCounit_tmul]
  refine congrArg (· • r)
    (FaithfulSMul.algebraMap_injective ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) ?_)
  rw [Subalgebra.IsStableUnderHopfOps.algebraMap_counitAlgHom, algebraMap_integralFormCounit]
  simp

/-- The antipode of `U_R` is the base change of the antipode of `U_A`. -/
@[simp] theorem antipode_integralFormBaseChange_tmul (r : R)
    (x : integralForm D (FractionRing ℤ[T;T⁻¹])) :
    HopfAlgebra.antipode R (r ⊗ₜ x : IntegralFormBaseChange D R) =
      r ⊗ₜ isStableUnderHopfOps_integralForm.antipode x := by
  rw [antipode_integralFormBaseChange, LinearMap.baseChange_tmul]

/-! ### Values on the generators -/

/-- `Δ(K_y) = K_y ⊗ K_y` in `U_R`. -/
@[simp] theorem comul_specializedK (y : Y) :
    Coalgebra.comul (R := R) (specializedK D R y) = specializedK D R y ⊗ₜ specializedK D R y := by
  rw [specializedK_def, comul_integralFormBaseChange_one_tmul D R _ (⟨_, k_mem_integralForm y⟩ ⊗ₜ
    ⟨_, k_mem_integralForm y⟩) (by simp), Algebra.TensorProduct.baseChangeSquare_tmul]

/-- `Δ(Eᵢ^(n)) = ∑ₐ vᵢ^(a(n - a)) Eᵢ^(a) Kᵢ^(n - a) ⊗ Eᵢ^(n - a)` in `U_R`. -/
theorem comul_specializedDividedE (i : ι) (n : ℕ) :
    Coalgebra.comul (R := R) (specializedDividedE D R i n) =
      ∑ a ∈ range (n + 1), (T (D.symmetrizer i * (a * (n - a)) : ℕ) : ℤ[T;T⁻¹]) •
        ((specializedDividedE D R i a * specializedK D R (D.simpleTorus i) ^ (n - a)) ⊗ₜ[R]
          specializedDividedE D R i (n - a)) := by
  rw [specializedDividedE_def, comul_integralFormBaseChange_one_tmul D R _
    (∑ a ∈ range (n + 1), (T (D.symmetrizer i * (a * (n - a)) : ℕ) : ℤ[T;T⁻¹]) •
      ((⟨_, quantumDividedPower_e_mem_integralForm i a⟩ *
        ⟨_, k_mem_integralForm (D.simpleTorus i)⟩ ^ (n - a)) ⊗ₜ
          ⟨_, quantumDividedPower_e_mem_integralForm i (n - a)⟩))]
  · simp only [map_sum, map_smul, Algebra.TensorProduct.baseChangeSquare_tmul,
      specializedDividedE_def,
      specializedK_def, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul,
      one_pow, one_mul]
  · rw [comulAlgHom_quantumDividedPower_e _ _ (quantumFactorial_ne_zero
      ((isGenericQuantumParameter_laurentParameter _).pow (D.symmetrizer_pos i)) n)]
    simp only [map_sum, map_smul, Subalgebra.tensorSquareMap_tmul]
    refine sum_congr rfl fun a _ => ?_
    rw [← algebraMap_smul (FractionRing ℤ[T;T⁻¹]), algebraMap_T_eq_laurentParameter_zpow,
      zpow_natCast, pow_mul, simpleK_def, Subalgebra.coe_mul, Subalgebra.coe_pow]

/-- `Δ(Fᵢ^(n)) = ∑ₐ vᵢ^(a(n - a)) Fᵢ^(a) ⊗ Fᵢ^(n - a) Kᵢ^(-a)` in `U_R`. -/
theorem comul_specializedDividedF (i : ι) (n : ℕ) :
    Coalgebra.comul (R := R) (specializedDividedF D R i n) =
      ∑ a ∈ range (n + 1), (T (D.symmetrizer i * (a * (n - a)) : ℕ) : ℤ[T;T⁻¹]) •
        (specializedDividedF D R i a ⊗ₜ[R]
          (specializedDividedF D R i (n - a) * specializedK D R (-D.simpleTorus i) ^ a)) := by
  rw [specializedDividedF_def, comul_integralFormBaseChange_one_tmul D R _
    (∑ a ∈ range (n + 1), (T (D.symmetrizer i * (a * (n - a)) : ℕ) : ℤ[T;T⁻¹]) •
      (⟨_, quantumDividedPower_f_mem_integralForm i a⟩ ⊗ₜ
        (⟨_, quantumDividedPower_f_mem_integralForm i (n - a)⟩ *
          ⟨_, k_mem_integralForm (-D.simpleTorus i)⟩ ^ a)))]
  · simp only [map_sum, map_smul, Algebra.TensorProduct.baseChangeSquare_tmul,
      specializedDividedF_def,
      specializedK_def, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul,
      one_pow, one_mul]
  · rw [comulAlgHom_quantumDividedPower_f _ _ (quantumFactorial_ne_zero
      ((isGenericQuantumParameter_laurentParameter _).pow (D.symmetrizer_pos i)) n)]
    simp only [map_sum, map_smul, Subalgebra.tensorSquareMap_tmul]
    refine sum_congr rfl fun a _ => ?_
    rw [← algebraMap_smul (FractionRing ℤ[T;T⁻¹]), algebraMap_T_eq_laurentParameter_zpow,
      zpow_natCast, pow_mul, simpleKInv_def, Subalgebra.coe_mul, Subalgebra.coe_pow]

/-- `Δ([K_y; c choose m]) = ∑ₐ v^(c(m - a)) [K_y; c choose a] K_y^(m - a) ⊗
K_y^(-a) [K_y; 0 choose m - a]` in `U_R`. -/
theorem comul_specializedToralBinomial (y : Y) (c : ℤ) (m : ℕ) :
    Coalgebra.comul (R := R) (specializedToralBinomial D R y c m) =
      ∑ a ∈ range (m + 1), (T (c * (m - a : ℕ)) : ℤ[T;T⁻¹]) •
        ((specializedToralBinomial D R y c a * specializedK D R ((m - a) • y)) ⊗ₜ[R]
          (specializedK D R (-(a • y)) * specializedToralBinomial D R y 0 (m - a))) := by
  rw [specializedToralBinomial_def, comul_integralFormBaseChange_one_tmul D R _
    (∑ a ∈ range (m + 1), (T (c * (m - a : ℕ)) : ℤ[T;T⁻¹]) •
      ((⟨_, toralBinomial_mem_integralForm y c a⟩ * ⟨_, k_mem_integralForm ((m - a) • y)⟩) ⊗ₜ
        (⟨_, k_mem_integralForm (-(a • y))⟩ * ⟨_, toralBinomial_mem_integralForm y 0 (m - a)⟩)))]
  · simp only [map_sum, map_smul, Algebra.TensorProduct.baseChangeSquare_tmul,
      specializedToralBinomial_def,
      specializedK_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  · rw [comulAlgHom_toralBinomial _ _ fun s _ => zpow_sub_zpow_neg_ne_zero
      (isGenericQuantumParameter_laurentParameter _) s]
    simp only [map_sum, map_smul, Subalgebra.tensorSquareMap_tmul]
    refine sum_congr rfl fun a _ => ?_
    rw [← algebraMap_smul (FractionRing ℤ[T;T⁻¹]), algebraMap_T_eq_laurentParameter_zpow,
      Subalgebra.coe_mul, Subalgebra.coe_mul]

/-- `Δ([Kᵢ; 0 choose m]) = ∑ₐ [Kᵢ; 0 choose a] Kᵢ^(m - a) ⊗ Kᵢ^(-a) [Kᵢ; 0 choose m - a]` in
`U_R`. -/
theorem comul_specializedSimpleToralBinomial (i : ι) (m : ℕ) :
    Coalgebra.comul (R := R) (specializedSimpleToralBinomial D R i m) =
      ∑ a ∈ range (m + 1), (specializedSimpleToralBinomial D R i a *
          specializedK D R ((m - a) • D.simpleTorus i)) ⊗ₜ[R]
        (specializedK D R (-(a • D.simpleTorus i)) *
          specializedSimpleToralBinomial D R i (m - a)) := by
  rw [specializedSimpleToralBinomial_def, comul_integralFormBaseChange_one_tmul D R _
    (∑ a ∈ range (m + 1), (⟨_, simpleToralBinomial_mem_integralForm i a⟩ *
        ⟨_, k_mem_integralForm ((m - a) • D.simpleTorus i)⟩) ⊗ₜ
      (⟨_, k_mem_integralForm (-(a • D.simpleTorus i))⟩ *
        ⟨_, simpleToralBinomial_mem_integralForm i (m - a)⟩))]
  · simp only [map_sum, Algebra.TensorProduct.baseChangeSquare_tmul,
      specializedSimpleToralBinomial_def,
      specializedK_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  · dsimp only
    rw [simpleToralBinomial_def, comulAlgHom_toralBinomial _ _ fun s _ =>
      zpow_sub_zpow_neg_ne_zero
        ((isGenericQuantumParameter_laurentParameter _).pow (D.symmetrizer_pos i)) s]
    simp only [map_sum, Subalgebra.tensorSquareMap_tmul, zero_mul, zpow_zero, one_smul,
      ← simpleToralBinomial_def, Subalgebra.coe_mul]

/-- The antipode of `U_R` on the image of an element of `U_A`. -/
private theorem antipode_one_tmul_eq {x x' : integralForm D (FractionRing ℤ[T;T⁻¹])}
    (h : antipodeLinearEquiv D (laurentParameter (FractionRing ℤ[T;T⁻¹])) x = x') :
    HopfAlgebra.antipode R (1 ⊗ₜ x : IntegralFormBaseChange D R) = 1 ⊗ₜ x' := by
  rw [antipode_integralFormBaseChange_tmul]
  exact congrArg _ (Subtype.ext ((coe_antipode_integralForm x).trans h))

/-- `S(K_y) = K_(-y)` in `U_R`. -/
@[simp] theorem antipode_specializedK (y : Y) :
    HopfAlgebra.antipode R (specializedK D R y) = specializedK D R (-y) := by
  rw [specializedK_def, specializedK_def]
  exact antipode_one_tmul_eq D R (antipodeLinearEquiv_k D _ y)

/-- `S([K_y; c choose m]) = [K_(-y); c choose m]` in `U_R`. -/
@[simp] theorem antipode_specializedToralBinomial (y : Y) (c : ℤ) (m : ℕ) :
    HopfAlgebra.antipode R (specializedToralBinomial D R y c m) =
      specializedToralBinomial D R (-y) c m := by
  rw [specializedToralBinomial_def, specializedToralBinomial_def]
  exact antipode_one_tmul_eq D R (antipodeLinearEquiv_toralBinomial D _ _ y c m)

/-- `S([K_(d y); c choose m]) = [K_(-d y); c choose m]` in `U_R`, for the toral binomials in the
parameter `v^d`. -/
@[simp] theorem antipode_specializedToralBinomialPow (d : ℕ) (y : Y) (c : ℤ) (m : ℕ) :
    HopfAlgebra.antipode R (specializedToralBinomialPow D R d y c m) =
      specializedToralBinomialPow D R d (-y) c m := by
  rw [specializedToralBinomialPow_def, specializedToralBinomialPow_def]
  exact antipode_one_tmul_eq D R
    ((antipodeLinearEquiv_toralBinomial D _ _ (d • y) c m).trans (by simp only [smul_neg]))

/-- `S([Kᵢ; 0 choose m]) = [Kᵢ⁻¹; 0 choose m]` in `U_R`, in the parameter `vᵢ`. -/
@[simp] theorem antipode_specializedSimpleToralBinomial (i : ι) (m : ℕ) :
    HopfAlgebra.antipode R (specializedSimpleToralBinomial D R i m) =
      specializedToralBinomialPow D R (D.symmetrizer i) (-D.coroot i) 0 m := by
  rw [← specializedToralBinomialPow_symmetrizer_coroot, antipode_specializedToralBinomialPow]

/-- `S(Eᵢ^(n)) = (-1)^n vᵢ^(n(n - 1)) Kᵢ^(-n) Eᵢ^(n)` in `U_R`. -/
theorem antipode_specializedDividedE (i : ι) (n : ℕ) :
    HopfAlgebra.antipode R (specializedDividedE D R i n) =
      ((-1) ^ n * T ((D.symmetrizer i * (n * (n - 1)) : ℕ) : ℤ) : ℤ[T;T⁻¹]) •
        (specializedK D R (-(n • D.simpleTorus i)) * specializedDividedE D R i n) := by
  rw [specializedDividedE_def, specializedK_def, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, ← TensorProduct.tmul_smul]
  refine antipode_one_tmul_eq D R ((antipodeLinearEquiv_quantumDividedPower_e D _ i n).trans ?_)
  have hc : (-1) ^ n * (laurentParameter (FractionRing ℤ[T;T⁻¹]) ^ D.symmetrizer i) ^
      (n * (n - 1)) = algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
        ((-1) ^ n * T ((D.symmetrizer i * (n * (n - 1)) : ℕ) : ℤ)) := by
    rw [map_mul, map_pow, map_neg, map_one, algebraMap_T_eq_laurentParameter_zpow, zpow_natCast,
      pow_mul _ (D.symmetrizer i)]
  rw [hc, algebraMap_smul, simpleKInv_pow, Subalgebra.coe_smul, Subalgebra.coe_mul]

/-- `S(Fᵢ^(n)) = (-1)^n vᵢ^(-n(n - 1)) Fᵢ^(n) Kᵢ^n` in `U_R`. -/
theorem antipode_specializedDividedF (i : ι) (n : ℕ) :
    HopfAlgebra.antipode R (specializedDividedF D R i n) =
      ((-1) ^ n * T (-(D.symmetrizer i * (n * (n - 1)) : ℕ)) : ℤ[T;T⁻¹]) •
        (specializedDividedF D R i n * specializedK D R (n • D.simpleTorus i)) := by
  rw [specializedDividedF_def, specializedK_def, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, ← TensorProduct.tmul_smul]
  refine antipode_one_tmul_eq D R ((antipodeLinearEquiv_quantumDividedPower_f D _ i n).trans ?_)
  have hc : (-1) ^ n * ((laurentParameter (FractionRing ℤ[T;T⁻¹]) ^ D.symmetrizer i)⁻¹) ^
      (n * (n - 1)) = algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
        ((-1) ^ n * T (-(D.symmetrizer i * (n * (n - 1)) : ℕ))) := by
    rw [map_mul, map_pow, map_neg, map_one, algebraMap_T_eq_laurentParameter_zpow, zpow_neg,
      zpow_natCast, pow_mul _ (D.symmetrizer i), inv_pow]
  rw [hc, algebraMap_smul, simpleK_pow, Subalgebra.coe_smul, Subalgebra.coe_mul]

/-- The square of the antipode of `U_R` on the image of an element of `U_A`. -/
private theorem antipode_antipode_one_tmul_eq
    {x x' : integralForm D (FractionRing ℤ[T;T⁻¹])}
    (h : antipodeSqEquiv D (laurentParameter (FractionRing ℤ[T;T⁻¹])) x = x') :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R (1 ⊗ₜ x : IntegralFormBaseChange D R)) =
      1 ⊗ₜ x' := by
  rw [antipode_integralFormBaseChange_tmul, antipode_integralFormBaseChange_tmul]
  refine congrArg _ (Subtype.ext ?_)
  rw [coe_antipode_integralForm, coe_antipode_integralForm,
    antipodeLinearEquiv_antipodeLinearEquiv, h]

/-- `S²(Eᵢ^(n)) = vᵢ^(-2n) Eᵢ^(n)` in `U_R`. -/
@[simp] theorem antipode_antipode_specializedDividedE (i : ι) (n : ℕ) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R (specializedDividedE D R i n)) =
      (T (-(D.symmetrizer i * (2 * n) : ℕ)) : ℤ[T;T⁻¹]) • specializedDividedE D R i n := by
  rw [specializedDividedE_def, ← TensorProduct.tmul_smul]
  refine antipode_antipode_one_tmul_eq D R ?_
  rw [map_quantumDividedPower, antipodeSqEquiv_e, quantumDividedPower_smul, Subalgebra.coe_smul,
    ← algebraMap_smul (FractionRing ℤ[T;T⁻¹]) (T _ : ℤ[T;T⁻¹]),
    algebraMap_T_eq_laurentParameter_zpow]
  simp only [zpow_neg, zpow_natCast, inv_pow, pow_mul]

/-- `S²(Fᵢ^(n)) = vᵢ^(2n) Fᵢ^(n)` in `U_R`. -/
@[simp] theorem antipode_antipode_specializedDividedF (i : ι) (n : ℕ) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R (specializedDividedF D R i n)) =
      (T ((D.symmetrizer i * (2 * n) : ℕ) : ℤ) : ℤ[T;T⁻¹]) • specializedDividedF D R i n := by
  rw [specializedDividedF_def, ← TensorProduct.tmul_smul]
  refine antipode_antipode_one_tmul_eq D R ?_
  rw [map_quantumDividedPower, antipodeSqEquiv_f, quantumDividedPower_smul, Subalgebra.coe_smul,
    ← algebraMap_smul (FractionRing ℤ[T;T⁻¹]) (T _ : ℤ[T;T⁻¹]),
    algebraMap_T_eq_laurentParameter_zpow]
  simp only [zpow_natCast, pow_mul]

/-- The counit of `U_R` on the image of an element of `U_A`. -/
private theorem counit_one_tmul_eq {x : integralForm D (FractionRing ℤ[T;T⁻¹])} {a : ℤ[T;T⁻¹]}
    (h : counitAlgHom D (laurentParameter (FractionRing ℤ[T;T⁻¹])) x =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) a) :
    Coalgebra.counit (R := R) (1 ⊗ₜ x : IntegralFormBaseChange D R) = algebraMap ℤ[T;T⁻¹] R a := by
  rw [counit_integralFormBaseChange_tmul, Algebra.algebraMap_eq_smul_one]
  congr 1
  exact FaithfulSMul.algebraMap_injective ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
    ((algebraMap_integralFormCounit x).trans h)

/-- `ε(K_y) = 1` in `U_R`. -/
@[simp] theorem counit_specializedK (y : Y) :
    Coalgebra.counit (R := R) (specializedK D R y) = 1 := by
  rw [specializedK_def, counit_one_tmul_eq D R (a := 1) (by simp), map_one]

/-- `K_y` is group-like in `U_R`. -/
theorem isGroupLikeElem_specializedK (y : Y) : IsGroupLikeElem R (specializedK D R y) :=
  ⟨counit_specializedK D R y, comul_specializedK D R y⟩

/-- `ε([K_y; c choose m]) = [c choose m]_v` in `U_R`. -/
@[simp] theorem counit_specializedToralBinomial (y : Y) (c : ℤ) (m : ℕ) :
    Coalgebra.counit (R := R) (specializedToralBinomial D R y c m) =
      algebraMap ℤ[T;T⁻¹] R (signedLaurentQuantumBinomial c m) := by
  rw [specializedToralBinomial_def]
  exact counit_one_tmul_eq D R (counitAlgHom_toralBinomial_laurentParameter y c
    (quantumFactorial_ne_zero (isGenericQuantumParameter_laurentParameter _) m))

/-- `ε([Kᵢ; 0 choose m]) = 0` in `U_R` for `m ≠ 0`. -/
@[simp] theorem counit_specializedSimpleToralBinomial (i : ι) {m : ℕ} (hm : m ≠ 0) :
    Coalgebra.counit (R := R) (specializedSimpleToralBinomial D R i m) = 0 := by
  rw [specializedSimpleToralBinomial_def, counit_one_tmul_eq D R (a := 0), map_zero]
  rw [map_zero]
  dsimp only
  rw [simpleToralBinomial_def, counitAlgHom_toralBinomial]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hm)) (by simp)

/-- `ε(Eᵢ^(n)) = 0` in `U_R` for `n ≠ 0`. -/
@[simp] theorem counit_specializedDividedE (i : ι) {n : ℕ} (hn : n ≠ 0) :
    Coalgebra.counit (R := R) (specializedDividedE D R i n) = 0 := by
  rw [specializedDividedE_def, counit_one_tmul_eq D R (a := 0), map_zero]
  simp [quantumDividedPower_def, hn]

/-- `ε(Fᵢ^(n)) = 0` in `U_R` for `n ≠ 0`. -/
@[simp] theorem counit_specializedDividedF (i : ι) {n : ℕ} (hn : n ≠ 0) :
    Coalgebra.counit (R := R) (specializedDividedF D R i n) = 0 := by
  rw [specializedDividedF_def, counit_one_tmul_eq D R (a := 0), map_zero]
  simp [quantumDividedPower_def, hn]

/-! ### Functoriality -/

/-- **`U_R` is functorial in `R`**: `R' ⊗[R] U_R ≃ U_(R')` as bialgebras over `R'`, so the Hopf
structures on all the `U_R` are compatible with specialization. -/
noncomputable def integralFormBaseChangeCancelBialgEquiv (R' : Type*) [CommRing R']
    [Algebra ℤ[T;T⁻¹] R'] [Algebra R R'] [IsScalarTower ℤ[T;T⁻¹] R R']
    [IsIntegralFormTensorSeparated D R'] :
    R' ⊗[R] IntegralFormBaseChange D R ≃ₐc[R'] IntegralFormBaseChange D R' :=
  isStableUnderHopfOps_integralForm.baseChangeCancelBialgEquiv R R'

/-- The isomorphism `R' ⊗[R] U_R ≃ U_(R')` sends `r' ⊗ (r ⊗ x)` to `(r • r') ⊗ x`. -/
@[simp] theorem integralFormBaseChangeCancelBialgEquiv_tmul (R' : Type*) [CommRing R']
    [Algebra ℤ[T;T⁻¹] R'] [Algebra R R'] [IsScalarTower ℤ[T;T⁻¹] R R']
    [IsIntegralFormTensorSeparated D R']
    (r' : R') (r : R) (x : integralForm D (FractionRing ℤ[T;T⁻¹])) :
    integralFormBaseChangeCancelBialgEquiv D R R' (r' ⊗ₜ (r ⊗ₜ x)) = (r • r') ⊗ₜ x :=
  isStableUnderHopfOps_integralForm.baseChangeCancelBialgEquiv_tmul R R' r' r x

/-- The isomorphism `U_(R') ≃ R' ⊗[R] U_R` sends `r' ⊗ x` to `r' ⊗ (1 ⊗ x)`. -/
@[simp] theorem integralFormBaseChangeCancelBialgEquiv_symm_tmul (R' : Type*) [CommRing R']
    [Algebra ℤ[T;T⁻¹] R'] [Algebra R R'] [IsScalarTower ℤ[T;T⁻¹] R R']
    [IsIntegralFormTensorSeparated D R']
    (r' : R') (x : integralForm D (FractionRing ℤ[T;T⁻¹])) :
    (integralFormBaseChangeCancelBialgEquiv D R R').symm (r' ⊗ₜ x) = r' ⊗ₜ (1 ⊗ₜ x) :=
  isStableUnderHopfOps_integralForm.baseChangeCancelBialgEquiv_symm_tmul R R' r' x

end QuantizedEnvelopingAlgebra

end TauCeti
