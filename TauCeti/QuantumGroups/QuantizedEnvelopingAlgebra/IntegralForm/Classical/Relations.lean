/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Presentation.Serre
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.AtOne.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.AtOne
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.BaseChange
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.Specialization

import TauCeti.Algebra.Lie.AdjointAction.AssociativeDividedPower
import TauCeti.Algebra.Polynomial.Laurent.AlgebraMap
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.DividedPowerCommutation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Basic

/-!
# The classical relations in the integral form at `v = 1`

Let `A = ℤ[v, v⁻¹]`, let `U_A` be Lusztig's integral form of the quantized enveloping algebra of a
Cartan datum with lattices `X` and `Y`, and let `R` be a commutative `A`-algebra in which `v = 1`.
This file proves relations in the quotient `IntegralFormAtOne D R` of `U_R = R ⊗_A U_A` by the
relations `K_y = 1`, for `y ∈ Y`. Write `Eᵢ^(n)`, `Fᵢ^(n)`, `H_y = [K_y; 0 choose 1]` and
`Hᵢ = [Kᵢ; 0 choose 1]` for the images in the quotient of these elements of `U_A`. Then

* `H_(y + z) = H_y + H_z`, and the `H_y` and `Hᵢ` commute;
* `Hᵢ = H_(hᵢ)` for the simple coroot `hᵢ`;
* `[H_y, Eⱼ^(n)] = n ⟨αⱼ, y⟩ Eⱼ^(n)` and `[H_y, Fⱼ^(n)] = -n ⟨αⱼ, y⟩ Fⱼ^(n)`, and the same for `Hᵢ`
  with the entry `aᵢⱼ` of the Cartan matrix in place of `⟨αⱼ, y⟩`;
* `Eᵢ`, `Fᵢ`, `Hᵢ` satisfy the Serre relations for the Cartan matrix of the datum, in particular
  `[Eᵢ, Fᵢ] = Hᵢ`;
* `n! Eᵢ^(n) = Eᵢⁿ` and `Eᵢ^(m) Eᵢ^(n) = (m + n choose m) Eᵢ^(m + n)`, and the same for `Fᵢ`;
  these hold if only `v^dᵢ = 1` in `R`.

For a datum of finite type with `X` and `Y` free of finite rank, these are the Chevalley--Serre
relations of the split reductive Lie algebra with Cartan subalgebra `R ⊗ Y`.

## Main results

* `IntegralFormAtOne.toralH_add`, `IntegralFormAtOne.lie_toralH_dividedE`,
  `IntegralFormAtOne.lie_toralH_dividedF`: the relations for all of `Y`.
* `IntegralFormAtOne.lie_simpleH_dividedE`, `IntegralFormAtOne.lie_simpleH_dividedF`: the
  relations for the `Hᵢ`.
* `IntegralFormAtOne.mk_specializedToralBinomial_add`: the Vandermonde identity for the
  `[K_y; c choose m]`, for any `R`. Additivity of `H_y` is the case `m = 1` with shifts `0`.
* `IntegralFormAtOne.mk_specializedToralBinomial_one`: `[K_y; c choose 1] = H_y + c`.
* `IntegralFormAtOne.toralAtOneHom`: the map induced by the toral inclusion on the quotients.
  `IntegralFormAtOne.toralAtOneHom_comp_torusQuotient` is its commutative square with the two
  quotient maps.
* `IntegralFormAtOne.factorial_smul_mk_specializedToralBinomial`:
  `m! [K_y; c choose m] = x (x - 1) ⋯ (x - m + 1)` for `x = H_y + c`.
* `IntegralFormAtOne.mk_specializedToralBinomialPow`: `[K_(d y); c choose m]` in `v^d`, for `d > 0`,
  and `[K_y; c choose m]` in `v` agree.
* `IntegralFormAtOne.mk_specializedSimpleToralBinomial`: `[Kᵢ; 0 choose m]` in `vᵢ` and
  `[K_(hᵢ); 0 choose m]` in `v` agree. The case `m = 1` is
  `IntegralFormAtOne.simpleH_eq_toralH_coroot`.
* `IntegralFormAtOne.lie_dividedE_one_dividedF_one_self`,
  `IntegralFormAtOne.lie_dividedE_dividedF_of_ne`: the commutators `[Eᵢ, Fᵢ] = Hᵢ`, and
  `[Eᵢ^(m), Fⱼ^(n)] = 0` for `i ≠ j`, for any `R`.
* `IntegralFormAtOne.isSerreSystem`: the Serre relations.
* `IntegralFormAtOne.factorial_smul_dividedE`, `IntegralFormAtOne.factorial_smul_dividedF`,
  `IntegralFormAtOne.dividedE_mul_dividedE`, `IntegralFormAtOne.dividedF_mul_dividedF`: the divided
  powers.

## References

* G. Lusztig, *Finite dimensional Hopf algebras arising from quantized universal enveloping
  algebras*, J. Amer. Math. Soc. 3 (1990), 257--296, §6.7, for the simply laced, simply connected
  case.
-/

public section

open Finset LaurentPolynomial TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-! ### Relations in the image of `U_A`

The Serre relations are proved for the image of `U_A` under any map `φ` of `A`-algebras to an
`R`-algebra in which `n! x^(n) = xⁿ` holds for the images. -/

section Relations

variable {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]

local notation "v" => laurentParameter K

variable {B : Type*} [Ring B] [Algebra ℤ[T;T⁻¹] B] [Algebra R B]
  {φ : integralForm D K →ₐ[ℤ[T;T⁻¹]] B}

omit [Algebra ℤ[T;T⁻¹] R] in
/-- The image of a quantum Serre relation, when `n! x^(n) = xⁿ` holds for the images. -/
private theorem ad_pow_map_eq_zero {i j : ι} (hij : i ≠ j)
    {x : ι → QuantizedEnvelopingAlgebra D v}
    (hx : ∀ l n, quantumDividedPower (v ^ D.symmetrizer l) (x l) n ∈ integralForm D K)
    (h : serreSum D v x i j = 0)
    (hφ : ∀ n, n.factorial • φ ⟨_, hx i n⟩ = φ ⟨_, hx i 1⟩ ^ n) :
    (LieAlgebra.ad R B (φ ⟨_, hx i 1⟩) ^ (-D.cartan i j).toNat)
      ⁅φ ⟨_, hx i 1⟩, φ ⟨_, hx j 1⟩⁆ = 0 := by
  rw [← ad_pow_succ_apply, ← D.serreLength_eq_toNat_add_one hij]
  refine LieAlgebra.ad_pow_apply_eq_zero_of_sum_eq_zero (a := fun n => φ ⟨_, hx i n⟩)
    (fun n _ => hφ n) ?_
  simpa only [map_sum, map_zsmul, map_mul, map_zero] using
    congrArg φ (sum_quantumDividedPower_mul_eq_zero hx h)

end Relations

/-! ### The relations in the quotient -/

namespace IntegralFormAtOne

local notation "𝕂" => FractionRing ℤ[T;T⁻¹]
local notation "v" => laurentParameter 𝕂

variable (D R)

/-- The map `U_A → IntegralFormAtOne D R`. -/
private noncomputable def ofIntegralForm : integralForm D 𝕂 →ₐ[ℤ[T;T⁻¹]] IntegralFormAtOne D R :=
  ((mk D R).restrictScalars ℤ[T;T⁻¹]).comp (toSpecialized D R)

private theorem ofIntegralForm_apply (x : integralForm D 𝕂) :
    ofIntegralForm D R x = mk D R (1 ⊗ₜ x) := by
  rw [ofIntegralForm, AlgHom.comp_apply, AlgHom.restrictScalars_apply, toSpecialized_apply]

/-- The map `e_y ↦ K_y` from the toral part of `K[Y]`, followed by the quotient map. -/
private noncomputable def ofTorus :
    integralToralSubalgebra 𝕂 Y →ₐ[ℤ[T;T⁻¹]] IntegralFormAtOne D R :=
  ((mk D R).restrictScalars ℤ[T;T⁻¹]).comp (specializedTorusHom D R)

private theorem ofTorus_apply (t : integralToralSubalgebra 𝕂 Y) :
    ofTorus D R t = mk D R (specializedTorusHom D R t) := by
  rw [ofTorus, AlgHom.comp_apply, AlgHom.restrictScalars_apply]

private theorem ofTorus_single (y : Y) :
    ofTorus D R ⟨_, single_mem_integralToralSubalgebra y⟩ = 1 := by
  rw [ofTorus_apply, specializedTorusHom_single, mk_specializedK]

private theorem ofTorus_toralBinomial (y : Y) (c : ℤ) (m : ℕ) :
    ofTorus D R ⟨_, groupAlgebraEval_toralBinomialPolynomial_mem_integralToralSubalgebra y c m⟩ =
      mk D R (specializedToralBinomial D R y c m) := by
  rw [ofTorus_apply, specializedTorusHom_toralBinomial]

/-- The map from the specialized toral quotient into the specialized integral form quotient,
induced by sending `e_y` to `K_y`. -/
noncomputable def toralAtOneHom : ToralAtOne 𝕂 Y R →ₐ[R] IntegralFormAtOne D R :=
  ToralAtOne.lift (B := IntegralFormAtOne D R) (ofTorus D R) (ofTorus_single D R)

/-- On a toral element, the induced map is specialization followed by the integral form quotient. -/
@[simp]
theorem toralAtOneHom_ofToral (t : integralToralSubalgebra 𝕂 Y) :
    toralAtOneHom D R (ToralAtOne.ofToral R t) = mk D R (specializedTorusHom D R t) := by
  rw [toralAtOneHom, ToralAtOne.lift_ofToral, ofTorus_apply]

/-- Toral binomials map to their images in the specialized integral form quotient. -/
@[simp]
theorem toralAtOneHom_binomial (y : Y) (c : ℤ) (m : ℕ) :
    toralAtOneHom D R (ToralAtOne.binomial 𝕂 R y c m) =
      mk D R (specializedToralBinomial D R y c m) := by
  rw [toralAtOneHom, ToralAtOne.lift_binomial, ofTorus_toralBinomial]

/-- The square of the quotient maps `R ⊗ U_A⁰ → ToralAtOne` and `R ⊗ U_A → IntegralFormAtOne D R`
with the maps induced by the inclusion `U_A⁰ → U_A` commutes. -/
theorem toralAtOneHom_comp_torusQuotient :
    (toralAtOneHom D R).comp (torusQuotient D R) = (mk D R).comp (torusToForm D R R) :=
  torus_algHom_ext D R fun y c m => by simp

@[simp]
theorem toralAtOneHom_torusQuotient (x : TorusBaseChange D R) :
    toralAtOneHom D R (torusQuotient D R x) = mk D R (torusToForm D R R x) :=
  DFunLike.congr_fun (toralAtOneHom_comp_torusQuotient D R) x

variable {D R}

private theorem dividedE_eq (i : ι) (n : ℕ) : dividedE D R i n =
    ofIntegralForm D R ⟨_, quantumDividedPower_e_mem_integralForm i n⟩ := by
  rw [dividedE_def, specializedDividedE_def, ofIntegralForm_apply]

private theorem dividedF_eq (i : ι) (n : ℕ) : dividedF D R i n =
    ofIntegralForm D R ⟨_, quantumDividedPower_f_mem_integralForm i n⟩ := by
  rw [dividedF_def, specializedDividedF_def, ofIntegralForm_apply]

private theorem toralH_eq (y : Y) : toralH D R y = ofTorus D R
    ⟨_, groupAlgebraEval_toralBinomialPolynomial_mem_integralToralSubalgebra y 0 1⟩ := by
  rw [toralH_def, ofTorus_toralBinomial]

private theorem simpleH_eq (i : ι) : simpleH D R i = ofTorus D R
    ⟨_, groupAlgebraEval_toralBinomialPolynomial_pow_mem_integralToralSubalgebra
      (isGenericQuantumParameter_laurentParameter 𝕂) (D.symmetrizer i) (D.coroot i) 0 1⟩ := by
  rw [simpleH_def, ← specializedToralBinomialPow_symmetrizer_coroot, ofTorus_apply,
    specializedTorusHom_toralBinomial_pow]

variable (D R) in
/-- **The Vandermonde identity** in the quotient: `[K_(y+z); c+d choose m]` is the sum over
`a + b = m` of the `v^(cb-da) [K_y; c choose a] [K_z; d choose b]`. -/
theorem mk_specializedToralBinomial_add (y z : Y) (c d : ℤ) (m : ℕ) :
    mk D R (specializedToralBinomial D R (y + z) (c + d) m) =
      ∑ p ∈ antidiagonal m, algebraMap ℤ[T;T⁻¹] R (T (c * p.2 - d * p.1)) •
        (mk D R (specializedToralBinomial D R y c p.1) *
          mk D R (specializedToralBinomial D R z d p.2)) := by
  have h := congrArg (ofTorus D R) (integralToralSubalgebra_toralBinomial_add (m := m)
    (fun s _ => zpow_sub_zpow_neg_ne_zero (isGenericQuantumParameter_laurentParameter 𝕂) s)
      y z c d)
  simpa only [map_sum, map_smul, map_mul, map_pow, ofTorus_single, ofTorus_toralBinomial, one_pow,
    mul_one, algebraMap_smul] using h

/-- `y ↦ H_y` is additive. -/
@[simp]
theorem toralH_add (y z : Y) : toralH D R (y + z) = toralH D R y + toralH D R z := by
  simpa [toralH_def, Finset.Nat.antidiagonal_succ, add_comm] using
    mk_specializedToralBinomial_add D R y z 0 0 1

theorem commute_toralH_toralH (y z : Y) : Commute (toralH D R y) (toralH D R z) := by
  rw [toralH_eq, toralH_eq]
  exact (Commute.all _ _).map (ofTorus D R)

theorem commute_simpleH_toralH (i : ι) (y : Y) : Commute (simpleH D R i) (toralH D R y) := by
  rw [simpleH_eq, toralH_eq]
  exact (Commute.all _ _).map (ofTorus D R)

theorem commute_simpleH_simpleH (i j : ι) : Commute (simpleH D R i) (simpleH D R j) := by
  rw [simpleH_eq, simpleH_eq]
  exact (Commute.all _ _).map (ofTorus D R)

variable (D R) in
/-- `y ↦ H_y`, as a homomorphism of additive groups. -/
noncomputable def toralHHom : Y →+ IntegralFormAtOne D R := .mk' (toralH D R) toralH_add

@[simp] theorem toralHHom_apply (y : Y) : toralHHom D R y = toralH D R y := (rfl)

variable (D R) in
@[simp] theorem toralH_zero : toralH D R 0 = 0 := by
  rw [← toralHHom_apply, map_zero]

@[simp] theorem toralH_neg (y : Y) : toralH D R (-y) = -toralH D R y := by
  simpa only [toralHHom_apply] using map_neg (toralHHom D R) y

@[simp] theorem toralH_sub (y z : Y) : toralH D R (y - z) = toralH D R y - toralH D R z := by
  simpa only [toralHHom_apply] using map_sub (toralHHom D R) y z

@[simp] theorem toralH_nsmul (n : ℕ) (y : Y) : toralH D R (n • y) = n • toralH D R y := by
  simpa only [toralHHom_apply] using map_nsmul (toralHHom D R) n y

@[simp] theorem toralH_zsmul (n : ℤ) (y : Y) : toralH D R (n • y) = n • toralH D R y := by
  simpa only [toralHHom_apply] using map_zsmul (toralHHom D R) n y

/-- When `v = 1` in `R`, the images of `[K_(d y); c choose m]`, in the parameter `v^d` for `d > 0`,
and of `[K_y; c choose m]`, in `v`, are equal. -/
theorem mk_specializedToralBinomialPow (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) {d : ℕ} (hd : 0 < d)
    (y : Y) (c : ℤ) (m : ℕ) : mk D R (specializedToralBinomialPow D R d y c m) =
      mk D R (specializedToralBinomial D R y c m) := by
  have h := congrArg (toralAtOneHom D R)
    (ToralAtOne.ofToral_nsmul_toralBinomialPolynomial_pow hR hd y c m)
  rw [toralAtOneHom_binomial] at h
  rwa [toralAtOneHom_ofToral, specializedTorusHom_toralBinomial_pow] at h

/-- The images of `[Kᵢ; 0 choose m]`, in `vᵢ`, and of `[K_(hᵢ); 0 choose m]`, in `v`, are equal for
the simple coroot `hᵢ`, when `v = 1` in `R`. -/
theorem mk_specializedSimpleToralBinomial (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (i : ι) (m : ℕ) :
    mk D R (specializedSimpleToralBinomial D R i m) =
      mk D R (specializedToralBinomial D R (D.coroot i) 0 m) := by
  rw [← specializedToralBinomialPow_symmetrizer_coroot,
    mk_specializedToralBinomialPow hR (D.symmetrizer_pos i)]

/-- `Hᵢ = H_(hᵢ)`, for the simple coroot `hᵢ`, when `v = 1` in `R`. -/
theorem simpleH_eq_toralH_coroot (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (i : ι) :
    simpleH D R i = toralH D R (D.coroot i) := by
  rw [simpleH_def, toralH_def, mk_specializedSimpleToralBinomial hR]

/-- `[K_y; c choose 1] = H_y + c`, when `v = 1` in `R`. -/
theorem mk_specializedToralBinomial_one (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (y : Y) (c : ℤ) :
    mk D R (specializedToralBinomial D R y c 1) = toralH D R y + c := by
  have h := ToralAtOne.binomial_one (K := 𝕂) hR (by
    simpa using zpow_sub_zpow_neg_ne_zero (isGenericQuantumParameter_laurentParameter 𝕂) 0) y c
  have hc : toralAtOneHom D R (c : ToralAtOne 𝕂 Y R) = (c : IntegralFormAtOne D R) :=
    map_intCast (toralAtOneHom D R).toRingHom c
  simpa only [map_add, hc, toralAtOneHom_binomial, ← toralH_def] using
    congrArg (toralAtOneHom D R) h

/-- `m! [K_y; c choose m] = x (x - 1) ⋯ (x - m + 1)` for `x = H_y + c`, when `v = 1` in `R`. -/
theorem factorial_smul_mk_specializedToralBinomial (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (y : Y)
    (c : ℤ) (m : ℕ) : m.factorial • mk D R (specializedToralBinomial D R y c m) =
      Polynomial.aeval (toralH D R y + c) (descPochhammer ℤ m) := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    have hq : algebraMap ℤ[T;T⁻¹] R (laurentQuantumInteger (m + 1)) = ((m + 1 : ℕ) : R) := by
      rw [algebraMap_eq_laurentEval 1 (by simpa using hR), laurentEval_one_laurentQuantumInteger]
      simp
    have h : (m + 1) • mk D R (specializedToralBinomial D R y c (m + 1)) =
        mk D R (specializedToralBinomial D R y (c - 1) m) * (toralH D R y + c) := by
      simpa only [hq, Nat.cast_smul_eq_nsmul, map_nsmul, map_mul,
        mk_specializedToralBinomial_one hR] using congrArg (mk D R)
        (laurentQuantumInteger_smul_specializedToralBinomial_succ D R y c m)
    calc (m + 1).factorial • mk D R (specializedToralBinomial D R y c (m + 1))
      _ = m.factorial • (mk D R (specializedToralBinomial D R y (c - 1) m) *
          (toralH D R y + c)) := by
        rw [Nat.factorial_succ, Nat.mul_comm (m + 1), mul_smul, h]
      _ = Polynomial.aeval (toralH D R y + (c - 1 : ℤ)) (descPochhammer ℤ m) *
          (toralH D R y + c) := by
        rw [← smul_mul_assoc, ih]
      _ = Polynomial.aeval (toralH D R y + c) (descPochhammer ℤ (m + 1)) := by
        rw [descPochhammer_succ_left, mul_comm (Polynomial.X : Polynomial ℤ)]
        simp [Polynomial.aeval_comp, ← add_sub_assoc]

/-- `[H_y, Eⱼ^(n)] = n ⟨αⱼ, y⟩ Eⱼ^(n)`, when `v = 1` in `R`. -/
theorem lie_toralH_dividedE (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (y : Y) (j : ι) (n : ℕ) :
    ⁅toralH D R y, dividedE D R j n⁆ = (n * D.pairing (D.root j) y) • dividedE D R j n := by
  have h := congrArg (mk D R) (specializedDividedE_mul_specializedToralBinomial D R y
    (n * D.pairing (D.root j) y) 1 j n)
  rw [map_mul, map_mul, mk_specializedToralBinomial_one hR, mk_specializedToralBinomial_one hR,
    ← dividedE_def, sub_self, Int.cast_zero, add_zero] at h
  rw [Ring.lie_def]
  refine sub_eq_of_eq_add' ?_
  rw [← h, mul_add, ← (Int.cast_commute _ (dividedE D R j n)).eq, ← zsmul_eq_mul]

/-- `[H_y, Fⱼ^(n)] = -n ⟨αⱼ, y⟩ Fⱼ^(n)`, when `v = 1` in `R`. -/
theorem lie_toralH_dividedF (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (y : Y) (j : ι) (n : ℕ) :
    ⁅toralH D R y, dividedF D R j n⁆ = -((n * D.pairing (D.root j) y) • dividedF D R j n) := by
  have h := congrArg (mk D R) (specializedToralBinomial_mul_specializedDividedF D R y 0 1 j n)
  rw [map_mul, map_mul, mk_specializedToralBinomial_one hR, mk_specializedToralBinomial_one hR,
    ← dividedF_def, Int.cast_zero, add_zero, zero_sub] at h
  rw [Ring.lie_def]
  refine sub_eq_of_eq_add' ?_
  rw [h, mul_add, ← (Int.cast_commute _ (dividedF D R j n)).eq, ← zsmul_eq_mul]
  exact congrArg _ (neg_zsmul (dividedF D R j n) (n * D.pairing (D.root j) y))

/-- `[Hᵢ, Eⱼ^(n)] = n aᵢⱼ Eⱼ^(n)`, when `v = 1` in `R`. -/
theorem lie_simpleH_dividedE (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (i j : ι) (n : ℕ) :
    ⁅simpleH D R i, dividedE D R j n⁆ = (n * D.cartan i j) • dividedE D R j n := by
  rw [simpleH_eq_toralH_coroot hR, lie_toralH_dividedE hR, D.pairing_root_coroot]

/-- `[Hᵢ, Fⱼ^(n)] = -n aᵢⱼ Fⱼ^(n)`, when `v = 1` in `R`. -/
theorem lie_simpleH_dividedF (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (i j : ι) (n : ℕ) :
    ⁅simpleH D R i, dividedF D R j n⁆ = -((n * D.cartan i j) • dividedF D R j n) := by
  rw [simpleH_eq_toralH_coroot hR, lie_toralH_dividedF hR, D.pairing_root_coroot]

/-- `[Eᵢ, Fᵢ] = Hᵢ`. -/
@[simp]
theorem lie_dividedE_one_dividedF_one_self (i : ι) :
    ⁅dividedE D R i 1, dividedF D R i 1⁆ = simpleH D R i := by
  rw [Ring.lie_def, sub_eq_iff_eq_add, dividedE_def, dividedF_def, simpleH_def, ← map_mul,
    ← map_mul, ← map_add, specializedDividedE_mul_specializedDividedF]
  simp [Finset.sum_range_succ, add_comm]

/-- `Eᵢ^(m)` and `Fⱼ^(n)` commute for `i ≠ j`. -/
theorem commute_dividedE_dividedF_of_ne {i j : ι} (hij : i ≠ j) (m n : ℕ) :
    Commute (dividedE D R i m) (dividedF D R j n) := by
  rw [dividedE_def, dividedF_def]
  exact (commute_specializedDividedE_specializedDividedF hij m n).map (mk D R)

/-- `[Eᵢ^(m), Fⱼ^(n)] = 0` for `i ≠ j`. -/
@[simp]
theorem lie_dividedE_dividedF_of_ne {i j : ι} (hij : i ≠ j) (m n : ℕ) :
    ⁅dividedE D R i m, dividedF D R j n⁆ = 0 :=
  (commute_dividedE_dividedF_of_ne hij m n).lie_eq

/-- `n! Eᵢ^(n) = Eᵢⁿ`, when `v^dᵢ = 1` in `R`, in particular when `v = 1`. -/
theorem factorial_smul_dividedE (i : ι) (hR : algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i)) = 1)
    (n : ℕ) :
    n.factorial • dividedE D R i n = dividedE D R i 1 ^ n := by
  rw [dividedE_def, dividedE_def, ← map_pow,
    specializedDividedE_one_pow_of_algebraMap_T_eq_one D R hR, map_smul,
    Nat.cast_smul_eq_nsmul]

/-- `n! Fᵢ^(n) = Fᵢⁿ`, when `v^dᵢ = 1` in `R`, in particular when `v = 1`. -/
theorem factorial_smul_dividedF (i : ι) (hR : algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i)) = 1)
    (n : ℕ) :
    n.factorial • dividedF D R i n = dividedF D R i 1 ^ n := by
  rw [dividedF_def, dividedF_def, ← map_pow,
    specializedDividedF_one_pow_of_algebraMap_T_eq_one D R hR, map_smul,
    Nat.cast_smul_eq_nsmul]

/-- `Eᵢ^(m) Eᵢ^(n) = (m + n choose m) Eᵢ^(m + n)`, when `v^dᵢ = 1` in `R`, in particular when
`v = 1`. -/
theorem dividedE_mul_dividedE (i : ι) (hR : algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i)) = 1)
    (m n : ℕ) :
    dividedE D R i m * dividedE D R i n = (m + n).choose m • dividedE D R i (m + n) := by
  rw [dividedE_def, dividedE_def, dividedE_def, ← map_mul,
    specializedDividedE_mul_specializedDividedE, map_smul,
    algebraMap_laurentQuantumBinomialAt_of_algebraMap_T_eq_one D hR,
    Nat.cast_smul_eq_nsmul]

/-- `Fᵢ^(m) Fᵢ^(n) = (m + n choose m) Fᵢ^(m + n)`, when `v^dᵢ = 1` in `R`, in particular when
`v = 1`. -/
theorem dividedF_mul_dividedF (i : ι) (hR : algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i)) = 1)
    (m n : ℕ) :
    dividedF D R i m * dividedF D R i n = (m + n).choose m • dividedF D R i (m + n) := by
  rw [dividedF_def, dividedF_def, dividedF_def, ← map_mul,
    specializedDividedF_mul_specializedDividedF, map_smul,
    algebraMap_laurentQuantumBinomialAt_of_algebraMap_T_eq_one D hR,
    Nat.cast_smul_eq_nsmul]

variable (D) in
/-- **The Serre relations at `v = 1`**: the images of `Eᵢ`, `Fᵢ` and `[Kᵢ; 0 choose 1]` form a Serre
system for the Cartan matrix of the datum. -/
theorem isSerreSystem (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) :
    IsSerreSystem R D.cartan (simpleH D R) (fun i => dividedE D R i 1)
      (fun i => dividedF D R i 1) := by
  have hs (i j : ι) : quantumFactorial (v ^ D.symmetrizer i) (D.serreLength i j) ≠ 0 :=
    quantumFactorial_ne_zero (isGenericQuantumParameter_laurentParameter_pow_symmetrizer D 𝕂 i) _
  exact
    { lie_H_H := fun i j => (commute_simpleH_simpleH i j).lie_eq
      lie_E_F_self := lie_dividedE_one_dividedF_one_self
      lie_E_F_of_ne := fun _ _ hij => lie_dividedE_dividedF_of_ne hij 1 1
      lie_H_E := fun i j => by rw [lie_simpleH_dividedE hR, Nat.cast_one, one_mul]
      lie_H_F := fun i j => by rw [lie_simpleH_dividedF hR, Nat.cast_one, one_mul]
      ad_pow_lie_E_E := fun i j => by
        rcases eq_or_ne i j with rfl | hij
        · rw [lie_self, map_zero]
        · simp only [dividedE_eq]
          exact ad_pow_map_eq_zero hij quantumDividedPower_e_mem_integralForm
              (serreE_eq_zero D v hij (hs i j)) fun n => by
                simpa only [dividedE_eq] using
                  factorial_smul_dividedE i (algebraMap_T_eq_one hR _) n
      ad_pow_lie_F_F := fun i j => by
        rcases eq_or_ne i j with rfl | hij
        · rw [lie_self, map_zero]
        · simp only [dividedF_eq]
          exact ad_pow_map_eq_zero hij quantumDividedPower_f_mem_integralForm
              (serreF_eq_zero D v hij (hs i j)) fun n => by
                simpa only [dividedF_eq] using
                  factorial_smul_dividedF i (algebraMap_T_eq_one hR _) n }

end IntegralFormAtOne

end TauCeti.QuantizedEnvelopingAlgebra
