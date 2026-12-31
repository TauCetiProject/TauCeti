/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.RingQuot
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization

import TauCeti.Algebra.Polynomial.Laurent.AlgebraMap
import TauCeti.Algebra.Subalgebra.Center.BaseChange

/-!
# The specialized integral form at `v = 1`

Let `A = ℤ[v, v⁻¹]` and let `R` be a commutative `A`-algebra in which `v = 1`. In the specialized
integral form `U_R = R ⊗_A U_A` of a quantized enveloping algebra, the toral generators `K_y` are
central and satisfy `K_y² = 1`, for every `y ∈ Y`. The second relation needs only `v = v⁻¹` in `R`,
so it also holds when `v = -1`.

On a vector of a `U_R`-module that is fixed by `K_y`, the action of the toral binomials
`[K_y; 0 choose n]` by integers `binom(N, n)` determines the action of the `[K_y; c choose n]` for
every integer `c`, by the Pascal recurrence `specializedToralBinomial_add_one`.

This file also defines the quotient `IntegralFormAtOne D R` of `U_R` by the relations `K_y = 1`, for
`y ∈ Y`, with its universal property and the images of the divided powers and of the toral binomials
of degree one. The definition makes sense for every commutative `A`-algebra `R`; the relations
between these elements when `v = 1` in `R` are in
`TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Classical.Relations`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne D R`: the quotient.
* `IntegralFormAtOne.mk`, `IntegralFormAtOne.lift`: the quotient map and the universal property.
* `IntegralFormAtOne.dividedE`, `IntegralFormAtOne.dividedF`, `IntegralFormAtOne.toralH`,
  `IntegralFormAtOne.simpleH`: the images of the divided powers and of the toral binomials of
  degree one.
* `IntegralFormAtOne.map`: the map of quotients for an `R`-algebra `S`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.commute_specializedK`: `K_y` is central in `U_R`.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedK_mul_self`: `K_y² = 1` in `U_R`, if
  `v = v⁻¹` in `R`.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedToralBinomial_smul_of_zero`: if the
  `[K_y; 0 choose n]` act by `binom(N, n)` on a vector fixed by `K_y`, then the `[K_y; c choose n]`
  act by `binom(N + c, n)`.
* `IntegralFormAtOne.lift_dividedE`, `IntegralFormAtOne.lift_dividedF`,
  `IntegralFormAtOne.lift_toralH`, `IntegralFormAtOne.lift_simpleH`: the values of
  `IntegralFormAtOne.lift` on these images.
* `IntegralFormAtOne.algHom_ext`: homomorphisms on the quotient that agree after `mk` are equal.

## References

* G. Lusztig, *Finite dimensional Hopf algebras arising from quantized universal enveloping
  algebras*, J. Amer. Math. Soc. 3 (1990), 257--296, §6.7, for the specialization at `v = 1`.
-/

public section

open LaurentPolynomial TensorProduct

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]

local notation "𝕂" => FractionRing ℤ[T;T⁻¹]
local notation "v" => laurentParameter 𝕂

/-- When `v = 1` in `R`, if `K_y` commutes with `x ∈ U_A` up to a power of `v`, then it commutes
with `1 ⊗ x` in `U_R`. -/
private theorem commute_specializedK_of_mul_eq (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) {y : Y}
    {x : integralForm D 𝕂} {n : ℤ} (h : k D v y * x.val = v ^ n • (x.val * k D v y)) :
    Commute (specializedK D R y) ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] x) := by
  have h' : (⟨k D v y, k_mem_integralForm y⟩ : integralForm D 𝕂) * x =
      (T n : ℤ[T;T⁻¹]) • (x * ⟨k D v y, k_mem_integralForm y⟩) := by
    refine Subtype.ext ?_
    rw [Subalgebra.coe_smul, ← algebraMap_smul 𝕂 (T n : ℤ[T;T⁻¹]),
      algebraMap_T_eq_laurentParameter_zpow]
    exact h
  rw [commute_iff_eq, specializedK_def, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, h', ← TensorProduct.smul_tmul]
  simp [Algebra.smul_def, algebraMap_T_eq_one hR]

variable (D) in
/-- **`K_y` is central in `U_R`** when `v = 1` in `R`. -/
theorem commute_specializedK (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (y : Y)
    (x : IntegralFormBaseChange D R) : Commute (specializedK D R y) x := by
  have hs : Algebra.adjoin ℤ[T;T⁻¹]
      ((integralForm D 𝕂).val ⁻¹' integralFormGenerators D 𝕂) = ⊤ := by
    simpa only [Subalgebra.coe_val] using adjoin_preimage_integralFormGenerators D 𝕂
  have hgen : integralFormGenerators D 𝕂 ⊆
      {z | ∀ hz : z ∈ integralForm D 𝕂,
        Commute (specializedK D R y) ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] ⟨z, hz⟩)} := by
    refine (integralFormGenerators_subset_iff D 𝕂).mpr
      ⟨fun i m _ => ?_, fun i m _ => ?_, fun z _ => ?_, fun i m _ => ?_, fun z c m _ => ?_⟩
    · refine commute_specializedK_of_mul_eq hR (n := D.pairing (D.root i) y * m) ?_
      rw [zpow_mul, zpow_natCast]
      exact k_mul_quantumDividedPower_e D v _ y i m
    · refine commute_specializedK_of_mul_eq hR (n := -D.pairing (D.root i) y * m) ?_
      rw [zpow_mul, zpow_natCast]
      exact k_mul_quantumDividedPower_f D v _ y i m
    · exact commute_specializedK_of_mul_eq hR (n := 0) (by
        rw [zpow_zero, one_smul]; exact commute_k_k D v y z)
    · exact commute_specializedK_of_mul_eq hR (n := 0) (by
        rw [zpow_zero, one_smul]
        have h := commute_k_toralBinomial D v y (v ^ D.symmetrizer i) (D.simpleTorus i) 0 m
        rwa [← simpleToralBinomial_def] at h)
    · exact commute_specializedK_of_mul_eq hR (n := 0) (by
        rw [zpow_zero, one_smul]; exact commute_k_toralBinomial D v y _ z c m)
  exact (Subalgebra.mem_center_iff.mp ((Subalgebra.mem_center_tensorProduct_iff_forall_commute
    hs).mpr fun c hc => (hgen hc c.property).symm) x).symm

private theorem algebraMap_T_one_sub_T_neg_one :
    algebraMap ℤ[T;T⁻¹] 𝕂 (T 1 - T (-1)) = v - v⁻¹ := by
  rw [map_sub, algebraMap_T_eq_laurentParameter_zpow, algebraMap_T_eq_laurentParameter_zpow,
    zpow_one, zpow_neg_one]

variable (D) in
/-- **`K_y² = 1` in `U_R`** when `v = v⁻¹` in `R`, for instance when `v = 1` or `v = -1`. -/
theorem specializedK_mul_self
    (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = algebraMap ℤ[T;T⁻¹] R (T (-1))) (y : Y) :
    specializedK D R y * specializedK D R y = 1 := by
  -- In `U_A`, the difference `K_y - K_y⁻¹` is `(v - v⁻¹) [K_y; 0 choose 1]`.
  have h : specializedK D R y = specializedK D R (-y) := by
    have hA : (⟨k D v y, k_mem_integralForm y⟩ : integralForm D 𝕂) -
        ⟨k D v (-y), k_mem_integralForm (-y)⟩ =
          (T 1 - T (-1) : ℤ[T;T⁻¹]) • ⟨_, toralBinomial_mem_integralForm y 0 1⟩ := by
      refine Subtype.ext ?_
      have hv := (isGenericQuantumParameter_laurentParameter 𝕂).sub_inv_ne_zero
      rw [Subalgebra.coe_smul, ← algebraMap_smul 𝕂 (T 1 - T (-1) : ℤ[T;T⁻¹]),
        algebraMap_T_one_sub_T_neg_one]
      simp only [toralBinomial_one, zpow_zero, neg_zero, one_smul, smul_inv_smul₀ hv,
        Subalgebra.coe_sub]
    rw [← sub_eq_zero, specializedK_def, specializedK_def, ← TensorProduct.tmul_sub, hA,
      ← TensorProduct.smul_tmul]
    simp only [Algebra.smul_def, map_sub, hR, sub_self, zero_mul, TensorProduct.zero_tmul]
  nth_rewrite 2 [h]
  rw [specializedK_mul_specializedK, add_neg_cancel, specializedK_zero]

/-- **Shifting toral binomials at `v = 1`.** Suppose that `v = 1` in `R`, and let `m` be a vector
fixed by `K_y`. If the `[K_y; 0 choose n]` act on `m` by the integers `binom(N, n)`, then the
`[K_y; c choose n]` act on `m` by the integers `binom(N + c, n)`. -/
theorem specializedToralBinomial_smul_of_zero {M : Type*} [AddCommGroup M]
    [Module (IntegralFormBaseChange D R) M] (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) {m : M} {y : Y}
    (hK : specializedK D R y • m = m) {N : ℤ}
    (h : ∀ n, specializedToralBinomial D R y 0 n • m = Ring.choose N n • m) (c : ℤ) (n : ℕ) :
    specializedToralBinomial D R y c n • m = Ring.choose (N + c) n • m := by
  have hT := algebraMap_T_eq_one hR
  have hK' : specializedK D R (-y) • m = m := by
    conv_lhs => rw [← hK]
    rw [smul_smul, specializedK_mul_specializedK, neg_add_cancel, specializedK_zero, one_smul]
  -- The Pascal recurrences for the toral binomials and for the integers, acting on `m`.
  have step {c a : ℤ} {t : ℕ} (hc : specializedToralBinomial D R y c t • m = a • m) :
      specializedToralBinomial D R y (c + 1) (t + 1) • m =
        specializedToralBinomial D R y c (t + 1) • m + a • m := by
    rw [specializedToralBinomial_add_one, hT, hT, one_smul, one_smul, add_smul, mul_smul, hc,
      smul_comm, hK']
  have pascal (a : ℤ) (t : ℕ) :
      Ring.choose (a + 1) (t + 1) • m = Ring.choose a (t + 1) • m + Ring.choose a t • m := by
    rw [Ring.choose_succ_succ, add_smul]
    exact add_comm _ _
  induction c using Int.induction_on generalizing n with
  | zero => simpa using h n
  | succ c ih =>
    cases n with
    | zero => simp
    | succ t => rw [step (ih t), ih, show N + ((c : ℤ) + 1) = N + c + 1 by omega, pascal]
  | pred c ih =>
    induction n with
    | zero => simp
    | succ t iht =>
      have h1 := step iht
      rw [show -(c : ℤ) - 1 + 1 = -c by omega, ih,
        show N + -(c : ℤ) = N + (-(c : ℤ) - 1) + 1 by omega, pascal] at h1
      exact (add_right_cancel h1).symm

/-! ### The quotient by the relations `K_y = 1` -/

variable (D R)

/-- The quotient of the specialized integral form `U_R` by the relations `K_y = 1`, for `y ∈ Y`. It
is of interest when `v = 1` in `R`. -/
abbrev IntegralFormAtOne : Type _ :=
  RingQuot fun a b : IntegralFormBaseChange D R => ∃ y : Y, a = specializedK D R y ∧ b = 1

namespace IntegralFormAtOne

/-- The Laurent polynomial algebra structure on `ℚ` given by evaluation at `v = 1`.
Open the `TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne` scope to activate it. -/
noncomputable scoped instance ratAlgebraAtOne : Algebra ℤ[T;T⁻¹] ℚ :=
  (laurentEval (R := ℤ) (1 : ℚˣ)).toRingHom.toAlgebra

/-- The Laurent parameter evaluates to one in the rational specialization. -/
@[simp]
theorem rat_laurentParameter_eq_one : laurentParameter ℚ = 1 := by
  rw [laurentParameter_def, ratAlgebraAtOne, RingHom.algebraMap_toAlgebra]
  simp


/-- The quotient map `U_R → IntegralFormAtOne D R`. -/
noncomputable def mk : IntegralFormBaseChange D R →ₐ[R] IntegralFormAtOne D R :=
  RingQuot.mkAlgHom R _

theorem mk_def : mk D R = RingQuot.mkAlgHom R _ := (rfl)

theorem mk_surjective : Function.Surjective (mk D R) := by
  rw [mk_def]
  exact RingQuot.mkAlgHom_surjective R _

@[simp] theorem mk_specializedK (y : Y) : mk D R (specializedK D R y) = 1 := by
  rw [mk, RingQuot.mkAlgHom_rel R ⟨y, rfl, rfl⟩, map_one]

/-- Algebra homomorphisms on the quotient which agree after `mk` are equal. The priority is high so
that `ext` uses this lemma, and not the one of Mathlib for `RingQuot`, which introduces
`RingQuot.mkAlgHom` instead of `mk`. -/
@[ext high]
theorem algHom_ext {B : Type*} [Semiring B] [Algebra R B] {f g : IntegralFormAtOne D R →ₐ[R] B}
    (h : f.comp (mk D R) = g.comp (mk D R)) : f = g :=
  RingQuot.ringQuot_ext' R f g (by simpa only [mk_def] using h)

/-- **The universal property of the quotient**: homomorphisms of `R`-algebras on
`IntegralFormAtOne D R` are those on `U_R` that send every `K_y` to `1`. -/
noncomputable def lift {B : Type*} [Semiring B] [Algebra R B] :
    {f : IntegralFormBaseChange D R →ₐ[R] B // ∀ y, f (specializedK D R y) = 1} ≃
      (IntegralFormAtOne D R →ₐ[R] B) :=
  (Equiv.subtypeEquivRight fun f => ⟨by rintro h _ _ ⟨y, rfl, rfl⟩; rw [h, map_one],
    fun h y => by rw [h ⟨y, rfl, rfl⟩, map_one]⟩).trans (RingQuot.liftAlgHom R)

@[simp]
theorem lift_mk {B : Type*} [Semiring B] [Algebra R B]
    (f : {f : IntegralFormBaseChange D R →ₐ[R] B // ∀ y, f (specializedK D R y) = 1})
    (x : IntegralFormBaseChange D R) : lift D R f (mk D R x) = f.val x := by
  rw [lift, Equiv.trans_apply, Equiv.subtypeEquivRight_apply, mk,
    RingQuot.liftAlgHom_mkAlgHom_apply]

@[simp]
theorem lift_comp_mk {B : Type*} [Semiring B] [Algebra R B]
    (f : {f : IntegralFormBaseChange D R →ₐ[R] B // ∀ y, f (specializedK D R y) = 1}) :
    (lift D R f).comp (mk D R) = f.val :=
  AlgHom.ext fun x => by rw [AlgHom.comp_apply, lift_mk]

@[simp]
theorem lift_symm_apply {B : Type*} [Semiring B] [Algebra R B] (g : IntegralFormAtOne D R →ₐ[R] B) :
    ((lift D R).symm g).val = g.comp (mk D R) := by
  rw [← lift_comp_mk, Equiv.apply_symm_apply]

/-- The image of `Eᵢ^(n)`. -/
noncomputable def dividedE (i : ι) (n : ℕ) : IntegralFormAtOne D R :=
  mk D R (specializedDividedE D R i n)

theorem dividedE_def (i : ι) (n : ℕ) : dividedE D R i n = mk D R (specializedDividedE D R i n) :=
  (rfl)

/-- The image of `Fᵢ^(n)`. -/
noncomputable def dividedF (i : ι) (n : ℕ) : IntegralFormAtOne D R :=
  mk D R (specializedDividedF D R i n)

theorem dividedF_def (i : ι) (n : ℕ) : dividedF D R i n = mk D R (specializedDividedF D R i n) :=
  (rfl)

/-- The image `H_y` of `[K_y; 0 choose 1]`. -/
noncomputable def toralH (y : Y) : IntegralFormAtOne D R :=
  mk D R (specializedToralBinomial D R y 0 1)

theorem toralH_def (y : Y) : toralH D R y = mk D R (specializedToralBinomial D R y 0 1) := (rfl)

/-- The image `Hᵢ` of `[Kᵢ; 0 choose 1]`, in `vᵢ`. -/
noncomputable def simpleH (i : ι) : IntegralFormAtOne D R :=
  mk D R (specializedSimpleToralBinomial D R i 1)

theorem simpleH_def (i : ι) : simpleH D R i = mk D R (specializedSimpleToralBinomial D R i 1) :=
  (rfl)

@[simp] theorem dividedE_zero (i : ι) : dividedE D R i 0 = 1 := by simp [dividedE]

@[simp] theorem dividedF_zero (i : ι) : dividedF D R i 0 = 1 := by simp [dividedF]

@[simp]
theorem lift_dividedE {B : Type*} [Semiring B] [Algebra R B]
    (f : {f : IntegralFormBaseChange D R →ₐ[R] B // ∀ y, f (specializedK D R y) = 1})
    (i : ι) (n : ℕ) :
    lift D R f (dividedE D R i n) = f.val (specializedDividedE D R i n) := by
  rw [dividedE_def, lift_mk]

@[simp]
theorem lift_dividedF {B : Type*} [Semiring B] [Algebra R B]
    (f : {f : IntegralFormBaseChange D R →ₐ[R] B // ∀ y, f (specializedK D R y) = 1})
    (i : ι) (n : ℕ) :
    lift D R f (dividedF D R i n) = f.val (specializedDividedF D R i n) := by
  rw [dividedF_def, lift_mk]

@[simp]
theorem lift_toralH {B : Type*} [Semiring B] [Algebra R B]
    (f : {f : IntegralFormBaseChange D R →ₐ[R] B // ∀ y, f (specializedK D R y) = 1}) (y : Y) :
    lift D R f (toralH D R y) = f.val (specializedToralBinomial D R y 0 1) := by
  rw [toralH_def, lift_mk]

@[simp]
theorem lift_simpleH {B : Type*} [Semiring B] [Algebra R B]
    (f : {f : IntegralFormBaseChange D R →ₐ[R] B // ∀ y, f (specializedK D R y) = 1}) (i : ι) :
    lift D R f (simpleH D R i) = f.val (specializedSimpleToralBinomial D R i 1) := by
  rw [simpleH_def, lift_mk]

/-! ### Change of the coefficient ring -/

section Map

variable (S : Type*) [CommRing S] [Algebra ℤ[T;T⁻¹] S] [Algebra R S] [IsScalarTower ℤ[T;T⁻¹] R S]

/-- The homomorphism from the quotient of `U_R` by the relations `K_y = 1` to that of `U_S`, for an
`R`-algebra `S`. -/
noncomputable def map : IntegralFormAtOne D R →ₐ[R] IntegralFormAtOne D S :=
  lift D R ⟨((mk D S).restrictScalars R).comp (specializedMap D R S), fun y => by simp⟩

variable {D R}

@[simp]
theorem map_mk (x : IntegralFormBaseChange D R) :
    map D R S (mk D R x) = mk D S (specializedMap D R S x) := by
  rw [map, lift_mk, AlgHom.comp_apply, AlgHom.restrictScalars_apply]

@[simp]
theorem map_dividedE (i : ι) (n : ℕ) : map D R S (dividedE D R i n) = dividedE D S i n := by
  simp [dividedE_def]

@[simp]
theorem map_dividedF (i : ι) (n : ℕ) : map D R S (dividedF D R i n) = dividedF D S i n := by
  simp [dividedF_def]

@[simp]
theorem map_toralH (y : Y) : map D R S (toralH D R y) = toralH D S y := by
  simp [toralH_def]

@[simp]
theorem map_simpleH (i : ι) : map D R S (simpleH D R i) = simpleH D S i := by
  simp [simpleH_def]

end Map

end IntegralFormAtOne

end QuantizedEnvelopingAlgebra

end TauCeti
