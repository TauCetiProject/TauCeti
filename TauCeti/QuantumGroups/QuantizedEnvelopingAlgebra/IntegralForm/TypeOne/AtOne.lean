/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Binomial
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne

/-!
# Type-1 modules at `q = 1`

Let `U_k = k ⊗ U_A` be the specialization of Lusztig's integral form at `v ↦ q ∈ kˣ`, and suppose
`q = 1`. This file rewrites the weight laws `SatisfiesWeightLaws` of a type-1 module over `U_k` in
classical terms: on `M_μ` every `K_y` acts by `1`, the toral binomials `[K_y; 0 choose n]` and
`[Kᵢ; 0 choose n]` act by the integers `binom(⟨μ, y⟩, n)` and `binom(⟨μ, hᵢ⟩, n)`, and the divided
powers `Eᵢ^(r)`, `Fᵢ^(r)` shift the weight by `±rαᵢ`. These are the conditions on a module with an
`X`-grading over the hyperalgebra of the split reductive group with root datum `(X, Y)`, where
`[K_y; 0 choose n]` becomes `binom(H_y, n)`.

The weight laws prescribe the action of `[K_y; c choose n]` for every integer `c`. At `q = 1` the
case `c = 0` suffices, by the Pascal recurrence for the toral binomials.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.specializedToralBinomial_add_one`: the Pascal recurrence for
  the toral binomials in the specialized integral form, over any commutative ring.
* `TauCeti.QuantizedEnvelopingAlgebra.satisfiesWeightLaws_iff_of_laurentParameter_eq_one`: the
  weight laws at `q = 1`.
* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.specializedK_smul_eq_self`: on a type-1
  module at `q = 1` every `K_y` acts as the identity.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113, §8.15.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., AMS (2003), II.1.12 and II.1.20.
-/

public section

open LaurentPolynomial
open scoped TensorProduct

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}

/-! ### The Pascal recurrence -/

section Pascal

variable (D) (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-- `[K_y; c + 1 choose t + 1] = v^(t+1) [K_y; c choose t + 1] + v^(t-c) K_y⁻¹ [K_y; c choose t]` in
the specialized integral form. -/
theorem specializedToralBinomial_add_one (y : Y) (c : ℤ) (t : ℕ) :
    specializedToralBinomial D R y (c + 1) (t + 1) =
      algebraMap ℤ[T;T⁻¹] R (T ((t : ℤ) + 1)) • specializedToralBinomial D R y c (t + 1) +
        algebraMap ℤ[T;T⁻¹] R (T ((t : ℤ) - c)) •
          (specializedK D R (-y) * specializedToralBinomial D R y c t) := by
  let K := FractionRing ℤ[T;T⁻¹]
  have ht : laurentParameter K ^ ((t : ℤ) + 1) - laurentParameter K ^ (-((t : ℤ) + 1)) ≠ 0 := by
    rw [← algebraMap_T_eq_laurentParameter_zpow, ← algebraMap_T_eq_laurentParameter_zpow,
      ← map_sub]
    exact (map_ne_zero_iff _ (IsFractionRing.injective ℤ[T;T⁻¹] K)).2
      (T_sub_T_ne_zero (by omega))
  have h : (⟨_, toralBinomial_mem_integralForm y (c + 1) (t + 1)⟩ : integralForm D K) =
      T (R := ℤ) ((t : ℤ) + 1) • ⟨_, toralBinomial_mem_integralForm y c (t + 1)⟩ +
        T (R := ℤ) ((t : ℤ) - c) • (⟨_, k_mem_integralForm (-y)⟩ *
          ⟨_, toralBinomial_mem_integralForm y c t⟩) := by
    apply Subtype.ext
    rw [Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_smul, Subalgebra.coe_mul,
      ← algebraMap_smul K, ← algebraMap_smul K (T (R := ℤ) ((t : ℤ) - c)),
      algebraMap_T_eq_laurentParameter_zpow, algebraMap_T_eq_laurentParameter_zpow]
    exact toralBinomial_add_one D _ ht y c
  rw [specializedToralBinomial_def, specializedToralBinomial_def, specializedToralBinomial_def,
    specializedK_def, h, Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.tmul_add,
    TensorProduct.tmul_smul, TensorProduct.tmul_smul, algebraMap_smul, algebraMap_smul]

end Pascal

/-! ### The weight laws -/

variable {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k] (hq : laurentParameter k = 1)

include hq in
private theorem algebraMap_signedLaurentQuantumBinomial_of_eq_one (N : ℤ) (n : ℕ) :
    algebraMap ℤ[T;T⁻¹] k (signedLaurentQuantumBinomial N n) = (Ring.choose N n : ℤ) := by
  rw [algebraMap_eq_laurentEval_laurentParameter, show laurentParameterUnit k = 1 from
    Units.ext (by rw [val_laurentParameterUnit, hq, Units.val_one]),
    laurentEval_one_signedLaurentQuantumBinomial]

include hq in
private theorem laurentEval_signedLaurentQuantumBinomial_of_eq_one (d : ℕ) (N : ℤ) (n : ℕ) :
    laurentEval (R := ℤ) (laurentParameterUnit k ^ d) (signedLaurentQuantumBinomial N n) =
      (Ring.choose N n : ℤ) := by
  rw [show laurentParameterUnit k = 1 from
    Units.ext (by rw [val_laurentParameterUnit, hq, Units.val_one]), one_pow,
    laurentEval_one_signedLaurentQuantumBinomial]

variable {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M]

omit [Module k M] [IsScalarTower k (IntegralFormBaseChange D k) M] in
include hq in
/-- The Pascal recurrence at `q = 1` on a vector fixed by the torus. -/
private theorem toralBinomial_add_one_smul {m : M} (hK : ∀ y, specializedK D k y • m = m) {y : Y}
    {c : ℤ} {t : ℕ} {a : ℤ} (h : specializedToralBinomial D k y c t • m = a • m) :
    specializedToralBinomial D k y (c + 1) (t + 1) • m =
      specializedToralBinomial D k y c (t + 1) • m + a • m := by
  rw [specializedToralBinomial_add_one, algebraMap_T_eq_laurentParameter_zpow,
    algebraMap_T_eq_laurentParameter_zpow, hq, one_zpow, one_zpow, one_smul, one_smul, add_smul,
    mul_smul, h, smul_comm, hK]

omit [Module k M] [IsScalarTower k (IntegralFormBaseChange D k) M] in
include hq in
/-- At `q = 1`, the action of the `[K_y; 0 choose n]` on a vector fixed by the torus determines the
action of the `[K_y; c choose n]`. -/
private theorem toralBinomial_smul_of_zero {m : M} (hK : ∀ y, specializedK D k y • m = m) {y : Y}
    {N : ℤ} (h : ∀ n, specializedToralBinomial D k y 0 n • m = Ring.choose N n • m) (c : ℤ) :
    ∀ n, specializedToralBinomial D k y c n • m = Ring.choose (N + c) n • m := by
  induction c using Int.induction_on with
  | zero => simpa using h
  | succ c ih =>
    rintro (_ | t)
    · simp
    · rw [toralBinomial_add_one_smul hq hK (ih t), ih, ← add_smul, ← add_assoc,
        Ring.choose_succ_succ, add_comm (Ring.choose _ t)]
  | pred c ih =>
    intro n
    induction n with
    | zero => simp
    | succ t iht =>
      have h1 := toralBinomial_add_one_smul hq hK iht
      rw [sub_add_cancel, ih, show N + -(c : ℤ) = N + (-(c : ℤ) - 1) + 1 by ring,
        Ring.choose_succ_succ, add_smul, add_comm] at h1
      exact (add_right_cancel h1).symm

variable (D M) in
include hq in
/-- **The weight laws at `q = 1`.** A family `M_μ` of subspaces of a module over the integral form
specialized at `q = 1` satisfies the weight laws exactly when, on `M_μ`, every `K_y` acts by `1`,
the toral binomials `[K_y; 0 choose n]` and `[Kᵢ; 0 choose n]` act by the integers
`binom(⟨μ, y⟩, n)` and `binom(⟨μ, hᵢ⟩, n)`, and `Eᵢ^(r)`, `Fᵢ^(r)` shift the weight by `±rαᵢ`. -/
theorem satisfiesWeightLaws_iff_of_laurentParameter_eq_one (w : X → Submodule k M) :
    SatisfiesWeightLaws D M w ↔ ∀ μ, ∀ m ∈ w μ,
      (∀ y, specializedK D k y • m = m) ∧
      (∀ y n, specializedToralBinomial D k y 0 n • m = Ring.choose (D.pairing μ y) n • m) ∧
      (∀ i n, specializedSimpleToralBinomial D k i n • m =
        Ring.choose (D.pairing μ (D.coroot i)) n • m) ∧
      (∀ i r, specializedDividedE D k i r • m ∈ w (μ + r • D.root i)) ∧
      ∀ i r, specializedDividedF D k i r • m ∈ w (μ - r • D.root i) := by
  refine ⟨fun h μ m hm => ⟨fun y => ?_, fun y n => ?_, fun i n => ?_, h.dividedE_smul_mem hm,
    h.dividedF_smul_mem hm⟩, fun h => ⟨fun hm y => ?_, fun hm y c n => ?_, fun hm i n => ?_,
      fun hm => (h _ _ hm).2.2.2.1, fun hm => (h _ _ hm).2.2.2.2⟩⟩
  · rw [h.k_smul hm, hq, one_zpow, one_smul]
  · rw [h.toralBinomial_smul hm, add_zero, algebraMap_signedLaurentQuantumBinomial_of_eq_one hq,
      Int.cast_smul_eq_zsmul]
  · rw [h.simpleToralBinomial_smul hm, laurentEval_signedLaurentQuantumBinomial_of_eq_one hq,
      Int.cast_smul_eq_zsmul]
  · rw [(h _ _ hm).1, hq, one_zpow, one_smul]
  · rw [toralBinomial_smul_of_zero hq (h _ _ hm).1 ((h _ _ hm).2.1 y),
      algebraMap_signedLaurentQuantumBinomial_of_eq_one hq, Int.cast_smul_eq_zsmul]
  · rw [(h _ _ hm).2.2.1, laurentEval_signedLaurentQuantumBinomial_of_eq_one hq,
      Int.cast_smul_eq_zsmul]

include hq in
/-- On a type-1 module at `q = 1` every `K_y` acts as the identity. -/
theorem SatisfiesWeightLaws.specializedK_smul_eq_self {w : X → Submodule k M}
    (h : SatisfiesWeightLaws D M w) (hw : ⨆ μ, w μ = ⊤) (y : Y) (m : M) :
    specializedK D k y • m = m := by
  have hm : m ∈ ⨆ μ, w μ := hw ▸ Submodule.mem_top
  induction hm using Submodule.iSup_induction' with
  | mem μ m hm =>
    exact ((satisfiesWeightLaws_iff_of_laurentParameter_eq_one D hq M w).1 h μ m hm).1 y
  | zero => rw [smul_zero]
  | add a b _ _ ha hb => rw [smul_add, ha, hb]

end QuantizedEnvelopingAlgebra

end TauCeti
