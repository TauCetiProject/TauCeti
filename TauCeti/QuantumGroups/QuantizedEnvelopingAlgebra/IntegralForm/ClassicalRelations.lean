/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.RingQuot
public import TauCeti.Algebra.Lie.Presentation.Serre
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization

import TauCeti.Algebra.Lie.AdjointAction.DividedPower
import TauCeti.Algebra.Polynomial.Laurent.AlgebraMap
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.AtOne
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Basic

/-!
# The classical relations in the integral form at `v = 1`

Let `A = ℤ[v, v⁻¹]`, let `U_A` be Lusztig's integral form of the quantized enveloping algebra of a
Cartan datum with lattices `X` and `Y`, and let `R` be a commutative `A`-algebra in which `v = 1`.
This file studies the quotient `IntegralFormAtOne D R` of `U_R = R ⊗_A U_A` by the relations
`K_y = 1`, for `y ∈ Y`. Write `Eᵢ^(n)`, `Fᵢ^(n)`, `H_y = [K_y; 0 choose 1]` and
`Hᵢ = [Kᵢ; 0 choose 1]` for the images in the quotient of these elements of `U_A`. Then

* `H_(y + z) = H_y + H_z`, and the `H_y` and `Hᵢ` commute;
* `Hᵢ = H_(hᵢ)` for the simple coroot `hᵢ`;
* `[H_y, Eⱼ^(n)] = n ⟨αⱼ, y⟩ Eⱼ^(n)` and `[H_y, Fⱼ^(n)] = -n ⟨αⱼ, y⟩ Fⱼ^(n)`, and the same for `Hᵢ`
  with the entry `aᵢⱼ` of the Cartan matrix in place of `⟨αⱼ, y⟩`;
* `Eᵢ`, `Fᵢ`, `Hᵢ` satisfy the Serre relations for the Cartan matrix of the datum, in particular
  `[Eᵢ, Fᵢ] = Hᵢ`;
* `n! Eᵢ^(n) = Eᵢⁿ` and `Eᵢ^(m) Eᵢ^(n) = (m + n choose m) Eᵢ^(m + n)`, and the same for `Fᵢ`.

For a datum of finite type with `X` and `Y` free of finite rank, these are the Chevalley--Serre
relations of the split reductive Lie algebra with Cartan subalgebra `R ⊗ Y`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne D R`: the quotient.
* `IntegralFormAtOne.mk`, `IntegralFormAtOne.lift`: the quotient map and the universal property.
* `IntegralFormAtOne.dividedE`, `IntegralFormAtOne.dividedF`, `IntegralFormAtOne.toralH`,
  `IntegralFormAtOne.simpleH`: the images of the divided powers and of the toral binomials of
  degree one.

## Main results

* `IntegralFormAtOne.toralH_add`, `IntegralFormAtOne.lie_toralH_dividedE`,
  `IntegralFormAtOne.lie_toralH_dividedF`: the relations for all of `Y`.
* `IntegralFormAtOne.lie_simpleH_dividedE`, `IntegralFormAtOne.lie_simpleH_dividedF`: the
  relations for the `Hᵢ`.
* `IntegralFormAtOne.simpleH_eq_toralH_coroot`: the classical `H` of a simple coroot.
* `IntegralFormAtOne.lie_dividedE_one_dividedF_one_self`,
  `IntegralFormAtOne.lie_dividedE_one_dividedF_one_of_ne`: the commutators `[Eᵢ, Fⱼ]`, for any `R`.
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

The relations are proved for the image of `U_A` under any map of `A`-algebras `φ` to an `R`-algebra
that sends every `K_y` to `1`. -/

section Relations

variable {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]

local notation "v" => laurentParameter K

/-- The Laurent polynomial `p(v^d)`. -/
private noncomputable def evalPow (d : ℕ) : ℤ[T;T⁻¹] →ₐ[ℤ] ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight (d : ℤ))

private theorem laurentEval_evalPow {A : Type*} [Ring A] (u : Aˣ) (d : ℕ) (p : ℤ[T;T⁻¹]) :
    laurentEval u (evalPow d p) = laurentEval (u ^ d) p := by
  rw [evalPow, ← AlgHom.comp_apply, laurentEval_comp_mapDomainAlgHom_mulRight, zpow_natCast]

private theorem algebraMap_evalPow (d : ℕ) (p : ℤ[T;T⁻¹]) :
    algebraMap ℤ[T;T⁻¹] K (evalPow d p) = laurentEval (laurentParameterUnit K ^ d) p := by
  rw [algebraMap_eq_laurentEval_laurentParameter, laurentEval_evalPow]

private theorem algebraMap_evalPow_eq (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (d : ℕ)
    (p : ℤ[T;T⁻¹]) : algebraMap ℤ[T;T⁻¹] R (evalPow d p) = laurentEval (1 : Rˣ) p := by
  rw [algebraMap_eq_laurentEval 1 hR, laurentEval_evalPow, one_pow]

private theorem coe_evalPow_smul (d : ℕ) (p : ℤ[T;T⁻¹]) (x : integralForm D K) :
    ((evalPow d p • x : integralForm D K) : QuantizedEnvelopingAlgebra D v) =
      laurentEval (laurentParameterUnit K ^ d) p • (x : QuantizedEnvelopingAlgebra D v) := by
  rw [Subalgebra.coe_smul, ← algebraMap_smul K (evalPow d p), algebraMap_evalPow]

variable {B : Type*} [Ring B] [Algebra ℤ[T;T⁻¹] B] [Algebra R B] [IsScalarTower ℤ[T;T⁻¹] R B]
  {φ : integralForm D K →ₐ[ℤ[T;T⁻¹]] B}

/-- A multiple of `x ∈ U_A` by `p(v^d)` is sent to the multiple by `p(1)`, when `v = 1` in `R`. -/
private theorem map_evalPow_smul (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (d : ℕ) (p : ℤ[T;T⁻¹])
    (x : integralForm D K) : φ (evalPow d p • x) = laurentEval (1 : Rˣ) p • φ x := by
  rw [map_smul, ← algebraMap_smul R (evalPow d p), algebraMap_evalPow_eq hR]

section Generic

variable [FaithfulSMul ℤ[T;T⁻¹] K]

private theorem lie_map_toralBinomial (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1)
    (hφ : ∀ y, φ ⟨k D v y, k_mem_integralForm y⟩ = 1) {d : ℕ} (hd : 0 < d) {z : Y} {n : ℤ}
    {h x : integralForm D K} (hh : h.val = toralBinomial D v (v ^ d) z 0 1)
    {x' : QuantizedEnvelopingAlgebra D v} (hx' : x.val = x')
    (hx : k D v z * x' = (v ^ d) ^ n • (x' * k D v z)) : ⁅φ h, φ x⁆ = n • φ x := by
  have key : h * x = evalPow d (T n) • (x * h) + evalPow d (laurentQuantumInteger n) •
      (x * ⟨k D v (-z), k_mem_integralForm (-z)⟩) := by
    refine Subtype.ext ?_
    rw [Subalgebra.coe_add, coe_evalPow_smul, coe_evalPow_smul, laurentEval_T,
      laurentEval_laurentQuantumInteger (u := laurentParameterUnit K ^ d)
        (by simpa using ((isGenericQuantumParameter_laurentParameter K).pow hd).sub_inv_ne_zero)]
    simpa [hh, hx'] using toralBinomial_one_mul_of_k_mul hx
  have h' := congrArg φ key
  simp only [map_mul, map_add, map_evalPow_smul hR, hφ, mul_one, laurentEval_T, one_zpow,
    Units.val_one, one_smul, laurentEval_one_laurentQuantumInteger, Int.cast_smul_eq_zsmul R] at h'
  rw [Ring.lie_def, h', add_sub_cancel_left]

/-- The map `e_y ↦ K_y` from the toral part of the integral form to `U_A`. -/
private noncomputable def toralMap : integralToralSubalgebra K Y →ₐ[ℤ[T;T⁻¹]] integralForm D K :=
  (((torusAlgHom D v).restrictScalars ℤ[T;T⁻¹]).comp
    (integralToralSubalgebra K Y).val).codRestrict _ fun t =>
      integralFormTorus_le_integralForm D <| by
        rw [integralFormTorus_eq_map]
        exact Subalgebra.mem_map.mpr ⟨t, t.property, rfl⟩

omit [FaithfulSMul ℤ[T;T⁻¹] K] in
private theorem coe_toralMap (t : integralToralSubalgebra K Y) :
    (toralMap t : integralForm D K).val = torusAlgHom D v t := by
  rw [toralMap, AlgHom.coe_codRestrict, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Subalgebra.val_apply]

omit [FaithfulSMul ℤ[T;T⁻¹] K] in
private theorem toralMap_single (y : Y) :
    (toralMap ⟨_, single_mem_integralToralSubalgebra y⟩ : integralForm D K) =
      ⟨k D v y, k_mem_integralForm y⟩ :=
  Subtype.ext <| by rw [coe_toralMap, torusAlgHom_single, one_smul]

omit [FaithfulSMul ℤ[T;T⁻¹] K] in
private theorem toralMap_toralBinomial (y : Y) (c : ℤ) (m : ℕ) :
    (toralMap ⟨_, groupAlgebraEval_toralBinomialPolynomial_mem_integralToralSubalgebra y c m⟩ :
      integralForm D K) = ⟨_, toralBinomial_mem_integralForm y c m⟩ :=
  Subtype.ext <| (coe_toralMap _).trans <|
    (torusAlgHom_groupAlgebraEval D y _).trans (toralBinomial_def ..).symm

/-- `[e_(dy); 0 choose 1]` in `v^d` lies in the toral part of the integral form. -/
private theorem groupAlgebraEval_nsmul_mem (d : ℕ) (y : Y) :
    groupAlgebraEval K (d • y) (toralBinomialPolynomial (v ^ d) 0 1) ∈
      integralToralSubalgebra K Y := by
  have h : toralBinomialSubalgebra K ≤ (integralToralSubalgebra K Y).comap
      ((groupAlgebraEval K y).restrictScalars ℤ[T;T⁻¹]) := by
    rw [toralBinomialSubalgebra_def]
    refine Algebra.adjoin_le ?_
    rintro _ ((rfl | rfl) | ⟨⟨c, m⟩, rfl⟩) <;>
      simp only [SetLike.mem_coe, Subalgebra.mem_comap, AlgHom.restrictScalars_apply]
    · simpa using single_mem_integralToralSubalgebra (K := K) y
    · simpa using single_mem_integralToralSubalgebra (K := K) (-y)
    · exact groupAlgebraEval_toralBinomialPolynomial_mem_integralToralSubalgebra y c m
  have hu : groupAlgebraUnit K (d • y) = groupAlgebraUnit K y ^ (d : ℤ) := by
    rw [groupAlgebraUnit_def, groupAlgebraUnit_def, ofAdd_nsmul, map_pow, zpow_natCast]
  rw [groupAlgebraEval, hu, ← laurentEval_comp_mapDomainAlgHom_mulRight, AlgHom.comp_apply]
  exact h (mapDomainAlgHom_mulRight_toralBinomialPolynomial_mem_toralBinomialSubalgebra
    (isGenericQuantumParameter_laurentParameter K) d 0 1)

/-- `[e_d; 0 choose 1]` in `v^d` and `[e_1; 0 choose 1]` in `v` agree at `v = 1`: both have the
value `s(1)` under the character attached to `s : ℤ → ℤ`. -/
private theorem ofToral_eq_binomial (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) {d : ℕ} (hd : 0 < d) :
    ToralAtOne.ofToral R ⟨_, groupAlgebraEval_nsmul_mem (K := K) d (1 : ℤ)⟩ =
      ToralAtOne.binomial K R (1 : ℤ) 0 1 := by
  refine ToralAtOne.ext_character hR fun s => ?_
  have hs : s.integralToralCharacter ⟨_, groupAlgebraEval_nsmul_mem (K := K) d (1 : ℤ)⟩ =
      evalPow d (signedLaurentQuantumBinomial (s 1 + 0) 1) := by
    refine FaithfulSMul.algebraMap_injective ℤ[T;T⁻¹] K ?_
    have hu : Units.map (laurentEval (R := K) (laurentParameterUnit K) : K[T;T⁻¹] →* K)
        (groupAlgebraUnit K (s (d • 1))) = (laurentParameterUnit K ^ d) ^ s 1 :=
      Units.ext <| by
        rw [Units.coe_map, MonoidHom.coe_ofClass, val_groupAlgebraUnit, map_nsmul, nsmul_eq_mul,
          ← zpow_natCast, ← zpow_mul]
        exact laurentEval_T _ _
    rw [AddMonoidHom.algebraMap_integralToralCharacter, ← groupAlgebraEval_map,
      ← AlgHom.comp_apply, comp_laurentEval, hu, algebraMap_evalPow,
      ← laurentEval_zpow_toralBinomialPolynomial _ _ _ (by
        simpa using quantumFactorial_ne_zero
          ((isGenericQuantumParameter_laurentParameter K).pow hd) 1)]
    simp
  rw [ToralAtOne.character_binomial, ToralAtOne.character_ofToral, hs, algebraMap_evalPow_eq hR,
    laurentEval_one_signedLaurentQuantumBinomial]

/-- `[K_(dy); 0 choose 1]_(v^d) = [K_y; 0 choose 1]_v` at `v = 1`. -/
private theorem map_toralBinomial_nsmul (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1)
    (hφ : ∀ y, φ ⟨k D v y, k_mem_integralForm y⟩ = 1) {d : ℕ} (hd : 0 < d) {y : Y}
    {a b : integralForm D K}
    (ha : a.val = toralBinomial D v (v ^ d) (d • y) 0 1) (hb : b.val = toralBinomial D v v y 0 1) :
    φ a = φ b := by
  let g : ℤ →+ Y := zmultiplesHom Y y
  have h := congrArg (ToralAtOne.lift (φ.comp (toralMap.comp (g.integralToralMap (K := K))))
    fun n => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AddMonoidHom.integralToralMap_single,
        toralMap_single, hφ]) (ofToral_eq_binomial (K := K) hR hd)
  rw [ToralAtOne.lift_ofToral, ToralAtOne.lift_binomial] at h
  simp only [AlgHom.comp_apply, AddMonoidHom.integralToralMap_toralBinomial,
    toralMap_toralBinomial] at h
  refine (congrArg φ (Subtype.ext ?_)).trans (h.trans (congrArg φ (Subtype.ext ?_)))
  · rw [ha, coe_toralMap, AddMonoidHom.coe_integralToralMap, ← groupAlgebraEval_map,
      torusAlgHom_groupAlgebraEval, toralBinomial_def]
    simp [g]
  · simp [g, hb]

/-- `y ↦ [K_y; 0 choose 1]` is additive where every `K_y` is `1`, by the quantum Vandermonde
identity. -/
private theorem map_toralBinomial_add (hφ : ∀ y, φ ⟨k D v y, k_mem_integralForm y⟩ = 1) (y z : Y) :
    φ ⟨_, toralBinomial_mem_integralForm (y + z) 0 1⟩ =
      φ ⟨_, toralBinomial_mem_integralForm y 0 1⟩ +
        φ ⟨_, toralBinomial_mem_integralForm z 0 1⟩ := by
  have h₀ (y : Y) : φ ⟨_, toralBinomial_mem_integralForm y 0 0⟩ = 1 := by
    rw [← map_one φ]
    exact congrArg φ (Subtype.ext (toralBinomial_zero ..))
  have h := congrArg (φ.comp toralMap) (integralToralSubalgebra_toralBinomial_add (m := 1)
    (fun s _ => zpow_sub_zpow_neg_ne_zero (isGenericQuantumParameter_laurentParameter K) s)
      y z 0 0)
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_zero,
    AlgHom.comp_apply, map_add, map_mul, map_pow, toralMap_single,
    toralMap_toralBinomial, hφ, h₀, one_pow, mul_one, one_mul, zero_mul, sub_zero, T_zero,
    one_smul, zero_add, add_zero, Nat.sub_self, Nat.sub_zero] at h
  rw [h, add_comm]

private theorem dividedPower_e_one (i : ι) :
    quantumDividedPower (v ^ D.symmetrizer i) (e D v i) 1 = e D v i :=
  quantumDividedPower_one
    (isGenericQuantumParameter_laurentParameter_pow_symmetrizer D K i).sub_inv_ne_zero _

private theorem dividedPower_f_one (i : ι) :
    quantumDividedPower (v ^ D.symmetrizer i) (f D v i) 1 = f D v i :=
  quantumDividedPower_one
    (isGenericQuantumParameter_laurentParameter_pow_symmetrizer D K i).sub_inv_ne_zero _

/-- The relation `[n]! x^(n) = xⁿ` at `v = 1`. -/
private theorem factorial_smul_map (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) {d : ℕ} (hd : 0 < d)
    {x : QuantizedEnvelopingAlgebra D v} {n : ℕ} {a b : integralForm D K}
    (ha : a.val = quantumDividedPower (v ^ d) x n) (hb : b.val = x) :
    n.factorial • φ a = φ b ^ n := by
  have key : evalPow d (laurentQuantumFactorial n) • a = b ^ n := by
    refine Subtype.ext ?_
    rw [coe_evalPow_smul, laurentEval_laurentQuantumFactorial (u := laurentParameterUnit K ^ d)
      (by simpa using ((isGenericQuantumParameter_laurentParameter K).pow hd).sub_inv_ne_zero),
      Subalgebra.coe_pow, ha, hb]
    simpa using quantumFactorial_smul_quantumDividedPower
      (quantumFactorial_ne_zero ((isGenericQuantumParameter_laurentParameter K).pow hd) n) x
  rw [← map_pow, ← key, map_evalPow_smul hR, laurentEval_one_laurentQuantumFactorial,
    Nat.cast_smul_eq_nsmul R]

/-- The relation `x^(m) x^(n) = [m + n choose m] x^(m + n)` at `v = 1`. -/
private theorem map_mul_map (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) {d : ℕ} (hd : 0 < d)
    {x : QuantizedEnvelopingAlgebra D v} {a : ℕ → integralForm D K}
    (ha : ∀ n, (a n).val = quantumDividedPower (v ^ d) x n) (m n : ℕ) :
    φ (a m) * φ (a n) = (m + n).choose m • φ (a (m + n)) := by
  have key : a m * a n = evalPow d (laurentQuantumBinomial (m + n) m) • a (m + n) := by
    refine Subtype.ext ?_
    rw [coe_evalPow_smul, laurentEval_laurentQuantumBinomial, Subalgebra.coe_mul, ha, ha, ha,
      quantumDividedPower_mul_quantumDividedPower x
        (quantumFactorial_ne_zero ((isGenericQuantumParameter_laurentParameter K).pow hd) _)]
    simp
  rw [← map_mul, key, map_evalPow_smul hR, laurentEval_one_laurentQuantumBinomial,
    Nat.cast_smul_eq_nsmul R]

/-- The image of a quantum Serre relation at `v = 1`. -/
private theorem ad_pow_map_eq_zero (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) {i j : ι} (hij : i ≠ j)
    {x : ι → QuantizedEnvelopingAlgebra D v} {a : ι → ℕ → integralForm D K}
    (ha : ∀ l n, (a l n).val = quantumDividedPower (v ^ D.symmetrizer l) (x l) n)
    (h : serreSum D v x i j = 0) :
    (LieAlgebra.ad R B (φ (a i 1)) ^ (-D.cartan i j).toNat) ⁅φ (a i 1), φ (a j 1)⁆ = 0 := by
  have h₁ (l : ι) : (a l 1).val = x l := by
    rw [ha, quantumDividedPower_one
      (isGenericQuantumParameter_laurentParameter_pow_symmetrizer D K l).sub_inv_ne_zero]
  rw [← ad_pow_succ_apply, ← D.serreLength_eq_toNat_add_one hij]
  refine LieAlgebra.ad_pow_apply_eq_zero_of_sum_eq_zero (a := fun n => φ (a i n))
    (fun n _ => factorial_smul_map hR (D.symmetrizer_pos i) (ha i n) (h₁ i)) ?_
  simp only [← map_mul, ← map_zsmul, ← map_sum]
  rw [← map_zero φ]
  refine congrArg φ (Subtype.ext ?_)
  rw [serreSum_def] at h
  refine (map_sum (integralForm D K).val _ _).trans ?_
  rw [ZeroMemClass.coe_zero, ← h]
  refine sum_congr rfl fun r _ => ?_
  rw [map_zsmul, map_mul, map_mul, Subalgebra.coe_val, ha i r, h₁, ha i, ← Int.cast_smul_eq_zsmul K,
    Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- The action of a toral element on the divided powers of `Eⱼ`, when `v = 1` in `R`. -/
private theorem lie_map_toralBinomial_dividedE (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1)
    (hφ : ∀ y, φ ⟨k D v y, k_mem_integralForm y⟩ = 1) {d : ℕ} (hd : 0 < d) {z : Y} {c : ℤ} {j : ι}
    (hc : v ^ D.pairing (D.root j) z = (v ^ d) ^ c) {h : integralForm D K}
    (hh : h.val = toralBinomial D v (v ^ d) z 0 1) (n : ℕ) :
    ⁅φ h, φ ⟨_, quantumDividedPower_e_mem_integralForm j n⟩⁆ =
      (n * c) • φ ⟨_, quantumDividedPower_e_mem_integralForm j n⟩ := by
  refine lie_map_toralBinomial hR hφ hd hh rfl ?_
  rw [k_mul_quantumDividedPower_e, hc, ← zpow_natCast _ n, ← zpow_mul, mul_comm c]

/-- The action of a toral element on the divided powers of `Fⱼ`, when `v = 1` in `R`. -/
private theorem lie_map_toralBinomial_dividedF (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1)
    (hφ : ∀ y, φ ⟨k D v y, k_mem_integralForm y⟩ = 1) {d : ℕ} (hd : 0 < d) {z : Y} {c : ℤ} {j : ι}
    (hc : v ^ D.pairing (D.root j) z = (v ^ d) ^ c) {h : integralForm D K}
    (hh : h.val = toralBinomial D v (v ^ d) z 0 1) (n : ℕ) :
    ⁅φ h, φ ⟨_, quantumDividedPower_f_mem_integralForm j n⟩⁆ =
      -((n * c) • φ ⟨_, quantumDividedPower_f_mem_integralForm j n⟩) := by
  rw [← neg_zsmul]
  refine lie_map_toralBinomial hR hφ hd hh rfl ?_
  rw [k_mul_quantumDividedPower_f, zpow_neg, hc, ← zpow_neg, ← zpow_natCast _ n, ← zpow_mul,
    neg_mul, mul_comm c]

private theorem lie_map_e_f_self (i : ι) :
    ⁅φ ⟨_, quantumDividedPower_e_mem_integralForm i 1⟩,
      φ ⟨_, quantumDividedPower_f_mem_integralForm i 1⟩⁆ =
        φ ⟨_, simpleToralBinomial_mem_integralForm i 1⟩ := by
  rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub]
  refine congrArg φ (Subtype.ext ?_)
  simpa [dividedPower_e_one, dividedPower_f_one] using
    e_mul_f_sub_f_mul_e_self_eq_simpleToralBinomial D v i

private theorem lie_map_e_f_of_ne {i j : ι} (hij : i ≠ j) :
    ⁅φ ⟨_, quantumDividedPower_e_mem_integralForm i 1⟩,
      φ ⟨_, quantumDividedPower_f_mem_integralForm j 1⟩⁆ = 0 := by
  rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, ← map_zero φ]
  refine congrArg φ (Subtype.ext ?_)
  simpa [dividedPower_e_one, dividedPower_f_one] using e_mul_f_sub_f_mul_e_of_ne D v hij

end Generic

/-- Toral binomials commute in `U_A`. -/
private theorem commute_of_eq_toralBinomial {a b : integralForm D K} {u u' : K} {y z : Y}
    (ha : a.val = toralBinomial D v u y 0 1) (hb : b.val = toralBinomial D v u' z 0 1) :
    Commute a b :=
  Subtype.ext <| by
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, ha, hb]
    exact (commute_toralBinomial_toralBinomial D v u u' y z 0 0 1 1).eq

end Relations

/-! ### The quotient at `v = 1` -/

variable (D R)

/-- The quotient of the specialized integral form `U_R` by the relations `K_y = 1`, for `y ∈ Y`. It
is of interest when `v = 1` in `R`. -/
abbrev IntegralFormAtOne : Type _ :=
  RingQuot fun a b : IntegralFormBaseChange D R => ∃ y : Y, a = specializedK D R y ∧ b = 1

namespace IntegralFormAtOne

local notation "𝕂" => FractionRing ℤ[T;T⁻¹]
local notation "v" => laurentParameter 𝕂

/-- The quotient map `U_R → IntegralFormAtOne D R`. -/
noncomputable def mk : IntegralFormBaseChange D R →ₐ[R] IntegralFormAtOne D R :=
  RingQuot.mkAlgHom R _

theorem mk_def : mk D R = RingQuot.mkAlgHom R _ := (rfl)

theorem mk_surjective : Function.Surjective (mk D R) := RingQuot.mkAlgHom_surjective R _

@[simp] theorem mk_specializedK (y : Y) : mk D R (specializedK D R y) = 1 := by
  rw [mk, RingQuot.mkAlgHom_rel R ⟨y, rfl, rfl⟩, map_one]

/-- Algebra homomorphisms on the quotient which agree after `mk` are equal. The priority is high so
that `ext` uses this lemma, and not the one of Mathlib for `RingQuot`, which introduces
`RingQuot.mkAlgHom` instead of `mk`. -/
@[ext high]
theorem algHom_ext {B : Type*} [Semiring B] [Algebra R B] {f g : IntegralFormAtOne D R →ₐ[R] B}
    (h : f.comp (mk D R) = g.comp (mk D R)) : f = g :=
  RingQuot.ringQuot_ext' R f g h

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

/-- The map `U_A → IntegralFormAtOne D R`. -/
private noncomputable def ofIntegralForm : integralForm D 𝕂 →ₐ[ℤ[T;T⁻¹]] IntegralFormAtOne D R :=
  (AlgHom.liftEquiv ℤ[T;T⁻¹] R (integralForm D 𝕂) (IntegralFormAtOne D R)).symm (mk D R)

private theorem ofIntegralForm_apply (x : integralForm D 𝕂) :
    ofIntegralForm D R x = mk D R (1 ⊗ₜ x) := by
  rw [ofIntegralForm, AlgHom.liftEquiv_symm_apply]

private theorem ofIntegralForm_k (y : Y) :
    ofIntegralForm D R ⟨k D v y, k_mem_integralForm y⟩ = 1 := by
  rw [ofIntegralForm_apply, ← specializedK_def, mk_specializedK]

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

variable {D R}

private theorem dividedE_eq (i : ι) (n : ℕ) : dividedE D R i n =
    ofIntegralForm D R ⟨_, quantumDividedPower_e_mem_integralForm i n⟩ := by
  rw [dividedE, specializedDividedE_def, ofIntegralForm_apply]

private theorem dividedF_eq (i : ι) (n : ℕ) : dividedF D R i n =
    ofIntegralForm D R ⟨_, quantumDividedPower_f_mem_integralForm i n⟩ := by
  rw [dividedF, specializedDividedF_def, ofIntegralForm_apply]

private theorem toralH_eq (y : Y) : toralH D R y =
    ofIntegralForm D R ⟨_, toralBinomial_mem_integralForm y 0 1⟩ := by
  rw [toralH, specializedToralBinomial_def, ofIntegralForm_apply]

private theorem simpleH_eq (i : ι) : simpleH D R i =
    ofIntegralForm D R ⟨_, simpleToralBinomial_mem_integralForm i 1⟩ := by
  rw [simpleH, specializedSimpleToralBinomial_def, ofIntegralForm_apply]

/-- `y ↦ H_y` is additive. -/
@[simp]
theorem toralH_add (y z : Y) : toralH D R (y + z) = toralH D R y + toralH D R z := by
  rw [toralH_eq, toralH_eq, toralH_eq]
  exact map_toralBinomial_add (B := IntegralFormAtOne D R) (ofIntegralForm_k D R) y z

theorem commute_toralH_toralH (y z : Y) : Commute (toralH D R y) (toralH D R z) := by
  simpa only [toralH_eq] using (commute_of_eq_toralBinomial rfl rfl).map (ofIntegralForm D R)

theorem commute_simpleH_toralH (i : ι) (y : Y) : Commute (simpleH D R i) (toralH D R y) := by
  simpa only [toralH_eq, simpleH_eq] using (commute_of_eq_toralBinomial
    (simpleToralBinomial_def D v i 1) rfl).map (ofIntegralForm D R)

theorem commute_simpleH_simpleH (i j : ι) : Commute (simpleH D R i) (simpleH D R j) := by
  simpa only [simpleH_eq] using (commute_of_eq_toralBinomial
    (simpleToralBinomial_def D v i 1) (simpleToralBinomial_def D v j 1)).map (ofIntegralForm D R)

variable (D R) in
/-- `y ↦ H_y`, as a homomorphism of additive groups. -/
noncomputable def toralHHom : Y →+ IntegralFormAtOne D R := .mk' (toralH D R) toralH_add

@[simp] theorem toralHHom_apply (y : Y) : toralHHom D R y = toralH D R y := (rfl)

variable (D R) in
@[simp] theorem toralH_zero : toralH D R 0 = 0 := map_zero (toralHHom D R)

@[simp] theorem toralH_neg (y : Y) : toralH D R (-y) = -toralH D R y := map_neg (toralHHom D R) y

@[simp] theorem toralH_sub (y z : Y) : toralH D R (y - z) = toralH D R y - toralH D R z :=
  map_sub (toralHHom D R) y z

@[simp] theorem toralH_nsmul (n : ℕ) (y : Y) : toralH D R (n • y) = n • toralH D R y :=
  map_nsmul (toralHHom D R) n y

@[simp] theorem toralH_zsmul (n : ℤ) (y : Y) : toralH D R (n • y) = n • toralH D R y :=
  map_zsmul (toralHHom D R) n y

/-- `Hᵢ = H_(hᵢ)`, for the simple coroot `hᵢ`, when `v = 1` in `R`. -/
theorem simpleH_eq_toralH_coroot (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (i : ι) :
    simpleH D R i = toralH D R (D.coroot i) := by
  rw [toralH_eq, simpleH_eq]
  exact map_toralBinomial_nsmul (B := IntegralFormAtOne D R) hR (ofIntegralForm_k D R)
    (D.symmetrizer_pos i) ((simpleToralBinomial_def D v i 1).trans (by rw [D.simpleTorus_def])) rfl

/-- `[H_y, Eⱼ^(n)] = n ⟨αⱼ, y⟩ Eⱼ^(n)`, when `v = 1` in `R`. -/
theorem lie_toralH_dividedE (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (y : Y) (j : ι) (n : ℕ) :
    ⁅toralH D R y, dividedE D R j n⁆ = (n * D.pairing (D.root j) y) • dividedE D R j n := by
  rw [toralH_eq, dividedE_eq]
  exact lie_map_toralBinomial_dividedE hR (ofIntegralForm_k D R) one_pos (by rw [pow_one])
    (by rw [pow_one]) n

/-- `[H_y, Fⱼ^(n)] = -n ⟨αⱼ, y⟩ Fⱼ^(n)`, when `v = 1` in `R`. -/
theorem lie_toralH_dividedF (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (y : Y) (j : ι) (n : ℕ) :
    ⁅toralH D R y, dividedF D R j n⁆ = -((n * D.pairing (D.root j) y) • dividedF D R j n) := by
  rw [toralH_eq, dividedF_eq]
  exact lie_map_toralBinomial_dividedF hR (ofIntegralForm_k D R) one_pos (by rw [pow_one])
    (by rw [pow_one]) n

/-- `[Hᵢ, Eⱼ^(n)] = n aᵢⱼ Eⱼ^(n)`, when `v = 1` in `R`. -/
theorem lie_simpleH_dividedE (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (i j : ι) (n : ℕ) :
    ⁅simpleH D R i, dividedE D R j n⁆ = (n * D.cartan i j) • dividedE D R j n := by
  rw [simpleH_eq, dividedE_eq]
  exact lie_map_toralBinomial_dividedE hR (ofIntegralForm_k D R) (D.symmetrizer_pos i)
    (zpow_pairing_simpleTorus D v i j) (simpleToralBinomial_def D v i 1) n

/-- `[Hᵢ, Fⱼ^(n)] = -n aᵢⱼ Fⱼ^(n)`, when `v = 1` in `R`. -/
theorem lie_simpleH_dividedF (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (i j : ι) (n : ℕ) :
    ⁅simpleH D R i, dividedF D R j n⁆ = -((n * D.cartan i j) • dividedF D R j n) := by
  rw [simpleH_eq, dividedF_eq]
  exact lie_map_toralBinomial_dividedF hR (ofIntegralForm_k D R) (D.symmetrizer_pos i)
    (zpow_pairing_simpleTorus D v i j) (simpleToralBinomial_def D v i 1) n

/-- `[Eᵢ, Fᵢ] = Hᵢ`. -/
@[simp]
theorem lie_dividedE_one_dividedF_one_self (i : ι) :
    ⁅dividedE D R i 1, dividedF D R i 1⁆ = simpleH D R i := by
  rw [simpleH_eq, dividedE_eq, dividedF_eq]
  exact lie_map_e_f_self i

/-- `[Eᵢ, Fⱼ] = 0` for `i ≠ j`. -/
@[simp]
theorem lie_dividedE_one_dividedF_one_of_ne {i j : ι} (hij : i ≠ j) :
    ⁅dividedE D R i 1, dividedF D R j 1⁆ = 0 := by
  rw [dividedE_eq, dividedF_eq]
  exact lie_map_e_f_of_ne hij

/-- `n! Eᵢ^(n) = Eᵢⁿ`, when `v = 1` in `R`. -/
theorem factorial_smul_dividedE (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (i : ι) (n : ℕ) :
    n.factorial • dividedE D R i n = dividedE D R i 1 ^ n := by
  rw [dividedE_eq, dividedE_eq]
  exact factorial_smul_map (B := IntegralFormAtOne D R) (φ := ofIntegralForm D R) (x := e D v i)
    (a := ⟨_, quantumDividedPower_e_mem_integralForm i n⟩)
    (b := ⟨_, quantumDividedPower_e_mem_integralForm i 1⟩) hR (D.symmetrizer_pos i) rfl
      (dividedPower_e_one i)

/-- `n! Fᵢ^(n) = Fᵢⁿ`, when `v = 1` in `R`. -/
theorem factorial_smul_dividedF (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (i : ι) (n : ℕ) :
    n.factorial • dividedF D R i n = dividedF D R i 1 ^ n := by
  rw [dividedF_eq, dividedF_eq]
  exact factorial_smul_map (B := IntegralFormAtOne D R) (φ := ofIntegralForm D R) (x := f D v i)
    (a := ⟨_, quantumDividedPower_f_mem_integralForm i n⟩)
    (b := ⟨_, quantumDividedPower_f_mem_integralForm i 1⟩) hR (D.symmetrizer_pos i) rfl
      (dividedPower_f_one i)

/-- `Eᵢ^(m) Eᵢ^(n) = (m + n choose m) Eᵢ^(m + n)`, when `v = 1` in `R`. -/
theorem dividedE_mul_dividedE (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (i : ι) (m n : ℕ) :
    dividedE D R i m * dividedE D R i n = (m + n).choose m • dividedE D R i (m + n) := by
  simp only [dividedE_eq]
  exact map_mul_map (B := IntegralFormAtOne D R) (φ := ofIntegralForm D R) (x := e D v i)
    (a := fun n => ⟨_, quantumDividedPower_e_mem_integralForm i n⟩) hR (D.symmetrizer_pos i)
      (fun _ => rfl) m n

/-- `Fᵢ^(m) Fᵢ^(n) = (m + n choose m) Fᵢ^(m + n)`, when `v = 1` in `R`. -/
theorem dividedF_mul_dividedF (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (i : ι) (m n : ℕ) :
    dividedF D R i m * dividedF D R i n = (m + n).choose m • dividedF D R i (m + n) := by
  simp only [dividedF_eq]
  exact map_mul_map (B := IntegralFormAtOne D R) (φ := ofIntegralForm D R) (x := f D v i)
    (a := fun n => ⟨_, quantumDividedPower_f_mem_integralForm i n⟩) hR (D.symmetrizer_pos i)
      (fun _ => rfl) m n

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
      lie_E_F_of_ne := fun _ _ hij => lie_dividedE_one_dividedF_one_of_ne hij
      lie_H_E := fun i j => by rw [lie_simpleH_dividedE hR, Nat.cast_one, one_mul]
      lie_H_F := fun i j => by rw [lie_simpleH_dividedF hR, Nat.cast_one, one_mul]
      ad_pow_lie_E_E := fun i j => by
        rcases eq_or_ne i j with rfl | hij
        · rw [lie_self, map_zero]
        · simp only [dividedE_eq]
          exact ad_pow_map_eq_zero hR hij (a := fun l n =>
            ⟨_, quantumDividedPower_e_mem_integralForm l n⟩) (fun _ _ => rfl)
              (serreE_eq_zero D v hij (hs i j))
      ad_pow_lie_F_F := fun i j => by
        rcases eq_or_ne i j with rfl | hij
        · rw [lie_self, map_zero]
        · simp only [dividedF_eq]
          exact ad_pow_map_eq_zero hR hij (a := fun l n =>
            ⟨_, quantumDividedPower_f_mem_integralForm l n⟩) (fun _ _ => rfl)
              (serreF_eq_zero D v hij (hs i j)) }

end IntegralFormAtOne

end TauCeti.QuantizedEnvelopingAlgebra
