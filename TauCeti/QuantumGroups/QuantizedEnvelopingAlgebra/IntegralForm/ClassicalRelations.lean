/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Presentation.Serre
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.AtOne
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.Specialization

import TauCeti.Algebra.Lie.AdjointAction.DividedPower
import TauCeti.Algebra.Polynomial.Laurent.AlgebraMap
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.DividedPowerCommutation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.AtOne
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
* `n! Eᵢ^(n) = Eᵢⁿ` and `Eᵢ^(m) Eᵢ^(n) = (m + n choose m) Eᵢ^(m + n)`, and the same for `Fᵢ`.

For a datum of finite type with `X` and `Y` free of finite rank, these are the Chevalley--Serre
relations of the split reductive Lie algebra with Cartan subalgebra `R ⊗ Y`.

## Main results

* `IntegralFormAtOne.toralH_add`, `IntegralFormAtOne.lie_toralH_dividedE`,
  `IntegralFormAtOne.lie_toralH_dividedF`: the relations for all of `Y`.
* `IntegralFormAtOne.lie_simpleH_dividedE`, `IntegralFormAtOne.lie_simpleH_dividedF`: the
  relations for the `Hᵢ`.
* `IntegralFormAtOne.mk_specializedToralBinomial_add`: the Vandermonde identity for the
  `[K_y; c choose m]`, for any `R`. Additivity of `H_y` is the case `m = 1` with shifts `0`.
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

The relations are proved for the image of `U_A` under any map of `A`-algebras `φ` to an `R`-algebra
that sends every `K_y` to `1`. -/

section Relations

variable {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]

local notation "v" => laurentParameter K

/-- If `u ∈ A` is sent to `1` in `R`, then `p(u)` is sent to `p(1)`. -/
private theorem algebraMap_laurentEval_of_eq_one {u : ℤ[T;T⁻¹]ˣ}
    (hu : algebraMap ℤ[T;T⁻¹] R u = 1) (p : ℤ[T;T⁻¹]) :
    algebraMap ℤ[T;T⁻¹] R (laurentEval u p) = laurentEval (1 : Rˣ) p := by
  have h : Units.map (algebraMap ℤ[T;T⁻¹] R : ℤ[T;T⁻¹] →* R) u = 1 := Units.ext (by simpa using hu)
  rw [RingHom.map_laurentEval, h]

private theorem algebraMap_genericUnit_pow (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (d : ℕ) :
    algebraMap ℤ[T;T⁻¹] R (genericUnit ℤ ^ d : ℤ[T;T⁻¹]ˣ) = 1 := by
  rw [Units.val_pow_eq_pow_val, genericUnit_val, map_pow, hR, one_pow]

/-- The Laurent polynomial `p(v^d)`. -/
private noncomputable def evalPow (d : ℕ) (p : ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] :=
  laurentEval (genericUnit ℤ ^ d) p

private theorem coe_evalPow_smul (d : ℕ) (p : ℤ[T;T⁻¹]) (x : integralForm D K) :
    ((evalPow d p • x : integralForm D K) : QuantizedEnvelopingAlgebra D v) =
      laurentEval (laurentParameterUnit K ^ d) p • (x : QuantizedEnvelopingAlgebra D v) := by
  rw [Subalgebra.coe_smul, ← algebraMap_smul K (evalPow d p), evalPow,
    algebraMap_laurentEval_genericUnit_pow]

variable {B : Type*} [Ring B] [Algebra ℤ[T;T⁻¹] B] [Algebra R B] [IsScalarTower ℤ[T;T⁻¹] R B]
  {φ : integralForm D K →ₐ[ℤ[T;T⁻¹]] B}

/-- A multiple of `x ∈ U_A` by `p(v^d)` is sent to the multiple by `p(1)`, when `v = 1` in `R`. -/
private theorem map_evalPow_smul (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (d : ℕ) (p : ℤ[T;T⁻¹])
    (x : integralForm D K) : φ (evalPow d p • x) = laurentEval (1 : Rˣ) p • φ x := by
  rw [map_smul, ← algebraMap_smul R (evalPow d p), evalPow,
    algebraMap_laurentEval_of_eq_one (algebraMap_genericUnit_pow hR d)]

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
    simpa [hh, hx'] using toralBinomial_one_mul_of_k_mul hx 0
  have h' := congrArg φ key
  simp only [map_mul, map_add, map_evalPow_smul hR, hφ, mul_one, laurentEval_T, one_zpow,
    Units.val_one, one_smul, laurentEval_one_laurentQuantumInteger, Int.cast_smul_eq_zsmul R] at h'
  rw [Ring.lie_def, h', add_sub_cancel_left]

omit [Algebra ℤ[T;T⁻¹] R] [IsScalarTower ℤ[T;T⁻¹] R B] in
/-- The image of a quantum Serre relation, when `n! x^(n) = xⁿ` holds for the images. -/
private theorem ad_pow_map_eq_zero {i j : ι} (hij : i ≠ j)
    {x : ι → QuantizedEnvelopingAlgebra D v} {a : ι → ℕ → integralForm D K}
    (ha : ∀ l n, (a l n).val = quantumDividedPower (v ^ D.symmetrizer l) (x l) n)
    (h : serreSum D v x i j = 0) (hφ : ∀ n, n.factorial • φ (a i n) = φ (a i 1) ^ n) :
    (LieAlgebra.ad R B (φ (a i 1)) ^ (-D.cartan i j).toNat) ⁅φ (a i 1), φ (a j 1)⁆ = 0 := by
  have h₁ (l : ι) : (a l 1).val = x l := by
    rw [ha, quantumDividedPower_one
      (isGenericQuantumParameter_laurentParameter_pow_symmetrizer D K l).sub_inv_ne_zero]
  rw [← ad_pow_succ_apply, ← D.serreLength_eq_toNat_add_one hij]
  refine LieAlgebra.ad_pow_apply_eq_zero_of_sum_eq_zero (a := fun n => φ (a i n))
    (fun n _ => hφ n) ?_
  simp only [← map_mul, ← map_zsmul, ← map_sum]
  rw [← map_zero φ]
  refine congrArg φ (Subtype.ext ?_)
  rw [serreSum_def] at h
  rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero, ← h]
  refine sum_congr rfl fun r _ => ?_
  rw [AddSubgroupClass.coe_zsmul, Subalgebra.coe_mul, Subalgebra.coe_mul, ha i r, h₁, ha i,
    ← Int.cast_smul_eq_zsmul K, Int.cast_pow, Int.cast_neg, Int.cast_one]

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

end Generic

/-- Toral binomials commute in `U_A`. -/
private theorem commute_of_eq_toralBinomial {a b : integralForm D K} {u u' : K} {y z : Y}
    {c c' : ℤ} {m m' : ℕ} (ha : a.val = toralBinomial D v u y c m)
    (hb : b.val = toralBinomial D v u' z c' m') :
    Commute a b :=
  (commute_iff_eq a b).mpr <| Subtype.ext <| by
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, ha, hb]
    exact (commute_toralBinomial_toralBinomial D v u u' y z c c' m m').eq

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

private theorem ofIntegralForm_k (y : Y) :
    ofIntegralForm D R ⟨k D v y, k_mem_integralForm y⟩ = 1 := by
  rw [ofIntegralForm_apply, ← specializedK_def, mk_specializedK]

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

variable {D R}

private theorem dividedE_eq (i : ι) (n : ℕ) : dividedE D R i n =
    ofIntegralForm D R ⟨_, quantumDividedPower_e_mem_integralForm i n⟩ := by
  rw [dividedE_def, specializedDividedE_def, ofIntegralForm_apply]

private theorem dividedF_eq (i : ι) (n : ℕ) : dividedF D R i n =
    ofIntegralForm D R ⟨_, quantumDividedPower_f_mem_integralForm i n⟩ := by
  rw [dividedF_def, specializedDividedF_def, ofIntegralForm_apply]

private theorem toralH_eq (y : Y) : toralH D R y =
    ofIntegralForm D R ⟨_, toralBinomial_mem_integralForm y 0 1⟩ := by
  rw [toralH_def, specializedToralBinomial_def, ofIntegralForm_apply]

private theorem simpleH_eq (i : ι) : simpleH D R i =
    ofIntegralForm D R ⟨_, simpleToralBinomial_mem_integralForm i 1⟩ := by
  rw [simpleH_def, specializedSimpleToralBinomial_def, ofIntegralForm_apply]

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
  have h := congrArg
    (ToralAtOne.lift (B := IntegralFormAtOne D R) (ofTorus D R) (ofTorus_single D R))
    (ToralAtOne.ofToral_nsmul_toralBinomialPolynomial_pow hR hd y c m)
  rwa [ToralAtOne.lift_ofToral, ToralAtOne.lift_binomial, ofTorus_toralBinomial, ofTorus_apply,
    specializedTorusHom_toralBinomial_pow] at h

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
  rw [Ring.lie_def, sub_eq_iff_eq_add, dividedE_def, dividedF_def, simpleH_def, ← map_mul,
    ← map_mul, ← map_add, specializedDividedE_mul_specializedDividedF]
  simp [Finset.sum_range_succ, add_comm]

/-- `Eᵢ^(m)` and `Fⱼ^(n)` commute for `i ≠ j`. -/
theorem commute_dividedE_dividedF_of_ne {i j : ι} (hij : i ≠ j) (m n : ℕ) :
    Commute (dividedE D R i m) (dividedF D R j n) := by
  rw [dividedE_eq, dividedF_eq]
  refine Commute.map ((commute_iff_eq _ _).mpr (Subtype.ext ?_)) (ofIntegralForm D R)
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul]
  exact quantumDividedPower_e_mul_quantumDividedPower_f_of_ne hij ..

/-- `[Eᵢ^(m), Fⱼ^(n)] = 0` for `i ≠ j`. -/
@[simp]
theorem lie_dividedE_dividedF_of_ne {i j : ι} (hij : i ≠ j) (m n : ℕ) :
    ⁅dividedE D R i m, dividedF D R j n⁆ = 0 :=
  (commute_dividedE_dividedF_of_ne hij m n).lie_eq

/-- The quantum factorial `[n]!` in `v^d` is `n!` when `v = 1` in `R`. -/
private theorem algebraMap_laurentQuantumFactorial (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1)
    (d n : ℕ) : algebraMap ℤ[T;T⁻¹] R
      (laurentEval (genericUnit ℤ ^ d) (laurentQuantumFactorial n)) = n.factorial := by
  rw [algebraMap_laurentEval_of_eq_one (algebraMap_genericUnit_pow hR d),
    laurentEval_one_laurentQuantumFactorial]

omit [DecidableEq ι] in
/-- The quantum binomial `[n choose r]` in `vᵢ` is `n choose r` when `v = 1` in `R`. -/
private theorem algebraMap_laurentQuantumBinomialAt_eq_choose
    (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (i : ι) (n r : ℕ) :
    algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i n r) = n.choose r := by
  rw [laurentQuantumBinomialAt_def, algebraMap_laurentEval_of_eq_one
    (by rw [IsUnit.unit_spec, algebraMap_T_eq_one hR]), laurentEval_one_laurentQuantumBinomial]

/-- `n! Eᵢ^(n) = Eᵢⁿ`, when `v = 1` in `R`. -/
theorem factorial_smul_dividedE (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (i : ι) (n : ℕ) :
    n.factorial • dividedE D R i n = dividedE D R i 1 ^ n := by
  rw [dividedE_def, dividedE_def, ← map_pow, specializedDividedE_one_pow,
    algebraMap_laurentQuantumFactorial hR, map_smul, Nat.cast_smul_eq_nsmul]

/-- `n! Fᵢ^(n) = Fᵢⁿ`, when `v = 1` in `R`. -/
theorem factorial_smul_dividedF (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (i : ι) (n : ℕ) :
    n.factorial • dividedF D R i n = dividedF D R i 1 ^ n := by
  rw [dividedF_def, dividedF_def, ← map_pow, specializedDividedF_one_pow,
    algebraMap_laurentQuantumFactorial hR, map_smul, Nat.cast_smul_eq_nsmul]

/-- `Eᵢ^(m) Eᵢ^(n) = (m + n choose m) Eᵢ^(m + n)`, when `v = 1` in `R`. -/
theorem dividedE_mul_dividedE (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (i : ι) (m n : ℕ) :
    dividedE D R i m * dividedE D R i n = (m + n).choose m • dividedE D R i (m + n) := by
  rw [dividedE_def, dividedE_def, dividedE_def, ← map_mul,
    specializedDividedE_mul_specializedDividedE, map_smul,
    algebraMap_laurentQuantumBinomialAt_eq_choose hR, Nat.cast_smul_eq_nsmul]

/-- `Fᵢ^(m) Fᵢ^(n) = (m + n choose m) Fᵢ^(m + n)`, when `v = 1` in `R`. -/
theorem dividedF_mul_dividedF (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (i : ι) (m n : ℕ) :
    dividedF D R i m * dividedF D R i n = (m + n).choose m • dividedF D R i (m + n) := by
  rw [dividedF_def, dividedF_def, dividedF_def, ← map_mul,
    specializedDividedF_mul_specializedDividedF, map_smul,
    algebraMap_laurentQuantumBinomialAt_eq_choose hR, Nat.cast_smul_eq_nsmul]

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
          exact ad_pow_map_eq_zero hij (a := fun l n =>
            ⟨_, quantumDividedPower_e_mem_integralForm l n⟩) (fun _ _ => rfl)
              (serreE_eq_zero D v hij (hs i j)) fun n => by
                simpa only [dividedE_eq] using factorial_smul_dividedE hR i n
      ad_pow_lie_F_F := fun i j => by
        rcases eq_or_ne i j with rfl | hij
        · rw [lie_self, map_zero]
        · simp only [dividedF_eq]
          exact ad_pow_map_eq_zero hij (a := fun l n =>
            ⟨_, quantumDividedPower_f_mem_integralForm l n⟩) (fun _ _ => rfl)
              (serreF_eq_zero D v hij (hs i j)) fun n => by
                simpa only [dividedF_eq] using factorial_smul_dividedF hR i n }

end IntegralFormAtOne

end TauCeti.QuantizedEnvelopingAlgebra
