/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.WeylLattice.BaseChange
import TauCeti.LinearAlgebra.Basis.MaxSupport
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.RankOneString

/-!
# The generators of the integral form on the rank-one Weyl lattice

Let `A = ℤ[v, v⁻¹]`, let `K` be a field with an injective map `A → K`, and let `D` be a Cartan datum
with one simple root `αᵢ`, `λ` a weight with `⟨λ, hᵢ⟩ = n ≥ 0`, and `vᵢ = v^(dᵢ)`. For a commutative
`A`-algebra `R`, this file computes the generators of `U_A` on the basis `b_j = 1 ⊗ Fᵢ^(j) v_λ`,
`0 ≤ j ≤ n`, of `R ⊗_A V_A(λ)`
(`TauCeti.QuantizedEnvelopingAlgebra.baseChangeWeylLatticeBasisOfSubsingleton`):

* `Fᵢ^(r) b_j = [j + r choose r]_(vᵢ) b_(j + r)`, which is `0` for `n < j + r`;
* `Eᵢ^(r) b_j = [n - j + r choose r]_(vᵢ) b_(j - r)`, which is `0` for `j < r`;
* `Kᵢ b_j = vᵢ^(n - 2j) b_j`, and `K_y`, `[Kᵢ; 0 choose m]` and `[K_y; c choose m]` act on `b_j`
  by the scalars for the weight `λ - j αᵢ`.

Since `b_0 = 1 ⊗ v_λ` generates `R ⊗_A V_A(λ)`, it follows that `k ⊗_A V_A(λ)` is simple for a field
`k` over `A` in which no `[n choose j]_(vᵢ)` with `j ≤ n` vanishes
(`isSimpleModule_baseChange_weylLattice_of_subsingleton_of_ne_zero`), as is the case when `vᵢ²` is a
primitive `l`-th root of unity in `k` with `n < l`
(`isSimpleModule_baseChange_weylLattice_of_subsingleton_of_lt`). These theorems are in the namespace
`TauCeti.QuantizedEnvelopingAlgebra`.

## References

* H. H. Andersen, P. Polo, K. Wen, *Representations of quantum algebras*, Invent. Math. 104
  (1991), 1–59, Proposition 1.22.
-/

public section

open LaurentPolynomial
open _root_.Module
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [Subsingleton ι]
  {D : CartanDatum ι X Y} [Field K] [Algebra ℤ[T;T⁻¹] K] [FaithfulSMul ℤ[T;T⁻¹] K] {i : ι}
  {lam : X} {n : ℕ} (hn : D.coweight lam i = n)
  (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

attribute [local instance low] CentralBaseChange.module

local notation "v" => laurentParameter K

/-- An identity `x Fᵢ^(j) v_λ = a Fᵢ^(l) v_λ` in `V(λ)` over `K` gives `(1 ⊗ x) b_j = a b_l`. -/
private theorem one_tmul_smul_basis_eq {x : integralForm D K} {j l : Fin (n + 1)} {a : ℤ[T;T⁻¹]}
    (h : (x : QuantizedEnvelopingAlgebra D v) •
        quantumDividedPower (v ^ D.symmetrizer i) (f D v i) j • highestVector D v lam =
      algebraMap ℤ[T;T⁻¹] K a •
        quantumDividedPower (v ^ D.symmetrizer i) (f D v i) l • highestVector D v lam) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] x) • baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn j =
      algebraMap ℤ[T;T⁻¹] R a • baseChangeWeylLatticeBasisOfSubsingleton R i hn l := by
  rw [baseChangeWeylLatticeBasisOfSubsingleton_eq_one_tmul,
    baseChangeWeylLatticeBasisOfSubsingleton_eq_one_tmul, CentralBaseChange.tmul_smul_tmul, one_mul,
    algebraMap_smul, ← TensorProduct.tmul_smul]
  refine congrArg _ (Subtype.ext ?_)
  rw [Submodule.coe_smul, Submodule.coe_smul_of_tower, Subalgebra.smul_def,
    coe_weylLatticeModuleBasisOfSubsingleton_apply, coe_weylLatticeModuleBasisOfSubsingleton_apply,
    h, algebraMap_smul]

/-- If `x Fᵢ^(j) v_λ = 0` in `V(λ)` over `K`, then `(1 ⊗ x) b_j = 0`. -/
private theorem one_tmul_smul_basis_eq_zero {x : integralForm D K} {j : Fin (n + 1)}
    (h : (x : QuantizedEnvelopingAlgebra D v) •
      quantumDividedPower (v ^ D.symmetrizer i) (f D v i) j • highestVector D v lam = 0) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] x) • baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn j = 0 := by
  rw [one_tmul_smul_basis_eq hn R (l := j) (a := 0) (by rw [h, map_zero, zero_smul]), map_zero,
    zero_smul]

/-- `Fᵢ^(r) b_j = [j + r choose r]_(vᵢ) b_(j + r)` for `j + r ≤ n`. -/
theorem one_tmul_quantumDividedPower_f_smul_baseChangeWeylLatticeBasisOfSubsingleton {j r : ℕ}
    (h : j + r ≤ n) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_f_mem_integralForm (D := D) (K := K) i r⟩ :
        integralForm D K)) •
      baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn ⟨j, by omega⟩ =
      algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i (j + r) r) •
        baseChangeWeylLatticeBasisOfSubsingleton R i hn ⟨j + r, by omega⟩ := by
  refine one_tmul_smul_basis_eq hn R ?_
  rw [algebraMap_laurentQuantumBinomialAt, smul_smul, quantumDividedPower_mul_quantumDividedPower _
    (quantumFactorial_ne_zero
      ((isGenericQuantumParameter_laurentParameter K).pow (D.symmetrizer_pos i)) _),
    add_comm r j, smul_assoc]

/-- `Fᵢ^(r) b_j = 0` for `n < j + r`. -/
theorem one_tmul_quantumDividedPower_f_smul_baseChangeWeylLatticeBasisOfSubsingleton_of_lt
    {j : Fin (n + 1)} {r : ℕ} (h : n < j + r) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_f_mem_integralForm (D := D) (K := K) i r⟩ :
        integralForm D K)) •
      baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn j = 0 := by
  refine one_tmul_smul_basis_eq_zero hn R ?_
  have h0 := congrArg Subtype.val (quantumDividedPower_f_smul_weylLatticeHighestVector_eq_zero
    (D := D) (K := K) (lam := lam) (i := i) (n := r + j) (by omega))
  rw [Submodule.coe_smul, Subalgebra.smul_def, coe_weylLatticeHighestVector,
    ZeroMemClass.coe_zero] at h0
  rw [smul_smul, quantumDividedPower_mul_quantumDividedPower _ (quantumFactorial_ne_zero
    ((isGenericQuantumParameter_laurentParameter K).pow (D.symmetrizer_pos i)) _),
    smul_assoc, h0, smul_zero]

/-- `Eᵢ^(r) b_j = [n - j + r choose r]_(vᵢ) b_(j - r)` for `r ≤ j`. -/
theorem one_tmul_quantumDividedPower_e_smul_baseChangeWeylLatticeBasisOfSubsingleton
    {j : Fin (n + 1)} {r : ℕ} (h : r ≤ j) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := K) i r⟩ :
        integralForm D K)) •
      baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn j =
      algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i (n - j + r) r) •
        baseChangeWeylLatticeBasisOfSubsingleton R i hn ⟨j - r, by omega⟩ := by
  refine one_tmul_smul_basis_eq hn R ?_
  have key := quantumDividedPower_e_smul_quantumDividedPower_f_add_smul_of_pairing_eq
    (D := D) (q := v) (i := i) (a := r) (b := j - r) (k := n - j + r)
    (quantumFactorial_ne_zero
      ((isGenericQuantumParameter_laurentParameter K).pow (D.symmetrizer_pos i)) _)
    highestVector_mem_weightSpace
    (e_smul_highestVector (lam := lam) i) (by rw [← D.coweight_def, hn]; omega)
  rwa [Nat.sub_add_cancel h, ← algebraMap_laurentQuantumBinomialAt] at key

/-- `Eᵢ^(r) b_j = 0` for `j < r`. -/
theorem one_tmul_quantumDividedPower_e_smul_baseChangeWeylLatticeBasisOfSubsingleton_of_lt
    {j : Fin (n + 1)} {r : ℕ} (h : j < r) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := K) i r⟩ :
        integralForm D K)) •
      baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn j = 0 := by
  refine one_tmul_smul_basis_eq_zero hn R ?_
  dsimp only
  rw [quantumDividedPower_def, quantumDividedPower_def, smul_assoc, smul_assoc, smul_comm (_ ^ r),
    e_pow_smul_f_pow_smul_eq_zero i (e_smul_highestVector i) h, smul_zero, smul_zero]

section Torus

variable (j : Fin (n + 1))

/-- `K_y` acts on `b_j` by the image of `v^⟨λ - j αᵢ, y⟩`. -/
theorem one_tmul_k_smul_baseChangeWeylLatticeBasisOfSubsingleton (y : Y) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, k_mem_integralForm y⟩ : integralForm D K)) •
        baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn j =
      algebraMap ℤ[T;T⁻¹] R (T (D.pairing (lam - (j : ℕ) • D.root i) y)) •
        baseChangeWeylLatticeBasisOfSubsingleton R i hn j := by
  classical
  exact one_tmul_k_smul_of_mem_baseChange_weylLatticeGrading_piece R
    (baseChangeWeylLatticeBasisOfSubsingleton_mem_baseChange_weylLatticeGrading_piece R
      (isGenericQuantumParameter_laurentParameter K) i hn j) y

/-- `Kᵢ` acts on `b_j` by the image of `vᵢ^(n - 2j)`. -/
theorem one_tmul_simpleK_smul_baseChangeWeylLatticeBasisOfSubsingleton :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, simpleK_mem_integralForm i⟩ : integralForm D K)) •
        baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn j =
      algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i * (n - 2 * (j : ℕ)))) •
        baseChangeWeylLatticeBasisOfSubsingleton R i hn j := by
  have hK : (⟨_, simpleK_mem_integralForm i⟩ : integralForm D K) =
      ⟨_, k_mem_integralForm (D.simpleTorus i)⟩ := Subtype.ext (simpleK_def _ _ i)
  have hp : D.pairing (lam - (j : ℕ) • D.root i) (D.simpleTorus i) =
      D.symmetrizer i * (n - 2 * (j : ℕ)) := by
    rw [D.simpleTorus_def, map_nsmul, D.pairing_sub_nsmul_root_coroot_self, ← D.coweight_def, hn,
      nsmul_eq_mul]
  rw [hK, one_tmul_k_smul_baseChangeWeylLatticeBasisOfSubsingleton, hp]

/-- `[K_y; c choose m]` acts on `b_j` by the image of `[⟨λ - j αᵢ, y⟩ + c choose m]_v`. -/
theorem one_tmul_toralBinomial_smul_baseChangeWeylLatticeBasisOfSubsingleton (y : Y) (c : ℤ)
    (m : ℕ) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, toralBinomial_mem_integralForm y c m⟩ : integralForm D K)) •
        baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn j =
      algebraMap ℤ[T;T⁻¹] R
          (signedLaurentQuantumBinomial (D.pairing (lam - (j : ℕ) • D.root i) y + c) m) •
        baseChangeWeylLatticeBasisOfSubsingleton R i hn j := by
  classical
  exact one_tmul_toralBinomial_smul_of_mem_baseChange_weylLatticeGrading_piece R
    (baseChangeWeylLatticeBasisOfSubsingleton_mem_baseChange_weylLatticeGrading_piece R
      (isGenericQuantumParameter_laurentParameter K) i hn j) y c m

/-- `[Kᵢ; 0 choose m]` acts on `b_j` by the image of `[⟨λ - j αᵢ, hᵢ⟩ choose m]_(vᵢ)`. -/
theorem one_tmul_simpleToralBinomial_smul_baseChangeWeylLatticeBasisOfSubsingleton (l : ι) (m : ℕ) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, simpleToralBinomial_mem_integralForm l m⟩ : integralForm D K)) •
        baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn j =
      algebraMap ℤ[T;T⁻¹] R
          (AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight (D.symmetrizer l : ℤ))
            (signedLaurentQuantumBinomial
              (D.pairing (lam - (j : ℕ) • D.root i) (D.coroot l)) m)) •
        baseChangeWeylLatticeBasisOfSubsingleton R i hn j := by
  classical
  exact one_tmul_simpleToralBinomial_smul_of_mem_baseChange_weylLatticeGrading_piece R
    (baseChangeWeylLatticeBasisOfSubsingleton_mem_baseChange_weylLatticeGrading_piece R
      (isGenericQuantumParameter_laurentParameter K) i hn j) l m

end Torus

/-! ### Simplicity -/

section Field

variable {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]

include hn in
/-- **The specialized Weyl module `k ⊗_A V_A(λ)` is simple** if no `[n choose j]_(vᵢ)` with `j ≤ n`
vanishes in the field `k`. -/
theorem isSimpleModule_baseChange_weylLattice_of_subsingleton_of_ne_zero
    (h : ∀ j ≤ n, algebraMap ℤ[T;T⁻¹] k (laurentQuantumBinomialAt D i n j) ≠ 0) :
    IsSimpleModule (k ⊗[ℤ[T;T⁻¹]] integralForm D K) (k ⊗[ℤ[T;T⁻¹]] weylLattice D K lam) := by
  set b := baseChangeWeylLatticeBasisOfSubsingleton (K := K) k i hn
  have : Nontrivial (k ⊗[ℤ[T;T⁻¹]] weylLattice D K lam) := nontrivial_of_ne _ _ (b.ne_zero 0)
  refine { eq_bot_or_eq_top := fun S => or_iff_not_imp_left.mpr fun hS => ?_ }
  obtain ⟨x, hx, hx0⟩ := S.ne_bot_iff.mp hS
  -- Apply `E^(j)`, where `b_j` is the last basis vector occurring in `x`.
  obtain ⟨j, hj, hxj⟩ := b.exists_repr_ne_zero_and_apply_eq_smul
    (fun j => Algebra.lsmul k k (k ⊗[ℤ[T;T⁻¹]] weylLattice D K lam)
      ((1 : k) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := K) i j⟩ :
        integralForm D K)))
    (fun j m hm =>
      one_tmul_quantumDividedPower_e_smul_baseChangeWeylLatticeBasisOfSubsingleton_of_lt hn k hm)
    hx0
  have hE := one_tmul_quantumDividedPower_e_smul_baseChangeWeylLatticeBasisOfSubsingleton (K := K)
    hn k (le_refl (j : ℕ))
  rw [Nat.sub_add_cancel j.is_le,
    show (⟨j - j, by omega⟩ : Fin (n + 1)) = 0 from Fin.ext (Nat.sub_self _),
    baseChangeWeylLatticeBasisOfSubsingleton_zero] at hE
  simp only [Algebra.lsmul_coe] at hxj
  rw [hE, smul_smul] at hxj
  exact eq_top_of_one_tmul_weylLatticeHighestVector_mem
    (((S.restrictScalars k).smul_mem_iff (mul_ne_zero hj (h j j.is_le))).mp (hxj ▸ S.smul_mem _ hx))

include hn in
/-- **The Weyl module of highest weight `λ` is simple when `⟨λ, hᵢ⟩ = n` is less than the order of
`vᵢ²`** in `k`. -/
theorem isSimpleModule_baseChange_weylLattice_of_subsingleton_of_lt {l : ℕ}
    (hq : IsPrimitiveRoot ((laurentParameter k ^ D.symmetrizer i) ^ 2) l) (hl : n < l) :
    IsSimpleModule (k ⊗[ℤ[T;T⁻¹]] integralForm D K) (k ⊗[ℤ[T;T⁻¹]] weylLattice D K lam) := by
  refine isSimpleModule_baseChange_weylLattice_of_subsingleton_of_ne_zero hn fun j hj => ?_
  rw [algebraMap_laurentQuantumBinomialAt]
  exact quantumBinomial_ne_zero_of_quantumFactorial_ne_zero
    ((quantumFactorial_ne_zero_iff_lt hq (by omega)).mpr hl) hj

end Field

end TauCeti.QuantizedEnvelopingAlgebra
