/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.WeylLattice.BaseChange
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

It follows that a submodule of `R ⊗_A V_A(λ)` which contains `b_0` is everything, and that
`k ⊗_A V_A(λ)` is simple for a field `k` over `A` in which no `[n choose j]_(vᵢ)` with `j ≤ n`
vanishes (`TauCeti.QuantizedEnvelopingAlgebra.isSimpleModule_baseChange_weylLattice_of_ne_zero`), as
is the case when `vᵢ²` is a primitive `l`-th root of unity in `k` with `n < l`
(`TauCeti.QuantizedEnvelopingAlgebra.isSimpleModule_baseChange_weylLattice_of_lt`).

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

omit [Subsingleton ι] [FaithfulSMul ℤ[T;T⁻¹] K] in
/-- An identity `x w = a w'` in the lattice gives `(1 ⊗ x) (1 ⊗ w) = a (1 ⊗ w')`. -/
private theorem one_tmul_smul_one_tmul_eq {x : integralForm D K} {w w' : weylLattice D K lam}
    {a : ℤ[T;T⁻¹]} (h : x • w = a • w') :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] x) • ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] w) =
      algebraMap ℤ[T;T⁻¹] R a • ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] w') := by
  rw [CentralBaseChange.tmul_smul_tmul, one_mul, h, TensorProduct.tmul_smul, algebraMap_smul]

omit [Subsingleton ι] [FaithfulSMul ℤ[T;T⁻¹] K] in
private theorem one_tmul_smul_one_tmul_eq_zero {x : integralForm D K} {w : weylLattice D K lam}
    (h : x • w = 0) : ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] x) • ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] w) = 0 := by
  rw [CentralBaseChange.tmul_smul_tmul, h, TensorProduct.tmul_zero]

/-- `Fᵢ^(r) b_j = [j + r choose r]_(vᵢ) b_(j + r)` for `j + r ≤ n`. -/
theorem one_tmul_quantumDividedPower_f_smul_baseChangeWeylLatticeBasis {j r : ℕ} (h : j + r ≤ n) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_f_mem_integralForm (D := D) (K := K) i r⟩ :
        integralForm D K)) •
      baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn ⟨j, by omega⟩ =
      algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i (j + r) r) •
        baseChangeWeylLatticeBasisOfSubsingleton R i hn ⟨j + r, by omega⟩ := by
  rw [baseChangeWeylLatticeBasisOfSubsingleton_eq_one_tmul,
    baseChangeWeylLatticeBasisOfSubsingleton_eq_one_tmul]
  refine one_tmul_smul_one_tmul_eq R (Subtype.ext ?_)
  rw [Submodule.coe_smul, Submodule.coe_smul_of_tower, Subalgebra.smul_def,
    coe_weylLatticeModuleBasisOfSubsingleton_apply, coe_weylLatticeModuleBasisOfSubsingleton_apply,
    ← algebraMap_smul K, algebraMap_laurentQuantumBinomialAt, smul_smul, ← smul_assoc]
  have key := quantumDividedPower_mul_quantumDividedPower (f D v i) (quantumFactorial_ne_zero
    ((isGenericQuantumParameter_laurentParameter K).pow (D.symmetrizer_pos i)) (r + j))
  rw [add_comm r j] at key
  exact congrArg (· • _) key

/-- `Fᵢ^(r) b_j = 0` for `n < j + r`. -/
theorem one_tmul_quantumDividedPower_f_smul_baseChangeWeylLatticeBasis_of_lt {j : Fin (n + 1)}
    {r : ℕ} (h : n < j + r) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_f_mem_integralForm (D := D) (K := K) i r⟩ :
        integralForm D K)) •
      baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn j = 0 := by
  rw [baseChangeWeylLatticeBasisOfSubsingleton_eq_one_tmul]
  refine one_tmul_smul_one_tmul_eq_zero R (Subtype.ext ?_)
  have hv := (isGenericQuantumParameter_laurentParameter K).pow (D.symmetrizer_pos i)
  have h0 := congrArg Subtype.val (quantumDividedPower_f_smul_weylLatticeHighestVector_eq_zero
    (D := D) (K := K) (lam := lam) (i := i) (n := r + j) (by omega))
  rw [Submodule.coe_smul, Subalgebra.smul_def, coe_weylLatticeHighestVector] at h0
  rw [Submodule.coe_smul, Subalgebra.smul_def, coe_weylLatticeModuleBasisOfSubsingleton_apply,
    smul_smul,
    quantumDividedPower_mul_quantumDividedPower _ (quantumFactorial_ne_zero hv _),
    smul_assoc, h0, ZeroMemClass.coe_zero, smul_zero]

/-- `Eᵢ^(r) b_j = [n - j + r choose r]_(vᵢ) b_(j - r)` for `r ≤ j`. -/
theorem one_tmul_quantumDividedPower_e_smul_baseChangeWeylLatticeBasis {j : Fin (n + 1)} {r : ℕ}
    (h : r ≤ j) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := K) i r⟩ :
        integralForm D K)) •
      baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn j =
      algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i (n - j + r) r) •
        baseChangeWeylLatticeBasisOfSubsingleton R i hn ⟨j - r, by omega⟩ := by
  rw [baseChangeWeylLatticeBasisOfSubsingleton_eq_one_tmul,
    baseChangeWeylLatticeBasisOfSubsingleton_eq_one_tmul]
  refine one_tmul_smul_one_tmul_eq R (Subtype.ext ?_)
  have key := quantumDividedPower_e_smul_quantumDividedPower_f_add_smul_of_pairing_eq
    (D := D) (q := v) (i := i) (a := r) (b := j - r) (k := n - j + r)
    (quantumFactorial_ne_zero
      ((isGenericQuantumParameter_laurentParameter K).pow (D.symmetrizer_pos i)) _)
    highestVector_mem_weightSpace
    (e_smul_highestVector (lam := lam) i) (by rw [← D.coweight_def, hn]; omega)
  rw [Nat.sub_add_cancel h] at key
  rw [Submodule.coe_smul, Submodule.coe_smul_of_tower, Subalgebra.smul_def,
    coe_weylLatticeModuleBasisOfSubsingleton_apply, coe_weylLatticeModuleBasisOfSubsingleton_apply,
    ← algebraMap_smul K, algebraMap_laurentQuantumBinomialAt]
  exact key

/-- `Eᵢ^(r) b_j = 0` for `j < r`. -/
theorem one_tmul_quantumDividedPower_e_smul_baseChangeWeylLatticeBasis_of_lt {j : Fin (n + 1)}
    {r : ℕ} (h : j < r) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := K) i r⟩ :
        integralForm D K)) •
      baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn j = 0 := by
  rw [baseChangeWeylLatticeBasisOfSubsingleton_eq_one_tmul]
  refine one_tmul_smul_one_tmul_eq_zero R (Subtype.ext ?_)
  rw [Submodule.coe_smul, Subalgebra.smul_def, coe_weylLatticeModuleBasisOfSubsingleton_apply]
  dsimp only
  rw [quantumDividedPower_def, quantumDividedPower_def, smul_assoc, smul_assoc, smul_comm (_ ^ r),
    e_pow_smul_f_pow_smul_eq_zero i (e_smul_highestVector i) h, smul_zero, smul_zero,
    ZeroMemClass.coe_zero]

section Torus

variable (j : Fin (n + 1))

private theorem baseChangeWeylLatticeBasis_mem_piece [DecidableEq X] :
    baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn j ∈
      ((weylLatticeGrading D lam (isGenericQuantumParameter_laurentParameter K)).piece
        (lam - (j : ℕ) • D.root i)).baseChange R := by
  rw [baseChangeWeylLatticeBasisOfSubsingleton_apply]
  exact Submodule.tmul_mem_baseChange_of_mem _
    (quantumDividedPower_f_smul_mem_weylLatticeGrading_piece
      (weylLatticeHighestVector_mem_weylLatticeGrading_piece _) i j)

/-- `K_y` acts on `b_j` by the image of `v^⟨λ - j αᵢ, y⟩`. -/
theorem one_tmul_k_smul_baseChangeWeylLatticeBasis (y : Y) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, k_mem_integralForm y⟩ : integralForm D K)) •
        baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn j =
      algebraMap ℤ[T;T⁻¹] R (T (D.pairing (lam - (j : ℕ) • D.root i) y)) •
        baseChangeWeylLatticeBasisOfSubsingleton R i hn j := by
  classical
  exact one_tmul_k_smul_of_mem_baseChange_weylLatticeGrading_piece R
    (baseChangeWeylLatticeBasis_mem_piece hn R j) y

/-- `Kᵢ` acts on `b_j` by the image of `vᵢ^(n - 2j)`. -/
theorem one_tmul_simpleK_smul_baseChangeWeylLatticeBasis :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, simpleK_mem_integralForm i⟩ : integralForm D K)) •
        baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn j =
      algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i * (n - 2 * (j : ℕ)))) •
        baseChangeWeylLatticeBasisOfSubsingleton R i hn j := by
  have hK : (⟨_, simpleK_mem_integralForm i⟩ : integralForm D K) =
      ⟨_, k_mem_integralForm (D.simpleTorus i)⟩ := Subtype.ext (simpleK_def _ _ i)
  have hp : D.pairing (lam - (j : ℕ) • D.root i) (D.simpleTorus i) =
      D.symmetrizer i * (n - 2 * (j : ℕ)) := by
    rw [D.simpleTorus_def, map_nsmul, ← D.coweight_def, D.coweight_sub, D.coweight_nsmul,
      D.coweight_root, D.cartan_apply_self, hn, nsmul_eq_mul]
    simp [mul_comm]
  rw [hK, one_tmul_k_smul_baseChangeWeylLatticeBasis, hp]

/-- `[K_y; c choose m]` acts on `b_j` by the image of `[⟨λ - j αᵢ, y⟩ + c choose m]_v`. -/
theorem one_tmul_toralBinomial_smul_baseChangeWeylLatticeBasis (y : Y) (c : ℤ) (m : ℕ) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, toralBinomial_mem_integralForm y c m⟩ : integralForm D K)) •
        baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn j =
      algebraMap ℤ[T;T⁻¹] R
          (signedLaurentQuantumBinomial (D.pairing (lam - (j : ℕ) • D.root i) y + c) m) •
        baseChangeWeylLatticeBasisOfSubsingleton R i hn j := by
  classical
  exact one_tmul_toralBinomial_smul_of_mem_baseChange_weylLatticeGrading_piece R
    (baseChangeWeylLatticeBasis_mem_piece hn R j) y c m

/-- `[Kᵢ; 0 choose m]` acts on `b_j` by the image of `[⟨λ - j αᵢ, hᵢ⟩ choose m]_(vᵢ)`. -/
theorem one_tmul_simpleToralBinomial_smul_baseChangeWeylLatticeBasis (l : ι) (m : ℕ) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, simpleToralBinomial_mem_integralForm l m⟩ : integralForm D K)) •
        baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn j =
      algebraMap ℤ[T;T⁻¹] R
          (AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight (D.symmetrizer l : ℤ))
            (signedLaurentQuantumBinomial
              (D.pairing (lam - (j : ℕ) • D.root i) (D.coroot l)) m)) •
        baseChangeWeylLatticeBasisOfSubsingleton R i hn j := by
  classical
  exact one_tmul_simpleToralBinomial_smul_of_mem_baseChange_weylLatticeGrading_piece R
    (baseChangeWeylLatticeBasis_mem_piece hn R j) l m

end Torus

/-! ### Simplicity -/

/-- A submodule of `R ⊗_A V_A(λ)` which contains `b_0 = 1 ⊗ v_λ` is everything. -/
theorem eq_top_of_baseChangeWeylLatticeBasis_zero_mem
    {S : Submodule (R ⊗[ℤ[T;T⁻¹]] integralForm D K) (R ⊗[ℤ[T;T⁻¹]] weylLattice D K lam)}
    (h0 : baseChangeWeylLatticeBasisOfSubsingleton R i hn 0 ∈ S) : S = ⊤ := by
  rw [← Submodule.restrictScalars_eq_top_iff R, Submodule.eq_top_iff_forall_basis_mem
    (baseChangeWeylLatticeBasisOfSubsingleton R i hn)]
  intro j
  have h := one_tmul_quantumDividedPower_f_smul_baseChangeWeylLatticeBasis (K := K) hn R
    (j := 0) (r := j) (by omega)
  simp only [zero_add, laurentQuantumBinomialAt_self, map_one, one_smul, Fin.eta] at h
  rw [Submodule.restrictScalars_mem, ← h]
  exact S.smul_mem _ h0

section Field

variable {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]

include hn in
/-- **The specialized Weyl module `k ⊗_A V_A(λ)` is simple** if no `[n choose j]_(vᵢ)` with `j ≤ n`
vanishes in the field `k`. -/
theorem isSimpleModule_baseChange_weylLattice_of_ne_zero
    (h : ∀ j ≤ n, algebraMap ℤ[T;T⁻¹] k (laurentQuantumBinomialAt D i n j) ≠ 0) :
    IsSimpleModule (k ⊗[ℤ[T;T⁻¹]] integralForm D K) (k ⊗[ℤ[T;T⁻¹]] weylLattice D K lam) := by
  set b := baseChangeWeylLatticeBasisOfSubsingleton (K := K) k i hn
  have : Nontrivial (k ⊗[ℤ[T;T⁻¹]] weylLattice D K lam) := nontrivial_of_ne _ _ (b.ne_zero 0)
  refine { eq_bot_or_eq_top := fun S => or_iff_not_imp_left.mpr fun hS => ?_ }
  obtain ⟨x, hx, hx0⟩ := S.ne_bot_iff.mp hS
  have hsupp : (b.repr x).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (b.repr.map_ne_zero_iff.mpr hx0)
  -- Apply `E^(j)`, where `b_j` is the last basis vector occurring in `x`.
  set j := (b.repr x).support.max' hsupp
  have hj : b.repr x j ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsupp)
  set E : k ⊗[ℤ[T;T⁻¹]] integralForm D K :=
    1 ⊗ₜ ⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := K) i j⟩
  have hE : E • b j = algebraMap ℤ[T;T⁻¹] k (laurentQuantumBinomialAt D i n j) • b 0 := by
    have hEj := one_tmul_quantumDividedPower_e_smul_baseChangeWeylLatticeBasis (K := K) hn k
      (le_refl (j : ℕ))
    rw [Nat.sub_add_cancel j.is_le] at hEj
    exact hEj.trans (congrArg _ (congrArg b (Fin.ext (Nat.sub_self _))))
  have hev : E • x = b.repr x j • E • b j := by
    conv_lhs => rw [← b.sum_repr x, Finset.smul_sum]
    rw [Finset.sum_eq_single j (fun m _ hm => ?_) (by simp), smul_comm]
    rw [smul_comm]
    rcases lt_or_gt_of_ne hm with hlt | hlt
    · rw [one_tmul_quantumDividedPower_e_smul_baseChangeWeylLatticeBasis_of_lt hn k hlt, smul_zero]
    · rw [Finsupp.notMem_support_iff.mp fun hmem => not_le.mpr hlt (Finset.le_max' _ m hmem),
        zero_smul]
  have hmem := S.smul_mem E hx
  rw [hev, hE, smul_smul] at hmem
  exact eq_top_of_baseChangeWeylLatticeBasis_zero_mem hn k
    (((S.restrictScalars k).smul_mem_iff (mul_ne_zero hj (h j j.is_le))).mp hmem)

include hn in
/-- **The Weyl module of highest weight `λ` is simple when `⟨λ, hᵢ⟩ = n` is less than the order of
`vᵢ²`** in `k`. -/
theorem isSimpleModule_baseChange_weylLattice_of_lt {l : ℕ}
    (hq : IsPrimitiveRoot ((laurentParameter k ^ D.symmetrizer i) ^ 2) l) (hl : n < l) :
    IsSimpleModule (k ⊗[ℤ[T;T⁻¹]] integralForm D K) (k ⊗[ℤ[T;T⁻¹]] weylLattice D K lam) := by
  refine isSimpleModule_baseChange_weylLattice_of_ne_zero hn fun j hj => ?_
  rw [algebraMap_laurentQuantumBinomialAt]
  exact quantumBinomial_ne_zero_of_quantumFactorial_ne_zero
    ((quantumFactorial_ne_zero_iff_lt hq (by omega)).mpr hl) hj

end Field

end TauCeti.QuantizedEnvelopingAlgebra
