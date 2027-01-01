/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.WeylLattice.BaseChange
public import TauCeti.Order.Superfluous
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Generators
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.RankOneString
import TauCeti.RingTheory.Jacobson.Module.Largest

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

The vectors `x` with `[n choose j]_(vᵢ) x_j = 0` for the coefficients `x_j` of `x` at all `b_j` form
a submodule `N` of `R ⊗_A V_A(λ)`
(`TauCeti.QuantizedEnvelopingAlgebra.baseChangeWeylLatticeRadicalOfSubsingleton`). For a field `k`
over `A` it is the largest proper submodule. So `k ⊗_A V_A(λ)` has a simple head, for every image of
`v` in `k`, roots of unity included.

## Main results

These theorems are in the namespace `TauCeti.QuantizedEnvelopingAlgebra`, for a commutative
`A`-algebra `R` and a field `k` over `A`.

* `eq_top_of_isUnit_baseChangeWeylLatticeBasisOfSubsingleton_repr_zero`: a submodule of
  `R ⊗_A V_A(λ)` which contains a vector whose coefficient at `b_0` is a unit is everything.
* `isSuperfluous_baseChangeWeylLatticeRadicalOfSubsingleton`: `N` is superfluous, that is, a
  submodule `S` with `N + S = R ⊗_A V_A(λ)` is everything.
* `isGreatest_baseChangeWeylLatticeRadicalOfSubsingleton` and
  `jacobson_baseChange_weylLattice_of_subsingleton`: `N` is the largest proper submodule and the
  Jacobson radical of `k ⊗_A V_A(λ)`.
* `isSimpleModule_baseChange_weylLattice_iff_of_subsingleton`: `k ⊗_A V_A(λ)` is simple if and only
  if no `[n choose j]_(vᵢ)` with `j ≤ n` vanishes in `k`.
* `isSimpleModule_baseChange_weylLattice_of_subsingleton_of_lt`: this is the case when `vᵢ²` is a
  primitive `l`-th root of unity in `k` with `n < l`.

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

/-! ### The submodule given by the vanishing binomials -/

section Radical

local notation "b" => baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn

/-- The coefficient of `Eᵢ^(j) x` at `b_0` is `[n choose j]_(vᵢ)` times that of `x` at `b_j`. -/
private theorem repr_quantumDividedPower_e_smul_zero (x : R ⊗[ℤ[T;T⁻¹]] weylLattice D K lam)
    (j : Fin (n + 1)) :
    (b).repr (((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := K)
        i j⟩ : integralForm D K)) • x) 0 =
      algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i n j) * (b).repr x j := by
  have h := (b).repr_apply_eq_sum (b) (Algebra.lsmul R R (R ⊗[ℤ[T;T⁻¹]] weylLattice D K lam)
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := K) i j⟩ :
      integralForm D K))) x 0
  simp only [Algebra.lsmul_coe] at h
  rw [h, Finset.sum_eq_single j (fun m _ hm => ?_) (by simp)]
  · rw [one_tmul_quantumDividedPower_e_smul_baseChangeWeylLatticeBasisOfSubsingleton hn R le_rfl,
      Nat.sub_add_cancel j.is_le, map_smul, smul_apply, Basis.repr_self,
      show (⟨j - j, by omega⟩ : Fin (n + 1)) = 0 from Fin.ext (Nat.sub_self _),
      Finsupp.single_eq_same, smul_eq_mul, mul_one, mul_comm]
  · rcases lt_or_gt_of_ne hm with h | h
    · rw [one_tmul_quantumDividedPower_e_smul_baseChangeWeylLatticeBasisOfSubsingleton_of_lt hn R h,
        LinearEquiv.map_zero, zero_apply, mul_zero]
    · have h0 : (⟨m - j, by omega⟩ : Fin (n + 1)) ≠ 0 := fun h' => by
        have := congrArg Fin.val h'
        simp only [Fin.val_zero] at this
        omega
      rw [one_tmul_quantumDividedPower_e_smul_baseChangeWeylLatticeBasisOfSubsingleton hn R h.le,
        map_smul, smul_apply, Basis.repr_self, Finsupp.single_eq_of_ne h0.symm, smul_zero,
        mul_zero]

/-- The `R`-submodule underlying `baseChangeWeylLatticeRadicalOfSubsingleton`. -/
private noncomputable def radicalAux : Submodule R (R ⊗[ℤ[T;T⁻¹]] weylLattice D K lam) :=
  ⨅ j : Fin (n + 1),
    LinearMap.ker (algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i n j) • (b).coord j)

private theorem mem_radicalAux {x : R ⊗[ℤ[T;T⁻¹]] weylLattice D K lam} :
    x ∈ radicalAux hn R ↔ ∀ j : Fin (n + 1),
      algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i n j) * (b).repr x j = 0 := by
  simp only [radicalAux, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.smul_apply,
    Basis.coord_apply, smul_eq_mul]

/-- `radicalAux` is stable under `u` if `[n choose m]` times the coefficient of `u b_j` at `b_m` is
always a multiple of `[n choose j]`. -/
private theorem smul_mem_radicalAux {u : R ⊗[ℤ[T;T⁻¹]] integralForm D K}
    (hu : ∀ j m : Fin (n + 1), ∃ c,
      algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i n m) * (b).repr (u • (b) j) m =
        c * algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i n j))
    {x : R ⊗[ℤ[T;T⁻¹]] weylLattice D K lam} (hx : x ∈ radicalAux hn R) :
    u • x ∈ radicalAux hn R := by
  rw [mem_radicalAux] at hx ⊢
  intro m
  have h := (b).repr_apply_eq_sum (b)
    (Algebra.lsmul R R (R ⊗[ℤ[T;T⁻¹]] weylLattice D K lam) u) x m
  simp only [Algebra.lsmul_coe] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨c, hc⟩ := hu j m
  rw [mul_left_comm, hc, mul_left_comm, mul_comm ((b).repr x j), hx j, mul_zero]

/-- If `u b_j = a b_l`, then `[n choose m]` times the coefficient of `u b_j` at `b_m` is a multiple
of `[n choose j]` as soon as `[n choose l] a` is. -/
private theorem exists_mul_repr_eq {j l : Fin (n + 1)} (m : Fin (n + 1)) {a c : ℤ[T;T⁻¹]}
    (h : laurentQuantumBinomialAt D i n l * a = c * laurentQuantumBinomialAt D i n j) :
    ∃ c', algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i n m) *
      (b).repr (algebraMap ℤ[T;T⁻¹] R a • (b) l) m =
        c' * algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i n j) := by
  rw [map_smul, smul_apply, Basis.repr_self, smul_eq_mul]
  rcases eq_or_ne m l with rfl | hm
  · exact ⟨algebraMap ℤ[T;T⁻¹] R c, by
      rw [Finsupp.single_eq_same, mul_one, ← map_mul, h, map_mul]⟩
  · exact ⟨0, by rw [Finsupp.single_eq_of_ne hm, mul_zero, mul_zero, zero_mul]⟩

private theorem quantumDividedPower_e_smul_mem_radicalAux (r : ℕ)
    {x : R ⊗[ℤ[T;T⁻¹]] weylLattice D K lam} (hx : x ∈ radicalAux hn R) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := K) i r⟩ :
      integralForm D K)) • x ∈ radicalAux hn R := by
  refine smul_mem_radicalAux hn R (fun j m => ?_) hx
  rcases lt_or_ge (j : ℕ) r with h | h
  · refine ⟨0, ?_⟩
    rw [one_tmul_quantumDividedPower_e_smul_baseChangeWeylLatticeBasisOfSubsingleton_of_lt hn R h,
      map_zero, zero_apply, mul_zero, zero_mul]
  · rw [one_tmul_quantumDividedPower_e_smul_baseChangeWeylLatticeBasisOfSubsingleton hn R h]
    refine exists_mul_repr_eq hn R m (c := laurentQuantumBinomialAt D i j r) ?_
    have key := laurentQuantumBinomialAt_mul_laurentQuantumBinomialAt_sub D i n r (j - r)
    rwa [show r + (j - r : ℕ) = j by omega, show n - (j - r : ℕ) = n - j + r by omega] at key

private theorem quantumDividedPower_f_smul_mem_radicalAux (r : ℕ)
    {x : R ⊗[ℤ[T;T⁻¹]] weylLattice D K lam} (hx : x ∈ radicalAux hn R) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_f_mem_integralForm (D := D) (K := K) i r⟩ :
      integralForm D K)) • x ∈ radicalAux hn R := by
  refine smul_mem_radicalAux hn R (fun j m => ?_) hx
  rcases lt_or_ge n (j + r) with h | h
  · refine ⟨0, ?_⟩
    rw [one_tmul_quantumDividedPower_f_smul_baseChangeWeylLatticeBasisOfSubsingleton_of_lt hn R h,
      map_zero, zero_apply, mul_zero, zero_mul]
  · have hF := one_tmul_quantumDividedPower_f_smul_baseChangeWeylLatticeBasisOfSubsingleton (K := K)
      hn R h
    rw [Fin.eta] at hF
    rw [hF]
    refine exists_mul_repr_eq hn R m (c := laurentQuantumBinomialAt D i (n - j) r) ?_
    have key := laurentQuantumBinomialAt_mul_laurentQuantumBinomialAt_sub D i n r j
    rw [add_comm r (j : ℕ)] at key
    exact (mul_comm _ _).trans (key.symm.trans (mul_comm _ _))

private theorem toralBinomial_smul_mem_radicalAux (y : Y) (c : ℤ) (r : ℕ)
    {x : R ⊗[ℤ[T;T⁻¹]] weylLattice D K lam} (hx : x ∈ radicalAux hn R) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, toralBinomial_mem_integralForm y c r⟩ : integralForm D K)) • x ∈
      radicalAux hn R := by
  refine smul_mem_radicalAux hn R (fun j m => ?_) hx
  rw [one_tmul_toralBinomial_smul_baseChangeWeylLatticeBasisOfSubsingleton]
  exact exists_mul_repr_eq hn R m (mul_comm _ _)

/-- The submodule of `R ⊗_A V_A(λ)` of the vectors `x` with `[n choose j]_(vᵢ) x_j = 0` for the
coefficients `x_j` of `x` at all `b_j`. Over a field it is the largest proper submodule
(`isGreatest_baseChangeWeylLatticeRadicalOfSubsingleton`). -/
noncomputable def baseChangeWeylLatticeRadicalOfSubsingleton :
    Submodule (R ⊗[ℤ[T;T⁻¹]] integralForm D K) (R ⊗[ℤ[T;T⁻¹]] weylLattice D K lam) where
  toAddSubmonoid := (radicalAux hn R).toAddSubmonoid
  smul_mem' u _ hx := by
    have hv := isGenericQuantumParameter_laurentParameter K
    refine smul_mem_of_forall_generators_smul_mem (S := radicalAux hn R) hv.sub_inv_ne_zero
      (fun _ => simpleToralBinomial_mem_integralFormTorus D (.inl hv)) ?_ ?_ ?_ u hx
    · intro l r x hx
      obtain rfl := Subsingleton.elim i l
      exact quantumDividedPower_e_smul_mem_radicalAux hn R r hx
    · intro l r x hx
      obtain rfl := Subsingleton.elim i l
      exact quantumDividedPower_f_smul_mem_radicalAux hn R r hx
    · exact fun y c r x hx => toralBinomial_smul_mem_radicalAux hn R y c r hx

/-- A vector is in `baseChangeWeylLatticeRadicalOfSubsingleton` if and only if `[n choose j]_(vᵢ)`
kills its coefficient at `b_j`, for every `j`. -/
theorem mem_baseChangeWeylLatticeRadicalOfSubsingleton
    {x : R ⊗[ℤ[T;T⁻¹]] weylLattice D K lam} :
    x ∈ baseChangeWeylLatticeRadicalOfSubsingleton hn R ↔ ∀ j : Fin (n + 1),
      algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i n j) *
        (baseChangeWeylLatticeBasisOfSubsingleton R i hn).repr x j = 0 :=
  mem_radicalAux hn R

/-- `b_j` is in `baseChangeWeylLatticeRadicalOfSubsingleton` if and only if `[n choose j]_(vᵢ)`
vanishes in `R`. -/
@[simp↓]
theorem basis_mem_baseChangeWeylLatticeRadicalOfSubsingleton_iff {j : Fin (n + 1)} :
    baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn j ∈
        baseChangeWeylLatticeRadicalOfSubsingleton hn R ↔
      algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i n j) = 0 := by
  rw [mem_baseChangeWeylLatticeRadicalOfSubsingleton]
  refine ⟨fun h => ?_, fun h m => ?_⟩
  · have hj := h j
    rwa [Basis.repr_self, Finsupp.single_eq_same, mul_one] at hj
  rcases eq_or_ne m j with rfl | hm
  · rw [h, zero_mul]
  · rw [Basis.repr_self, Finsupp.single_eq_of_ne hm, mul_zero]

variable {R} in
/-- A submodule of `R ⊗_A V_A(λ)` which contains a vector whose coefficient at `b_0 = 1 ⊗ v_λ` is a
unit is everything. -/
theorem eq_top_of_isUnit_baseChangeWeylLatticeBasisOfSubsingleton_repr_zero
    {S : Submodule (R ⊗[ℤ[T;T⁻¹]] integralForm D K) (R ⊗[ℤ[T;T⁻¹]] weylLattice D K lam)}
    {x : R ⊗[ℤ[T;T⁻¹]] weylLattice D K lam} (hx : x ∈ S)
    (h0 : IsUnit ((baseChangeWeylLatticeBasisOfSubsingleton R i hn).repr x 0)) : S = ⊤ := by
  set w := baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn
  -- `F^(n)` maps `b_0` to `b_n` and kills the other `b_m`, and `E^(n)` maps `b_n` to `b_0`.
  have hF0 := one_tmul_quantumDividedPower_f_smul_baseChangeWeylLatticeBasisOfSubsingleton
    (K := K) hn R (j := 0) (r := n) (by omega)
  have hEn := one_tmul_quantumDividedPower_e_smul_baseChangeWeylLatticeBasisOfSubsingleton
    (K := K) hn R (j := Fin.last n) (r := n) (by simp)
  simp only [zero_add, Fin.val_last, Nat.sub_self, laurentQuantumBinomialAt_self, map_one, one_smul,
    Fin.mk_zero'] at hF0 hEn
  have hF : ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]]
      (⟨_, quantumDividedPower_f_mem_integralForm (D := D) (K := K) i n⟩ : integralForm D K)) • x =
        w.repr x 0 • w (Fin.last n) := by
    conv_lhs => rw [← w.sum_repr x, Finset.smul_sum]
    rw [Finset.sum_eq_single 0 (fun m _ hm => ?_) (by simp), smul_comm]
    · exact congrArg (w.repr x 0 • ·) hF0
    · have hm0 : 0 < (m : ℕ) := Fin.pos_iff_ne_zero.mpr hm
      rw [smul_comm,
        one_tmul_quantumDividedPower_f_smul_baseChangeWeylLatticeBasisOfSubsingleton_of_lt
          hn R (by omega), smul_zero]
  have hn' : w (Fin.last n) ∈ S :=
    ((S.restrictScalars R).smul_mem_iff_of_isUnit h0).mp (hF ▸ S.smul_mem _ hx)
  refine eq_top_of_one_tmul_weylLatticeHighestVector_mem ?_
  rw [← baseChangeWeylLatticeBasisOfSubsingleton_zero R i hn, ← hEn]
  exact S.smul_mem _ hn'

/-- **`baseChangeWeylLatticeRadicalOfSubsingleton` is a superfluous submodule of `R ⊗_A V_A(λ)`**,
for every commutative `A`-algebra `R`: a submodule which together with it generates everything is
everything. -/
theorem isSuperfluous_baseChangeWeylLatticeRadicalOfSubsingleton :
    IsSuperfluous (baseChangeWeylLatticeRadicalOfSubsingleton (K := K) hn R) := by
  refine isSuperfluous_iff.mpr fun S hS => ?_
  obtain ⟨y, hy, s, hs, hys⟩ := Submodule.mem_sup.mp
    (hS.ge Submodule.mem_top : (b) 0 ∈ baseChangeWeylLatticeRadicalOfSubsingleton hn R ⊔ S)
  refine eq_top_of_isUnit_baseChangeWeylLatticeBasisOfSubsingleton_repr_zero hn hs ?_
  -- The coefficient of `y` at `b_0` is `0`, so that of `s` is `1`.
  have hy0 := (mem_baseChangeWeylLatticeRadicalOfSubsingleton hn R).mp hy 0
  rw [Fin.val_zero, laurentQuantumBinomialAt_zero_right, map_one, one_mul] at hy0
  have hs0 := congrArg (fun z => (b).repr z 0) hys
  simp only [map_add, add_apply, hy0, zero_add, Basis.repr_self, Finsupp.single_eq_same] at hs0
  rw [hs0]
  exact isUnit_one

end Radical

/-! ### The simple head and simplicity -/

section Field

variable {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]

variable (k) in
/-- **The specialized Weyl module `k ⊗_A V_A(λ)` has a simple head**, for every image of `v` in the
field `k`: the vectors `x` with `[n choose j]_(vᵢ) x_j = 0` for all `j` form its largest proper
submodule. -/
theorem isGreatest_baseChangeWeylLatticeRadicalOfSubsingleton :
    IsGreatest {S : Submodule (k ⊗[ℤ[T;T⁻¹]] integralForm D K) (k ⊗[ℤ[T;T⁻¹]] weylLattice D K lam) |
      S ≠ ⊤} (baseChangeWeylLatticeRadicalOfSubsingleton hn k) := by
  refine ⟨fun h => ?_, fun S hS x hx => ?_⟩
  · have h0 := (basis_mem_baseChangeWeylLatticeRadicalOfSubsingleton_iff (K := K) hn k
      (j := 0)).mp (h ▸ Submodule.mem_top)
    rw [Fin.val_zero, laurentQuantumBinomialAt_zero_right, map_one] at h0
    exact one_ne_zero h0
  · refine (mem_baseChangeWeylLatticeRadicalOfSubsingleton hn k).mpr fun j => ?_
    by_contra hj
    -- The coefficient of `Eᵢ^(j) x` at `b_0` is `[n choose j] x_j`.
    rw [← repr_quantumDividedPower_e_smul_zero] at hj
    exact hS (eq_top_of_isUnit_baseChangeWeylLatticeBasisOfSubsingleton_repr_zero hn
      (S.smul_mem _ hx) (isUnit_iff_ne_zero.mpr hj))

variable (k) in
/-- **The Jacobson radical of `k ⊗_A V_A(λ)`** is `baseChangeWeylLatticeRadicalOfSubsingleton`: the
vectors `x` with `[n choose j]_(vᵢ) x_j = 0` for all `j`. -/
theorem jacobson_baseChange_weylLattice_of_subsingleton :
    Module.jacobson (k ⊗[ℤ[T;T⁻¹]] integralForm D K) (k ⊗[ℤ[T;T⁻¹]] weylLattice D K lam) =
      baseChangeWeylLatticeRadicalOfSubsingleton hn k :=
  have h := isGreatest_baseChangeWeylLatticeRadicalOfSubsingleton (K := K) hn k
  jacobson_eq_of_forall_ne_top_le h.1 fun _ hS => h.2 hS

include hn in
/-- **The specialized Weyl module `k ⊗_A V_A(λ)` is simple** if no `[n choose j]_(vᵢ)` with `j ≤ n`
vanishes in the field `k`. -/
theorem isSimpleModule_baseChange_weylLattice_of_subsingleton_of_ne_zero
    (h : ∀ j ≤ n, algebraMap ℤ[T;T⁻¹] k (laurentQuantumBinomialAt D i n j) ≠ 0) :
    IsSimpleModule (k ⊗[ℤ[T;T⁻¹]] integralForm D K) (k ⊗[ℤ[T;T⁻¹]] weylLattice D K lam) := by
  set b := baseChangeWeylLatticeBasisOfSubsingleton (K := K) k i hn
  have : Nontrivial (k ⊗[ℤ[T;T⁻¹]] weylLattice D K lam) := nontrivial_of_ne _ _ (b.ne_zero 0)
  refine { eq_bot_or_eq_top := fun S => or_iff_not_imp_right.mpr fun hS => ?_ }
  refine S.eq_bot_iff.mpr fun x hx => b.ext_elem fun j => ?_
  have hx' := (mem_baseChangeWeylLatticeRadicalOfSubsingleton hn k).mp
    ((isGreatest_baseChangeWeylLatticeRadicalOfSubsingleton hn k).2 hS hx) j
  rw [(mul_eq_zero.mp hx').resolve_left (h j j.is_le), map_zero, zero_apply]

include hn in
/-- **Simplicity of the specialized Weyl modules in rank one**: `k ⊗_A V_A(λ)` is simple if and only
if no `[n choose j]_(vᵢ)` with `j ≤ n` vanishes in the field `k`. -/
theorem isSimpleModule_baseChange_weylLattice_iff_of_subsingleton :
    IsSimpleModule (k ⊗[ℤ[T;T⁻¹]] integralForm D K) (k ⊗[ℤ[T;T⁻¹]] weylLattice D K lam) ↔
      ∀ j ≤ n, algebraMap ℤ[T;T⁻¹] k (laurentQuantumBinomialAt D i n j) ≠ 0 := by
  refine ⟨fun h j hj h0 => ?_, isSimpleModule_baseChange_weylLattice_of_subsingleton_of_ne_zero hn⟩
  have hbot := (eq_bot_or_eq_top (baseChangeWeylLatticeRadicalOfSubsingleton (K := K) hn k)
    ).resolve_right (isGreatest_baseChangeWeylLatticeRadicalOfSubsingleton hn k).1
  have hmem := (basis_mem_baseChangeWeylLatticeRadicalOfSubsingleton_iff (K := K) hn k
    (j := ⟨j, by omega⟩)).mpr h0
  rw [hbot, Submodule.mem_bot] at hmem
  exact (baseChangeWeylLatticeBasisOfSubsingleton (K := K) k i hn).ne_zero _ hmem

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
