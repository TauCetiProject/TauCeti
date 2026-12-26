/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Module.Torsion
public import TauCeti.LinearAlgebra.End.JordanChain.Partition
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.Data.Multiset.Fintype
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Order.BigOperators.Sum.Min
import TauCeti.Algebra.Polynomial.Module.AEval
import TauCeti.Data.Multiset.CountLE
import TauCeti.LinearAlgebra.End.Prod
import TauCeti.LinearAlgebra.Pi

/-!
# The orbit type of an endomorphism

Let `g` be an endomorphism of a finite-dimensional vector space `V` over a field `K`. For a monic
irreducible polynomial `f` over `K`, let `k i` be the dimension of the kernel of `f(g) ^ i`. The
*orbit type* of `g` at `f`, `Module.End.orbitType g f`, is the partition whose conjugate has
`i`-th part `(k i - k (i - 1)) / natDegree f` for `i ≥ 1`. For nilpotent `g` and `f = X` it is the
partition into the sizes of the Jordan blocks (`Module.End.orbitType_X_parts_of_isNilpotent`), and
the family of these partitions plays the role of the Jordan form over a field over which the
characteristic polynomial of `g` need not split.

The orbit type records the elementary divisors of the `K[X]`-module `Module.AEval' g`, on which `X`
acts by `g`: the parts at `f` are the exponents of the factors `K[X] ⧸ (f ^ m)` in any decomposition
of this module into finitely many modules `K[X] ⧸ (p ^ e)` with `p` monic irreducible and `e`
positive.

## Main definitions

* `Module.End.orbitType`: the orbit type, defined from kernel dimensions. It is valued in partitions
  of a varying natural number, because the number partitioned depends on `g`.

## Main results

* `Module.End.finrank_ker_aeval_pow_eq_natDegree_mul_sum_orbitType`:
  `k i = natDegree f * ∑ min i m` over the parts `m` at `f`.
* `Module.End.orbitType_parts_eq_of_finrank_ker`: this formula determines the parts. If a multiset
  of positive numbers satisfies it for every `i`, then it is the multiset of parts at `f`.
* `Module.End.countP_orbitType_parts`: the conjugate partition. The number of parts at `f` larger
  than `i` is `(k (i + 1) - k i) / natDegree f`.
* `Module.End.nonempty_linearEquiv_directSum_orbitType`: `AEval' g` is the direct sum of the modules
  `K[X] ⧸ (f ^ m)` over all `f` and all parts `m` at `f`.
* `Module.End.orbitType_parts_of_linearEquiv`: any finite decomposition of `AEval' g` into modules
  `K[X] ⧸ (p ^ e)` with `p` monic irreducible and `e` positive computes the orbit type.
* `Module.End.orbitType_conj`, `Module.End.orbitType_prodMap_parts`: invariance under conjugation,
  and additivity for componentwise products of endomorphisms of finite-dimensional spaces.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., §1.10.
* J. Fulman, *Random matrix theory over finite fields*, §2.1.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Chapter IV, §2.
-/

public section

open Finset Module Polynomial TauCeti.Polynomial
open scoped DirectSum

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **The orbit type of an endomorphism** `g` of `V` at a monic irreducible polynomial `f`. For
finite-dimensional `V` it is the partition whose conjugate has `i`-th part
`(k i - k (i - 1)) / natDegree f` for `i ≥ 1`, where `k i` is the dimension of the kernel of
`f(g) ^ i`. The number of parts equal to `i + 1` is thus the drop
`((k (i + 1) - k i) - (k (i + 2) - k (i + 1))) / natDegree f`. For infinite-dimensional `V` the
definition gives the empty partition. -/
noncomputable def orbitType (g : End K V) (f : MonicIrreducible K) : Σ m : ℕ, m.Partition :=
  let k (i : ℕ) := finrank K (LinearMap.ker (aeval g f.val ^ i))
  ⟨_, .ofMultiset (∑ i ∈ range (finrank K V), Multiset.replicate
    ((k (i + 1) - k i - (k (i + 2) - k (i + 1))) / f.val.natDegree) (i + 1))⟩

/-- If `V`, as a `K[X]`-module through `g`, is a finite product of modules `K[X] ⧸ (p j ^ e j)` with
`p j` monic irreducible, then the kernel of `f(g) ^ i` has dimension `natDegree f * ∑ min i (e j)`,
summed over the `j` with `p j = f`. The exponents `e j` may be zero. -/
theorem finrank_ker_aeval_pow_of_linearEquiv [DecidableEq (MonicIrreducible K)] {ι : Type*}
    [Fintype ι] {g : End K V} {p : ι → MonicIrreducible K} {e : ι → ℕ}
    (φ : AEval' g ≃ₗ[K[X]] ∀ j, K[X] ⧸ Ideal.span {(p j).val ^ e j})
    (f : MonicIrreducible K) (i : ℕ) :
    finrank K (LinearMap.ker (aeval g f.val ^ i)) =
      f.val.natDegree * ∑ j with p j = f, min i (e j) := by
  have (j : ι) : FiniteDimensional K (K[X] ⧸ Ideal.span {(p j).val ^ e j}) :=
    ((p j).property.1.pow (e j)).finite_quotient
  have (j : ι) : FiniteDimensional K
      (Submodule.torsionBy K[X] (K[X] ⧸ Ideal.span {(p j).val ^ e j}) (f.val ^ i)) :=
    .of_injective ((Submodule.torsionBy K[X] _ _).subtype.restrictScalars K) Subtype.val_injective
  have (j : ι) : Module.Free K
      (Submodule.torsionBy K[X] (K[X] ⧸ Ideal.span {(p j).val ^ e j}) (f.val ^ i)) :=
    .of_divisionRing K _
  rw [← map_pow, finrank_ker_aeval_eq_finrank_torsionBy φ, Submodule.torsionBy_pi,
    ((Submodule.piEquiv _).restrictScalars K).finrank_eq, finrank_pi_fintype, mul_sum, sum_filter]
  exact sum_congr rfl fun j _ ↦ finrank_torsionBy_quotient_span_pow _ _ _ _

variable [FiniteDimensional K V]

/-- The `K[X]`-module defined by an endomorphism of a finite-dimensional space is a finite product
of modules `K[X] ⧸ (p ^ e)` with `p` monic irreducible and `e` positive. -/
theorem exists_linearEquiv_pi_monicIrreducible (g : End K V) :
    ∃ (n : ℕ) (p : Fin n → MonicIrreducible K) (e : Fin n → ℕ), (∀ j, 0 < e j) ∧
      Nonempty (AEval' g ≃ₗ[K[X]] ∀ j, K[X] ⧸ Ideal.span {(p j).val ^ e j}) :=
  Module.exists_linearEquiv_pi_monicIrreducible (AEval.isTorsion_of_finiteDimensional K V g)

/-- The multiplicity of the part `i + 1` in the orbit type at `f` is the drop, divided by the degree
of `f`, between two successive increases of the dimension of the kernel of `f(g) ^ i`. -/
theorem count_orbitType_parts_succ (g : End K V) (f : MonicIrreducible K) (i : ℕ) :
    (orbitType g f).2.parts.count (i + 1) =
      (finrank K (LinearMap.ker (aeval g f.val ^ (i + 1))) -
          finrank K (LinearMap.ker (aeval g f.val ^ i)) -
        (finrank K (LinearMap.ker (aeval g f.val ^ (i + 2))) -
          finrank K (LinearMap.ker (aeval g f.val ^ (i + 1))))) / f.val.natDegree := by
  rw [orbitType, Nat.Partition.ofMultiset_parts,
    Multiset.count_filter_of_pos (p := (· ≠ 0)) i.succ_ne_zero, Multiset.count_sum']
  simp only [Multiset.count_replicate, Nat.succ_eq_add_one, add_left_inj, sum_ite_eq', mem_range]
  split_ifs with hi
  · rfl
  · -- Beyond the dimension of `V` the kernels are stationary.
    rw [not_lt] at hi
    rw [ker_pow_eq_ker_pow_finrank_of_le hi, ker_pow_eq_ker_pow_finrank_of_le (m := i + 1) (by lia)]
    simp

/-- The orbit type is determined by kernel dimensions: a multiset `s` of positive numbers is the
multiset of parts of the orbit type of `g` at `f` if the kernel of `f(g) ^ i` has dimension
`natDegree f * ∑ min i m`, summed over the `m` in `s`, for every `i`. -/
theorem orbitType_parts_eq_of_finrank_ker (g : End K V) (f : MonicIrreducible K) {s : Multiset ℕ}
    (hs : 0 ∉ s) (h : ∀ i, finrank K (LinearMap.ker (aeval g f.val ^ i)) =
      f.val.natDegree * (s.map (min i)).sum) :
    (orbitType g f).2.parts = s := by
  ext i
  cases i with
  | zero => simp [Multiset.count_eq_zero_of_notMem hs]
  | succ i =>
    simp only [count_orbitType_parts_succ, h, Multiset.sum_map_min_add_one s (i + 1),
      Multiset.sum_map_min_add_one s i, Nat.mul_add, Nat.add_sub_cancel_left, ← Nat.mul_sub]
    rw [Nat.mul_div_cancel_left _ f.property.2.natDegree_pos,
      Multiset.countP_lt_eq_count_add_one_add_countP_add_one_lt, Nat.add_sub_cancel_right]

/-- **The orbit type from elementary divisors.** If `V`, as a `K[X]`-module through `g`, is a finite
product of modules `K[X] ⧸ (p j ^ e j)` with `p j` monic irreducible and `e j` positive, then the
parts of the orbit type of `g` at `f` are the exponents `e j` with `p j = f`. -/
theorem orbitType_parts_of_linearEquiv [DecidableEq (MonicIrreducible K)] {ι : Type*}
    [Fintype ι] {g : End K V} {p : ι → MonicIrreducible K} {e : ι → ℕ} (he : ∀ j, 0 < e j)
    (φ : AEval' g ≃ₗ[K[X]] ∀ j, K[X] ⧸ Ideal.span {(p j).val ^ e j})
    (f : MonicIrreducible K) :
    (orbitType g f).2.parts = ({j | p j = f} : Finset ι).val.map e := by
  refine orbitType_parts_eq_of_finrank_ker g f (by simp [(he _).ne']) fun i ↦ ?_
  rw [finrank_ker_aeval_pow_of_linearEquiv φ, Multiset.map_map]
  simp only [sum_eq_multiset_sum, Function.comp_def]

/-- **Kernel dimensions from the orbit type.** The kernel of `f(g) ^ i` has dimension
`natDegree f * ∑ min i m`, summed over the parts `m` of the orbit type of `g` at `f`. -/
theorem finrank_ker_aeval_pow_eq_natDegree_mul_sum_orbitType (g : End K V)
    (f : MonicIrreducible K) (i : ℕ) :
    finrank K (LinearMap.ker (aeval g f.val ^ i)) =
      f.val.natDegree * ((orbitType g f).2.parts.map (min i)).sum := by
  classical
  obtain ⟨n, p, e, he, ⟨φ⟩⟩ := g.exists_linearEquiv_pi_monicIrreducible
  rw [orbitType_parts_of_linearEquiv he φ, finrank_ker_aeval_pow_of_linearEquiv φ,
    Multiset.map_map]
  simp only [sum_eq_multiset_sum, Function.comp_def]

/-- The dimension of the kernel of `f(g) ^ i` increases from `i` to `i + 1` by the degree of `f`
times the number of parts larger than `i` of the orbit type at `f`. In particular the increases are
multiples of the degree and do not grow with `i`. -/
theorem finrank_ker_aeval_pow_succ_eq_add_natDegree_mul_countP_orbitType (g : End K V)
    (f : MonicIrreducible K) (i : ℕ) :
    finrank K (LinearMap.ker (aeval g f.val ^ (i + 1))) =
      finrank K (LinearMap.ker (aeval g f.val ^ i)) +
        f.val.natDegree * (orbitType g f).2.parts.countP (i < ·) := by
  rw [finrank_ker_aeval_pow_eq_natDegree_mul_sum_orbitType,
    finrank_ker_aeval_pow_eq_natDegree_mul_sum_orbitType, Multiset.sum_map_min_add_one,
    Nat.mul_add]

/-- The dimension of the kernel of `f(g)` is the degree of `f` times the number of parts of the
orbit type at `f`. -/
theorem finrank_ker_aeval_eq_natDegree_mul_card_orbitType (g : End K V) (f : MonicIrreducible K) :
    finrank K (LinearMap.ker (aeval g f.val)) =
      f.val.natDegree * (orbitType g f).2.parts.card := by
  have h := g.finrank_ker_aeval_pow_succ_eq_add_natDegree_mul_countP_orbitType f 0
  rwa [zero_add, pow_one, pow_zero, one_eq_id, LinearMap.ker_id, finrank_bot, zero_add,
    Multiset.countP_eq_card.2 fun _ ↦ (orbitType g f).2.parts_pos] at h

/-- The conjugate of the orbit type at `f`: the number of parts larger than `i` is the increase from
`i` to `i + 1` of the dimension of the kernel of `f(g) ^ i`, divided by the degree of `f`. -/
theorem countP_orbitType_parts (g : End K V) (f : MonicIrreducible K) (i : ℕ) :
    (orbitType g f).2.parts.countP (i < ·) =
      (finrank K (LinearMap.ker (aeval g f.val ^ (i + 1))) -
        finrank K (LinearMap.ker (aeval g f.val ^ i))) / f.val.natDegree := by
  rw [finrank_ker_aeval_pow_succ_eq_add_natDegree_mul_countP_orbitType, Nat.add_sub_cancel_left,
    Nat.mul_div_cancel_left _ f.property.2.natDegree_pos]

/-- **The primary decomposition of an endomorphism.** As a `K[X]`-module through `g`, the space `V`
is the direct sum of the modules `K[X] ⧸ (f ^ m)`, over the monic irreducible polynomials `f` and
the parts `m` of the orbit type of `g` at `f`. -/
theorem nonempty_linearEquiv_directSum_orbitType (g : End K V) :
    Nonempty (AEval' g ≃ₗ[K[X]] ⨁ (f : MonicIrreducible K) (m : (orbitType g f).2.parts),
      K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)}) := by
  classical
  obtain ⟨n, p, e, he, ⟨φ⟩⟩ := g.exists_linearEquiv_pi_monicIrreducible
  -- For each `f`, the exponents of the factors at `f` are the parts of the orbit type at `f`.
  have h (f : MonicIrreducible K) :
      ∃ τ : {j // p j = f} ≃ (orbitType g f).2.parts, ∀ j : {j // p j = f}, e j = (τ j).1 := by
    refine Fintype.exists_equiv_of_forall_sum_min_eq (fun j ↦ he j)
      (fun m ↦ (orbitType g f).2.parts_pos (Multiset.coe_mem (x := m))) fun i ↦ ?_
    have h₁ := finrank_ker_aeval_pow_of_linearEquiv φ f i
    rw [finrank_ker_aeval_pow_eq_natDegree_mul_sum_orbitType,
      Nat.mul_right_inj f.property.2.natDegree_pos.ne', ← sum_subtype_eq_sum_filter,
      subtype_univ] at h₁
    rw [← h₁, ← Multiset.map_univ, sum_eq_multiset_sum]
  choose τ hτ using h
  let σ : Fin n ≃ Σ f, (orbitType g f).2.parts :=
    (Equiv.sigmaFiberEquiv p).symm.trans (Equiv.sigmaCongrRight τ)
  -- By definition, `σ` sends `j` to its fibre `p j` and to the part which `τ` assigns to `j` there.
  have hσj (j : Fin n) : σ j = ⟨p j, τ (p j) ⟨j, rfl⟩⟩ := rfl
  have hσ (x : Σ f, (orbitType g f).2.parts) :
      Ideal.span {(p (σ.symm x)).val ^ e (σ.symm x)} = Ideal.span {x.1.val ^ (x.2 : ℕ)} := by
    obtain ⟨j, rfl⟩ := σ.surjective x
    rw [Equiv.symm_apply_apply, hσj, hτ (p j) ⟨j, rfl⟩]
  exact ⟨φ ≪≫ₗ (DirectSum.linearEquivFunOnFintype K[X] (Fin n) _).symm ≪≫ₗ
    DirectSum.lequivCongrLeft K[X] σ ≪≫ₗ
    DFinsupp.mapRange.linearEquiv (fun x ↦ Submodule.quotEquivOfEq _ _ (hσ x)) ≪≫ₗ
    DirectSum.sigmaLcurryEquiv K[X]
      (δ := fun (f : MonicIrreducible K) (m : (orbitType g f).2.parts) ↦
        K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)})⟩

/-- Multiplication by the class of `X` on `K[X] ⧸ (p ^ e)`, for `p` monic irreducible and `e`
positive, has the single part `e` in its orbit type at `p`, and no parts elsewhere. -/
theorem orbitType_lmul_root_parts [DecidableEq (MonicIrreducible K)] (p : MonicIrreducible K)
    {e : ℕ} (he : 0 < e) (f : MonicIrreducible K) :
    (orbitType (Algebra.lmul K (AdjoinRoot (p.val ^ e)) (AdjoinRoot.root _)) f).2.parts =
      if p = f then {e} else 0 := by
  have : FiniteDimensional K (AdjoinRoot (p.val ^ e)) := (p.property.1.pow e).finite_adjoinRoot
  -- `AdjoinRoot (p ^ e)` is by definition `K[X] ⧸ (p ^ e)`, with root the class of `X`.
  let φ : AEval' (Algebra.lmul K (AdjoinRoot (p.val ^ e)) (AdjoinRoot.root _)) ≃ₗ[K[X]]
      (K[X] ⧸ Ideal.span {p.val ^ e}) :=
    LinearEquiv.ofAEval _ (LinearEquiv.refl K (K[X] ⧸ Ideal.span {p.val ^ e})) fun x ↦
      (Algebra.smul_def (A := K[X] ⧸ Ideal.span {p.val ^ e}) (X : K[X]) x).symm
  rw [orbitType_parts_of_linearEquiv (ι := Unit) (p := fun _ ↦ p) (e := fun _ ↦ e) (fun _ ↦ he)
    (φ ≪≫ₗ (LinearEquiv.funUnique Unit K[X] _).symm)]
  split_ifs with h <;> simp [h]

/-! ### Invariance, additivity, and nilpotent endomorphisms -/

section Invariance

variable {W : Type*} [AddCommGroup W] [Module K W]

omit [FiniteDimensional K V] in
/-- Endomorphisms intertwined by a linear equivalence have the same orbit type. -/
theorem orbitType_eq_of_apply_eq {g : End K V} {h : End K W} (e : V ≃ₗ[K] W)
    (he : ∀ v, e (g v) = h (e v)) : orbitType g = orbitType h := by
  obtain ⟨φ⟩ := AEval'.nonempty_linearEquiv_iff.2 ⟨e, he⟩
  funext f
  have hk (i : ℕ) : finrank K (LinearMap.ker (aeval g f.val ^ i)) =
      finrank K (LinearMap.ker (aeval h f.val ^ i)) := by
    rw [← map_pow, ← map_pow, finrank_ker_aeval_eq_finrank_torsionBy φ,
      finrank_ker_aeval_eq_finrank_torsionBy (LinearEquiv.refl _ (AEval' h))]
  exact TauCeti.sigmaPartition_ext (by
    simp only [orbitType, Nat.Partition.ofMultiset_parts, hk, e.finrank_eq])

omit [FiniteDimensional K V] in
/-- Conjugate endomorphisms have the same orbit type. -/
@[simp]
theorem orbitType_conj (e : V ≃ₗ[K] W) (g : End K V) : orbitType (e.conj g) = orbitType g :=
  (orbitType_eq_of_apply_eq e fun v ↦ by simp [LinearEquiv.conj_apply]).symm

/-- For endomorphisms `g` and `h` of finite-dimensional spaces, the parts of the orbit type of the
componentwise product `g × h` are those of `g` together with those of `h`. -/
@[simp]
theorem orbitType_prodMap_parts [FiniteDimensional K W] (g : End K V) (h : End K W)
    (f : MonicIrreducible K) :
    (orbitType (g.prodMap h) f).2.parts =
      (orbitType g f).2.parts + (orbitType h f).2.parts := by
  refine orbitType_parts_eq_of_finrank_ker _ f ?_ fun i ↦ ?_
  · simp [← Multiset.count_eq_zero]
  · rw [aeval_prodMap, prodMap_pow, LinearMap.ker_prodMap,
      (Submodule.prodEquiv _ _).finrank_eq, finrank_prod,
      finrank_ker_aeval_pow_eq_natDegree_mul_sum_orbitType,
      finrank_ker_aeval_pow_eq_natDegree_mul_sum_orbitType, Multiset.map_add,
      Multiset.sum_add, Nat.mul_add]

end Invariance

/-- The orbit type at `X` of a nilpotent endomorphism has the same parts as its Jordan partition. -/
theorem orbitType_X_parts_of_isNilpotent {g : End K V} (hg : IsNilpotent g) :
    (orbitType g (monicIrreducibleX K)).2.parts = (g.jordanPartition hg).parts := by
  refine orbitType_parts_eq_of_finrank_ker _ _
    (Multiset.count_eq_zero.1 (Nat.Partition.count_parts_zero _)) fun i ↦ ?_
  rw [val_monicIrreducibleX, aeval_X, natDegree_X, one_mul,
    finrank_ker_pow_eq_sum_jordanPartition g hg]

end Module.End
