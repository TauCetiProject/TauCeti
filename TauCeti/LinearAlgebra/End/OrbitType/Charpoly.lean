/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Semisimple
public import TauCeti.LinearAlgebra.End.OrbitType.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.RingTheory.AdjoinRoot.Charpoly

/-!
# Invariants of an endomorphism read off from its orbit type

Let `g` be an endomorphism of a finite-dimensional vector space `V` over a field `K`, with orbit
type `Φ = Module.End.orbitType g`, a partition for every monic irreducible polynomial. This file
expresses the characteristic and minimal polynomials of `g` and its basic properties through `Φ`.
No assumption is made on the field, so the statements cover endomorphisms without eigenvalues.

## Main results

* `Module.End.charpoly_eq_finprod_orbitType`: the characteristic polynomial is `∏ f ^ |Φ(f)|`. In
  particular `Φ(f)` is nonempty exactly when `f` divides it
  (`Module.End.orbitType_fst_ne_zero_iff_dvd_charpoly`), and the dimension of `V` is
  `∑ natDegree f * |Φ(f)|` (`Module.End.finsum_natDegree_mul_orbitType_fst`).
* `Module.End.minpoly_eq_finprod_orbitType`: the minimal polynomial is `∏ f ^ m(f)`, with `m(f)`
  the largest part of `Φ(f)`.
* `Module.End.aeval_eq_zero_iff_orbitType_pow_dvd`: the polynomials annihilating `g` are those
  divisible by `f ^ m` for all `f` and all parts `m` of `Φ(f)`.
* `Module.End.isNilpotent_aeval_iff_orbitType`: `q(g)` is nilpotent exactly when `q` is divisible by
  every `f` with `Φ(f)` nonempty.
* `Module.End.isUnit_iff_orbitType_X`, `Module.End.isNilpotent_iff_orbitType`: `g` is invertible
  exactly when `Φ(X)` is empty, and nilpotent exactly when `Φ` is supported at `X`.
* `Module.End.eq_smul_one_iff_orbitType`: `g` is the scalar `a` exactly when `Φ(X - a)` is
  `(1, …, 1)` with `dim V` parts.
* `Module.End.isSemisimple_iff_orbitType`: `g` is semisimple exactly when all parts are `1`.
* `Module.End.iSup_eigenspace_eq_top_iff_orbitType`: `V` is spanned by eigenvectors of `g` exactly
  when moreover `Φ` is supported on polynomials of degree one.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., §1.10.
* J. Fulman, *Random matrix theory over finite fields*, §2.1.
-/

public section

open Finset Module Polynomial TauCeti.Polynomial

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The orbit type of `g` at `f` is empty exactly when `f(g)` is invertible. -/
theorem orbitType_fst_eq_zero_iff (g : End K V) (f : MonicIrreducible K) :
    (orbitType g f).1 = 0 ↔ IsUnit (aeval g f.val) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, ← Submodule.finrank_eq_zero (R := K),
    finrank_ker_aeval_eq_natDegree_mul_card_orbitType, Nat.mul_eq_zero,
    or_iff_right f.property.2.natDegree_pos.ne', Multiset.card_eq_zero,
    Nat.Partition.parts_eq_zero_iff]

/-- An endomorphism is invertible exactly when its orbit type at `X` is empty. -/
theorem isUnit_iff_orbitType_X (g : End K V) :
    IsUnit g ↔ (orbitType g ⟨X, monic_X, irreducible_X⟩).1 = 0 := by
  rw [orbitType_fst_eq_zero_iff, aeval_X]

/-- A polynomial `q` annihilates `g` exactly when, for every monic irreducible `f` and every part
`m` of the orbit type of `g` at `f`, it is divisible by `f ^ m`. -/
theorem aeval_eq_zero_iff_orbitType_pow_dvd (g : End K V) (q : K[X]) :
    aeval g q = 0 ↔
      ∀ (f : MonicIrreducible K), ∀ m ∈ (orbitType g f).2.parts, f.val ^ m ∣ q := by
  classical
  obtain ⟨n, p, e, he, ⟨φ⟩⟩ := g.exists_linearEquiv_pi_monicIrreducible
  have h : aeval g q = 0 ↔ q ∈ annihilator K[X] (AEval' g) := by
    rw [AEval.annihilator_eq_ker_aeval]
    exact RingHom.mem_ker.symm
  rw [h, φ.annihilator_eq, annihilator_pi]
  simp only [orbitType_parts_of_linearEquiv he φ, Submodule.mem_iInf, Ideal.annihilator_quotient,
    Ideal.mem_span_singleton, Multiset.mem_map, Finset.mem_val, mem_filter, mem_univ, true_and]
  exact ⟨fun hq f m ⟨j, hj, hm⟩ ↦ hj ▸ hm ▸ hq j, fun hq j ↦ hq (p j) _ ⟨j, rfl, rfl⟩⟩

omit [FiniteDimensional K V] in
/-- An orbit type with a part is a partition of a nonzero number. -/
private theorem orbitType_fst_ne_zero_of_mem {g : End K V} {f : MonicIrreducible K} {m : ℕ}
    (hm : m ∈ (orbitType g f).2.parts) : (orbitType g f).1 ≠ 0 :=
  (((orbitType g f).2.parts_pos hm).trans_le (Nat.Partition.le_of_mem_parts hm)).ne'

/-- If the orbit type of `g` at `f` is nonempty, then `f` divides every polynomial annihilating
`g`. -/
theorem dvd_of_aeval_eq_zero_of_orbitType_fst_ne_zero (g : End K V) {q : K[X]} (hq : aeval g q = 0)
    {f : MonicIrreducible K} (hf : (orbitType g f).1 ≠ 0) : f.val ∣ q := by
  obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero ((orbitType g f).2.parts_ne_zero hf)
  exact (dvd_pow_self _ ((orbitType g f).2.parts_pos hm).ne').trans
    ((g.aeval_eq_zero_iff_orbitType_pow_dvd q).1 hq f m hm)

/-- If `g` is annihilated by a squarefree polynomial, then all parts of its orbit types are `1`. -/
theorem eq_one_of_squarefree_of_aeval_eq_zero_of_mem_orbitType_parts (g : End K V)
    {q : K[X]} (hsq : Squarefree q) (hq : aeval g q = 0) {f : MonicIrreducible K} {m : ℕ}
    (hm : m ∈ (orbitType g f).2.parts) : m = 1 := by
  refine le_antisymm ?_ ((orbitType g f).2.parts_pos hm)
  by_contra! h
  refine f.property.2.not_isUnit (hsq _ ?_)
  rw [← pow_two]
  exact (pow_dvd_pow _ h).trans ((g.aeval_eq_zero_iff_orbitType_pow_dvd q).1 hq f m hm)

/-- If the monic irreducible polynomial `f` annihilates `g`, then the orbit type of `g` at `f` has
`finrank K V / natDegree f` parts, all equal to `1`. -/
theorem orbitType_parts_of_aeval_eq_zero (g : End K V) {f : MonicIrreducible K}
    (hf : aeval g f.val = 0) :
    (orbitType g f).2.parts = Multiset.replicate (finrank K V / f.val.natDegree) 1 := by
  have h := g.finrank_ker_aeval_eq_natDegree_mul_card_orbitType f
  rw [hf, LinearMap.ker_zero, finrank_top] at h
  rw [h, Nat.mul_div_cancel_left _ f.property.2.natDegree_pos]
  exact Multiset.eq_replicate_card.2 fun m hm ↦
    g.eq_one_of_squarefree_of_aeval_eq_zero_of_mem_orbitType_parts f.property.2.squarefree hf hm

/-- If `V`, as a `K[X]`-module through `g`, is the product of the modules `K[X] ⧸ (p j ^ e j)`, then
the orbit type of `g` at `f` is a partition of the sum of the exponents `e j` with `p j = f`. -/
theorem orbitType_fst_of_linearEquiv [DecidableEq (MonicIrreducible K)] {ι : Type*}
    [Fintype ι] {g : End K V} {p : ι → MonicIrreducible K} {e : ι → ℕ} (he : ∀ j, 0 < e j)
    (φ : AEval' g ≃ₗ[K[X]] ∀ j, K[X] ⧸ Ideal.span {(p j).val ^ e j})
    (f : MonicIrreducible K) : (orbitType g f).1 = ∑ j with p j = f, e j := by
  rw [← (orbitType g f).2.parts_sum, orbitType_parts_of_linearEquiv he φ, sum_eq_multiset_sum]

/-- The orbit type of `g` is nonempty at only finitely many monic irreducible polynomials. -/
theorem finite_setOf_orbitType_fst_ne_zero (g : End K V) : {f | (orbitType g f).1 ≠ 0}.Finite := by
  classical
  obtain ⟨n, p, e, he, ⟨φ⟩⟩ := g.exists_linearEquiv_pi_monicIrreducible
  refine (Set.finite_range p).subset fun f hf ↦ ?_
  rw [Set.mem_ofPred_eq, orbitType_fst_of_linearEquiv he φ] at hf
  obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero hf
  exact ⟨j, (mem_filter.1 hj).2⟩

/-- The factors `f ^ |Φ(f)|` of the characteristic polynomial are trivial outside the support of the
orbit type. -/
private theorem mulSupport_pow_orbitType_fst_subset (g : End K V) :
    (Function.mulSupport fun f : MonicIrreducible K ↦ f.val ^ (orbitType g f).1) ⊆
      g.finite_setOf_orbitType_fst_ne_zero.toFinset := by
  intro f hf
  rw [Set.Finite.coe_toFinset]
  exact fun h0 ↦ hf (by simp [h0])

/-- **The characteristic polynomial from the orbit type.** It is the product of `f ^ |Φ(f)|` over
the monic irreducible polynomials `f`, where `|Φ(f)|` is the number partitioned by the orbit type of
`g` at `f`. -/
theorem charpoly_eq_finprod_orbitType (g : End K V) :
    g.charpoly = ∏ᶠ f : MonicIrreducible K, f.val ^ (orbitType g f).1 := by
  classical
  obtain ⟨n, p, e, he, ⟨φ⟩⟩ := g.exists_linearEquiv_pi_monicIrreducible
  have hS (j : Fin n) : p j ∈ g.finite_setOf_orbitType_fst_ne_zero.toFinset := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, orbitType_fst_of_linearEquiv he φ]
    exact (sum_pos (fun j _ ↦ he j) ⟨j, by simp⟩).ne'
  rw [AEval'.charpoly_eq_prod_of_linearEquiv (fun j ↦ (p j).property.1.pow _) φ,
    finprod_eq_prod_of_mulSupport_subset _ g.mulSupport_pow_orbitType_fst_subset,
    ← prod_fiberwise_of_maps_to fun j _ ↦ hS j]
  refine prod_congr rfl fun f _ ↦ ?_
  rw [orbitType_fst_of_linearEquiv he φ, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun j hj ↦ by rw [(mem_filter.1 hj).2]

/-- The numbers partitioned by the orbit types of `g`, weighted by the degrees of the monic
irreducible polynomials, add up to the dimension of `V`. -/
theorem finsum_natDegree_mul_orbitType_fst (g : End K V) :
    ∑ᶠ f : MonicIrreducible K, f.val.natDegree * (orbitType g f).1 = finrank K V := by
  rw [← g.charpoly_natDegree, charpoly_eq_finprod_orbitType,
    finprod_eq_prod_of_mulSupport_subset _ g.mulSupport_pow_orbitType_fst_subset,
    natDegree_prod_of_monic _ _ fun f _ ↦ f.property.1.pow _,
    finsum_eq_sum_of_support_subset (s := g.finite_setOf_orbitType_fst_ne_zero.toFinset)]
  · exact sum_congr rfl fun f _ ↦ by rw [natDegree_pow, mul_comm]
  · intro f hf
    rw [Set.Finite.coe_toFinset]
    exact fun h0 ↦ hf (by simp [h0])

/-- The orbit type of `g` is nonempty exactly at the monic irreducible factors of its characteristic
polynomial. -/
theorem orbitType_fst_ne_zero_iff_dvd_charpoly (g : End K V) (f : MonicIrreducible K) :
    (orbitType g f).1 ≠ 0 ↔ f.val ∣ g.charpoly := by
  refine ⟨g.dvd_of_aeval_eq_zero_of_orbitType_fst_ne_zero g.aeval_self_charpoly, fun h ↦ ?_⟩
  rw [charpoly_eq_finprod_orbitType, finprod_eq_prod_of_mulSupport_subset _
    g.mulSupport_pow_orbitType_fst_subset] at h
  obtain ⟨f', hf', h⟩ := f.property.2.prime.exists_mem_finset_dvd h
  obtain rfl : f = f' := by
    by_contra hne
    exact f.property.2.not_isUnit
      ((isCoprime_of_monicIrreducible_ne hne).isUnit_of_dvd' dvd_rfl
        (f.property.2.prime.dvd_of_dvd_pow h))
  simpa using hf'

/-- **The minimal polynomial from the orbit type.** It is the product over the monic irreducible
polynomials `f` of `f` raised to the largest part of the orbit type of `g` at `f`, with exponent `0`
if there are no parts. -/
theorem minpoly_eq_finprod_orbitType (g : End K V) :
    minpoly K g = ∏ᶠ f : MonicIrreducible K, f.val ^ (orbitType g f).2.parts.sup := by
  classical
  let S := g.finite_setOf_orbitType_fst_ne_zero.toFinset
  have hS (f : MonicIrreducible K) (hf : f ∉ S) : (orbitType g f).2.parts = 0 := by
    simpa [S] using hf
  rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ fun f hf ↦ by
    by_contra h
    simp [hS f h] at hf]
  refine eq_of_monic_of_associated (minpoly.monic (Algebra.IsIntegral.isIntegral g))
    (monic_prod_of_monic _ _ fun f _ ↦ f.property.1.pow _) (associated_of_dvd_dvd
      (minpoly.dvd K g ((g.aeval_eq_zero_iff_orbitType_pow_dvd _).2 fun f m hm ↦ ?_))
      (prod_dvd_of_coprime (fun f _ h _ hfh ↦ (isCoprime_of_monicIrreducible_ne hfh).pow)
        fun f _ ↦ ?_))
  · have hf : f ∈ S := by
      by_contra h
      simp [hS f h] at hm
    exact (pow_dvd_pow _ (Multiset.le_sup hm)).trans (dvd_prod_of_mem _ hf)
  · have h := (g.aeval_eq_zero_iff_orbitType_pow_dvd _).1 (minpoly.aeval K g) f
    generalize (orbitType g f).2.parts = s at h
    induction s using Multiset.induction_on with
    | empty => simp
    | cons m s ih =>
      rw [Multiset.sup_cons]
      rcases max_choice m s.sup with hm | hm <;> rw [hm]
      exacts [h m (Multiset.mem_cons_self _ _), ih fun k hk ↦ h k (Multiset.mem_cons_of_mem hk)]

/-- For a polynomial `q`, the endomorphism `q(g)` is nilpotent exactly when `q` is divisible by
every monic irreducible `f` at which the orbit type of `g` is nonempty. In particular, for `q` monic
irreducible, `q(g)` is nilpotent exactly when the orbit types of `g` are empty away from `q`. -/
theorem isNilpotent_aeval_iff_orbitType (g : End K V) (q : K[X]) :
    IsNilpotent (aeval g q) ↔
      ∀ f : MonicIrreducible K, (orbitType g f).1 ≠ 0 → f.val ∣ q := by
  refine ⟨fun ⟨n, hn⟩ f hf ↦ f.property.2.prime.dvd_of_dvd_pow
    (g.dvd_of_aeval_eq_zero_of_orbitType_fst_ne_zero (by rwa [map_pow]) hf),
    fun h ↦ ⟨finrank K V, ?_⟩⟩
  rw [← map_pow, aeval_eq_zero_iff_orbitType_pow_dvd]
  intro f m hm
  -- The part `m` is at most the dimension of `V`, since `f ^ m` divides the characteristic
  -- polynomial.
  have hd := natDegree_le_of_dvd
    ((g.aeval_eq_zero_iff_orbitType_pow_dvd _).1 g.aeval_self_charpoly f m hm)
    g.charpoly_monic.ne_zero
  rw [natDegree_pow, g.charpoly_natDegree] at hd
  exact (pow_dvd_pow_of_dvd (h f (orbitType_fst_ne_zero_of_mem hm)) m).trans
    (pow_dvd_pow q ((Nat.le_mul_of_pos_right m f.property.2.natDegree_pos).trans hd))

/-- An endomorphism is nilpotent exactly when its orbit types are empty away from `X`. -/
theorem isNilpotent_iff_orbitType (g : End K V) :
    IsNilpotent g ↔ ∀ f : MonicIrreducible K, f.val ≠ X → (orbitType g f).1 = 0 := by
  have h := g.isNilpotent_aeval_iff_orbitType X
  rw [aeval_X] at h
  refine h.trans (forall_congr' fun f ↦ not_imp_comm.trans (imp_congr_left (not_congr ?_)))
  exact ⟨fun hd ↦ eq_of_monic_of_associated f.property.1 monic_X
    (f.property.2.associated_of_dvd irreducible_X hd), fun hf ↦ hf.dvd⟩

/-- An endomorphism of `V` is the scalar `a` exactly when its orbit type at `X - C a` has
`finrank K V` parts, all equal to `1`. The other orbit types are then empty
(`Module.End.orbitType_smul_one_fst_eq_zero`). -/
theorem eq_smul_one_iff_orbitType (g : End K V) (a : K) :
    g = a • 1 ↔ (orbitType g ⟨X - C a, monic_X_sub_C a, irreducible_X_sub_C a⟩).2.parts =
      Multiset.replicate (finrank K V) 1 := by
  have h : g = a • 1 ↔ aeval g (X - C a) = 0 := by
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_eq_smul_one]
  rw [h]
  let f : MonicIrreducible K := ⟨X - C a, monic_X_sub_C a, irreducible_X_sub_C a⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [f] using orbitType_parts_of_aeval_eq_zero (f := f) g h
  have hk := g.finrank_ker_aeval_eq_natDegree_mul_card_orbitType f
  rw [h, natDegree_X_sub_C, one_mul, Multiset.card_replicate] at hk
  exact LinearMap.ker_eq_top.1 (Submodule.eq_top_of_finrank_eq hk)

/-- The orbit types of the scalar endomorphism `a` are empty away from `X - C a`. -/
theorem orbitType_smul_one_fst_eq_zero (a : K) {f : MonicIrreducible K} (hf : f.val ≠ X - C a) :
    (orbitType (a • 1 : End K V) f).1 = 0 := by
  by_contra h0
  have hd : f.val ∣ X - C a :=
    (isNilpotent_aeval_iff_orbitType (a • 1 : End K V) _).1
      (by simp [Algebra.algebraMap_eq_smul_one]) f h0
  exact hf (eq_of_monic_of_associated f.property.1 (monic_X_sub_C a)
    (f.property.2.associated_of_dvd (irreducible_X_sub_C a) hd))

/-- An endomorphism is semisimple exactly when all parts of its orbit types are `1`. -/
theorem isSemisimple_iff_orbitType (g : End K V) :
    g.IsSemisimple ↔ ∀ f : MonicIrreducible K, ∀ m ∈ (orbitType g f).2.parts, m = 1 := by
  refine ⟨fun h f m ↦ g.eq_one_of_squarefree_of_aeval_eq_zero_of_mem_orbitType_parts
    h.minpoly_squarefree (minpoly.aeval K g), fun h ↦ ?_⟩
  refine isSemisimple_of_squarefree_aeval_eq_zero
    (p := ∏ f ∈ g.finite_setOf_orbitType_fst_ne_zero.toFinset, f.val)
    (squarefree_prod_of_pairwise_isCoprime
      (fun f _ f' _ hf ↦ (isCoprime_of_monicIrreducible_ne hf).isRelPrime)
      fun f _ ↦ f.property.2.squarefree)
    ((g.aeval_eq_zero_iff_orbitType_pow_dvd _).2 fun f m hm ↦ ?_)
  rw [h f m hm, pow_one]
  refine dvd_prod_of_mem _ ?_
  simpa using orbitType_fst_ne_zero_of_mem hm

/-- The space is spanned by eigenvectors of `g` exactly when the orbit types of `g` are supported on
polynomials of degree one and all their parts are `1`. -/
theorem iSup_eigenspace_eq_top_iff_orbitType (g : End K V) :
    ⨆ a, eigenspace g a = ⊤ ↔ ∀ f : MonicIrreducible K, ∀ m ∈ (orbitType g f).2.parts,
      f.val.natDegree = 1 ∧ m = 1 := by
  refine ⟨fun h f m hm ↦ ?_, fun h ↦ ?_⟩
  · have hg := TauCeti.isSemisimple_of_iSup_eigenspace_eq_top h
    have hs : (minpoly K g).Splits := iSup_maxGenEigenspace_eq_top_iff_splits_minpoly.1
      (hg.iSup_maxGenEigenspace_eq_top_iff.2 h)
    refine ⟨le_antisymm ?_ f.property.2.natDegree_pos, g.isSemisimple_iff_orbitType.1 hg f m hm⟩
    exact (hs.of_dvd (minpoly.ne_zero (Algebra.IsIntegral.isIntegral g))
      (g.dvd_of_aeval_eq_zero_of_orbitType_fst_ne_zero (minpoly.aeval K g)
        (orbitType_fst_ne_zero_of_mem hm))).natDegree_le_one_of_irreducible f.property.2
  · have hg := g.isSemisimple_iff_orbitType.2 fun f m hm ↦ (h f m hm).2
    refine hg.iSup_maxGenEigenspace_eq_top_iff.1
      (iSup_maxGenEigenspace_eq_top_iff_splits_minpoly.2 ?_)
    rw [minpoly_eq_finprod_orbitType]
    refine finprod_induction Splits Splits.one (fun _ _ ↦ Splits.mul) fun f ↦ ?_
    obtain h0 | ⟨m, hm⟩ := (orbitType g f).2.parts.empty_or_exists_mem
    · simp [h0]
    · exact (Splits.of_natDegree_le_one_of_monic (h f m hm).1.le f.property.1).pow _

end Module.End
