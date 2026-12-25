/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Algebra.Polynomial.Module.AEval
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
import Mathlib.Data.FunLike.Fintype
import Mathlib.GroupTheory.Index
import TauCeti.Algebra.DirectSum.End
import TauCeti.Algebra.DirectSum.FiniteSupport
import TauCeti.Algebra.Module.Equiv.AutCongr
import TauCeti.Algebra.Module.Equiv.RestrictScalars.Basic
import TauCeti.Algebra.Module.Torsion.Coprime
import TauCeti.Algebra.Order.BigOperators.Sum.Min
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# The number of automorphisms commuting with an endomorphism

Let `g` be an endomorphism of a finite-dimensional vector space `V` over a field `K`. The space `V`
is a `K[X]`-module on which `X` acts by `g`, and it is a direct sum of modules `K[X] ⧸ (f ^ m)`,
where `f` runs over the monic irreducible polynomials and `m` over the parts of a partition `Φ f`.
This file computes the order of the centralizer of `g` in `GL(V)`, and the size of the conjugacy
class of `g`, from such a decomposition: the centralizer has `∏ f, c_f(Φ f)` elements, where
`c_f(μ)` is the number of automorphisms of the `K[X]`-module `⨁ m ∈ μ, K[X] ⧸ (f ^ m)`.

The factorization over `f` holds because there are no nonzero linear maps between the summands for
two different polynomials. For the partition of `k` into parts equal to `1`, the number `c_f(1ᵏ)`
is the order of the general linear group of degree `k` over a field with `q ^ deg f` elements,
`q` being the number of elements of `K`.

All cardinalities are `Nat.card`, so an infinite set counts as `0`. The statements hold over every
field, and are of interest when `K` is finite.

## Main definitions

* `TauCeti.Polynomial.MonicIrreducible.centralizerCount`: the number `c_f(μ)`.

## Main results

* `TauCeti.Polynomial.MonicIrreducible.centralizerCount_eq_natCard_linearEquiv_pi`: `c_f(μ)`
  counts the automorphisms of `∏ i, K[X] ⧸ (f ^ e i)` for every finite family `e` whose members are
  the parts of `μ`.
* `TauCeti.Polynomial.MonicIrreducible.centralizerCount_ones`: `c_f(1ᵏ) = |GLₖ(L)|` for a field `L`
  with `q ^ deg f` elements.
* `TauCeti.Polynomial.MonicIrreducible.centralizerCount_X_sub_C_ones`: `c_{X - a}(1ᵏ) = |GLₖ(K)|`.
* `TauCeti.Polynomial.natCard_linearEquiv_directSum_eq_finprod_centralizerCount`: the number of
  automorphisms of `⨁ f, ⨁ m ∈ Φ f, K[X] ⧸ (f ^ m)` is `∏ f, c_f(Φ f)`.
* `Module.End.natCard_stabilizer_conjAct_eq_finprod` and
  `Module.End.natCard_orbit_conjAct_mul_finprod`: the order of the centralizer and the size of the
  conjugacy class of an endomorphism.
* `Matrix.natCard_stabilizer_conjAct_eq_finprod` and
  `Matrix.natCard_orbit_conjAct_mul_finprod`: the same for a square matrix.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  §1.10: the numbers `c_f(λ)`, Lemma 1.10.5 and (1.107).
* J. Fulman, *Random matrix theory over finite fields*, Bull. Amer. Math. Soc. 39 (2002), 51–85,
  §2.1.
* The file follows `EnumerativeCombinatorics/FiniteFieldMatrix/CycleIndicator.lean` (C. Defant) of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics) at
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0), in particular
  `card_centralizer_eq_finprod`, `card_isConj_mul_finprod` and `centralizerCount_X_sub_C_replicate`.
-/

public section

open Module Polynomial
open scoped DirectSum

namespace TauCeti.Polynomial

variable {K : Type*} [Field K]

namespace MonicIrreducible

/-- The number `c_f(μ)` of automorphisms of the `K[X]`-module `⨁ m ∈ μ, K[X] ⧸ (f ^ m)`, for a
monic irreducible polynomial `f` and a partition `μ` of a natural number. It is the order of the
centralizer in `GL(V)` of an endomorphism of `V` for which the `K[X]`-module `V` is isomorphic to
this direct sum. It is `0` when there are infinitely many automorphisms. -/
noncomputable def centralizerCount (f : MonicIrreducible K) (μ : Σ m : ℕ, m.Partition) : ℕ :=
  Nat.card ((⨁ m : μ.2.parts, K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)}) ≃ₗ[K[X]]
    ⨁ m : μ.2.parts, K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)})

/-- The defining formula of `centralizerCount`. -/
theorem centralizerCount_def (f : MonicIrreducible K) (μ : Σ m : ℕ, m.Partition) :
    f.centralizerCount μ =
      Nat.card ((⨁ m : μ.2.parts, K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)}) ≃ₗ[K[X]]
        ⨁ m : μ.2.parts, K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)}) :=
  (rfl)

/-- `c_f(μ)` is the number of automorphisms of the `K[X]`-module `∏ i, K[X] ⧸ (f ^ e i)`, for every
finite family `e` whose members, with multiplicity, are the parts of `μ`. -/
theorem centralizerCount_eq_natCard_linearEquiv_pi (f : MonicIrreducible K)
    (μ : Σ m : ℕ, m.Partition) {ι : Type*} [Fintype ι] (e : ι → ℕ)
    (he : Finset.univ.val.map e = μ.2.parts) :
    f.centralizerCount μ =
      Nat.card ((∀ i, K[X] ⧸ Ideal.span {f.val ^ e i}) ≃ₗ[K[X]]
        ∀ i, K[X] ⧸ Ideal.span {f.val ^ e i}) := by
  classical
  obtain ⟨σ, hσ⟩ : ∃ σ : ι ≃ μ.2.parts, ∀ i, e i = (σ i : ℕ) := by
    refine Fintype.exists_equiv_of_forall_sum_min_eq
      (fun i ↦ μ.2.parts_pos (he ▸ Multiset.mem_map_of_mem e (Finset.mem_univ_val i)))
      (fun m ↦ μ.2.parts_pos (Multiset.coe_mem (x := m))) fun k ↦ ?_
    calc ∑ i, min k (e i) = ((Finset.univ.val.map e).map (min k)).sum := by
          rw [Multiset.map_map, Finset.sum_eq_multiset_sum, Function.comp_def]
      _ = ∑ m : μ.2.parts, min k (m : ℕ) := by
          rw [he, ← Multiset.map_univ, Finset.sum_eq_multiset_sum]
  exact Nat.card_congr (LinearEquiv.autCongr <|
    (DirectSum.linearEquivFunOnFintype K[X] μ.2.parts _).trans <|
      (LinearEquiv.piCongrLeft K[X] (fun m : μ.2.parts ↦ K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)})
        σ).symm.trans <|
      LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (by rw [hσ])).toEquiv

/-- `c_f(∅) = 1`. -/
@[simp]
theorem centralizerCount_zero (f : MonicIrreducible K) (μ : Nat.Partition 0) :
    f.centralizerCount ⟨0, μ⟩ = 1 := by
  rw [centralizerCount_eq_natCard_linearEquiv_pi f ⟨0, μ⟩ (Fin.elim0 : Fin 0 → ℕ)
    (by simp [Subsingleton.elim μ default])]
  exact Nat.card_unique

/-- Over a finite field, `c_f(μ)` is positive. -/
theorem centralizerCount_pos [Finite K] (f : MonicIrreducible K) (μ : Σ m : ℕ, m.Partition) :
    0 < f.centralizerCount μ := by
  have (m : μ.2.parts) : Finite (K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)}) :=
    have := (f.property.1.pow m).finite_quotient
    Module.finite_of_finite K
  rw [centralizerCount_eq_natCard_linearEquiv_pi f μ (fun m : μ.2.parts ↦ (m : ℕ))
    (Multiset.map_univ_coe _), Nat.card_pos_iff]
  exact ⟨⟨.refl _ _⟩, FunLike.finite _⟩

/-- **The centralizer of a scalar type**: `c_f(1ᵏ)` is the order of the general linear group of
degree `k` over a field `L` with `q ^ deg f` elements, where `K` has `q` elements. -/
theorem centralizerCount_ones (f : MonicIrreducible K) (k : ℕ) {L : Type*} [Field L]
    (hL : Nat.card L = Nat.card K ^ f.val.natDegree) :
    f.centralizerCount ⟨k, Nat.Partition.ones k⟩ = Nat.card (GL (Fin k) L) := by
  have : (Ideal.span {f.val}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible f.property.2
  let : Field (K[X] ⧸ Ideal.span {f.val}) := Ideal.Quotient.field _
  have := f.property.1.finite_quotient
  let e : (Fin k → K[X] ⧸ Ideal.span {f.val ^ 1}) ≃ₗ[K[X]] (Fin k → K[X] ⧸ Ideal.span {f.val}) :=
    LinearEquiv.piCongrRight fun _ ↦ Submodule.quotEquivOfEq _ _ (by rw [pow_one])
  have : LinearMap.CompatibleSMul (Fin k → K[X] ⧸ Ideal.span {f.val})
      (Fin k → K[X] ⧸ Ideal.span {f.val}) (K[X] ⧸ Ideal.span {f.val}) K[X] :=
    ⟨fun φ ↦ (φ.extendScalarsOfSurjective Ideal.Quotient.mk_surjective).map_smul⟩
  have hcard : Nat.card (K[X] ⧸ Ideal.span {f.val}) = Nat.card L := by
    rw [hL, Module.natCard_eq_pow_finrank (K := K),
      finrank_quotient_span_eq_natDegree]
  calc f.centralizerCount ⟨k, Nat.Partition.ones k⟩
      = Nat.card ((Fin k → K[X] ⧸ Ideal.span {f.val ^ 1}) ≃ₗ[K[X]]
          (Fin k → K[X] ⧸ Ideal.span {f.val ^ 1})) :=
        f.centralizerCount_eq_natCard_linearEquiv_pi _ (fun _ ↦ 1) (by simp)
    _ = Nat.card ((Fin k → K[X] ⧸ Ideal.span {f.val}) ≃ₗ[K[X]]
          (Fin k → K[X] ⧸ Ideal.span {f.val})) :=
        Nat.card_congr (LinearEquiv.autCongr e).toEquiv
    _ = Nat.card ((Fin k → K[X] ⧸ Ideal.span {f.val}) ≃ₗ[K[X] ⧸ Ideal.span {f.val}]
          (Fin k → K[X] ⧸ Ideal.span {f.val})) :=
        (Nat.card_congr (LinearEquiv.restrictScalarsMulEquiv _ _ _).toEquiv).symm
    _ = Nat.card (GL (Fin k) (K[X] ⧸ Ideal.span {f.val})) :=
        natCard_linearEquiv_eq_natCard_GL _ (finrank_fin_fun _) (finrank_fin_fun _)
    _ = Nat.card (GL (Fin k) L) := by rw [natCard_GL, natCard_GL, hcard]

/-- **The centralizer of a scalar matrix is the whole general linear group**:
`c_{X - a}(1ᵏ) = |GLₖ(K)|`. -/
theorem centralizerCount_X_sub_C_ones (a : K) (k : ℕ) :
    centralizerCount ⟨X - C a, monic_X_sub_C a, irreducible_X_sub_C a⟩
      ⟨k, Nat.Partition.ones k⟩ = Nat.card (GL (Fin k) K) :=
  centralizerCount_ones _ k (by rw [natDegree_X_sub_C, pow_one])

end MonicIrreducible

/-- The module `⨁ m ∈ μ, K[X] ⧸ (f ^ m)` is killed by `f ^ |μ|`. -/
private theorem isTorsionBy_directSum_quotient_span_pow (f : K[X]) (μ : Σ m : ℕ, m.Partition) :
    IsTorsionBy K[X] (⨁ m : μ.2.parts, K[X] ⧸ Ideal.span {f ^ (m : ℕ)}) (f ^ μ.1) := fun x ↦ by
  refine DFinsupp.ext fun m ↦ ?_
  have hm : (m : ℕ) ≤ μ.1 :=
    (Multiset.le_sum_of_mem Multiset.coe_mem).trans_eq μ.2.parts_sum
  have h : IsTorsionBy K[X] (K[X] ⧸ Ideal.span {f ^ (m : ℕ)}) (f ^ μ.1) :=
    (isTorsionBy_quotient_iff _ _).2 fun p ↦
      Ideal.mem_span_singleton.2 ((pow_dvd_pow f hm).mul_right p)
  rw [DirectSum.smul_apply, DirectSum.zero_apply]
  exact @h (x m)

/-- There are no nonzero linear maps between the modules attached to two different monic
irreducible polynomials. -/
private theorem subsingleton_linearMap_directSum {f g : MonicIrreducible K} (hfg : f ≠ g)
    (μ ν : Σ m : ℕ, m.Partition) :
    Subsingleton ((⨁ m : μ.2.parts, K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)}) →ₗ[K[X]]
      ⨁ m : ν.2.parts, K[X] ⧸ Ideal.span {g.val ^ (m : ℕ)}) := by
  have h : IsCoprime f.val g.val := (f.property.2.coprime_iff_not_dvd).2 fun hdvd ↦
    hfg <| Subtype.ext <| eq_of_monic_of_associated f.property.1 g.property.1 <|
      f.property.2.associated_of_dvd g.property.2 hdvd
  exact h.pow.subsingleton_linearMap (isTorsionBy_directSum_quotient_span_pow _ μ)
    (isTorsionBy_directSum_quotient_span_pow _ ν)

/-- **Automorphisms of a torsion `K[X]`-module factor over its primary components.** The number of
automorphisms of `⨁ f, ⨁ m ∈ Φ f, K[X] ⧸ (f ^ m)` is `∏ f, c_f(Φ f)`, for partitions `Φ f` all but
finitely many of which are empty. -/
theorem natCard_linearEquiv_directSum_eq_finprod_centralizerCount
    (Φ : MonicIrreducible K → Σ m : ℕ, m.Partition) (hΦ : {f | (Φ f).1 ≠ 0}.Finite) :
    Nat.card ((⨁ (f : MonicIrreducible K) (m : (Φ f).2.parts),
        K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)}) ≃ₗ[K[X]]
      ⨁ (f : MonicIrreducible K) (m : (Φ f).2.parts), K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)}) =
      ∏ᶠ f : MonicIrreducible K, f.centralizerCount (Φ f) := by
  classical
  have h0 (f : MonicIrreducible K) (hf : f ∉ hΦ.toFinset) : (Φ f).1 = 0 := by simpa using hf
  have hsub (f : MonicIrreducible K) (hf : f ∉ hΦ.toFinset) :
      Subsingleton (⨁ m : (Φ f).2.parts, K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)}) :=
    ⟨fun x y ↦ DFinsupp.ext fun m ↦ absurd ((Φ f).2.parts_pos (Multiset.coe_mem (x := m)))
      (((Φ f).2.le_of_mem_parts Multiset.coe_mem).trans_eq (h0 f hf)).not_gt⟩
  rw [Nat.card_congr (LinearEquiv.autCongr (DirectSum.restrictLinearEquiv (R := K[X])
      (fun f : MonicIrreducible K ↦ ⨁ m : (Φ f).2.parts, K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)})
      hΦ.toFinset hsub)).toEquiv,
    Nat.card_congr (DirectSum.autMulEquivPi fun f g hfg ↦
      subsingleton_linearMap_directSum (Subtype.coe_ne_coe.2 hfg) _ _).toEquiv, Nat.card_pi,
    finprod_eq_prod_of_mulSupport_subset _ (s := hΦ.toFinset) fun f hf ↦ ?_]
  · exact Finset.prod_coe_sort hΦ.toFinset fun f ↦ f.centralizerCount (Φ f)
  · by_contra hf'
    have := hsub f hf'
    exact hf ((MonicIrreducible.centralizerCount_def f _).trans Nat.card_unique)

/-- If `⨁ f, ⨁ m ∈ Φ f, K[X] ⧸ (f ^ m)` is finitely generated, all but finitely many of the
partitions `Φ f` are empty. -/
private theorem finite_setOf_fst_ne_zero {Φ : MonicIrreducible K → Σ m : ℕ, m.Partition}
    (h : Module.Finite K[X] (⨁ (f : MonicIrreducible K) (m : (Φ f).2.parts),
      K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)})) : {f | (Φ f).1 ≠ 0}.Finite := by
  classical
  refine (DirectSum.finite_setOf_nontrivial_of_finite _ h).subset fun f hf ↦ ?_
  obtain ⟨m, hm⟩ : ∃ m, m ∈ (Φ f).2.parts := Multiset.exists_mem_of_ne_zero fun h0 ↦
    hf (by rw [← (Φ f).2.parts_sum, h0, Multiset.sum_zero])
  let i : (Φ f).2.parts := (Φ f).2.parts.mkToType m ⟨0, Multiset.count_pos.2 hm⟩
  have : Nontrivial (K[X] ⧸ Ideal.span {f.val ^ (i : ℕ)}) := Ideal.Quotient.nontrivial_iff.2 <| by
    rw [Ne, Ideal.span_singleton_eq_top, isUnit_pow_iff ((Φ f).2.parts_pos hm).ne']
    exact f.property.2.not_isUnit
  exact (DirectSum.of_injective i).nontrivial

end TauCeti.Polynomial

open MulAction TauCeti.Polynomial

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Φ : MonicIrreducible K → Σ m : ℕ, m.Partition}

/-- **The order of the centralizer of an endomorphism.** If the `K[X]`-module defined by an
endomorphism `g` of a finite-dimensional space `V` is `⨁ f, ⨁ m ∈ Φ f, K[X] ⧸ (f ^ m)`, then
`∏ f, c_f(Φ f)` elements of `GL(V)` commute with `g`. The centralizer is written as the stabilizer
of `g` under conjugation. -/
theorem natCard_stabilizer_conjAct_eq_finprod (g : End K V)
    (e : AEval' g ≃ₗ[K[X]] ⨁ (f : MonicIrreducible K) (m : (Φ f).2.parts),
      K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)}) :
    Nat.card (stabilizer (ConjAct (End K V)ˣ) g) =
      ∏ᶠ f : MonicIrreducible K, f.centralizerCount (Φ f) := by
  rw [Nat.card_congr ((AEval'.stabilizerMulEquiv g).trans (LinearEquiv.autCongr e)).toEquiv]
  exact natCard_linearEquiv_directSum_eq_finprod_centralizerCount Φ
    (finite_setOf_fst_ne_zero (Module.Finite.equiv e))

/-- **The size of the conjugacy class of an endomorphism.** If the `K[X]`-module defined by an
endomorphism `g` of a finite-dimensional space `V` is `⨁ f, ⨁ m ∈ Φ f, K[X] ⧸ (f ^ m)`, then the
number of conjugates of `g` times `∏ f, c_f(Φ f)` is the order of `GL(V)`. -/
theorem natCard_orbit_conjAct_mul_finprod (g : End K V)
    (e : AEval' g ≃ₗ[K[X]] ⨁ (f : MonicIrreducible K) (m : (Φ f).2.parts),
      K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)}) :
    Nat.card (orbit (ConjAct (End K V)ˣ) g) *
        ∏ᶠ f : MonicIrreducible K, f.centralizerCount (Φ f) = Nat.card (End K V)ˣ := by
  rw [← natCard_stabilizer_conjAct_eq_finprod g e, Nat.card_coe_set_eq, ← index_stabilizer,
    mul_comm, Subgroup.card_mul_index, Nat.card_congr ConjAct.ofConjAct.toEquiv]

end Module.End

namespace Matrix

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
  {Φ : MonicIrreducible K → Σ m : ℕ, m.Partition}

/-- **The order of the centralizer of a matrix.** If the `K[X]`-module defined by a square matrix
`A` is `⨁ f, ⨁ m ∈ Φ f, K[X] ⧸ (f ^ m)`, then `∏ f, c_f(Φ f)` invertible matrices commute with
`A`. The centralizer is written as the stabilizer of `A` under conjugation. -/
theorem natCard_stabilizer_conjAct_eq_finprod (A : Matrix n n K)
    (e : AEval' (toLin' A) ≃ₗ[K[X]] ⨁ (f : MonicIrreducible K) (m : (Φ f).2.parts),
      K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)}) :
    Nat.card (stabilizer (ConjAct (GL n K)) A) =
      ∏ᶠ f : MonicIrreducible K, f.centralizerCount (Φ f) := by
  rw [← Module.End.natCard_stabilizer_conjAct_eq_finprod (toLin' A) e]
  refine Nat.card_congr <| (ConjAct.ofConjAct.toEquiv.trans <|
    (Units.mapEquiv (toLinAlgEquiv' (R := K) (n := n)).toMulEquiv).toEquiv.trans
      ConjAct.toConjAct.toEquiv).subtypeEquiv fun u ↦ ?_
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ConjAct.units_smul_eq_self_iff,
    ConjAct.units_smul_eq_self_iff]
  exact (commute_map_iff (toLinAlgEquiv' (R := K) (n := n)).injective).symm

/-- **The size of the conjugacy class of a matrix.** If the `K[X]`-module defined by a square
matrix `A` is `⨁ f, ⨁ m ∈ Φ f, K[X] ⧸ (f ^ m)`, then the number of matrices similar to `A` times
`∏ f, c_f(Φ f)` is the order of the general linear group. -/
theorem natCard_orbit_conjAct_mul_finprod (A : Matrix n n K)
    (e : AEval' (toLin' A) ≃ₗ[K[X]] ⨁ (f : MonicIrreducible K) (m : (Φ f).2.parts),
      K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)}) :
    Nat.card (orbit (ConjAct (GL n K)) A) *
        ∏ᶠ f : MonicIrreducible K, f.centralizerCount (Φ f) = Nat.card (GL n K) := by
  rw [← natCard_stabilizer_conjAct_eq_finprod A e, Nat.card_coe_set_eq, ← index_stabilizer,
    mul_comm, Subgroup.card_mul_index, Nat.card_congr ConjAct.ofConjAct.toEquiv]

end Matrix
