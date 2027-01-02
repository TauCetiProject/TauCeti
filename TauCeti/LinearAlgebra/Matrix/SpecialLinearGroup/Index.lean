/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.GroupTheory.Index.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.Relative
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Data.Nat.GCD
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# Finite-index subgroups of special linear groups

Over a field `K` of characteristic `p`, every proper subgroup of finite index in `SL(ι, K)` or in
`PSL(ι, K)` has index at least `p`. In particular, for every prime `p`, every proper subgroup of
`SL(2, 𝔽_p)` or of `PSL(2, 𝔽_p)` has index at least `p`, so the smallest index of a proper
subgroup tends to infinity with `p`. The bound is attained at `p = 2` and `p = 3`, and a Borel
subgroup of `SL(2, 𝔽_p)` has index `p + 1`.

The proof needs no classification of subgroups. Elementary transvections generate `SL(ι, K)`
(`Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field`), and in
characteristic `p` each of them has `p`-th power `1`. A subgroup of index `d < p` contains every
element whose `p`-th power is `1`, since some power `g ^ n` with `0 < n ≤ d` lies in it and `n` is
prime to `p`. The bound for `PSL(ι, K)` follows by pulling a subgroup back to `SL(ι, K)` with
`Subgroup.liftSL`, which does not change its index.

Lower bounds of this kind on the index of a proper subgroup of the finite image of a monodromy
representation are what turn lower bounds on the gonality of modular curves into the statement
that the mod `p` monodromy of a nonisotrivial elliptic curve over a function field of bounded
gonality is all of `SL(2, 𝔽_p)` for large `p`.

Over an arbitrary commutative ring `A`, a finite-index subgroup `H` of `SL(ι, A)` contains, for
every root `(i, j)`, the normal closure of the transvections `e_ij(t)` with `t` in the ideal `m A`
for some integer `m ≠ 0`. The transvection parameters lying in the normal core `N` of `H` form a
subgroup of finite index `m` of the additive group of `A`, so `e_ij(m a) ∈ N` for every `a`, and
`N`, being normal, contains the normal closure of these transvections. This is the general-rank
form of Serre's proof of [Serre 1970, §1.4, Proposition 1], stated there for `SL₂`.

If `ι` has at least three elements, more is true. The `t ∈ A` such that `e_ij(t) ∈ N` for all roots
`(i, j)` form an ideal `I`, because `e_ij(b t) = ⁅e_ik(b), e_kj(t)⁆` for a third index `k`. It has
finite index in `A`, and `H` contains the whole relative elementary subgroup `E(A, I)`, the normal
closure in `E(A)` of all the `e_ij(t)` with `t ∈ I`. This is the first step of the solution of the
congruence subgroup problem by Bass, Milnor and Serre.

## Main results

* `Subgroup.le_index_matrixSpecialLinearGroup`: a proper finite-index subgroup of `SL(ι, K)` has
  index at least the characteristic `p` of `K`.
* `Subgroup.le_index_projectiveSpecialLinearGroup`: the same bound in `PSL(ι, K)`.
* `Subgroup.exists_normalClosure_transvection_span_le`: a finite-index subgroup of `SL(ι, A)`
  contains the normal closure of the transvections `e_ij(t)`, `t ∈ m A`, for some integer
  `m ≠ 0`.
* `Subgroup.exists_comap_toGL_relativeElementarySubgroupGL_le`: if `ι` has at least three elements,
  a finite-index subgroup of `SL(ι, A)` contains the relative elementary subgroup `E(A, I)` of an
  ideal `I` with `A ⧸ I` finite. If `A` is infinite, then `I ≠ 0`
  (`Subgroup.exists_ne_bot_comap_toGL_relativeElementarySubgroupGL_le`).

## References

* B. Bakker and J. Tsimerman, *p-torsion monodromy representations of elliptic curves over
  geometric function fields*, Ann. of Math. 184 (2016), 709–744, remark after Theorem 2.
* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, Corollary 4.3.
* J.-P. Serre, *Le problème des groupes de congruence pour SL2*, Ann. of Math. (2) 92 (1970),
  489–527, §1.4, Proposition 1.
-/

public section

open Matrix TauCeti

namespace Subgroup

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {p : ℕ} [CharP K p]

/-- Over a field of characteristic `p`, every proper subgroup of finite index in `SL(ι, K)` has
index at least `p`. For `K = ZMod p` the finite-index hypothesis holds automatically. -/
theorem le_index_matrixSpecialLinearGroup {H : Subgroup (SpecialLinearGroup ι K)} [H.FiniteIndex]
    (hH : H ≠ ⊤) : p ≤ H.index := by
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · refine le_index_of_closure_eq_top
      (SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field (ι := ι) (K := K))
      hp ?_ hH
    rintro _ ⟨⟨i, j, hij, c⟩, rfl⟩
    simp [TransvectionStruct.toSpecialLinearGroup_mk, SpecialLinearGroup.transvection_coeff_zero]
  · exact Nat.zero_le _

/-- Over a field of characteristic `p`, every proper subgroup of finite index in `PSL(ι, K)` has
index at least `p`. For `K = ZMod p` the finite-index hypothesis holds automatically. -/
theorem le_index_projectiveSpecialLinearGroup
    {H : Subgroup (ProjectiveSpecialLinearGroup ι K)} [H.FiniteIndex] (hH : H ≠ ⊤) :
    p ≤ H.index := by
  rw [← H.index_liftSL]
  exact le_index_matrixSpecialLinearGroup fun h ↦ hH (liftSL_injective (h.trans liftSL_top.symm))

end Subgroup

namespace Subgroup

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A]

/-- A finite-index subgroup of `SL(ι, A)` contains, for some integer `m ≠ 0`, the normal closure
of the transvections `e_ij(t)` with `t` in the ideal `m A`. This is the general-rank form of
Serre's argument for [Serre 1970, §1.4, Proposition 1]. -/
theorem exists_normalClosure_transvection_span_le (H : Subgroup (SpecialLinearGroup ι A))
    [H.FiniteIndex] {i j : ι} (hij : i ≠ j) :
    ∃ m : ℕ, m ≠ 0 ∧
      normalClosure (SpecialLinearGroup.transvection hij '' (Ideal.span {(m : A)} : Set A)) ≤
        H := by
  -- the transvection parameters lying in the normal core form a finite-index subgroup of `A`
  set K := H.normalCore.comap (SpecialLinearGroup.transvectionHom hij)
  refine ⟨K.index, FiniteIndex.index_ne_zero, (normalClosure_le_normal ?_).trans H.normalCore_le⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 ht
  simpa [nsmul_eq_mul, mul_comm] using mem_comap.1 (K.pow_index_mem (Multiplicative.ofAdd a))

/-- If `p` is invertible in `A`, the transvection level for any pair of distinct indices
can be chosen positive and coprime to `p`. -/
theorem exists_normalClosure_transvection_span_le_of_isUnit_natCast
    (H : Subgroup (SpecialLinearGroup ι A)) [H.FiniteIndex] {i j : ι} (hij : i ≠ j)
    {p : ℕ} (hu : IsUnit (p : A)) :
    ∃ m : ℕ, 0 < m ∧ m.Coprime p ∧
      normalClosure (SpecialLinearGroup.transvection hij '' (Ideal.span {(m : A)} : Set A)) ≤
        H := by
  obtain ⟨n, hn, hH⟩ := H.exists_normalClosure_transvection_span_le hij
  obtain ⟨a, m, rfl, ha, hm⟩ := Nat.exists_eq_mul_dvd_pow_coprime hn p
  have hau : IsUnit (a : A) := isUnit_of_dvd_unit (Nat.cast_dvd_cast ha)
    (by rw [Nat.cast_pow]; exact hu.pow _)
  refine ⟨m, Nat.pos_of_ne_zero (right_ne_zero_of_mul hn), hm, ?_⟩
  rwa [Nat.cast_mul, Ideal.span_singleton_mul_left_unit hau] at hH

/-- **Finite-index subgroups contain relative elementary subgroups.** Let `A` be a commutative ring
and let `ι` have at least three elements. Every finite-index subgroup of `SL(ι, A)` contains the
relative elementary subgroup `E(A, I)` of some ideal `I` with `A ⧸ I` finite. -/
theorem exists_comap_toGL_relativeElementarySubgroupGL_le (hι : 3 ≤ Fintype.card ι)
    (H : Subgroup (SpecialLinearGroup ι A)) [H.FiniteIndex] :
    ∃ I : Ideal A, Finite (A ⧸ I) ∧
      (relativeElementarySubgroupGL ι I.toTwoSided).comap SpecialLinearGroup.toGL ≤ H := by
  let N := H.normalCore
  -- the common parameters of the transvections in `N`, a finite-index subgroup of `A`
  let P : AddSubgroup A := ⨅ p : {p : ι × ι // p.1 ≠ p.2},
    N.toAddSubgroup.comap (SpecialLinearGroup.transvectionHom p.property).toAdditiveRight
  have hP {t : A} : t ∈ P ↔
      ∀ (i j : ι) (hij : i ≠ j), SpecialLinearGroup.transvection hij t ∈ N := by
    simp [P, AddSubgroup.mem_iInf]
  -- they form an ideal, by the commutator formula with a third index
  let I : Ideal A :=
    { P with
      smul_mem' b t ht := by
        refine hP.2 fun i j hij ↦ ?_
        obtain ⟨k, hki, hkj⟩ := Cardinal.exists_ne_ne_of_three_le (by simpa using hι) i j
        rw [smul_eq_mul, ← SpecialLinearGroup.commutatorElement_transvection hki.symm hkj hij]
        exact commutator_le_right ⊤ N (commutator_mem_commutator (mem_top _) (hP.1 ht k j hkj)) }
  -- by construction, `I` has the elements of `P`
  have hI : I.toAddSubgroup = P := AddSubgroup.ext fun _ ↦ Iff.rfl
  refine ⟨I, ?_, fun g hg ↦ H.normalCore_le ?_⟩
  · have : N.toAddSubgroup.FiniteIndex := finiteIndex_toAddSubgroup_iff.2 inferInstance
    have : I.toAddSubgroup.FiniteIndex :=
      hI ▸ AddSubgroup.finiteIndex_iInf fun _ ↦ inferInstance
    exact I.toAddSubgroup.finite_quotient_of_finiteIndex
  · -- elementary matrices have determinant one, so they normalize the image of `N`
    have h : relativeElementarySubgroupGL ι I.toTwoSided ≤ N.map SpecialLinearGroup.toGL := by
      refine relativeElementarySubgroupGL_le_iff.2 fun e he i j hij x hx ↦ ?_
      obtain ⟨e, rfl⟩ : e ∈ (SpecialLinearGroup.toGL (n := ι) (R := A)).range :=
        SpecialLinearGroup.range_toGL_eq_ker_det (n := ι) (R := A) ▸
          elementarySubgroup_le_ker_det he
      rw [← toGL_transvection_eq_transvectionUnit, ← map_mul, ← map_inv, ← map_mul]
      exact mem_map_of_mem _ (H.normalCore_normal.conj_mem _
        (hP.1 (hI ▸ I.mem_toAddSubgroup.2 (Ideal.mem_toTwoSided.1 hx)) i j hij) e)
    exact (mem_map_iff_mem SpecialLinearGroup.toGL_injective).1 (h hg)

/-- Let `A` be an infinite commutative ring and let `ι` have at least three elements. Every
finite-index subgroup of `SL(ι, A)` contains the relative elementary subgroup `E(A, I)` of some
nonzero ideal `I`. -/
theorem exists_ne_bot_comap_toGL_relativeElementarySubgroupGL_le [Infinite A]
    (hι : 3 ≤ Fintype.card ι) (H : Subgroup (SpecialLinearGroup ι A)) [H.FiniteIndex] :
    ∃ I : Ideal A, I ≠ ⊥ ∧
      (relativeElementarySubgroupGL ι I.toTwoSided).comap SpecialLinearGroup.toGL ≤ H := by
  obtain ⟨I, hI, hIH⟩ := H.exists_comap_toGL_relativeElementarySubgroupGL_le hι
  refine ⟨I, ?_, hIH⟩
  rintro rfl
  exact not_finite_iff_infinite.2 ‹_› (.of_equiv _ (RingEquiv.quotientBot A).toEquiv)

end Subgroup
