/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.TwistedCoxeterElement.Basic
public import TauCeti.NumberTheory.HeckeStacks.ADLV.FullSupport
public import TauCeti.NumberTheory.HeckeStacks.ADLV.GenericClass.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.CoxeterReduction
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation
import TauCeti.NumberTheory.HeckeStacks.ADLV.Levi.FiniteSupport
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.Isocrystal.DecentBasis.CoxeterElement
import TauCeti.RingTheory.Isocrystal.DecentBasis.GeneralLinearGroup
import TauCeti.RingTheory.LocalRing.DifferenceEquation
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.ResidueField

/-!
# Coxeter elements and nonemptiness for nonbasic classes, for `GL_n`

Let `L` be the fraction field of a complete discrete valuation ring `O` with algebraically closed
residue field of characteristic `p`, let `σ` be a lift of a nontrivial power of the Frobenius which
fixes a uniformizer `π`, and let `I` be the Iwahori subgroup of `GL_(n+1)(L)`, the matrices with
integral entries and integral inverse that are upper triangular modulo `π`. For `w` in the
Iwahori–Weyl group `ℤ ^ (n + 1) ⋊ S_(n+1)` let `X_w(b) = {g I | g⁻¹ b σ(g) ∈ I m_w I}`, where `m_w`
is the monomial lift of `w` for `π` (`TauCeti.GeneralLinear.iwahoriWeylLift`), so that `t_λ` lifts
to the diagonal matrix with entries `π ^ (-λ i)`.

Let `λ` be nonincreasing. This file proves two statements about the elements `a t_λ` with
`a ∈ S_(n+1)`, for arbitrary, not necessarily basic, `b`.

* If `c` is a Coxeter element, then `X_{c t_λ}(b)` is nonempty if and only if the Newton slopes of
  `b` are majorized by `-λ`. So every class which meets `GL_(n+1)(O) t_λ GL_(n+1)(O)` already meets
  `I c t_λ I`.
* Let `ν` be the decreasing vector of Newton slopes of `b`, and suppose that it lies strictly below
  the decreasing rearrangement of `-λ`: all partial sums except the total are strictly smaller. Then
  `X_{a t_λ}(b)` is nonempty if and only if `ν` and `-λ` have the same sum and `a` lies in no proper
  standard parabolic subgroup of `S_(n+1)`.

## The proof

For a Coxeter element `c` and every `ν` below `-λ` there is an explicit matrix `U M_c t_λ` with the
Newton slopes `ν`, where `U` is upper triangular with integral entries and unit diagonal entries
(`TauCeti.exists_blockTriangular_mul_permMatrix_mul_diagonal_hasNewtonSlopes`). It lies in
`I c t_λ I`, and the Newton slopes determine the `σ`-conjugacy class. If `ν` is strictly below
`-λ`, then `U` is diagonal modulo `π`, so `U M_c = M_c U'` with `U' ∈ I`. Conjugation by `t_λ` then
gives the element `t_λ M_c U'` of `I t_λ c I` with the same slopes. The Deligne–Lusztig reduction
method leads from `a t_λ` to `t_λ c`, for a Coxeter element `c`, if `a` has full support and `λ` is
not constant, and nonemptiness propagates backwards along the reduction path.

Conversely, a nonempty `X_{a t_λ}(b)` forces `ν` to be majorized by `-λ`, and the strict
inequalities exclude proper support
(`TauCeti.ADLV.eq_univ_of_affineDeligneLusztigPoints_nonempty_of_mem_parabolic`).

## Main results

* `TauCeti.ADLV.occurringClasses_iwahoriWeylLift_eq_of_isTwistedCoxeterElement`: the classes that
  occur for `c t_λ`.
* `TauCeti.ADLV.affineDeligneLusztigPoints_inl_mul_inr_nonempty_of_isTwistedCoxeterElement`:
  nonemptiness for `t_λ c`.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_of_prefixSum_lt`: the criterion for `a t_λ`
  and `b` strictly below `-λ`.
* `TauCeti.ADLV.occurringClasses_iwahoriWeylLift_eq_wittVector_of_isTwistedCoxeterElement`,
  `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_wittVector_of_prefixSum_lt`,
  `TauCeti.ADLV.occurringClasses_iwahoriWeylLift_eq_breve_of_isTwistedCoxeterElement` and
  `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_breve_of_prefixSum_lt`: the statements over
  the fraction field of the Witt vectors of an algebraically closed field, and over the completion
  `Breve E` of the maximal unramified extension of a nonarchimedean local field `E` of any
  characteristic.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, §11.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §6.
* U. Görtz, X. He and S. Nie, *P-alcoves and non-emptiness of affine Deligne–Lusztig varieties*,
  Ann. Sci. Éc. Norm. Supér. 48 (2015), 647–665, for the necessity of full support.
-/

public section

open Equiv hiding swap_mul_self
open DoubleCoset IsLocalRing _root_.Matrix MonoidHom SemidirectProduct TauCeti.GeneralLinear
open scoped Isocrystal MatrixGroups

namespace TauCeti.ADLV

universe v

/-- Let `ν` be nonincreasing, with the same sum as `-λ`, and with smaller partial sums. If `λ` is
nonincreasing and `a` has full support, then there is a reduction path from `a t_λ` to `t_λ c` for
a Coxeter element `c`. -/
private theorem exists_hasReductionPath_of_prefixSum_lt {n : ℕ}
    [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
    {ν : Fin (n + 1) → ℚ} (hν : Antitone ν) {lam : Fin (n + 1) → ℤ} (hlam : Antitone lam)
    (hlt : ∀ m, 0 < m → m < n + 1 → prefixSum m ν < prefixSum m fun i ↦ (-lam i.rev : ℚ))
    (hsum : ∑ i, ν i = -∑ i, (lam i : ℚ)) {a : Perm (Fin (n + 1))}
    (ha : ∀ J, a ∈ (permCoxeterSystem (n + 1)).parabolic J → J = Set.univ) :
    ∃ c m, (permCoxeterSystem (n + 1)).IsTwistedCoxeterElement 1 c ∧
      (MonoidHom.id _).HasReductionPath
        (fun w ↦ (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w))
        (fun k : Fin n ↦ inr (swap k.castSucc k.succ)) m
        (inr a * inl fun i ↦ .ofAdd (lam i)) ((inl fun i ↦ .ofAdd (lam i)) * inr c) := by
  by_cases hne : ∃ i j, lam i ≠ lam j
  · exact exists_hasReductionPath_isTwistedCoxeterElement hlam hne ha
  push Not at hne
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · have : Subsingleton (Fin (0 + 1)) := Fin.subsingleton_one
    obtain ⟨c, hc⟩ := (permCoxeterSystem 1).exists_isTwistedCoxeterElement 1
    refine ⟨c, 0, hc, ?_⟩
    rw [Subsingleton.elim a 1, Subsingleton.elim c 1, map_one, one_mul, mul_one]
    exact .refl _
  · -- a constant `λ` is excluded by the strict inequality for the first slope
    have h0 : ν 0 < -lam 0 := by
      simpa [prefixSum_one, hne _ 0] using hlt 1 one_pos (by omega)
    refine absurd hsum (ne_of_lt ?_)
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
      (hν (Fin.zero_le i)).trans_lt (hne 0 i ▸ h0)

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p f n : ℕ}
  [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} {π : O}
  {L : Type*} [Field L] [Algebra O L] [IsFractionRing O L] {σ : L →+* L}
  (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
  (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
  {b : GL (Fin (n + 1)) L} {u : Lˣ} (hu : (u : L) = algebraMap O L π)
  {ν : Fin (n + 1) → ℚ} {lam : Fin (n + 1) → ℤ} {a c : Perm (Fin (n + 1))}

/-- The Iwahori subgroup of `GL_(n+1)(L)`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap O L)) (iwahori (Fin (n + 1)) O)

/-- The lift of an element of the Iwahori–Weyl group. -/
local notation "m_" w:max => (iwahoriWeylLift u w : GL (Fin (n + 1)) L)

include hσ hf hφ hπ hφπ hu

/-- Let `c` be a Coxeter element and let `ν ≼ -λ`, where the entries of `-λ` are taken in the order
`-λ n, …, -λ 0`. The class with the Newton slopes `ν` contains `g m_w` for `w = c t_λ` and an
element `g` of the Iwahori subgroup. If the inequalities of the partial sums are strict, then the
conjugate of `g` by the permutation matrix of `c` also lies in the Iwahori subgroup. -/
private theorem exists_mem_iwahori_mk_mul_eq (hν : Antitone ν)
    (hb : (TwistedConjClasses.mk (GeneralLinearGroup.map σ) b).HasNewtonSlopes (u : L) ν)
    (h : Dominates ν fun i ↦ ((-lam i.rev : ℤ) : ℚ))
    (hc : (permCoxeterSystem (n + 1)).IsTwistedCoxeterElement 1 c) :
    ∃ g ∈ I, TwistedConjClasses.mk (GeneralLinearGroup.map σ)
        (g * m_(inr c * inl fun i ↦ .ofAdd (lam i))) = .mk _ b ∧
      ((∀ m, 0 < m → m < n + 1 → prefixSum m ν < prefixSum m fun i ↦ ((-lam i.rev : ℤ) : ℚ)) →
        (permutationGL c)⁻¹ * g * permutationGL c ∈ I) := by
  have hv := IsDiscreteValuationRing.valuation_map_eq_of_irreducible hσ
    (hφπ.symm ▸ hπ : Irreducible (φ π))
  have hvπ := IsDiscreteValuationRing.valuation_algebraMap_of_irreducible L hπ
  have hint := IsDiscreteValuationRing.integers_valuation_maximalIdeal (R := O) L
  rw [hu] at hb
  have hν := hb.isNewtonVector hv hvπ hν
  obtain ⟨U, hU, hUv, hUd, hUlt, hs⟩ :=
    exists_blockTriangular_mul_permMatrix_mul_diagonal_hasNewtonSlopes (σ := σ)
      (by simpa using hπ.ne_zero) (hvπ.trans_lt (by simp)) (by rw [hσ, hφπ]) hν
      (w := fun i ↦ -lam i) h hc
  have hdet : IsDedekindDomain.HeightOneSpectrum.valuation L
      (IsDiscreteValuationRing.maximalIdeal O) U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU, map_prod, Finset.prod_eq_one fun i _ ↦ hUd i]
  let g : GL (Fin (n + 1)) L := GeneralLinearGroup.mk'' U
    (isUnit_iff_ne_zero.2 fun h0 ↦ by simp [h0] at hdet)
  have hg : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) L) = U := GeneralLinearGroup.val_mk'' _ _
  refine ⟨g, hint.mem_map_iwahori_iff.2 ⟨fun i j ↦ hg ▸ hUv i j, fun i j hij ↦ ?_, hg ▸ hdet⟩,
    ?_, fun hst ↦ hint.mem_map_iwahori_iff.2 ?_⟩
  · rw [hg, hU hij]
    simp
  · have hmk (x : GL (Fin (n + 1)) L) := IsDiscreteValuationRing.newtonVectorEquiv_mk_eq_iff
      hσ hf hφ hπ hφπ (b := x) (ν := ⟨ν, hν⟩)
    rw [← Equiv.apply_eq_iff_eq (IsDiscreteValuationRing.newtonVectorEquiv hσ hf hφ hπ hφπ (n + 1)),
      (hmk b).2 (TwistedConjClasses.hasNewtonSlopes_mk.1 hb), hmk]
    convert hs using 2
    rw [Units.val_mul, hg, map_mul, iwahoriWeylLift_inr, iwahoriWeylLift_inl, mul_assoc]
    congr 1
    ext i j
    simp [hu, Units.val_zpow_eq_zpow_val]
  · simp only [coe_permutationGL_inv_mul_mul_permutationGL_apply, hg]
    refine ⟨fun _ _ ↦ hUv _ _, fun i j hij ↦ hUlt hst _ _ (c.injective.ne hij.ne'), ?_⟩
    rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj', hg, hdet]

/-- **The classes that occur for `c t_λ`, for a Coxeter element `c`.** Let `O` be a complete
discrete valuation ring with algebraically closed residue field of characteristic `p` and fraction
field `L`, let `φ` be an endomorphism of `O` that lifts the `p ^ f`-power map for some `f ≠ 0` and
fixes a uniformizer `π`, and let `σ` be its extension to `L`. Let `λ` be nonincreasing and let `c`
be a Coxeter element of `S_(n+1)`, a product of all adjacent transpositions in some order. The
classes `[b]` whose affine Deligne–Lusztig set for `c t_λ` at Iwahori level is nonempty are exactly
those whose Newton slopes are majorized by `-λ`. -/
theorem occurringClasses_iwahoriWeylLift_eq_of_isTwistedCoxeterElement (hlam : Antitone lam)
    (hc : (permCoxeterSystem (n + 1)).IsTwistedCoxeterElement 1 c) :
    occurringClasses (GeneralLinearGroup.map σ) I
        (m_(inr c * inl fun i ↦ .ofAdd (lam i))) =
      acceptableClasses σ (u : L) fun i ↦ -lam i := by
  have hv := IsDiscreteValuationRing.valuation_map_eq_of_irreducible hσ
    (hφπ.symm ▸ hπ : Irreducible (φ π))
  have hvπ := IsDiscreteValuationRing.valuation_algebraMap_of_irreducible L hπ
  refine subset_antisymm ?_ fun x hx ↦ ?_
  · refine (occurringClasses_iwahoriWeylLift_subset hσ hf hφ hπ hφπ hu _).trans_eq ?_
    rw [← acceptableClasses_comp_perm c⁻¹ (μ := fun i ↦ -lam i)]
    congr 1
    ext i
    simp
  · obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ x
    have hb := TwistedConjClasses.hasNewtonSlopes_mk.2
      ((IsDiscreteValuationRing.newtonVectorEquiv_mk_eq_iff hσ hf hφ hπ hφπ (b := b)).1 rfl)
    have hν := IsNewtonVector.antitone (Subtype.property
      (IsDiscreteValuationRing.newtonVectorEquiv hσ hf hφ hπ hφπ (n + 1) (.mk _ b)))
    have hrev : acceptableClasses σ (u : L) (fun i ↦ -lam i.rev) =
        acceptableClasses σ (u : L) fun i ↦ -lam i :=
      acceptableClasses_comp_perm (μ := fun i ↦ -lam i) Fin.revPerm
    rw [← hrev, hu,
      mem_acceptableClasses_iff_mem_admissibleNewtonVectors hv hvπ
        (fun i j hij ↦ neg_le_neg (hlam (Fin.rev_le_rev.2 hij))) hν hb,
      mem_admissibleNewtonVectors] at hx
    obtain ⟨g, hg, hgb, -⟩ := exists_mem_iwahori_mk_mul_eq hσ hf hφ hπ hφπ hu hν (hu ▸ hb) hx.2 hc
    exact mem_occurringClasses_iff.2
      ⟨_, mem_doubleCoset.2 ⟨g, hg, 1, one_mem _, (mul_one _).symm⟩, hgb⟩

/-- **Nonemptiness for `t_λ c`, for a Coxeter element `c`.** Let `O`, `L`, `φ`, `σ` and `π` be as in
`TauCeti.ADLV.occurringClasses_iwahoriWeylLift_eq_of_isTwistedCoxeterElement`, let `c` be a product
of all adjacent transpositions in some order, and let `ν` be the decreasing vector of Newton slopes
of `b`. Suppose that `ν` and `-λ` have the same sum, and that for `0 < m < n + 1` the sum of the
first `m` entries of `ν` is less than that of the last `m` entries of `-λ`. Then the affine
Deligne–Lusztig set of `b` and `t_λ c` at Iwahori level is nonempty. Here `λ` need not be
nonincreasing. -/
theorem affineDeligneLusztigPoints_inl_mul_inr_nonempty_of_isTwistedCoxeterElement
    (hν : Antitone ν)
    (hb : (TwistedConjClasses.mk (GeneralLinearGroup.map σ) b).HasNewtonSlopes (u : L) ν)
    (hsum : ∑ i, ν i = -∑ i, (lam i : ℚ))
    (hlt : ∀ m, 0 < m → m < n + 1 → prefixSum m ν < prefixSum m fun i ↦ (-lam i.rev : ℚ))
    (hc : (permCoxeterSystem (n + 1)).IsTwistedCoxeterElement 1 c) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b
      (m_((inl fun i ↦ .ofAdd (lam i)) * inr c))).Nonempty := by
  simp only [← Int.cast_neg] at hlt
  have hdom : Dominates ν fun i ↦ ((-lam i.rev : ℤ) : ℚ) := by
    have hsum' : ∑ i : Fin (n + 1), ((-lam i.rev : ℤ) : ℚ) = ∑ i, ν i := by
      rw [hsum, ← Finset.sum_neg_distrib, ← Equiv.sum_comp Fin.revPerm]
      simp
    refine dominates_iff_forall_prefixSum_le.2 ⟨hsum', fun m ↦ ?_⟩
    obtain rfl | hm := Nat.eq_zero_or_pos m
    · simp
    · obtain hmn | hmn := lt_or_ge m (n + 1)
      · exact (hlt m hm hmn).le
      · rw [prefixSum_of_le hmn, prefixSum_of_le hmn, hsum']
  obtain ⟨g, -, hgb, hg⟩ := exists_mem_iwahori_mk_mul_eq hσ hf hφ hπ hφπ hu hν hb hdom hc
  rw [← mk_mem_occurringClasses_iff, ← hgb]
  refine mem_occurringClasses_iff.2 ⟨_, mem_doubleCoset.2 ⟨1, one_mem _, _, hg hlt, rfl⟩, ?_⟩
  -- conjugate by the diagonal matrix, which `σ` fixes
  have hfix := map_iwahoriWeylLift_of_apply_eq (ι := Fin (n + 1)) (f := σ) (u := u)
    (by rw [hu, hσ, hφπ])
  rw [← TwistedConjClasses.mk_inv_mul_mul (σ := GeneralLinearGroup.map σ)
    (m_(inl fun i ↦ .ofAdd (lam i))), hfix, map_mul,
    map_mul, iwahoriWeylLift_inr]
  congr 1
  group

/-- **The nonemptiness criterion for `a t_λ` and `b` strictly below `-λ`.** Let `O` be a complete
discrete valuation ring with algebraically closed residue field of characteristic `p` and fraction
field `L`, let `φ` be an endomorphism of `O` that lifts the `p ^ f`-power map for some `f ≠ 0` and
fixes a uniformizer `π`, and let `σ` be its extension to `L`. Let `λ` be nonincreasing, let `a` be a
permutation, and let `ν` be the decreasing vector of Newton slopes of `b`. Suppose that for
`0 < m < n + 1` the sum of the `m` greatest entries of `ν` is less than the sum of the `m` greatest
entries of `-λ`. Then the affine Deligne–Lusztig set of `b` and `a t_λ` at Iwahori level is nonempty
if and only if `ν` and `-λ` have the same sum and `a` lies in no proper standard parabolic
subgroup. -/
theorem affineDeligneLusztigPoints_nonempty_iff_of_prefixSum_lt (hν : Antitone ν)
    (hb : (TwistedConjClasses.mk (GeneralLinearGroup.map σ) b).HasNewtonSlopes (u : L) ν)
    (hlam : Antitone lam)
    (hlt : ∀ m, 0 < m → m < n + 1 → prefixSum m ν < prefixSum m fun i ↦ (-lam i.rev : ℚ)) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b
      (m_(inr a * inl fun i ↦ .ofAdd (lam i)))).Nonempty ↔
      ∑ i, ν i = -∑ i, (lam i : ℚ) ∧
        ∀ J, a ∈ (permCoxeterSystem (n + 1)).parabolic J → J = Set.univ := by
  classical
  have hσu : σ u = u := by rw [hu, hσ, hφπ]
  refine ⟨fun h ↦ ⟨?_, fun J hJ ↦ ?_⟩, fun ⟨hsum, ha⟩ ↦ ?_⟩
  · have hv := IsDiscreteValuationRing.valuation_map_eq_of_irreducible hσ
      (hφπ.symm ▸ hπ : Irreducible (φ π))
    have hvu := IsDiscreteValuationRing.valuation_algebraMap_of_irreducible L hπ
    rw [← hu] at hvu
    have hsum := ((mem_acceptableClasses_iff_majorizes hv (by simp [hvu]) hb).1
      (occurringClasses_iwahoriWeylLift_subset hσ hf hφ hπ hφπ hu _
        (mk_mem_occurringClasses_iff.2 h))).sum
    rw [hsum, ← Finset.sum_neg_distrib]
    simpa using Equiv.sum_comp a⁻¹ fun i ↦ (-lam i : ℚ)
  · exact eq_univ_of_affineDeligneLusztigPoints_nonempty_of_mem_parabolic hσ hf hφ hπ hφπ hu hb hν
      (x := a) (y := 1) hlam (fun i j hij h ↦ absurd hij (by simpa using h.not_gt))
      (fun i _ ↦ hlt _ (by omega) (by omega))
      (by rwa [map_one, mul_one]) (by rwa [one_mul])
  · obtain ⟨c, m, hc, hpath⟩ := exists_hasReductionPath_of_prefixSum_lt.{0} hν hlam hlt hsum ha
    exact affineDeligneLusztigPoints_iwahoriWeylLift_nonempty_of_hasReductionPath
      (map_map_algebraMap_iwahori_of_surjective hσ
        (IsLocalRing.surjective_of_residue_eq_pow hφ hπ.maximalIdeal_eq hφπ))
      ((mem_maximalIdeal π).2 hπ.not_isUnit) hu hσu hpath
      (affineDeligneLusztigPoints_inl_mul_inr_nonempty_of_isTwistedCoxeterElement
        hσ hf hφ hπ hφπ hu hν hb hsum hlt hc)

end DiscreteValuationRing

section WittVector

variable {p n : ℕ} [Fact p.Prime] {k : Type*} [Field k] [IsAlgClosed k] [CharP k p]
  {b : GL (Fin (n + 1)) K(p, k)} {u : K(p, k)ˣ} {lam : Fin (n + 1) → ℤ} {a c : Perm (Fin (n + 1))}

/-- The image of the Iwahori subgroup of `GL_(n+1)(W(k))` in `GL_(n+1)(K(p, k))`. -/
local notation "I" => Subgroup.map
  (GeneralLinearGroup.map (algebraMap (_root_.WittVector p k) K(p, k)))
  (iwahori (Fin (n + 1)) (_root_.WittVector p k))

/-- **The classes that occur for `c t_λ`, over the Witt vectors** of an algebraically closed field
of characteristic `p`. Let `λ` be nonincreasing and let `c` be a product of all adjacent
transpositions of `S_(n+1)` in some order, lifted for the uniformizer `p`. The classes `[b]` whose
affine Deligne–Lusztig set for `c t_λ` at Iwahori level is nonempty are exactly those whose Newton
slopes are majorized by `-λ`. -/
theorem occurringClasses_iwahoriWeylLift_eq_wittVector_of_isTwistedCoxeterElement
    (hu : (u : K(p, k)) = p) (hlam : Antitone lam)
    (hc : (permCoxeterSystem (n + 1)).IsTwistedCoxeterElement 1 c) :
    occurringClasses (GeneralLinearGroup.map φ(p, k)) I
        (iwahoriWeylLift u (inr c * inl fun i ↦ .ofAdd (lam i))) =
      acceptableClasses φ(p, k) (p : K(p, k)) fun i ↦ -lam i :=
  hu ▸ occurringClasses_iwahoriWeylLift_eq_of_isTwistedCoxeterElement (O := _root_.WittVector p k)
    (φ := _root_.WittVector.frobenius) (f := 1)
    (_root_.WittVector.FractionRing.frobenius_algebraMap p k) one_ne_zero
    (fun x ↦ by rw [_root_.WittVector.residue_frobenius, pow_one])
    (_root_.WittVector.irreducible p) (map_natCast _ p) (by rw [hu, map_natCast]) hlam hc

/-- **The nonemptiness criterion for `a t_λ` and `b` strictly below `-λ`, over the Witt vectors** of
an algebraically closed field of characteristic `p`. Let `λ` be nonincreasing, let `a` be a
permutation, and let `ν` be the decreasing vector of Newton slopes of `b` with respect to `p`.
Suppose that for `0 < m < n + 1` the sum of the `m` greatest entries of `ν` is less than the sum of
the `m` greatest entries of `-λ`. Then the affine Deligne–Lusztig set of `b` and `a t_λ` at Iwahori
level, with `a t_λ` lifted for `p`, is nonempty if and only if `ν` and `-λ` have the same sum and
`a` lies in no proper standard parabolic subgroup. -/
theorem affineDeligneLusztigPoints_nonempty_iff_wittVector_of_prefixSum_lt
    (hu : (u : K(p, k)) = p) {ν : Fin (n + 1) → ℚ} (hν : Antitone ν)
    (hb : (TwistedConjClasses.mk (GeneralLinearGroup.map φ(p, k)) b).HasNewtonSlopes
      (p : K(p, k)) ν)
    (hlam : Antitone lam)
    (hlt : ∀ m, 0 < m → m < n + 1 → prefixSum m ν < prefixSum m fun i ↦ (-lam i.rev : ℚ)) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map φ(p, k)) I b
      (iwahoriWeylLift u (inr a * inl fun i ↦ .ofAdd (lam i)))).Nonempty ↔
      ∑ i, ν i = -∑ i, (lam i : ℚ) ∧
        ∀ J, a ∈ (permCoxeterSystem (n + 1)).parabolic J → J = Set.univ :=
  affineDeligneLusztigPoints_nonempty_iff_of_prefixSum_lt (O := _root_.WittVector p k)
    (φ := _root_.WittVector.frobenius) (f := 1)
    (_root_.WittVector.FractionRing.frobenius_algebraMap p k) one_ne_zero
    (fun x ↦ by rw [_root_.WittVector.residue_frobenius, pow_one])
    (_root_.WittVector.irreducible p) (map_natCast _ p) (by rw [hu, map_natCast]) hν (hu ▸ hb) hlam
    hlt

end WittVector

section LocalField

open MaxUnramifiedCompletion _root_.ValuativeRel

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {π : 𝒪[E]} {n : ℕ} {b : GL (Fin (n + 1)) (Breve E)}
  {u : (Breve E)ˣ} {lam : Fin (n + 1) → ℤ} {a c : Perm (Fin (n + 1))}

/-- The image of the Iwahori subgroup of `GL_(n+1)(𝒪[Breve E])` in `GL_(n+1)(Breve E)`. -/
local notation "I" => Subgroup.map (GeneralLinearGroup.map (algebraMap 𝒪[Breve E] (Breve E)))
  (iwahori (Fin (n + 1)) 𝒪[Breve E])

/-- **The classes that occur for `c t_λ`, over `Breve E`**, for the arithmetic Frobenius and a
uniformizer `π` of the nonarchimedean local field `E`. Let `λ` be nonincreasing and let `c` be a
product of all adjacent transpositions of `S_(n+1)` in some order, lifted for `π`. The classes `[b]`
whose affine Deligne–Lusztig set for `c t_λ` at Iwahori level is nonempty are exactly those whose
Newton slopes are majorized by `-λ`. -/
theorem occurringClasses_iwahoriWeylLift_eq_breve_of_isTwistedCoxeterElement (hπ : Irreducible π)
    (hu : (u : Breve E) = algebraMap E (Breve E) π) (hlam : Antitone lam)
    (hc : (permCoxeterSystem (n + 1)).IsTwistedCoxeterElement 1 c) :
    occurringClasses (GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E)) I
        (iwahoriWeylLift u (inr c * inl fun i ↦ .ofAdd (lam i))) =
      acceptableClasses (frobenius E : Breve E →+* Breve E) (algebraMap E (Breve E) π)
        fun i ↦ -lam i := by
  refine of_integer_breve (E := E) fun hσ hf hφ h ↦ ?_
  obtain ⟨ϖ, hϖ, hφϖ, hϖπ⟩ := h hπ
  rw [← hu]
  exact occurringClasses_iwahoriWeylLift_eq_of_isTwistedCoxeterElement hσ hf hφ hϖ hφϖ
    (hu.trans hϖπ.symm) hlam hc

/-- **The nonemptiness criterion for `a t_λ` and `b` strictly below `-λ`, over `Breve E`**, for the
arithmetic Frobenius and a uniformizer `π` of the nonarchimedean local field `E`. Let `λ` be
nonincreasing, let `a` be a permutation, and let `ν` be the decreasing vector of Newton slopes of
`b` with respect to `π`. Suppose that for `0 < m < n + 1` the sum of the `m` greatest entries of `ν`
is less than the sum of the `m` greatest entries of `-λ`. Then the affine Deligne–Lusztig set of `b`
and `a t_λ` at Iwahori level, with `a t_λ` lifted for `π`, is nonempty if and only if `ν` and `-λ`
have the same sum and `a` lies in no proper standard parabolic subgroup. -/
theorem affineDeligneLusztigPoints_nonempty_iff_breve_of_prefixSum_lt (hπ : Irreducible π)
    (hu : (u : Breve E) = algebraMap E (Breve E) π) {ν : Fin (n + 1) → ℚ} (hν : Antitone ν)
    (hb : (TwistedConjClasses.mk (GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E))
      b).HasNewtonSlopes (algebraMap E (Breve E) π) ν)
    (hlam : Antitone lam)
    (hlt : ∀ m, 0 < m → m < n + 1 → prefixSum m ν < prefixSum m fun i ↦ (-lam i.rev : ℚ)) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E)) I b
      (iwahoriWeylLift u (inr a * inl fun i ↦ .ofAdd (lam i)))).Nonempty ↔
      ∑ i, ν i = -∑ i, (lam i : ℚ) ∧
        ∀ J, a ∈ (permCoxeterSystem (n + 1)).parabolic J → J = Set.univ := by
  refine of_integer_breve (E := E) fun hσ hf hφ h ↦ ?_
  obtain ⟨ϖ, hϖ, hφϖ, hϖπ⟩ := h hπ
  exact affineDeligneLusztigPoints_nonempty_iff_of_prefixSum_lt hσ hf hφ hϖ hφϖ
    (hu.trans hϖπ.symm) hν (hu ▸ hb) hlam hlt

end LocalField

end TauCeti.ADLV
