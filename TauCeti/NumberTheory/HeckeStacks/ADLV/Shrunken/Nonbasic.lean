/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeStacks.ADLV.DoubleFlat.GeneralLinear
public import TauCeti.NumberTheory.HeckeStacks.ADLV.FullSupport
import TauCeti.NumberTheory.HeckeStacks.ADLV.CoxeterElement
import TauCeti.NumberTheory.HeckeStacks.ADLV.KottwitzObstruction
import TauCeti.NumberTheory.HeckeStacks.ADLV.Levi.FiniteSupport
import TauCeti.NumberTheory.HeckeStacks.ADLV.Shrunken.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.LocalRing.DifferenceEquation
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.ResidueField

/-!
# Nonemptiness in the shrunken Weyl chambers for nonbasic classes, for `GL_n`

Let `L` be the fraction field of a complete discrete valuation ring `O` with algebraically closed
residue field of characteristic `p`, let `σ` be a lift of a nontrivial power of the Frobenius which
fixes a uniformizer `π`, and let `I` be the Iwahori subgroup of `GL_(n+1)(L)`, the matrices with
integral entries and integral inverse that are upper triangular modulo `π`. For `w` in the
Iwahori–Weyl group `ℤ ^ (n + 1) ⋊ S_(n+1)` let `X_w(b) = {g I | g⁻¹ b σ(g) ∈ I m_w I}`, where `m_w`
is the monomial lift of `w` for `π` (`TauCeti.GeneralLinear.iwahoriWeylLift`), so that `t_λ` lifts
to the diagonal matrix with entries `π ^ (-λ i)`.

Let `w = x t_λ y` be shrunken in dominant normal form: `λ` is nonincreasing, `λ i ≠ λ j` for every
inversion `(i, j)` of `y⁻¹`, and for all `i < j` with `x i < x j` the difference `λ i - λ j` is at
least `1`, and at least `2` if `(i, j)` is an inversion of `y⁻¹`. Let `λ_w^♭♭` be its double-flat
vector (`TauCeti.GeneralLinear.doubleFlatVector`), which is nonincreasing and dominated by `λ`. Let
`b ∈ GL_(n+1)(L)` be an element, not necessarily basic, whose decreasing vector `ν` of Newton slopes
lies strictly below the decreasing rearrangement of `-λ_w^♭♭`: all partial sums except the total are
strictly smaller. This file proves that `X_w(b)` is nonempty if and only if `ν` and `-λ` have the
same sum and `y x` lies in no proper standard parabolic subgroup of `S_(n+1)`.

This is the case of `GL_(n+1)` of a theorem of He, for classes `b` with strict inequalities. He
assumes strict inequalities only between `ν` and `-λ`, and `ν ≤ -λ_w^♭♭`. The strict inequalities
for `λ_w^♭♭` hold for large `λ`, by
`TauCeti.GeneralLinear.prefixSum_lt_prefixSum_neg_doubleFlatVector_rev`. For basic `b` no condition
on `λ_w^♭♭` is necessary, by
`TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_of_shrunken_of_isBasic`.

## The proof

If `X_w(b)` is nonempty, then the sums agree, and since `ν` lies strictly below `-λ`, the
permutation `y x` has full support. Conversely, `X_w(b)` is nonempty if `X_{c t_γ}(b)` is nonempty,
for a permutation `c` whose support contains that of `y x` and a nonincreasing vector `γ`
(`TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_of_shrunken_of_nonempty`). The vector `γ`
dominates `λ_w^♭♭`, so `ν` also lies strictly below `-γ`, and then `X_{c t_γ}(b)` is nonempty by
`TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_of_prefixSum_lt`.

## Main results

* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_of_shrunken_of_prefixSum_lt`: the criterion.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_wittVector_of_shrunken_of_prefixSum_lt` and
  `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_breve_of_shrunken_of_prefixSum_lt`: the
  criterion over the fraction field of the Witt vectors of an algebraically closed field, and over
  the completion `Breve E` of the maximal unramified extension of a nonarchimedean local field `E`
  of any characteristic.

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, Theorem 6.1.
-/

public section

open Equiv hiding swap_mul_self
open IsLocalRing _root_.Matrix MonoidHom SemidirectProduct TauCeti.GeneralLinear
open scoped Isocrystal MatrixGroups

namespace TauCeti.ADLV

variable {n : ℕ} {x y : Perm (Fin (n + 1))} {lam : Fin (n + 1) → ℤ} {ν : Fin (n + 1) → ℚ}

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p f : ℕ}
  [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} {π : O}
  {L : Type*} [Field L] [Algebra O L] [IsFractionRing O L] {σ : L →+* L}
  {b : GL (Fin (n + 1)) L} {u : Lˣ}

/-- **The nonemptiness criterion in the shrunken Weyl chambers, for nonbasic classes.** Let `O` be a
complete discrete valuation ring with algebraically closed residue field of characteristic `p` and
fraction field `L`, let `φ` be an endomorphism of `O` that lifts the `p ^ f`-power map for some
`f ≠ 0` and fixes a uniformizer `π`, and let `σ` be its extension to `L`. Let `w = x t_λ y` be
shrunken in dominant normal form: `λ` is nonincreasing, not constant on the inversions of `y⁻¹`, and
for all `i < j` with `x i < x j` the difference `λ i - λ j` is at least `1`, and at least `2` if
`(i, j)` is an inversion of `y⁻¹`. Let `ν` be the decreasing vector of Newton slopes of `b`. Suppose
that for `0 < m < n + 1` the sum of the `m` greatest entries of `ν` is less than the sum of the `m`
greatest entries of `-λ_w^♭♭`, for the double-flat vector
`λ_w^♭♭ = TauCeti.GeneralLinear.doubleFlatVector y λ`. Then the affine Deligne–Lusztig set of `b`
and `w` at Iwahori level is nonempty if and only if `ν` and `-λ` have the same sum and `y x` lies in
no proper standard parabolic subgroup. -/
theorem affineDeligneLusztigPoints_nonempty_iff_of_shrunken_of_prefixSum_lt
    (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
    (hu : (u : L) = algebraMap O L π) (hν : Antitone ν)
    (hb : (TwistedConjClasses.mk (GeneralLinearGroup.map σ) b).HasNewtonSlopes (u : L) ν)
    (hlam : Antitone lam) (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → lam i ≠ lam j)
    (hx : ∀ i j, i < j → x i < x j → (if y⁻¹ j < y⁻¹ i then 2 else 1) ≤ lam i - lam j)
    (hlt : ∀ m, 0 < m → m < n + 1 →
      prefixSum m ν < prefixSum m fun i ↦ (-doubleFlatVector y lam i.rev : ℚ)) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map σ)
      ((iwahori (Fin (n + 1)) O).map (GeneralLinearGroup.map (algebraMap O L))) b
      (iwahoriWeylLift u (inr x * inl (fun i ↦ .ofAdd (lam i)) * inr y))).Nonempty ↔
      ∑ i, ν i = -∑ i, (lam i : ℚ) ∧
        ∀ J, y * x ∈ (permCoxeterSystem (n + 1)).parabolic J → J = Set.univ := by
  -- the inequalities for `λ_w^♭♭` imply those for `λ` and for `γ`
  have hlt' {g : Fin (n + 1) → ℤ} (h : Dominates (doubleFlatVector y lam) g) (m : ℕ) (hm : 0 < m)
      (hmn : m < n + 1) : prefixSum m ν < prefixSum m fun i ↦ (-g i.rev : ℚ) :=
    (hlt m hm hmn).trans_le
      ((dominates_iff_forall_prefixSum_le.1 (dominates_intCast_iff.2 h).neg_comp_rev).2 m)
  refine ⟨fun h ↦ ⟨?_, fun J ↦ ?_⟩, fun ⟨hsum, hfull⟩ ↦ ?_⟩
  · have hv := IsDiscreteValuationRing.valuation_map_eq_of_irreducible hσ (hφπ.symm ▸ hπ)
    have hvu := IsDiscreteValuationRing.valuation_algebraMap_of_irreducible L hπ
    rw [← hu] at hvu
    rw [hb.sum_eq_kottwitzInvariant hv hvu,
      kottwitzInvariant_eq_of_affineDeligneLusztigPoints_nonempty hv
        (IsDiscreteValuationRing.maximalIdeal O).valuation_le_one hvu (Subgroup.map_le_range _ _) h]
    simpa using Equiv.sum_comp x⁻¹ fun i ↦ (lam i : ℚ)
  · exact eq_univ_of_affineDeligneLusztigPoints_nonempty_of_mem_parabolic hσ hf hφ hπ hφπ hu hb hν
      hlam hy (fun i _ ↦ hlt' (dominates_doubleFlatVector_self hlam) _ (by omega) (by omega)) h
  · refine affineDeligneLusztigPoints_nonempty_of_shrunken_of_nonempty
      (map_map_algebraMap_iwahori_of_surjective hσ
        (TauCeti.IsLocalRing.surjective_of_residue_eq_pow hφ hπ.maximalIdeal_eq hφπ)).ge
      ((mem_maximalIdeal π).2 hπ.not_isUnit) hu (by rw [hu, hσ, hφπ]) hlam hy hx ?_
    refine (affineDeligneLusztigPoints_nonempty_iff_of_prefixSum_lt hσ hf hφ hπ hφπ hu hν hb
      (antitone_shrunkenComparisonCocharacter x y lam)
      (hlt' (dominates_doubleFlatVector_shrunkenComparisonCocharacter x y lam))).2
      ⟨hsum.trans ?_, fun J hJ ↦ hfull J (mul_mem_parabolic_of_shrunkenComparisonFinitePart_mem hJ)⟩
    exact_mod_cast congrArg Neg.neg (sum_shrunkenComparisonCocharacter x y lam).symm

end DiscreteValuationRing

section WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [IsAlgClosed k] [CharP k p]

/-- **The nonemptiness criterion in the shrunken Weyl chambers for nonbasic classes, over the Witt
vectors** of an algebraically closed field of characteristic `p`. Let `w = x t_λ y` be shrunken in
dominant normal form, lifted for the uniformizer `p`: `λ` is nonincreasing, not constant on the
inversions of `y⁻¹`, and for all `i < j` with `x i < x j` the difference `λ i - λ j` is at least
`1`, and at least `2` if `(i, j)` is an inversion of `y⁻¹`. Let `ν` be the decreasing vector of
Newton slopes of `b` with respect to `p`. Suppose that for `0 < m < n + 1` the sum of the `m`
greatest entries of `ν` is less than the sum of the `m` greatest entries of `-λ_w^♭♭`, for the
double-flat vector `λ_w^♭♭ = TauCeti.GeneralLinear.doubleFlatVector y λ`. Then the affine
Deligne–Lusztig set of `b` and `w` at Iwahori level is nonempty if and only if `ν` and `-λ` have the
same sum and `y x` lies in no proper standard parabolic subgroup. -/
theorem affineDeligneLusztigPoints_nonempty_iff_wittVector_of_shrunken_of_prefixSum_lt
    {b : GL (Fin (n + 1)) K(p, k)} {u : K(p, k)ˣ} (hu : (u : K(p, k)) = p) (hν : Antitone ν)
    (hb : (TwistedConjClasses.mk (GeneralLinearGroup.map φ(p, k)) b).HasNewtonSlopes
      (p : K(p, k)) ν)
    (hlam : Antitone lam) (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → lam i ≠ lam j)
    (hx : ∀ i j, i < j → x i < x j → (if y⁻¹ j < y⁻¹ i then 2 else 1) ≤ lam i - lam j)
    (hlt : ∀ m, 0 < m → m < n + 1 →
      prefixSum m ν < prefixSum m fun i ↦ (-doubleFlatVector y lam i.rev : ℚ)) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map φ(p, k))
      ((iwahori (Fin (n + 1)) (_root_.WittVector p k)).map
        (GeneralLinearGroup.map (algebraMap (_root_.WittVector p k) K(p, k)))) b
      (iwahoriWeylLift u (inr x * inl (fun i ↦ .ofAdd (lam i)) * inr y))).Nonempty ↔
      ∑ i, ν i = -∑ i, (lam i : ℚ) ∧
        ∀ J, y * x ∈ (permCoxeterSystem (n + 1)).parabolic J → J = Set.univ :=
  affineDeligneLusztigPoints_nonempty_iff_of_shrunken_of_prefixSum_lt (O := _root_.WittVector p k)
    (φ := _root_.WittVector.frobenius) (f := 1)
    (_root_.WittVector.FractionRing.frobenius_algebraMap p k) one_ne_zero
    (fun x ↦ by rw [_root_.WittVector.residue_frobenius, pow_one])
    (_root_.WittVector.irreducible p) (map_natCast _ p) (by rw [hu, map_natCast]) hν (hu ▸ hb) hlam
    hy hx hlt

end WittVector

section LocalField

open MaxUnramifiedCompletion _root_.ValuativeRel

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- **The nonemptiness criterion in the shrunken Weyl chambers for nonbasic classes, over
`Breve E`**, for the arithmetic Frobenius and a uniformizer `π` of a nonarchimedean local field `E`
of any characteristic. Let `w = x t_λ y` be shrunken in dominant normal form, lifted for `π`: `λ` is
nonincreasing, not constant on the inversions of `y⁻¹`, and for all `i < j` with `x i < x j` the
difference `λ i - λ j` is at least `1`, and at least `2` if `(i, j)` is an inversion of `y⁻¹`. Let
`ν` be the decreasing vector of Newton slopes of `b` with respect to `π`. Suppose that for
`0 < m < n + 1` the sum of the `m` greatest entries of `ν` is less than the sum of the `m` greatest
entries of `-λ_w^♭♭`, for the double-flat vector
`λ_w^♭♭ = TauCeti.GeneralLinear.doubleFlatVector y λ`. Then the affine Deligne–Lusztig set of `b`
and `w` at Iwahori level is nonempty if and only if `ν` and `-λ` have the same sum and `y x` lies in
no proper standard parabolic subgroup. -/
theorem affineDeligneLusztigPoints_nonempty_iff_breve_of_shrunken_of_prefixSum_lt
    {π : 𝒪[E]} (hπ : Irreducible π) {b : GL (Fin (n + 1)) (Breve E)} {u : (Breve E)ˣ}
    (hu : (u : Breve E) = algebraMap E (Breve E) π) (hν : Antitone ν)
    (hb : (TwistedConjClasses.mk (GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E))
      b).HasNewtonSlopes (algebraMap E (Breve E) π) ν)
    (hlam : Antitone lam) (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → lam i ≠ lam j)
    (hx : ∀ i j, i < j → x i < x j → (if y⁻¹ j < y⁻¹ i then 2 else 1) ≤ lam i - lam j)
    (hlt : ∀ m, 0 < m → m < n + 1 →
      prefixSum m ν < prefixSum m fun i ↦ (-doubleFlatVector y lam i.rev : ℚ)) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E))
      ((iwahori (Fin (n + 1)) 𝒪[Breve E]).map
        (GeneralLinearGroup.map (algebraMap 𝒪[Breve E] (Breve E)))) b
      (iwahoriWeylLift u (inr x * inl (fun i ↦ .ofAdd (lam i)) * inr y))).Nonempty ↔
      ∑ i, ν i = -∑ i, (lam i : ℚ) ∧
        ∀ J, y * x ∈ (permCoxeterSystem (n + 1)).parabolic J → J = Set.univ := by
  refine of_integer_breve (E := E) fun hσ hf hφ h ↦ ?_
  obtain ⟨ϖ, hϖ, hφϖ, hϖπ⟩ := h hπ
  exact affineDeligneLusztigPoints_nonempty_iff_of_shrunken_of_prefixSum_lt hσ hf hφ hϖ hφϖ
    (hu.trans hϖπ.symm) hν (hu ▸ hb) hlam hy hx hlt

end LocalField

end TauCeti.ADLV
