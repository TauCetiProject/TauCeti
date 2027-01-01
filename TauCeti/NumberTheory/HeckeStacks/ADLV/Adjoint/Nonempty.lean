/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeStacks.ADLV.Adjoint.ProjectiveGeneralLinear
public import TauCeti.NumberTheory.HeckeStacks.ADLV.GeneralLinearGroup
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Shrunken.Basic
import TauCeti.RingTheory.Valuation.StrictlyHenselian
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.ResidueField

/-!
# Nonemptiness of affine Deligne–Lusztig sets for `PGL_n`

Let `L` be a complete discretely valued field with algebraically closed residue field of
characteristic `p` and ring of integers `O`, and let `σ` be an endomorphism of `L` that lifts a
nontrivial power of the Frobenius and fixes a uniformizer `π`. This file transfers two nonemptiness
criteria for affine Deligne–Lusztig sets from `GL_n` to the simple group `PGL_n`.

* **Hyperspecial level.** Let `w` be a nonincreasing integral vector, and let `ν` be the
  nonincreasing vector of Newton slopes of `b`. The set for the classes of `b` and `π ^ w` in
  `PGL_n(L)` at the level of the image of `GL_n(O)` is nonempty if and only if the Kottwitz
  invariants agree modulo `n`, and the projection of `ν` to the vectors with sum `0` is dominated
  by that of `w`. So the congruence of `ord (det b)` and `∑ w i` modulo `n` takes the place of their
  equality for `GL_n`, and the dominance order is taken on the apartment of `PGL_n`.
* **Iwahori level.** Let `w = x t_λ y` lie in a shrunken Weyl chamber, in the dominant normal form
  of `TauCeti.NumberTheory.HeckeStacks.ADLV.Shrunken`. The set for the classes of a basic `b` and
  the lift of `w` at the level of the image of the Iwahori subgroup is nonempty if and only if the
  Kottwitz invariants agree modulo `n` and `y x` has full support.

The transfer rests on `TauCeti.ADLV.affineDeligneLusztigPoints_PGL_nonempty_iff_exists_zpow`: the
set for `PGL_n` is nonempty if and only if the set for `GL_n` is nonempty after multiplication of
`w` by some power of the scalar `π`. Such a multiplication adds a constant to `w` or to `-λ`, which
changes the sum by a multiple of `n` and changes neither the shrunken condition nor the differences
of the entries.

## Main results

* `TauCeti.ADLV.affineDeligneLusztigPoints_PGL_nonempty_iff_of_hasNewtonSlopes`,
  `TauCeti.ADLV.affineDeligneLusztigPoints_PGL_nonempty_iff_wittVector` and
  `TauCeti.ADLV.affineDeligneLusztigPoints_PGL_nonempty_iff_breve`: the criterion at hyperspecial
  level, over a complete discretely valued field, over the fraction field of the Witt vectors, and
  over the completion `Breve E` of the maximal unramified extension of a nonarchimedean local field.
* `TauCeti.ADLV.affineDeligneLusztigPoints_PGL_nonempty_iff_of_shrunken_of_isBasic`,
  `TauCeti.ADLV.affineDeligneLusztigPoints_PGL_nonempty_iff_wittVector_of_shrunken_of_isBasic` and
  `TauCeti.ADLV.affineDeligneLusztigPoints_PGL_nonempty_iff_breve_of_shrunken_of_isBasic`: the
  criterion for basic `b` in the shrunken Weyl chambers, over the same fields.

## References

* U. Görtz, X. He and S. Nie, *P-alcoves and non-emptiness of affine Deligne–Lusztig varieties*,
  Ann. Sci. Éc. Norm. Supér. 48 (2015), 647–665, Corollary 2.2.2, for the reduction to
  adjoint groups.
* U. Görtz, X. He and S. Nie, *Erratum: P-alcoves and nonemptiness of affine Deligne–Lusztig
  varieties*, [author's version](https://www.esaga.uni-due.de/f/ulrich.goertz/pdf/Erratum-GHN.pdf),
  Proposition 0.0.1, which corrects Proposition 2.2.1 of the paper.
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, Theorem 7.1 and Theorem 12.1, for the two criteria.
-/

public section

open IsLocalRing _root_.Matrix MonoidHom SemidirectProduct TauCeti.GeneralLinear
open scoped Isocrystal MatrixGroups WithZero

namespace TauCeti.ADLV

/-- If `c` is the sum of the entries of `w + m`, then `ν` is dominated by `w + m` exactly when
`ν - c / n` is dominated by the projection of `w` to the vectors with sum `0`. -/
private theorem dominates_add_iff {n : ℕ} {ν : Fin n → ℚ} {w : Fin n → ℤ} {c m : ℤ}
    (hc : c = ∑ i, w i + n * m) :
    Dominates ν (fun i ↦ ((m + w i : ℤ) : ℚ)) ↔
      Dominates (fun i ↦ ν i - c / n) fun i ↦ w i - (∑ j, w j : ℤ) / n := by
  have hw : (fun i : Fin n ↦ (w i : ℚ) - (∑ j, w j : ℤ) / n) =
      (fun i ↦ ((m + w i : ℤ) : ℚ)) + fun _ ↦ -(c / n : ℚ) := funext fun i ↦ by
    have : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
    simp only [Pi.add_apply, hc]
    push_cast
    field_simp
    ring
  have hν : (fun i ↦ ν i - c / n) = ν + fun _ ↦ -(c / n : ℚ) :=
    funext fun _ ↦ sub_eq_add_neg _ _
  rw [hw, hν]
  exact ⟨fun h ↦ h.add_right _, .of_add_right⟩

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p f : ℕ}
  [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} {π : O}
  {L : Type*} [Field L] [Algebra O L] [IsFractionRing O L] {σ : L →+* L}
  (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
  (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hφπ : φ π = π)
  {n : ℕ} {u : Lˣ} (hu : (u : L) = algebraMap O L π)
  {v : Valuation L ℤᵐ⁰} (hv : ∀ x, v (σ x) = v x)
  (hvπ : v (algebraMap O L π) = WithZero.exp (-1))

include hσ hf hφ hφπ hu hvπ

/-- **Nonemptiness for `PGL_n` at hyperspecial level.** Let `O` be a complete discrete valuation
ring with algebraically closed residue field of characteristic `p` and fraction field `L`, let `φ`
be an endomorphism of `O` that lifts the `p ^ f`-power map for some `f ≠ 0` and fixes `π`, let `σ`
be its extension to `L`, and let `v` be a `σ`-invariant valuation of `L` which is equal to
`exp (-1)` at `π`; so `π` is a uniformizer. Let `ν` be the nonincreasing vector of Newton slopes of
`x ↦ b σ(x)`, and let `w` be a nonincreasing integral vector. The affine Deligne–Lusztig set of the
classes of `b` and `π ^ w` in `PGL_n(L)`, at the level of the image of `GL_n(O)`, is nonempty if and
only if the Kottwitz invariant `κ` of `b` is congruent to `∑ w i` modulo `n`, and `ν - κ / n` is
dominated by `w - (∑ w i) / n`. Since the slopes add up to `κ`, these vectors are the projections of
`ν` and `w` to the vectors with sum `0`. -/
theorem affineDeligneLusztigPoints_PGL_nonempty_iff_of_hasNewtonSlopes {b : GL (Fin n) L}
    {ν : Fin n → ℚ} (hν : Antitone ν)
    (hb : ((b : Matrix (Fin n) (Fin n) L).mulVecSemilinear σ).HasNewtonSlopes (algebraMap O L π) ν)
    {w : Fin n → ℤ} (hw : Antitone w) :
    (affineDeligneLusztigPoints (ProjGenLinGroup.map σ)
      ((GeneralLinearGroup.map (algebraMap O L)).range.map ProjGenLinGroup.mk)
        (ProjGenLinGroup.mk b)
        (ProjGenLinGroup.mk (GeneralLinearGroup.diagonal fun i ↦ u ^ w i))).Nonempty ↔
      TwistedConjClasses.kottwitzInvariant hv (.mk _ b) ≡ ∑ i, w i [ZMOD n] ∧
        Dominates (fun i ↦ ν i - TwistedConjClasses.kottwitzInvariant hv (.mk _ b) / n)
          fun i ↦ w i - (∑ j, w j : ℤ) / n := by
  have hπ := Valuation.irreducible_of_map_algebraMap_eq_exp_neg_one hvπ
  have hsum := (TwistedConjClasses.hasNewtonSlopes_mk.2 hb).sum_eq_kottwitzInvariant hv hvπ
  have hord : v.ord (u : L) = 1 := by rw [Valuation.ord_def, hu, hvπ, WithZero.log_exp, neg_neg]
  have key (m : ℤ) := affineDeligneLusztigPoints_nonempty_iff_of_hasNewtonSlopes hσ hf hφ hπ hφπ hu
    hν hb (w := fun i ↦ m + w i) fun _ _ hij ↦ add_le_add_right (hw hij) m
  simp only [_root_.zpow_add, diagGL_const_mul] at key
  rw [range_eq_map, affineDeligneLusztigPoints_PGL_nonempty_iff_exists_zpow
    (Valuation.integers_of_map_algebraMap_eq_exp_neg_one hvπ) le_top hord, ← range_eq_map]
  simp only [key]
  constructor
  · rintro ⟨m, hm⟩
    have h : TwistedConjClasses.kottwitzInvariant hv (.mk _ b) = ∑ i, w i + n * m := by
      have := hsum.symm.trans (dominates_def.1 hm).1.symm
      norm_cast at this
      simpa [Finset.sum_add_distrib, add_comm] using this
    exact ⟨(Int.modEq_iff_add_fac.2 ⟨m, h⟩).symm, (dominates_add_iff h).1 hm⟩
  · rintro ⟨hκ, hm⟩
    obtain ⟨m, h⟩ := Int.modEq_iff_add_fac.1 hκ.symm
    exact ⟨m, (dominates_add_iff h).2 hm⟩

/-- **The nonemptiness criterion for `PGL_(n+1)`, for basic `b` in the shrunken Weyl chambers.** Let
`O` be a complete discrete valuation ring with algebraically closed residue field of characteristic
`p` and fraction field `L`, let `φ` be an endomorphism of `O` that lifts the `p ^ f`-power map for
some `f ≠ 0` and fixes `π`, let `σ` be its extension to `L`, and let `v` be a `σ`-invariant
valuation of `L` which is equal to `exp (-1)` at `π`; so `π` is a uniformizer. Let `w = x t_λ y` be
shrunken in dominant normal form: `λ` is nonincreasing, not constant on the inversions of `y⁻¹`, and
for all `i < j` with `x i < x j` the difference `λ i - λ j` is at least `1`, and at least `2` if
`(i, j)` is an inversion of `y⁻¹`. For basic `b`, the affine Deligne–Lusztig set of the classes of
`b` and `w` in `PGL_(n+1)(L)`, at the level of the image of the Iwahori subgroup, is nonempty if and
only if the Kottwitz invariant of `b` is congruent to `-∑ λ i` modulo `n + 1`, and `y x` lies in no
proper standard parabolic subgroup. -/
theorem affineDeligneLusztigPoints_PGL_nonempty_iff_of_shrunken_of_isBasic
    {b : GL (Fin (n + 1)) L} {x y : Equiv.Perm (Fin (n + 1))} {lam : Fin (n + 1) → ℤ}
    (hlam : Antitone lam) (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → lam i ≠ lam j)
    (hx : ∀ i j, i < j → x i < x j → (if y⁻¹ j < y⁻¹ i then 2 else 1) ≤ lam i - lam j)
    (hb : (TwistedConjClasses.mk (GeneralLinearGroup.map σ) b).IsBasic (algebraMap O L π)) :
    (affineDeligneLusztigPoints (ProjGenLinGroup.map σ)
      (((iwahori (Fin (n + 1)) O).map (GeneralLinearGroup.map (algebraMap O L))).map
        ProjGenLinGroup.mk) (ProjGenLinGroup.mk b)
      (ProjGenLinGroup.mk
        (iwahoriWeylLift u (inr x * inl (fun i ↦ .ofAdd (lam i)) * inr y)))).Nonempty ↔
      TwistedConjClasses.kottwitzInvariant hv (.mk _ b) ≡ -∑ i, lam i [ZMOD (n + 1 : ℕ)] ∧
        ∀ J, y * x ∈ (permCoxeterSystem (n + 1)).parabolic J → J = Set.univ := by
  have hord : v.ord (u : L) = 1 := by rw [Valuation.ord_def, hu, hvπ, WithZero.log_exp, neg_neg]
  -- multiplication by the scalar `u ^ m` replaces `λ` by `λ - m`
  have hw (m : ℤ) : GeneralLinearGroup.scalar (Fin (n + 1)) (u ^ m) *
      iwahoriWeylLift u (inr x * inl (fun i ↦ .ofAdd (lam i)) * inr y) =
        iwahoriWeylLift u (inr x * inl (fun i ↦ .ofAdd (lam i - m)) * inr y) := by
    have h : (fun i ↦ Multiplicative.ofAdd (lam i - m)) =
        (fun _ ↦ .ofAdd (-m)) * fun i ↦ .ofAdd (lam i) := by
      ext i
      simp [sub_eq_neg_add]
    simp only [h, map_mul, iwahoriWeylLift_inl_const, mul_assoc]
    rw [← mul_assoc, GeneralLinearGroup.scalar_commute, mul_assoc]
  have key (m : ℤ) := affineDeligneLusztigPoints_nonempty_iff_of_shrunken_of_isBasic hσ hf hφ hφπ
    hu hv hvπ (x := x) (y := y) (lam := fun i ↦ lam i - m)
    (fun _ _ hij ↦ sub_le_sub_right (hlam hij) m) (fun i j hij h ↦ by simpa using hy i j hij h)
    (fun i j hij h ↦ by simpa using hx i j hij h) hb
  rw [affineDeligneLusztigPoints_PGL_nonempty_iff_exists_zpow
    (Valuation.integers_of_map_algebraMap_eq_exp_neg_one hvπ)
    (center_le_upperTriangularCongruenceSubgroup _ _) hord]
  simp only [hw, key, exists_and_right]
  refine and_congr_left fun _ ↦ ?_
  rw [Int.modEq_comm, Int.modEq_iff_add_fac]
  refine exists_congr fun m ↦ ?_
  have h : -∑ i, (lam i - m) = -∑ i, lam i + (n + 1 : ℕ) * m := by
    simp only [Finset.sum_sub_distrib, Fin.sum_const, nsmul_eq_mul]
    ring
  rw [h]

end DiscreteValuationRing

section WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [IsAlgClosed k] [CharP k p] {n : ℕ}
  {u : K(p, k)ˣ}

/-- **Nonemptiness for `PGL_n` at hyperspecial level, over the Witt vectors** of an algebraically
closed field `k` of characteristic `p`. Let `b` be an invertible matrix over `K(p, k)`, with the
nonincreasing vector `ν` of Newton slopes, and let `w` be a nonincreasing integral vector. The
affine Deligne–Lusztig set of the classes of `b` and `p ^ w` in `PGL_n(K(p, k))`, at the level of
the image of `GL_n(W(k))`, is nonempty if and only if the Kottwitz invariant `κ` of `b` is congruent
to `∑ w i` modulo `n`, and the projection `ν - κ / n` of `ν` to the vectors with sum `0` is
dominated by the projection `w - (∑ w i) / n` of `w`. -/
theorem affineDeligneLusztigPoints_PGL_nonempty_iff_wittVector {b : GL (Fin n) K(p, k)}
    (hu : (u : K(p, k)) = p) {w : Fin n → ℤ} (hw : Antitone w) :
    (affineDeligneLusztigPoints (ProjGenLinGroup.map φ(p, k))
      ((GeneralLinearGroup.map (algebraMap (_root_.WittVector p k) K(p, k))).range.map
        ProjGenLinGroup.mk) (ProjGenLinGroup.mk b)
        (ProjGenLinGroup.mk (GeneralLinearGroup.diagonal fun i ↦ u ^ w i))).Nonempty ↔
      TwistedConjClasses.kottwitzInvariant (_root_.WittVector.FractionRing.valuation_frobenius p k)
        (.mk _ b) ≡ ∑ i, w i [ZMOD n] ∧
        Dominates (fun i ↦ (WittVector.newtonVectorEquiv p k n (.mk _ b) : Fin n → ℚ) i -
            TwistedConjClasses.kottwitzInvariant
              (_root_.WittVector.FractionRing.valuation_frobenius p k) (.mk _ b) / n)
          fun i ↦ w i - (∑ j, w j : ℤ) / n := by
  have hb := (WittVector.newtonVectorEquiv_mk_eq_iff_mulVecSemilinear (b := b)).1 rfl
  rw [← map_natCast (algebraMap (_root_.WittVector p k) K(p, k))] at hu hb
  refine affineDeligneLusztigPoints_PGL_nonempty_iff_of_hasNewtonSlopes
    (φ := _root_.WittVector.frobenius) (f := 1)
    (_root_.WittVector.FractionRing.frobenius_algebraMap p k) one_ne_zero
    (fun x ↦ by rw [_root_.WittVector.residue_frobenius, pow_one])
    (map_natCast _ p) hu _ ?_ (IsNewtonVector.antitone (Subtype.property _)) hb hw
  rw [map_natCast, _root_.WittVector.FractionRing.valuation_natCast_p]

/-- **The nonemptiness criterion for `PGL_(n+1)`, for basic `b` in the shrunken Weyl chambers, over
the Witt vectors** of an algebraically closed field of characteristic `p`. Let `w = x t_λ y` be
shrunken in dominant normal form, lifted for the uniformizer `p`: `λ` is nonincreasing, not constant
on the inversions of `y⁻¹`, and for all `i < j` with `x i < x j` the difference `λ i - λ j` is at
least `1`, and at least `2` if `(i, j)` is an inversion of `y⁻¹`. For basic
`b ∈ GL_(n+1)(K(p, k))`, the affine Deligne–Lusztig set of the classes of `b` and `w` in
`PGL_(n+1)(K(p, k))`, at the level of the image of the Iwahori subgroup, is nonempty if and only if
the Kottwitz invariant of `b` is congruent to `-∑ λ i` modulo `n + 1`, and `y x` lies in no proper
standard parabolic subgroup. -/
theorem affineDeligneLusztigPoints_PGL_nonempty_iff_wittVector_of_shrunken_of_isBasic
    {b : GL (Fin (n + 1)) K(p, k)} {x y : Equiv.Perm (Fin (n + 1))} {lam : Fin (n + 1) → ℤ}
    (hu : (u : K(p, k)) = p)
    (hlam : Antitone lam) (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → lam i ≠ lam j)
    (hx : ∀ i j, i < j → x i < x j → (if y⁻¹ j < y⁻¹ i then 2 else 1) ≤ lam i - lam j)
    (hb : (TwistedConjClasses.mk (GeneralLinearGroup.map φ(p, k)) b).IsBasic (p : K(p, k))) :
    (affineDeligneLusztigPoints (ProjGenLinGroup.map φ(p, k))
      (((iwahori (Fin (n + 1)) (_root_.WittVector p k)).map
        (GeneralLinearGroup.map (algebraMap (_root_.WittVector p k) K(p, k)))).map
          ProjGenLinGroup.mk) (ProjGenLinGroup.mk b)
      (ProjGenLinGroup.mk
        (iwahoriWeylLift u (inr x * inl (fun i ↦ .ofAdd (lam i)) * inr y)))).Nonempty ↔
      TwistedConjClasses.kottwitzInvariant (_root_.WittVector.FractionRing.valuation_frobenius p k)
        (.mk _ b) ≡ -∑ i, lam i [ZMOD (n + 1 : ℕ)] ∧
        ∀ J, y * x ∈ (permCoxeterSystem (n + 1)).parabolic J → J = Set.univ := by
  rw [← map_natCast (algebraMap (_root_.WittVector p k) K(p, k))] at hu hb
  refine affineDeligneLusztigPoints_PGL_nonempty_iff_of_shrunken_of_isBasic
    (φ := _root_.WittVector.frobenius) (f := 1)
    (_root_.WittVector.FractionRing.frobenius_algebraMap p k) one_ne_zero
    (fun x ↦ by rw [_root_.WittVector.residue_frobenius, pow_one])
    (map_natCast _ p) hu _ ?_ hlam hy hx hb
  rw [map_natCast, _root_.WittVector.FractionRing.valuation_natCast_p]

end WittVector

section LocalField

open MaxUnramifiedCompletion _root_.ValuativeRel

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {π : 𝒪[E]} (hπ : Irreducible π) {n : ℕ} {u : (Breve E)ˣ}
  (hu : (u : Breve E) = algebraMap E (Breve E) π)

include hu

/-- **Nonemptiness for `PGL_n` at hyperspecial level, over `Breve E`**, for the arithmetic Frobenius
and a uniformizer `π` of a nonarchimedean local field `E` of any characteristic. Let `b` be an
invertible matrix over `Breve E`, with the nonincreasing vector `ν` of Newton slopes, and let `w` be
a nonincreasing integral vector. The affine Deligne–Lusztig set of the classes of `b` and `π ^ w` in
`PGL_n(Breve E)`, at the level of the image of `GL_n(𝒪[Breve E])`, is nonempty if and only if the
Kottwitz invariant `κ` of `b` is congruent to `∑ w i` modulo `n`, and the projection `ν - κ / n` of
`ν` to the vectors with sum `0` is dominated by the projection `w - (∑ w i) / n` of `w`. -/
theorem affineDeligneLusztigPoints_PGL_nonempty_iff_breve {b : GL (Fin n) (Breve E)}
    {w : Fin n → ℤ} (hw : Antitone w) :
    (affineDeligneLusztigPoints (ProjGenLinGroup.map (frobenius E : Breve E →+* Breve E))
      ((GeneralLinearGroup.map (algebraMap 𝒪[Breve E] (Breve E))).range.map ProjGenLinGroup.mk)
        (ProjGenLinGroup.mk b)
        (ProjGenLinGroup.mk (GeneralLinearGroup.diagonal fun i ↦ u ^ w i))).Nonempty ↔
      MaxUnramifiedCompletion.kottwitzInvariant E (Fin n) (.mk _ b) ≡ ∑ i, w i [ZMOD n] ∧
        Dominates (fun i ↦ (newtonVectorEquiv hπ n (.mk _ b) : Fin n → ℚ) i -
            MaxUnramifiedCompletion.kottwitzInvariant E (Fin n) (.mk _ b) / n)
          fun i ↦ w i - (∑ j, w j : ℤ) / n := by
  refine of_integer_breve (E := E) fun hσ hf hφ h ↦ ?_
  obtain ⟨ϖ, -, hφϖ, hϖπ⟩ := h hπ
  have hb := (newtonVectorEquiv_mk_eq_iff hπ (b := b)).1 rfl
  exact affineDeligneLusztigPoints_PGL_nonempty_iff_of_hasNewtonSlopes hσ hf hφ hφϖ
    (hu.trans hϖπ.symm) (discreteNormalization_frobenius E)
    (hϖπ ▸ discreteNormalization_algebraMap_of_irreducible hπ)
    (IsNewtonVector.antitone (Subtype.property _)) (hϖπ ▸ hb) hw

include hπ

/-- **The nonemptiness criterion for `PGL_(n+1)`, for basic `b` in the shrunken Weyl chambers, over
`Breve E`**, for the arithmetic Frobenius and a uniformizer `π` of a nonarchimedean local field `E`
of any characteristic. Let `w = x t_λ y` be shrunken in dominant normal form, lifted for `π`: `λ` is
nonincreasing, not constant on the inversions of `y⁻¹`, and for all `i < j` with `x i < x j` the
difference `λ i - λ j` is at least `1`, and at least `2` if `(i, j)` is an inversion of `y⁻¹`. For
basic `b ∈ GL_(n+1)(Breve E)`, the affine Deligne–Lusztig set of the classes of `b` and `w` in
`PGL_(n+1)(Breve E)`, at the level of the image of the Iwahori subgroup, is nonempty if and only if
the Kottwitz invariant of `b` is congruent to `-∑ λ i` modulo `n + 1`, and `y x` lies in no proper
standard parabolic subgroup. -/
theorem affineDeligneLusztigPoints_PGL_nonempty_iff_breve_of_shrunken_of_isBasic
    {b : GL (Fin (n + 1)) (Breve E)} {x y : Equiv.Perm (Fin (n + 1))} {lam : Fin (n + 1) → ℤ}
    (hlam : Antitone lam) (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → lam i ≠ lam j)
    (hx : ∀ i j, i < j → x i < x j → (if y⁻¹ j < y⁻¹ i then 2 else 1) ≤ lam i - lam j)
    (hb : (TwistedConjClasses.mk (GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E))
      b).IsBasic (algebraMap E (Breve E) π)) :
    (affineDeligneLusztigPoints (ProjGenLinGroup.map (frobenius E : Breve E →+* Breve E))
      (((iwahori (Fin (n + 1)) 𝒪[Breve E]).map
        (GeneralLinearGroup.map (algebraMap 𝒪[Breve E] (Breve E)))).map ProjGenLinGroup.mk)
      (ProjGenLinGroup.mk b)
      (ProjGenLinGroup.mk
        (iwahoriWeylLift u (inr x * inl (fun i ↦ .ofAdd (lam i)) * inr y)))).Nonempty ↔
      MaxUnramifiedCompletion.kottwitzInvariant E (Fin (n + 1)) (.mk _ b) ≡ -∑ i, lam i
          [ZMOD (n + 1 : ℕ)] ∧
        ∀ J, y * x ∈ (permCoxeterSystem (n + 1)).parabolic J → J = Set.univ := by
  refine of_integer_breve (E := E) fun hσ hf hφ h ↦ ?_
  obtain ⟨ϖ, -, hφϖ, hϖπ⟩ := h hπ
  exact affineDeligneLusztigPoints_PGL_nonempty_iff_of_shrunken_of_isBasic hσ hf hφ hφϖ
    (hu.trans hϖπ.symm) (discreteNormalization_frobenius E)
    (hϖπ ▸ discreteNormalization_algebraMap_of_irreducible hπ) hlam hy hx (hϖπ ▸ hb)

end LocalField

end TauCeti.ADLV
