/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.NumberTheory.Redei.ConicField.Basic
import TauCeti.Algebra.Field.Basic
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.SplittingField.Basic
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Existence, uniqueness and Galois group of conic fields

Let `(x, y, z) ≠ 0` be a point of the conic `x² - a y² - b z² = 0` over a field `K`, and let
`F = K(√a, √b, √(x + y √a))` be a conic field at this point (`TauCeti.IsConicFieldOf`). This file
shows that such a field exists and, when `a` is not a square and `y ≠ 0`, is unique up to
isomorphism. In characteristic not two with `a`, `b` not squares, it determines the Galois group of
`F / K`, which has order `4` or `8` by `TauCeti.IsConicFieldOf.finrank_eq`.

## Main results

* `TauCeti.isConicFieldOf_adjoin`, `TauCeti.exists_isConicFieldOf` and
  `TauCeti.IsConicFieldOf.of_algEquiv`: the three square roots generate a conic field in any
  extension containing them, every nonzero point of the conic has a conic field, and a field
  `K`-isomorphic to a conic field is a conic field.
* `TauCeti.IsConicFieldOf.exists_sq_eq_and_adjoin_eq_top`: for `a` not a square, any chosen `√a`,
  `√b` in a conic field extend to generators `√a`, `√b`, `√(x + y √a)`. By
  `TauCeti.IsConicFieldOf.exists_apply_eq_and_adjoin_eq_top`, an embedding of the conic field can be
  made to send `√a` to a given square root of `a`.
* `TauCeti.IsConicFieldOf.not_commute`: for `a`, `b` nonzero and `2 ≠ 0` in `K`, an automorphism
  negating `√a` does not commute with one that fixes `√a` and negates `√b`.
* `TauCeti.IsConicFieldOf.isSplittingField`: for `a` not a square and `y ≠ 0` (for example `b` not a
  square, by `TauCeti.IsConicFieldOf.y_ne_zero`), `F` is the splitting field of
  `X⁴ - 2x X² + b z²`, whose roots are the square roots of `x + y √a` and of `x - y √a`.
* `TauCeti.IsConicFieldOf.nonempty_algEquiv`: for `a` not a square and `y ≠ 0`, two conic fields at
  the same point are isomorphic over `K`.
* `TauCeti.IsConicFieldOf.isCyclic_algEquiv_of_isSquare_mul`: if `2 ≠ 0` in `K`, `a`, `b` are not
  squares and `a b` is a square, then the Galois group of `F / K` is cyclic (of order `4`).
* `TauCeti.IsConicFieldOf.sq_eq_one_iff_apply_eq_self`: in that cyclic case, an automorphism has
  square `1` exactly when it fixes `√a`.
* `TauCeti.IsConicFieldOf.nonempty_dihedralGroup_mulEquiv`: if `2 ≠ 0` in `K` and none of `a`, `b`,
  `a b` is a square, then the Galois group of `F / K` is dihedral of order `8`.

For the last result, let `σ` be a generator of the cyclic group of order `4` of `F / K(√a √b)`, and
let `τ` be an automorphism fixing `√a` and negating `√b`. An automorphism that fixes `√a` sends
`√(x + y √a)` to itself or its negative, so its square is `1`. By the symmetry
`TauCeti.IsConicFieldOf.swap` the same holds for an automorphism that fixes `√b`. Hence `σ` negates
`√b`, and `τ` and `τ σ` are involutions whose product `σ` has order `4`.

## References

* P. Stevenhagen, *Rédei reciprocity, governing fields, and negative Pell*, Math. Proc.
  Cambridge Philos. Soc. 172 (2022), Lemma 5.1 and Corollaries 5.2–5.3;
  [arXiv:1806.06250](https://arxiv.org/abs/1806.06250).
-/

public section

open IntermediateField Polynomial

namespace TauCeti

universe u

variable {K : Type u} [Field K] {F : Type*} [Field F] [Algebra K F] {a b x y z : K}

/-! ### Existence -/

/-- In any extension containing square roots of `a`, `b` and `x + y √a`, these generate a conic
field. -/
theorem isConicFieldOf_adjoin (hne : (x, y, z) ≠ 0) (hpt : x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0)
    {sa sb r : F} (hsa : sa ^ 2 = algebraMap K F a) (hsb : sb ^ 2 = algebraMap K F b)
    (hr : r ^ 2 = algebraMap K F x + algebraMap K F y * sa) :
    IsConicFieldOf a b x y z (adjoin K {sa, sb, r}) := by
  have hmem {s : F} (hs : s ∈ ({sa, sb, r} : Set F)) : s ∈ adjoin K {sa, sb, r} :=
    subset_adjoin K _ hs
  refine isConicFieldOf_iff.mpr ⟨hne, hpt, ⟨sa, hmem (by simp)⟩, ⟨sb, hmem (by simp)⟩,
    ⟨r, hmem (by simp)⟩, Subtype.ext hsa, Subtype.ext hsb, Subtype.ext hr, ?_⟩
  apply lift_injective
  rw [lift_adjoin, lift_top]
  simp [Set.image_insert_eq]

/-- Every nonzero point of the conic `x² - a y² - b z² = 0` has a conic field. -/
theorem exists_isConicFieldOf (hne : (x, y, z) ≠ 0) (hpt : x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F), IsConicFieldOf a b x y z F := by
  obtain ⟨sa, hsa⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) a) two_pos
  obtain ⟨sb, hsb⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) b) two_pos
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap K (AlgebraicClosure K) x + algebraMap K _ y * sa) two_pos
  exact ⟨_, _, _, isConicFieldOf_adjoin hne hpt hsa hsb hr⟩

namespace IsConicFieldOf

/-- A field isomorphic over `K` to a conic field is a conic field at the same point. -/
theorem of_algEquiv {F' : Type*} [Field F'] [Algebra K F'] (h : IsConicFieldOf a b x y z F)
    (e : F ≃ₐ[K] F') : IsConicFieldOf a b x y z F' := by
  obtain ⟨hne, hpt, sa, sb, r, hsa, hsb, hr, htop⟩ := isConicFieldOf_iff.mp h
  refine isConicFieldOf_iff.mpr ⟨hne, hpt, e sa, e sb, e r, by rw [← map_pow, hsa, e.commutes],
    by rw [← map_pow, hsb, e.commutes], by rw [← map_pow, hr]; simp, ?_⟩
  have hmap := IntermediateField.adjoin_map K {sa, sb, r} (e : F →ₐ[K] F')
  rw [htop, ← AlgHom.fieldRange_eq_map, AlgEquiv.fieldRange_eq_top] at hmap
  simpa [Set.image_insert_eq] using hmap.symm

/-- **Generators for a choice of square roots.** If `a` is not a square, then for any square roots
`√a`, `√b` in a conic field of `(a, b)` there is a square root of `x + y √a` that generates the
field together with `√a` and `√b`. -/
theorem exists_sq_eq_and_adjoin_eq_top (h : IsConicFieldOf a b x y z F) (ha : ¬IsSquare a)
    {sa sb : F} (hsa : sa ^ 2 = algebraMap K F a) (hsb : sb ^ 2 = algebraMap K F b) :
    ∃ r : F, r ^ 2 = algebraMap K F x + algebraMap K F y * sa ∧ adjoin K {sa, sb, r} = ⊤ := by
  obtain ⟨-, hpt, sa', sb', r, hsa', hsb', hr, htop⟩ := isConicFieldOf_iff.mp h
  -- It is enough to generate `√a`, `√b` up to sign, and `r`.
  have hgen {r' : F} (hr' : r ∈ adjoin K {sa, sb, r'}) : adjoin K {sa, sb, r'} = ⊤ := by
    have hmem {s : F} (hs : s ∈ ({sa, sb, r'} : Set F)) : s ∈ adjoin K {sa, sb, r'} :=
      subset_adjoin K _ hs
    refine eq_top_iff.mpr (htop ▸ adjoin_le_iff.mpr ?_)
    rintro s (rfl | rfl | rfl)
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsa'.trans hsa.symm) with rfl | rfl
      exacts [hmem (by simp), neg_mem (hmem (by simp))]
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsb'.trans hsb.symm) with rfl | rfl
      exacts [hmem (by simp), neg_mem (hmem (by simp))]
    · exact hr'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsa'.trans hsa.symm) with rfl | rfl
  · exact ⟨r, hr, hgen (subset_adjoin K _ (by simp))⟩
  -- For the other sign of `√a`, take the conjugate root `r'`; then `r = z √b / r'`.
  obtain ⟨r', hr', hrr'⟩ := exists_sq_eq_sub_and_mul_eq hsa' hsb hpt hr (.inl ha)
  rw [mul_neg, sub_neg_eq_add] at hr'
  refine ⟨r', hr', hgen ?_⟩
  by_cases hr0 : r' = 0
  · obtain ⟨hx, hy⟩ := (algebraMap_add_algebraMap_mul_eq_zero_iff ha hsa (A := x) (B := y)).mp
      (by rw [← hr', hr0]; ring)
    have hr0' : r = 0 := by simpa [hx, hy] using hr
    rw [hr0']
    exact zero_mem _
  · rw [eq_div_of_mul_eq hr0 hrr']
    exact div_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin K _ (by simp)))
      (subset_adjoin K _ (by simp))

/-- **Generators above a given square root.** Let `a` not be a square, let `i` embed a conic field
`F` of `(a, b)` in an extension `Ω` of `K`, and let `sa ∈ Ω` be a square root of `a`. Then `F` is
generated by square roots `√a`, `√b` and `√(x + y √a)` such that `i` sends `√a` to `sa`. -/
theorem exists_apply_eq_and_adjoin_eq_top {Ω : Type*} [Field Ω] [Algebra K Ω]
    (h : IsConicFieldOf a b x y z F) (ha : ¬IsSquare a) (i : F →ₐ[K] Ω) {sa : Ω}
    (hsa : sa ^ 2 = algebraMap K Ω a) :
    ∃ sa₀ sb r : F, i sa₀ = sa ∧ sa₀ ^ 2 = algebraMap K F a ∧ sb ^ 2 = algebraMap K F b ∧
      r ^ 2 = algebraMap K F x + algebraMap K F y * sa₀ ∧ adjoin K {sa₀, sb, r} = ⊤ := by
  obtain ⟨-, -, sa', sb, -, hsa', hsb, -⟩ := isConicFieldOf_iff.mp h
  obtain ⟨sa₀, hi, hsa₀⟩ : ∃ sa₀ : F, i sa₀ = sa ∧ sa₀ ^ 2 = algebraMap K F a := by
    have h1 : i sa' ^ 2 = sa ^ 2 := by rw [← map_pow, hsa', hsa, i.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h1 | h1
    · exact ⟨sa', h1, hsa'⟩
    · exact ⟨-sa', by rw [map_neg, h1, neg_neg], by rw [neg_sq, hsa']⟩
  obtain ⟨r, hr, htop⟩ := h.exists_sq_eq_and_adjoin_eq_top ha hsa₀ hsb
  exact ⟨sa₀, sb, r, hi, hsa₀, hsb, hr, htop⟩

/-! ### Automorphisms that do not commute -/

/-- **Noncommuting automorphisms of a conic field.** In characteristic not two, let `a` and `b` be
nonzero and let `√a`, `√b` be square roots of them in a conic field of `(a, b)`. An automorphism
that negates `√a` does not commute with one that fixes `√a` and negates `√b`. -/
theorem not_commute [NeZero (2 : K)] (h : IsConicFieldOf a b x y z F) (ha : a ≠ 0) (hb : b ≠ 0)
    {sa sb : F} (hsa : sa ^ 2 = algebraMap K F a) (hsb : sb ^ 2 = algebraMap K F b)
    {σ φ : F ≃ₐ[K] F} (hσ : σ sa = -sa) (hφa : φ sa = sa) (hφb : φ sb = -sb) :
    ¬Commute σ φ := by
  have : NeZero (2 : F) :=
    NeZero.nat_of_injective (n := 2) (f := algebraMap K F) (algebraMap K F).injective
  have hne {s : F} {c : K} (hc : c ≠ 0) (hs : s ^ 2 = algebraMap K F c) : s ≠ 0 :=
    pow_ne_zero_iff two_ne_zero |>.mp (hs ▸ (_root_.map_ne_zero _).mpr hc)
  have hself {s : F} (hs : s = -s) : s = 0 :=
    (mul_eq_zero.mp (by linear_combination hs : (2 : F) * s = 0)).resolve_left two_ne_zero
  have hns : ¬IsSquare a := by
    rintro ⟨c, rfl⟩
    refine hne ha hsa (hself ?_)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsa.trans (by rw [map_mul, sq]) :
      sa ^ 2 = algebraMap K F c ^ 2) with rfl | rfl <;> simpa using hσ
  have hz := h.z_ne_zero hns
  obtain ⟨r, hr, -⟩ := h.exists_sq_eq_and_adjoin_eq_top hns hsa hsb
  obtain ⟨r', hr', hrr'⟩ :=
    exists_sq_eq_sub_and_mul_eq hsa hsb (isConicFieldOf_iff.mp h).2.1 hr (.inl hns)
  have hmul : r * r' ≠ 0 := hrr' ▸ mul_ne_zero ((_root_.map_ne_zero _).mpr hz) (hne hb hsb)
  -- `φ` negates `r r' = z √b`, and it sends `r` to `± r`, while `σ` sends `r` to `± r'`.
  have hφrr : φ r * φ r' = -(r * r') := by
    rw [← map_mul, hrr', map_mul, φ.commutes, hφb, mul_neg]
  have hφr : φ r = r ∨ φ r = -r := sq_eq_sq_iff_eq_or_eq_neg.mp (by
    rw [← map_pow, hr, map_add, map_mul, φ.commutes, φ.commutes, hφa])
  have hσr : σ r = r' ∨ σ r = -r' := sq_eq_sq_iff_eq_or_eq_neg.mp (by
    rw [← map_pow, hr, hr', map_add, map_mul, σ.commutes, σ.commutes, hσ, mul_neg, sub_eq_add_neg])
  intro hcomm
  have hfix : σ (φ r) = φ (σ r) := DFunLike.congr_fun hcomm.eq r
  refine hmul (hself ?_)
  rw [← hφrr]
  rcases hφr with h1 | h1 <;> rcases hσr with h2 | h2 <;>
    simp only [h1, h2, map_neg, neg_neg, neg_inj] at hfix ⊢ <;>
    first | linear_combination r * hfix | linear_combination -r * hfix

/-! ### The splitting field of a quartic -/

/-- **A conic field is a splitting field.** If `a` is not a square and `y ≠ 0`, which holds when
`b` is not a square (`TauCeti.IsConicFieldOf.y_ne_zero`), a conic field of `(a, b)` at `(x, y, z)`
is the splitting field over `K` of `X⁴ - 2x X² + b z²`. -/
theorem isSplittingField (h : IsConicFieldOf a b x y z F) (ha : ¬IsSquare a) (hy : y ≠ 0) :
    IsSplittingField K F (X ^ 4 - C (2 * x) * X ^ 2 + C (b * z ^ 2)) := by
  have hz' : algebraMap K F z ≠ 0 := (_root_.map_ne_zero _).mpr (h.z_ne_zero ha)
  have hy' : algebraMap K F y ≠ 0 := (_root_.map_ne_zero _).mpr hy
  obtain ⟨-, hpt, sa, sb, r, hsa, hsb, hr, htop⟩ := isConicFieldOf_iff.mp h
  obtain ⟨r', hr', hrr'⟩ := exists_sq_eq_sub_and_mul_eq hsa hsb hpt hr (.inl ha)
  have hmap := map_X_pow_four_sub_add_eq_mul hsb hr hr' hrr'
  refine IsSplittingField.of_adjoin_eq_top (S := {r, r'}) ?_ ?_ ?_
  · rw [hmap]
    exact ((Splits.X_sub_C r).mul (Splits.X_add_C r)).mul
      ((Splits.X_sub_C r').mul (Splits.X_add_C r'))
  · intro w hw
    rw [mem_rootSet', ← eval_map_algebraMap, hmap]
    refine ⟨by simp [X_sub_C_ne_zero, X_add_C_ne_zero], ?_⟩
    rcases hw with rfl | rfl <;> simp
  -- The roots `r, r'` generate `√a = (r² - x) / y` and `√b = r r' / z`.
  have hrR : r ∈ adjoin K {r, r'} := subset_adjoin K _ (by simp)
  have hr'R : r' ∈ adjoin K {r, r'} := subset_adjoin K _ (by simp)
  have hsaR : sa ∈ adjoin K {r, r'} := by
    rw [show sa = (r ^ 2 - algebraMap K F x) / algebraMap K F y by
      rw [eq_div_iff hy', hr]; ring]
    exact div_mem (sub_mem (pow_mem hrR 2) (IntermediateField.algebraMap_mem _ _))
      (IntermediateField.algebraMap_mem _ _)
  have hsbR : sb ∈ adjoin K {r, r'} := by
    rw [show sb = r * r' / algebraMap K F z by rw [eq_div_iff hz', hrr', mul_comm]]
    exact div_mem (mul_mem hrR hr'R) (IntermediateField.algebraMap_mem _ _)
  rw [eq_top_iff, ← htop, adjoin_le_iff]
  rintro w (rfl | rfl | rfl)
  exacts [hsaR, hsbR, hrR]

/-- **Uniqueness of conic fields.** If `a` is not a square and `y ≠ 0`, which holds when `b` is not
a square (`TauCeti.IsConicFieldOf.y_ne_zero`), any two conic fields of `(a, b)` at the same point
`(x, y, z)` are isomorphic over `K`. -/
theorem nonempty_algEquiv {F' : Type*} [Field F'] [Algebra K F'] (h : IsConicFieldOf a b x y z F)
    (h' : IsConicFieldOf a b x y z F') (ha : ¬IsSquare a) (hy : y ≠ 0) :
    Nonempty (F ≃ₐ[K] F') :=
  have := h.isSplittingField ha hy
  have := h'.isSplittingField ha hy
  ⟨(IsSplittingField.algEquiv F (X ^ 4 - C (2 * x) * X ^ 2 + C (b * z ^ 2))).trans
    (IsSplittingField.algEquiv F' (X ^ 4 - C (2 * x) * X ^ 2 + C (b * z ^ 2))).symm⟩

/-! ### The Galois group -/

/-- **Conic fields of a square class are cyclic.** If `2 ≠ 0` in `K`, `a, b` are not squares and
`a b` is a square, the Galois group over `K` of a conic field of `(a, b)` is cyclic (of order four,
by `TauCeti.IsConicFieldOf.finrank_eq`). -/
theorem isCyclic_algEquiv_of_isSquare_mul [NeZero (2 : K)] (h : IsConicFieldOf a b x y z F)
    (ha : ¬IsSquare a) (hb : ¬IsSquare b) (hab : IsSquare (a * b)) : IsCyclic (F ≃ₐ[K] F) := by
  obtain ⟨_, _, sa, sb, _, hsa, hsb, _⟩ := isConicFieldOf_iff.mp h
  -- This is the case `K(√a √b) = K` of `isCyclic_algEquiv_adjoin_mul`.
  have hfix : K⟮sa * sb⟯.fixingSubgroup = ⊤ := by
    rw [(TauCeti.IntermediateField.adjoin_simple_eq_bot_iff_isSquare
      (by rw [mul_pow, hsa, hsb, map_mul])).mpr hab, IntermediateField.fixingSubgroup_bot]
  exact (((MulEquiv.subgroupCongr hfix).trans Subgroup.topEquiv).symm.trans
    (fixingSubgroupEquiv _)).isCyclic.mpr (h.isCyclic_algEquiv_adjoin_mul ha hb hsa hsb)

/-- **Automorphisms of square one of a cyclic conic field.** If `2 ≠ 0` in `K`, `a, b` are not
squares and `a b` is a square, an automorphism over `K` of a conic field of `(a, b)` has square `1`
exactly when it fixes a given square root of `a`. -/
theorem sq_eq_one_iff_apply_eq_self [NeZero (2 : K)] (h : IsConicFieldOf a b x y z F)
    (ha : ¬IsSquare a) (hb : ¬IsSquare b) (hab : IsSquare (a * b)) {sa : F}
    (hsa : sa ^ 2 = algebraMap K F a) (σ : F ≃ₐ[K] F) : σ ^ 2 = 1 ↔ σ sa = sa := by
  have := h.finiteDimensional
  have := h.isGalois
  have := h.isCyclic_algEquiv_of_isSquare_mul ha hb hab
  -- The automorphisms fixing `√a` form the subgroup of order two of a cyclic group of order four.
  have hcard : Nat.card K⟮sa⟯.fixingSubgroup = 2 := by
    have hmul := Module.finrank_mul_finrank K K⟮sa⟯ F
    rw [TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hsa ha,
      h.finrank_eq ha hb, ite_eq_left hab] at hmul
    rw [IsGalois.card_fixingSubgroup_eq_finrank]
    omega
  have hmem : σ ∈ K⟮sa⟯.fixingSubgroup ↔ σ sa = sa := by
    simpa using forall_mem_adjoin_smul_eq_self_iff K (S := {sa}) σ
  rw [← hmem, ← Subgroup.zpowers_le, IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers, hcard,
    orderOf_dvd_iff_pow_eq_one]

/-- An automorphism of a conic field of `(a, b)` that fixes `√a` has square `1`. -/
private theorem mul_self_eq_one_of_apply_eq (h : IsConicFieldOf a b x y z F) (ha : ¬IsSquare a)
    {sa : F} (hsa : sa ^ 2 = algebraMap K F a) {φ : F ≃ₐ[K] F} (hφ : φ sa = sa) : φ * φ = 1 := by
  obtain ⟨_, _, _, sb, _, _, hsb, _⟩ := isConicFieldOf_iff.mp h
  obtain ⟨r, hr, htop⟩ := h.exists_sq_eq_and_adjoin_eq_top ha hsa hsb
  have hφr : φ r ^ 2 = r ^ 2 := by
    rw [← map_pow, hr, map_add, map_mul, φ.commutes, φ.commutes, hφ]
  refine TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top htop ?_
  rintro s (rfl | rfl | rfl)
  · simp [hφ]
  · rcases φ.apply_eq_or_eq_neg_of_sq_eq hsb with h1 | h1 <;> simp [h1]
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hφr with h1 | h1 <;> simp [h1]

/-- **The Galois group of a conic field is dihedral.** If `2 ≠ 0` in `K` and none of `a`, `b`,
`a b` is a square, the Galois group over `K` of a conic field of `(a, b)` is the dihedral group of
order eight. -/
theorem nonempty_dihedralGroup_mulEquiv [NeZero (2 : K)] (h : IsConicFieldOf a b x y z F)
    (ha : ¬IsSquare a) (hb : ¬IsSquare b) (hab : ¬IsSquare (a * b)) :
    Nonempty (DihedralGroup 4 ≃* (F ≃ₐ[K] F)) := by
  have := h.finiteDimensional
  have := h.isGalois
  obtain ⟨_, _, sa, sb, _, hsa, hsb, _⟩ := isConicFieldOf_iff.mp h
  -- An automorphism that fixes `√a` or `√b` has square `1`.
  have hA {φ : F ≃ₐ[K] F} (hφ : φ sa = sa) : φ * φ = 1 := h.mul_self_eq_one_of_apply_eq ha hsa hφ
  have hB {φ : F ≃ₐ[K] F} (hφ : φ sb = sb) : φ * φ = 1 :=
    (h.swap ha hb).mul_self_eq_one_of_apply_eq hb hsb hφ
  -- A generator `σ` of the Galois group over `K(√a √b)` has order four, so it negates `√b`.
  obtain ⟨σ, hσ⟩ : ∃ σ : F ≃ₐ[K] F, orderOf σ = 4 := by
    have := h.isCyclic_algEquiv_adjoin_mul ha hb hsa hsb
    obtain ⟨σ, hσ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := F ≃ₐ[K⟮sa * sb⟯] F)
    rw [IsGalois.card_aut_eq_finrank, h.finrank_adjoin_mul ha hb hsa hsb] at hσ
    exact ⟨_, (orderOf_injective _ (AlgEquiv.restrictScalarsHom_injective K) σ).trans hσ⟩
  have hσ1 : σ * σ ≠ 1 := fun h1 ↦ by
    have h2 := orderOf_dvd_of_pow_eq_one ((pow_two σ).trans h1)
    rw [hσ] at h2
    omega
  have hσb : σ sb = -sb := (σ.apply_eq_or_eq_neg_of_sq_eq hsb).resolve_left fun h1 ↦ hσ1 (hB h1)
  -- Some `τ` fixes `√a` and moves `√b`, since `√b ∉ K(√a)`.
  obtain ⟨τ, hτa, hτb⟩ : ∃ τ : F ≃ₐ[K] F, τ sa = sa ∧ τ sb ≠ sb := by
    have : NeZero (2 : K⟮sa⟯) := NeZero.nat_of_injective (n := 2) (f := algebraMap K K⟮sa⟯)
      (algebraMap K K⟮sa⟯).injective
    by_contra! hall
    obtain ⟨m, hm⟩ := mem_range_algebraMap_of_sq_eq_of_forall_apply_eq (K := K⟮sa⟯)
      (hsb.trans (IsScalarTower.algebraMap_apply K K⟮sa⟯ F b)) two_ne_zero
      fun τ ↦ hall (τ.restrictScalars K) (τ.commutes ⟨sa, mem_adjoin_simple_self K sa⟩)
    have hsbE : sb ∈ K⟮sa⟯ := by rw [← hm]; exact m.property
    have h4 := TauCeti.IntermediateField.finrank_adjoin_pair_eq_of_not_isSquare hsa hsb ha hb
    rw [ite_eq_right hab, Set.insert_eq, adjoin_union,
      sup_eq_left.mpr (adjoin_simple_le_iff.mpr hsbE),
      TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hsa ha] at h4
    omega
  -- So `τ` and `τ σ` are involutions, and their product is `σ`.
  have hs : τ * τ = 1 := hA hτa
  have ht : τ * σ * (τ * σ) = 1 := hB <| by
    simp [hσb, (τ.apply_eq_or_eq_neg_of_sq_eq hsb).resolve_left hτb]
  have hs1 : τ ≠ 1 := fun h1 ↦ hτb (by rw [h1, AlgEquiv.one_apply])
  have hst : τ * (τ * σ) = σ := by rw [← mul_assoc, hs, one_mul]
  have ht1 : τ * σ ≠ 1 := fun h1 ↦ hσ1 (by rw [← hst, h1, mul_one, hs])
  have hn : orderOf (τ * (τ * σ)) = 4 := by rw [hst, hσ]
  refine ⟨MulEquiv.ofBijective _
    ((TauCeti.dihedralHom_injective hs ht hs1 ht1 hn).bijective_of_nat_card_le ?_)⟩
  rw [IsGalois.card_aut_eq_finrank, h.finrank_eq ha hb, DihedralGroup.nat_card]
  simp [hab]

end IsConicFieldOf

end TauCeti
