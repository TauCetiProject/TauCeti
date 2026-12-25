/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.FieldTheory.IntermediateField.Quadratic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Int.Basic
import TauCeti.Algebra.Field.Basic
import TauCeti.Algebra.Group.Even
import TauCeti.Algebra.Squarefree

/-!
# Conic fields

Let `a, b` be elements of a field `K` that are not squares, and let `(x, y, z) ≠ 0` be a point of
the conic `x² - a y² - b z² = 0`. Adjoining to `K` square roots `√a`, `√b` and a square root of
`β = x + y √a` gives the *conic field* `F = K(√a, √b, √β)`. For `K = ℚ` these are the fields from
which Rédei symbols are built: `F` is cyclic of degree four over `K(√(ab))`, and the splitting
behaviour of primes in `F` defines the symbol.

This file defines the predicate `TauCeti.IsConicFieldOf` and proves the Galois structure of
conic fields in characteristic not two:

* `TauCeti.finrank_adjoin_pair_eq`: `[K(√a, √b) : K]` is `4`, or `2` when `ab` is a square;
* `TauCeti.IsConicFieldOf.finrank_eq`: `[F : K]` is `8`, or `4` when `ab` is a square;
* `TauCeti.IsConicFieldOf.isGalois`: `F / K` is Galois, being the splitting field of
  `(X² - a)(X² - b)(X⁴ - 2x X² + b z²)`;
* `TauCeti.IsConicFieldOf.swap`: `F` is also the conic field of `(b, a)` at `(2x, 2z, 2y)`;
* `TauCeti.IsConicFieldOf.isCyclic_algEquiv_adjoin_mul` and
  `TauCeti.IsConicFieldOf.finrank_adjoin_mul`: for any square roots `sa, sb` of `a, b` in `F`,
  the extension `F / K(sa sb)` is cyclic of degree four;
* `TauCeti.IsConicFieldOf.finrank_eq_of_squarefree`: for squarefree integers `a, b ≠ 1`, the
  degree over `ℚ` is `8`, or `4` when `a = b`.

The key point is that `β` is not a square in `E = K(√a, √b)`
(`TauCeti.notMem_adjoin_pair_of_sq_eq`): `β β' = b z²` for the conjugate `β' = x - y √a`,
so a square root of `β` in `E` would make `b` a square. The other roots of the quartic factor
are `±r'` with `r' = z √b / r`, and an automorphism over `K(√(ab))` moving `√a` sends `r` to
`±r'` and has order four.

## References

* P. Stevenhagen, *Rédei reciprocity, governing fields, and negative Pell*, Math. Proc.
  Cambridge Philos. Soc. 172 (2022), Lemma 5.1 and Corollaries 5.2–5.3;
  [arXiv:1806.06250](https://arxiv.org/abs/1806.06250).
-/

public section

open IntermediateField Polynomial

namespace TauCeti

variable {K : Type*} [Field K]

/-- `F` is the *conic field* of `(a, b)` at the point `(x, y, z)`: the point is a nonzero
solution of `x² - a y² - b z² = 0`, and `F` is generated over `K` by elements `sa, sb, r` with
`sa² = a`, `sb² = b` and `r² = x + y sa`. -/
def IsConicFieldOf (a b x y z : K) (F : Type*) [Field F] [Algebra K F] : Prop :=
  (x, y, z) ≠ 0 ∧ x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0 ∧
    ∃ sa sb r : F, sa ^ 2 = algebraMap K F a ∧ sb ^ 2 = algebraMap K F b ∧
      r ^ 2 = algebraMap K F x + algebraMap K F y * sa ∧ adjoin K {sa, sb, r} = ⊤

variable {F : Type*} [Field F] [Algebra K F] {a b x y z : K}

/-- The defining unfolding of `TauCeti.IsConicFieldOf`. -/
theorem isConicFieldOf_iff :
    IsConicFieldOf a b x y z F ↔ (x, y, z) ≠ 0 ∧ x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0 ∧
      ∃ sa sb r : F, sa ^ 2 = algebraMap K F a ∧ sb ^ 2 = algebraMap K F b ∧
        r ^ 2 = algebraMap K F x + algebraMap K F y * sa ∧ adjoin K {sa, sb, r} = ⊤ :=
  Iff.rfl

/-! ### Points of the conic and square roots -/

/-- A nonzero point of `x² - a y² - b z² = 0` with `a` not a square has `z ≠ 0`. -/
private theorem ne_zero_of_conic (ha : ¬IsSquare a) (hne : (x, y, z) ≠ 0)
    (hpt : x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0) : z ≠ 0 := by
  rintro rfl
  by_cases hy : y = 0
  · subst hy
    exact hne (by simp_all)
  · exact ha ⟨x / y, by field_simp; linear_combination -hpt⟩

variable {sa sb r : F}

/-- `1` and a square root of a non-square are linearly independent over `K`. -/
private theorem eq_zero_of_add_mul_eq_zero (hsa : sa ^ 2 = algebraMap K F a) (ha : ¬IsSquare a)
    {A B : K} (h : algebraMap K F A + algebraMap K F B * sa = 0) : A = 0 ∧ B = 0 := by
  have hB : B = 0 := by
    by_contra hB
    refine notMem_range_algebraMap_of_sq_eq_of_not_isSquare ha hsa ⟨-A / B, ?_⟩
    have : algebraMap K F B ≠ 0 := (_root_.map_ne_zero _).mpr hB
    rw [map_div₀, map_neg]
    field_simp
    linear_combination -h
  subst hB
  exact ⟨by simpa using h, rfl⟩

/-- If an element of `K(sa)` squares to `X + Y sa`, then its norm shows that `X² - a Y²` is a
square in `K`. -/
private theorem isSquare_sq_sub_mul_sq_of_mem_adjoin (hsa : sa ^ 2 = algebraMap K F a)
    (ha : ¬IsSquare a) {X Y : K} {w : F} (hw : w ∈ K⟮sa⟯)
    (hw2 : w ^ 2 = algebraMap K F X + algebraMap K F Y * sa) : IsSquare (X ^ 2 - a * Y ^ 2) := by
  have hx2 : sa ^ 2 ∈ (⊥ : IntermediateField K F) := hsa ▸ IntermediateField.algebraMap_mem _ _
  obtain ⟨p, q, hp, hq, rfl⟩ :=
    (TauCeti.IntermediateField.mem_sup_adjoin_sq hx2).mp (by rwa [bot_sup_eq])
  obtain ⟨p, rfl⟩ := mem_bot.mp hp
  obtain ⟨q, rfl⟩ := mem_bot.mp hq
  obtain ⟨h1, h2⟩ := eq_zero_of_add_mul_eq_zero hsa ha (A := p ^ 2 + a * q ^ 2 - X)
    (B := 2 * p * q - Y) (by
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
      linear_combination hw2 - algebraMap K F q ^ 2 * hsa)
  exact ⟨p ^ 2 - a * q ^ 2, by
    linear_combination (-(X + (p ^ 2 + a * q ^ 2))) * h1 + (a * (Y + 2 * p * q)) * h2⟩

/-- On a conic field, the square root `r` of `x + y sa` is nonzero. -/
private theorem ne_zero_of_sq_eq (hsa : sa ^ 2 = algebraMap K F a) (ha : ¬IsSquare a) (hb : b ≠ 0)
    (hz : z ≠ 0) (hpt : x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0)
    (hr : r ^ 2 = algebraMap K F x + algebraMap K F y * sa) : r ≠ 0 := by
  rintro rfl
  obtain ⟨rfl, rfl⟩ := eq_zero_of_add_mul_eq_zero hsa ha (A := x) (B := y) (by
    rw [← hr]; ring)
  have : b * z ^ 2 = 0 := by linear_combination -hpt
  simp [hb, hz] at this

/-- The conjugate root `z sb / r` squares to `x - y sa`. -/
private theorem conj_sq_eq (hsa : sa ^ 2 = algebraMap K F a) (hsb : sb ^ 2 = algebraMap K F b)
    (hpt : x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0)
    (hr : r ^ 2 = algebraMap K F x + algebraMap K F y * sa) (hr0 : r ≠ 0) :
    (algebraMap K F z * sb / r) ^ 2 = algebraMap K F x - algebraMap K F y * sa := by
  have hpt' := congrArg (algebraMap K F) hpt
  simp only [map_sub, map_mul, map_pow, map_zero] at hpt'
  rw [div_pow, mul_pow, hsb, div_eq_iff (pow_ne_zero 2 hr0), hr]
  linear_combination -hpt' + algebraMap K F y ^ 2 * hsa

/-! ### The degree -/

open Classical in
/-- The biquadratic degree: for `a, b` not squares, `[K(sa, sb) : K]` is `2` when `ab` is a
square and `4` otherwise. -/
theorem finrank_adjoin_pair_eq [NeZero (2 : K)] (hsa : sa ^ 2 = algebraMap K F a)
    (hsb : sb ^ 2 = algebraMap K F b) (ha : ¬IsSquare a) (hb : ¬IsSquare b) :
    Module.finrank K (adjoin K {sa, sb}) = if IsSquare (a * b) then 2 else 4 := by
  have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
  have h2a := TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hsa ha
  rw [Set.insert_eq, adjoin_union]
  split_ifs with hab
  · rwa [sup_eq_left.mpr (adjoin_simple_le_iff.mpr
      (TauCeti.IntermediateField.mem_adjoin_simple_of_isSquare_mul hsa hsb ha0 hab))]
  · have : FiniteDimensional K K⟮sa⟯ := .of_finrank_pos (by omega)
    have hsbE : sb ∉ K⟮sa⟯ := fun hmem ↦ hab <|
      TauCeti.IntermediateField.isSquare_mul_of_adjoin_simple_eq hsa hsb
        (IntermediateField.eq_of_le_of_finrank_eq (adjoin_simple_le_iff.mpr hmem) (by
          rw [h2a,
            TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hsb hb])).symm
    rw [K⟮sa⟯.finrank_sup_adjoin_simple_eq_mul_two
      (hsb ▸ IntermediateField.algebraMap_mem _ _) hsbE, h2a]

/-- **`β` is not a square in `K(√a, √b)`.** If `r² = x + y sa` for a nonzero point of
`x² - a y² - b z² = 0` with `a, b` not squares, then `r ∉ K(sa, sb)`: otherwise the norm
`(x + y √a)(x - y √a) = b z²` would make `b` a square. -/
theorem notMem_adjoin_pair_of_sq_eq [NeZero (2 : K)] (hsa : sa ^ 2 = algebraMap K F a)
    (hsb : sb ^ 2 = algebraMap K F b) (ha : ¬IsSquare a) (hb : ¬IsSquare b) (hz : z ≠ 0)
    (hpt : x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0)
    (hr : r ^ 2 = algebraMap K F x + algebraMap K F y * sa) : r ∉ adjoin K {sa, sb} := by
  have hb0 : b ≠ 0 := by rintro rfl; exact hb ⟨0, by simp⟩
  have : NeZero (2 : F) :=
    NeZero.nat_of_injective (n := 2) (f := algebraMap K F) (algebraMap K F).injective
  -- First case: `r ∈ K(sa)`, so `x² - a y² = z² b` is a square.
  have h1 : r ∉ K⟮sa⟯ := fun hmem ↦ hb <| (IsUnit.isSquare_sq_mul_iff hz.isUnit).mp <| by
    simpa [show x ^ 2 - a * y ^ 2 = z ^ 2 * b by linear_combination hpt] using
      isSquare_sq_sub_mul_sq_of_mem_adjoin hsa ha hmem hr
  intro hmem
  rw [Set.insert_eq, adjoin_union] at hmem
  by_cases hsbE : sb ∈ K⟮sa⟯
  · exact h1 (by rwa [sup_eq_left.mpr (adjoin_simple_le_iff.mpr hsbE)] at hmem)
  have hsb2 : sb ^ 2 ∈ K⟮sa⟯ := hsb ▸ IntermediateField.algebraMap_mem _ _
  obtain ⟨u, v, hu, hv, rfl⟩ :=
    TauCeti.IntermediateField.exists_add_mul_of_mem_sup_adjoin_sq hsb2 hmem
  have hr2 : (u + v * sb) ^ 2 ∈ K⟮sa⟯ := by
    rw [hr]
    exact add_mem (IntermediateField.algebraMap_mem _ _)
      (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self K sa))
  rcases mul_eq_zero.mp ((TauCeti.add_mul_sq_mem_iff_mul_eq_zero hsb2 hsbE hu hv).mp hr2) with
    rfl | rfl
  · -- Second case: `r = v sb` with `v ∈ K(sa)`, so `(b v)² = b x + b y sa` and
    -- `(b x)² - a (b y)² = (b z)² b` is a square.
    rw [zero_add] at hr
    refine hb ((IsUnit.isSquare_sq_mul_iff (mul_ne_zero hb0 hz).isUnit).mp ?_)
    have hbv : (algebraMap K F b * v) ^ 2 =
        algebraMap K F (b * x) + algebraMap K F (b * y) * sa := by
      simp only [map_mul]
      linear_combination algebraMap K F b * hr - algebraMap K F b * v ^ 2 * hsb
    simpa [show (b * x) ^ 2 - a * (b * y) ^ 2 = (b * z) ^ 2 * b by linear_combination b ^ 2 * hpt]
      using isSquare_sq_sub_mul_sq_of_mem_adjoin hsa ha
        (mul_mem (IntermediateField.algebraMap_mem _ _) hv) hbv
  · exact h1 (by simpa using hu)

namespace IsConicFieldOf

/-- A nonzero point of the conic of `(a, b)` with `a` not a square has third coordinate
`z ≠ 0`. -/
theorem z_ne_zero (h : IsConicFieldOf a b x y z F) (ha : ¬IsSquare a) : z ≠ 0 :=
  ne_zero_of_conic ha h.1 h.2.1

/-- A conic field is finite-dimensional. -/
theorem finiteDimensional (h : IsConicFieldOf a b x y z F) : FiniteDimensional K F := by
  obtain ⟨-, -, sa, sb, r, hsa, hsb, hr, htop⟩ := h
  have hint : ∀ {w : F} {c : F}, IsIntegral K c → w ^ 2 = c → IsIntegral K w :=
    fun hc hw ↦ IsIntegral.of_pow two_pos (hw ▸ hc)
  have hsa' : IsIntegral K sa := hint isIntegral_algebraMap hsa
  have hfin : FiniteDimensional K (adjoin K {sa, sb, r}) := by
    refine finiteDimensional_adjoin ?_
    rintro w (rfl | rfl | rfl)
    exacts [hsa', hint isIntegral_algebraMap hsb,
      hint (isIntegral_algebraMap.add (isIntegral_algebraMap.mul hsa')) hr]
  rw [htop] at hfin
  exact (topEquiv : (⊤ : IntermediateField K F) ≃ₐ[K] F).toLinearEquiv.finiteDimensional

open Classical in
/-- **Degree of a conic field.** For `a, b` not squares, a conic field of `(a, b)` has degree
`4` over `K` when `ab` is a square and `8` otherwise. -/
theorem finrank_eq [NeZero (2 : K)] (h : IsConicFieldOf a b x y z F) (ha : ¬IsSquare a)
    (hb : ¬IsSquare b) : Module.finrank K F = if IsSquare (a * b) then 4 else 8 := by
  have hz := h.z_ne_zero ha
  obtain ⟨-, hpt, sa, sb, r, hsa, hsb, hr, htop⟩ := h
  have hr2 : r ^ 2 ∈ adjoin K {sa, sb} := by
    rw [hr]
    exact add_mem (IntermediateField.algebraMap_mem _ _)
      (mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ (by simp)))
  rw [← finrank_top', ← htop, show ({sa, sb, r} : Set F) = {sa, sb} ∪ {r} by
      rw [Set.insert_union, Set.singleton_union], adjoin_union,
    finrank_sup_adjoin_simple_eq_mul_two _ hr2
      (notMem_adjoin_pair_of_sq_eq hsa hsb ha hb hz hpt hr),
    finrank_adjoin_pair_eq hsa hsb ha hb]
  split_ifs <;> rfl

/-- **A conic field is normal.** For `a` not a square and `b ≠ 0`, a conic field of `(a, b)` is
the splitting field over `K` of `(X² - a)(X² - b)(X⁴ - 2x X² + b z²)`, whose last factor has the
roots `±r` and `±z sb / r`. -/
theorem normal (h : IsConicFieldOf a b x y z F) (ha : ¬IsSquare a) (hb : b ≠ 0) : Normal K F := by
  have hz := h.z_ne_zero ha
  obtain ⟨-, hpt, sa, sb, r, hsa, hsb, hr, htop⟩ := h
  have hr0 := ne_zero_of_sq_eq hsa ha hb hz hpt hr
  set r' := algebraMap K F z * sb / r
  have hr' : r' ^ 2 = _ := conj_sq_eq hsa hsb hpt hr hr0
  have hpt' := congrArg (algebraMap K F) hpt
  simp only [map_sub, map_mul, map_pow, map_zero] at hpt'
  have h2x : algebraMap K F (2 * x) = r ^ 2 + r' ^ 2 := by
    rw [hr, hr', map_mul, map_ofNat]; ring
  have hbz : algebraMap K F (b * z ^ 2) = r ^ 2 * r' ^ 2 := by
    rw [hr, hr', map_mul, map_pow]
    linear_combination -hpt' + algebraMap K F y ^ 2 * hsa
  let p : K[X] := (X ^ 2 - C a) * (X ^ 2 - C b) * (X ^ 4 - C (2 * x) * X ^ 2 + C (b * z ^ 2))
  have hmap : p.map (algebraMap K F) = (X - C sa) * (X + C sa) * ((X - C sb) * (X + C sb)) *
      ((X - C r) * (X + C r) * ((X - C r') * (X + C r'))) := by
    simp only [p, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      map_X, map_C, h2x, hbz, ← hsa, ← hsb]
    simp only [C_add, C_mul, C_pow]
    ring
  have hlin : ∀ w : F, ((X - C w) * (X + C w)).Splits :=
    fun w ↦ (Splits.X_sub_C w).mul (Splits.X_add_C w)
  have hsplits : (p.map (algebraMap K F)).Splits := by
    rw [hmap]
    exact ((hlin sa).mul (hlin sb)).mul ((hlin r).mul (hlin r'))
  have hp0 : p ≠ 0 := fun h0 ↦ by
    have hne : p.map (algebraMap K F) ≠ 0 := by
      rw [hmap]
      simp only [ne_eq, mul_eq_zero, X_sub_C_ne_zero, X_add_C_ne_zero, or_self, not_false_eq_true]
    simp [h0] at hne
  have hroot : ∀ w : F, (p.map (algebraMap K F)).eval w = 0 → w ∈ p.rootSet F := fun w hw ↦
    mem_rootSet.mpr ⟨hp0, by rwa [← eval_map_algebraMap]⟩
  have : p.IsSplittingField K F := by
    rw [isSplittingField_iff_intermediateField]
    refine ⟨hsplits, eq_top_iff.mpr ?_⟩
    rw [← htop, adjoin_le_iff]
    rintro w (rfl | rfl | rfl) <;> exact subset_adjoin _ _ (hroot _ (by rw [hmap]; simp))
  exact Normal.of_isSplittingField p

/-- In characteristic not two, a conic field of `(a, b)` with `a` not a square and `b ≠ 0` is
separable over `K`: it is generated by square roots of nonzero elements. -/
theorem isSeparable [NeZero (2 : K)] (h : IsConicFieldOf a b x y z F) (ha : ¬IsSquare a)
    (hb : b ≠ 0) : Algebra.IsSeparable K F := by
  have hz := h.z_ne_zero ha
  obtain ⟨-, hpt, sa, sb, r, hsa, hsb, hr, htop⟩ := h
  have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
  have hr0 := ne_zero_of_sq_eq hsa ha hb hz hpt hr
  -- A square root of a nonzero element is a root of the separable polynomial `X² - c`.
  have hsq : ∀ {c : K} {w : F}, c ≠ 0 → w ^ 2 = algebraMap K F c → IsSeparable K w :=
    fun hc hw ↦ (separable_X_pow_sub_C _ (by exact_mod_cast two_ne_zero (α := K)) hc).of_dvd
      (minpoly.dvd K _ (by simp [hw]))
  have hsa' : IsSeparable K sa := hsq ha0 hsa
  have : Algebra.IsSeparable K K⟮sa⟯ :=
    (isSeparable_adjoin_iff_isSeparable K F).mpr (by simpa using hsa')
  have : NeZero (2 : K⟮sa⟯) := NeZero.nat_of_injective (n := 2)
    (f := algebraMap K K⟮sa⟯) (algebraMap K K⟮sa⟯).injective
  -- `r` is a square root of the nonzero element `x + y sa` of `K(sa)`.
  let β : K⟮sa⟯ := ⟨algebraMap K F x + algebraMap K F y * sa, add_mem
    (IntermediateField.algebraMap_mem _ _)
    (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self K sa))⟩
  have hβ : β ≠ 0 := fun h0 ↦ hr0 (pow_eq_zero_iff two_ne_zero |>.mp (by
    rw [hr]; exact congrArg Subtype.val h0))
  have hr' : IsSeparable K r := IsSeparable.of_algebra_isSeparable_of_isSeparable K <|
    (separable_X_pow_sub_C β (by exact_mod_cast two_ne_zero (α := K⟮sa⟯)) hβ).of_dvd
      (minpoly.dvd _ _ (by simp [β, hr]))
  have hsep : Algebra.IsSeparable K (adjoin K {sa, sb, r}) := by
    refine (isSeparable_adjoin_iff_isSeparable K F).mpr ?_
    rintro w (rfl | rfl | rfl)
    exacts [hsa', hsq hb hsb, hr']
  rw [htop] at hsep
  exact Algebra.IsSeparable.of_algHom K (⊤ : IntermediateField K F)
    (topEquiv : (⊤ : IntermediateField K F) ≃ₐ[K] F).symm.toAlgHom

/-- **A conic field is Galois.** In characteristic not two, a conic field of `(a, b)` with `a`
not a square and `b ≠ 0` is Galois over `K`. -/
theorem isGalois [NeZero (2 : K)] (h : IsConicFieldOf a b x y z F) (ha : ¬IsSquare a)
    (hb : b ≠ 0) : IsGalois K F :=
  isGalois_iff.mpr ⟨h.isSeparable ha hb, h.normal ha hb⟩

/-- **Symmetry of conic fields.** In characteristic not two, a conic field of `(a, b)` at
`(x, y, z)`, with `a, b` not squares, is also the conic field of `(b, a)` at `(2x, 2z, 2y)`: with
`r' = z sb / r`, the element `r + r'` squares to `2x + 2z sb`. -/
theorem swap [NeZero (2 : K)] (h : IsConicFieldOf a b x y z F) (ha : ¬IsSquare a)
    (hb : ¬IsSquare b) : IsConicFieldOf b a (2 * x) (2 * z) (2 * y) F := by
  have hz := h.z_ne_zero ha
  obtain ⟨hne, hpt, sa, sb, r, hsa, hsb, hr, htop⟩ := h
  have hb0 : b ≠ 0 := by rintro rfl; exact hb ⟨0, by simp⟩
  have : NeZero (2 : F) :=
    NeZero.nat_of_injective (n := 2) (f := algebraMap K F) (algebraMap K F).injective
  have hr0 := ne_zero_of_sq_eq hsa ha hb0 hz hpt hr
  set r' := algebraMap K F z * sb / r
  have hr' : r' ^ 2 = _ := conj_sq_eq hsa hsb hpt hr hr0
  have hrr' : r * r' = algebraMap K F z * sb := mul_div_cancel₀ _ hr0
  have hs2 : (r + r') ^ 2 = algebraMap K F (2 * x) + algebraMap K F (2 * z) * sb := by
    simp only [map_mul, map_ofNat]
    linear_combination hr + hr' + 2 * hrr'
  have hs0 : r + r' ≠ 0 := fun h0 ↦ hz <| by
    obtain ⟨-, h2z⟩ := eq_zero_of_add_mul_eq_zero hsb hb (by rw [← hs2, h0]; ring)
    exact (mul_eq_zero.mp h2z).resolve_left two_ne_zero
  have hsd : (r + r') * (r - r') = algebraMap K F (2 * y) * sa := by
    simp only [map_mul, map_ofNat]
    linear_combination hr - hr'
  refine ⟨fun h0 ↦ hne ?_, by linear_combination 4 * hpt, sb, sa, r + r', hsb, hsa, hs2, ?_⟩
  · simp only [Prod.mk_eq_zero, mul_eq_zero, two_ne_zero, false_or] at h0 ⊢
    exact ⟨h0.1, h0.2.2, h0.2.1⟩
  -- `r = (s + 2 y sa / s) / 2` for `s = r + r'`.
  have hsa' : sa ∈ adjoin K {sb, sa, r + r'} := subset_adjoin _ _ (by simp)
  have hs' : r + r' ∈ adjoin K {sb, sa, r + r'} := subset_adjoin _ _ (by simp)
  have hrM : r ∈ adjoin K {sb, sa, r + r'} := by
    have hreq : r = algebraMap K F 2⁻¹ * ((r + r') + algebraMap K F (2 * y) * sa / (r + r')) := by
      rw [← hsd, mul_div_cancel_left₀ _ hs0, map_inv₀, map_ofNat]
      field_simp
      ring
    have := mul_mem (IntermediateField.algebraMap_mem _ (2⁻¹ : K))
      (add_mem hs' (div_mem (mul_mem (IntermediateField.algebraMap_mem _ (2 * y)) hsa') hs'))
    rwa [← hreq] at this
  rw [eq_top_iff, ← htop, adjoin_le_iff]
  rintro w (rfl | rfl | rfl)
  exacts [hsa', subset_adjoin _ _ (by simp), hrM]

/-- For `a, b` not squares and any square roots `sa, sb` of `a, b` in a conic field `F`, the field
`K(sa sb)` has degree `1` over `K` when `ab` is a square and `2` otherwise, so
`[F : K(sa sb)] = 4`. -/
theorem finrank_adjoin_mul [NeZero (2 : K)] (h : IsConicFieldOf a b x y z F) (ha : ¬IsSquare a)
    (hb : ¬IsSquare b) {sa sb : F} (hsa : sa ^ 2 = algebraMap K F a)
    (hsb : sb ^ 2 = algebraMap K F b) : Module.finrank K⟮sa * sb⟯ F = 4 := by
  classical
  have := h.finiteDimensional
  have hmul := Module.finrank_mul_finrank K K⟮sa * sb⟯ F
  have hsasb : (sa * sb) ^ 2 = algebraMap K F (a * b) := by rw [mul_pow, hsa, hsb, map_mul]
  have h1 : Module.finrank K K⟮sa * sb⟯ = if IsSquare (a * b) then 1 else 2 := by
    split_ifs with hab
    · rw [(TauCeti.IntermediateField.adjoin_simple_eq_bot_iff_isSquare hsasb).mpr hab,
        IntermediateField.finrank_bot]
    · exact TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hsasb hab
  rw [h.finrank_eq ha hb, h1] at hmul
  split_ifs at hmul <;> omega

/-- For `a, b` not squares, a square root `sa` of `a` does not lie in `K(sa sb)`: otherwise
`sa = q sa sb` for some `q ∈ K`, and `sb = q⁻¹` would lie in `K`. -/
private theorem notMem_adjoin_mul [NeZero (2 : K)] {sa sb : F} (hsa : sa ^ 2 = algebraMap K F a)
    (hsb : sb ^ 2 = algebraMap K F b) (ha : ¬IsSquare a) (hb : ¬IsSquare b) :
    sa ∉ K⟮sa * sb⟯ := fun hmem ↦ by
  have hsab : (sa * sb) ^ 2 = algebraMap K F (a * b) := by rw [mul_pow, hsa, hsb, map_mul]
  have hsa0 : sa ≠ 0 := by
    rintro rfl
    exact notMem_range_algebraMap_of_sq_eq_of_not_isSquare ha hsa ⟨0, map_zero _⟩
  obtain ⟨q, hq⟩ := TauCeti.IntermediateField.exists_algebraMap_mul_eq_of_mem_adjoin_simple
    hsab hsa hmem (by rw [mem_bot]; exact notMem_range_algebraMap_of_sq_eq_of_not_isSquare ha hsa)
  have hq1 : algebraMap K F q * sb = 1 := mul_left_cancel₀ hsa0 (by linear_combination hq)
  exact notMem_range_algebraMap_of_sq_eq_of_not_isSquare hb hsb
    ⟨q⁻¹, by rw [map_inv₀, eq_inv_of_mul_eq_one_right hq1]⟩

/-- An automorphism over an intermediate field that negates `sa` and `sb` squares to `-1` on the
square root `r` of `x + y sa`, since it exchanges `r` with `±z sb / r` up to sign. -/
private theorem sq_apply_eq_neg {E : Type*} [Field E] [Algebra K E] [Algebra E F]
    [IsScalarTower K E F] (hsa : sa ^ 2 = algebraMap K F a) (hsb : sb ^ 2 = algebraMap K F b)
    (hb : b ≠ 0) (hz : z ≠ 0) (hpt : x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0)
    (hr : r ^ 2 = algebraMap K F x + algebraMap K F y * sa) (hr0 : r ≠ 0) (σ : F ≃ₐ[E] F)
    (hσa : σ sa = -sa) (hσb : σ sb = -sb) : (σ ^ 2) r = -r := by
  have hσK : ∀ c : K, σ (algebraMap K F c) = algebraMap K F c := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K E F, σ.commutes]
  set r' := algebraMap K F z * sb / r
  have hr' : r' ^ 2 = _ := conj_sq_eq hsa hsb hpt hr hr0
  have hsb0 : sb ≠ 0 := fun h0 ↦ hb <| (algebraMap K F).injective <| by
    rw [map_zero, ← hsb, h0, zero_pow two_ne_zero]
  have hr'0 : r' ≠ 0 := div_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr hz) hsb0) hr0
  have hrr' : r * r' = algebraMap K F z * sb := mul_div_cancel₀ _ hr0
  have hσrr' : σ r * σ r' = -(r * r') := by
    rw [← map_mul, hrr', map_mul, hσK, hσb, mul_neg]
  have hσr : σ r ^ 2 = r' ^ 2 := by
    rw [← map_pow, hr, map_add, map_mul, hσK, hσK, hσa, hr']
    ring
  rw [pow_two, AlgEquiv.mul_apply]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hσr with h1 | h1
  · rw [h1] at hσrr' ⊢
    exact mul_left_cancel₀ hr'0 (by linear_combination hσrr')
  · rw [h1] at hσrr'
    rw [h1, map_neg]
    exact neg_eq_iff_eq_neg.mpr (mul_left_cancel₀ hr'0 (by linear_combination -hσrr'))

/-- **The cyclic quartic structure of a conic field.** In characteristic not two, for `a, b` not
squares and any square roots `sa, sb` of `a, b` in a conic field `F` of `(a, b)`, the extension
`F / K(sa sb)` is cyclic (of degree four, by `TauCeti.IsConicFieldOf.finrank_adjoin_mul`). An
automorphism moving `sa` has order four. -/
theorem isCyclic_algEquiv_adjoin_mul [NeZero (2 : K)] (h : IsConicFieldOf a b x y z F)
    (ha : ¬IsSquare a) (hb : ¬IsSquare b) {sa sb : F} (hsa : sa ^ 2 = algebraMap K F a)
    (hsb : sb ^ 2 = algebraMap K F b) : IsCyclic (F ≃ₐ[K⟮sa * sb⟯] F) := by
  have hz := h.z_ne_zero ha
  have hb0 : b ≠ 0 := by rintro rfl; exact hb ⟨0, by simp⟩
  have := h.finiteDimensional
  have := h.isGalois ha hb0
  obtain ⟨-, hpt, sa₀, sb₀, r, hsa₀, hsb₀, hr, -⟩ := id h
  have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
  have hsq : ∀ {u v : F}, u ^ 2 = algebraMap K F a → v ^ 2 = algebraMap K F b →
      (u * v) ^ 2 = algebraMap K F (a * b) := fun hu hv ↦ by rw [mul_pow, hu, hv, map_mul]
  -- The field `K(sa sb)` does not depend on the choice of square roots.
  rw [TauCeti.IntermediateField.adjoin_simple_eq_of_isSquare_mul (hsq hsa hsb) (hsq hsa₀ hsb₀)
    (mul_ne_zero ha0 hb0) (mul_ne_zero ha0 hb0) ⟨a * b, rfl⟩]
  have hcard : Nat.card (F ≃ₐ[K⟮sa₀ * sb₀⟯] F) = 4 := by
    rw [IsGalois.card_aut_eq_finrank]
    exact h.finrank_adjoin_mul ha hb hsa₀ hsb₀
  have hsa0 : sa₀ ≠ 0 := fun h0 ↦ ha0 <| (algebraMap K F).injective <| by
    rw [map_zero, ← hsa₀, h0, zero_pow two_ne_zero]
  have hsa_notMem := notMem_adjoin_mul hsa₀ hsb₀ ha hb
  -- So some automorphism over `K(sa₀ sb₀)` moves `sa₀`; it negates `sa₀` and `sb₀`.
  obtain ⟨σ, hσ⟩ : ∃ σ : F ≃ₐ[K⟮sa₀ * sb₀⟯] F, σ sa₀ ≠ sa₀ := by
    by_contra! hall
    obtain ⟨w, hw⟩ := mem_bot.mp ((IsGalois.mem_bot_iff_fixed sa₀).mpr hall)
    have hw' : (w : F) = sa₀ := hw
    have hmem := w.property
    rw [hw'] at hmem
    exact hsa_notMem hmem
  have hσK : ∀ c : K, σ (algebraMap K F c) = algebraMap K F c := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K K⟮sa₀ * sb₀⟯ F, σ.commutes]
  have hσa : σ sa₀ = -sa₀ := by
    have : σ sa₀ ^ 2 = sa₀ ^ 2 := by rw [← map_pow, hsa₀, hσK]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp this).resolve_left hσ
  have hσab : σ (sa₀ * sb₀) = sa₀ * sb₀ := σ.commutes ⟨sa₀ * sb₀, mem_adjoin_simple_self K _⟩
  have hσb : σ sb₀ = -sb₀ := by
    rw [map_mul, hσa] at hσab
    exact mul_left_cancel₀ hsa0 (by linear_combination -hσab)
  -- `σ²` negates `r`, so `σ` has order four.
  have hr0 := ne_zero_of_sq_eq hsa₀ ha hb0 hz hpt hr
  have hσ2 := sq_apply_eq_neg hsa₀ hsb₀ hb0 hz hpt hr hr0 σ hσa hσb
  have : NeZero (2 : F) :=
    NeZero.nat_of_injective (n := 2) (f := algebraMap K F) (algebraMap K F).injective
  have horder : orderOf σ = 4 := by
    refine orderOf_eq_prime_pow (p := 2) (n := 1) (fun h1 ↦ hr0 ?_) ?_
    · rw [pow_one] at h1
      rw [h1, AlgEquiv.one_apply] at hσ2
      have h2r : (2 : F) * r = 0 := by linear_combination hσ2
      exact (mul_eq_zero.mp h2r).resolve_left two_ne_zero
    · have := pow_card_eq_one' (x := σ)
      rwa [hcard] at this
  exact isCyclic_of_orderOf_eq_card σ (horder.trans hcard.symm)

/-- **Degree of a rational conic field.** For squarefree integers `a, b ≠ 1`, a conic field of
`(a, b)` over `ℚ` has degree `4` when `a = b` and `8` otherwise. -/
theorem finrank_eq_of_squarefree {a b : ℤ} {x y z : ℚ} [Algebra ℚ F]
    (h : IsConicFieldOf (a : ℚ) b x y z F) (ha : Squarefree a) (hb : Squarefree b) (ha1 : a ≠ 1)
    (hb1 : b ≠ 1) : Module.finrank ℚ F = if a = b then 4 else 8 := by
  have hab : IsSquare ((a : ℚ) * b) ↔ a = b := by
    rw [← Int.cast_mul, Rat.isSquare_intCast_iff]
    exact ⟨Int.eq_of_squarefree_of_isSquare_mul ha hb, by rintro rfl; exact ⟨a, rfl⟩⟩
  rw [h.finrank_eq (ha.isSquare_intCast_rat_iff_eq_one.not.mpr ha1)
    (hb.isSquare_intCast_rat_iff_eq_one.not.mpr hb1)]
  simp only [hab]

end IsConicFieldOf

end TauCeti
