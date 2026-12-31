/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Redei.MinimalRamification
import TauCeti.Algebra.Field.Basic
import TauCeti.FieldTheory.Galois.SquareRoot.SquareClass
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.NumberTheory.Padics.PadicVal.BinaryForm
import TauCeti.NumberTheory.Redei.ConicField.GaloisGroup

/-!
# Points of the conic with a two-minimal conic field

Let `F = ℚ(√a, √b, √β)`, `β = x + y √a`, be a conic field of `(a, b)` at `(x, y, z)`. If `F` is
two-minimal (`TauCeti.IsTwoMinimalAt`), then `F = ℚ(√a, √b, √β₀)` for some `β₀ ∈ 1 + 2ℤ[√a]`. By
Kummer theory `β` lies in the square class of `β₀` or of `b β₀`, so two-minimality restricts the
point `(x, y, z)`.

## Main results

* `TauCeti.IsConicFieldOf.exists_isSquare_mul_of_isTwoMinimalAt`: if `F` is two-minimal for
  `(a, b)`, then `β β₀` or `b β β₀` is a square for some `β₀ ∈ 1 + 2ℤ[√a]`.
* `TauCeti.IsMinRamifiedOf.exists_isSquare_mul`: if `F` is minimally ramified, `a ≡ 3 mod 4` and
  `b ≡ 5 mod 8`, then `β` lies in the square class of an element of `1 + 2ℤ[√a]`.
* `TauCeti.IsConicFieldOf.even_padicValRat_two_of_isTwoMinimalAt`: if `F` is two-minimal for
  `(b, a)`, `a ≡ 5 mod 8` and `b` is odd and not a square, then `z` has even valuation at `2`.

## References

* P. Stevenhagen, *Rédei reciprocity, governing fields, and negative Pell*, Math. Proc.
  Cambridge Philos. Soc. 172 (2022), Definition 7.6 and Lemma 8.1;
  [arXiv:1806.06250](https://arxiv.org/abs/1806.06250).
-/

public section

open IntermediateField NumberField

namespace TauCeti

variable {a b : ℤ} {x y z : ℚ} {F : Type*} [Field F] [Algebra ℚ F] {L : Type*} [Field L]
  [NumberField L] {α : L}

/-- If a conic field of `(a, b)` at `(x, y, z)` is two-minimal for `(a, b)`, then `β = x + y √a`
lies in the square class of some `β₀ ∈ 1 + 2ℤ[√a]` or in that of `b β₀`, by Kummer theory for
`F = L(√b, √β) = L(√b, √β₀)` over `L = ℚ(√a)`. -/
theorem IsConicFieldOf.exists_isSquare_mul_of_isTwoMinimalAt (hF : IsConicFieldOf (a : ℚ) b x y z F)
    (hns : ¬IsSquare (a : ℚ)) (hmin : IsTwoMinimalAt a b F) (hα : α ^ 2 = algebraMap ℚ L a)
    (htop : adjoin ℚ {α} = ⊤) :
    ∃ u v : ℤ, IsSquare ((algebraMap ℚ L x + algebraMap ℚ L y * α) * (2 * u + 1 + 2 * v * α)) ∨
      IsSquare ((b : L) *
        ((algebraMap ℚ L x + algebraMap ℚ L y * α) * (2 * u + 1 + 2 * v * α))) := by
  have := hF.numberField
  obtain rfl : ‹Algebra ℚ F› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have := hF.isGalois
  obtain ⟨φ⟩ := hF.nonempty_algHom hα htop
  let _ : Algebra L F := φ.toRingHom.toAlgebra
  have := IsGalois.tower_top_of_isGalois ℚ L F
  obtain ⟨sd, sb, r₀, u, v, hsd, hsb, hr₀, htop₀⟩ := isTwoMinimalAt_iff.mp hmin
  have hsa : algebraMap L F α ^ 2 = algebraMap ℚ F a := by
    rw [← map_pow, hα, ← IsScalarTower.algebraMap_apply]
  obtain ⟨r, hr, htop₁⟩ := hF.exists_sq_eq_and_adjoin_eq_top hns hsa (sb := sb) (by simpa using hsb)
  -- Replacing `v` by `-v` if necessary, `√a` is the image of `α`.
  obtain ⟨v', hv', hsd'⟩ : ∃ v' : ℤ, (v' : F) * algebraMap L F α = v * sd ∧
      (algebraMap L F α = sd ∨ algebraMap L F α = -sd) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsa.trans (by simpa using hsd.symm)) with h | h
    exacts [⟨v, by rw [h], .inl h⟩, ⟨-v, by rw [h]; push_cast; ring, .inr h⟩]
  refine ⟨u, v', isSquare_mul_or_isSquare_mul_mul_of_forall_apply_eq_iff (F := F) (s := sb)
    (r := r) (r' := r₀) (by simpa using hsb) ?_ ?_ fun σ hσ ↦ ?_⟩
  · rw [hr, map_add, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  · simp only [map_add, map_mul, map_ofNat, map_one, map_intCast]
    linear_combination hr₀ - 2 * hv'
  -- An automorphism that fixes `√b` and one of `√β`, `√β₀` is the identity.
  have hone {ρ s : F} (hs : adjoin ℚ {s, sb, ρ} = ⊤) (hσs : σ s = s) (hσρ : σ ρ = ρ) : σ = 1 := by
    refine AlgEquiv.restrictScalars_injective ℚ
      (TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top hs ?_)
    rintro _ (rfl | rfl | rfl) <;> rw [AlgEquiv.restrictScalars_apply]
    exacts [hσs, hσ, hσρ]
  have hσd : σ sd = sd := by
    rcases hsd' with h | h
    · rw [← h, σ.commutes]
    · rw [← neg_eq_iff_eq_neg.mpr h, map_neg, σ.commutes]
  exact ⟨fun h ↦ by rw [hone htop₁ (σ.commutes α) h, AlgEquiv.one_apply],
    fun h ↦ by rw [hone htop₀ hσd h, AlgEquiv.one_apply]⟩

/-- If `F` is minimally ramified for `(a, b)` at `(x, y, z)`, with `a ≡ 3 mod 4` and `b ≡ 5 mod 8`,
then `β = x + y √a` lies in the square class of an element of `1 + 2ℤ[√a]`. -/
theorem IsMinRamifiedOf.exists_isSquare_mul (hF : IsMinRamifiedOf a b x y z F)
    (ha : a % 4 = 3) (hb : b % 8 = 5) (hα : α ^ 2 = algebraMap ℚ L a)
    (htop : adjoin ℚ {α} = ⊤) {β : Lˣ} (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α) :
    ∃ (B : Lˣ) (m n : ℤ), (B : L) = 2 * m + 1 + 2 * n * α ∧ IsSquare (β * B) := by
  have hns : ¬IsSquare (a : ℚ) := by
    rw [Rat.isSquare_intCast_iff]
    rintro ⟨m, rfl⟩
    have h := Int.mul_emod m m 4
    rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with hm | hm | hm | hm <;>
      norm_num [hm] at h <;> omega
  obtain ⟨u, v, huv⟩ := hF.isConicFieldOf.exists_isSquare_mul_of_isTwoMinimalAt hns
    (hF.isTwoMinimalAt ha hb) hα htop
  have hne (m n : ℤ) : (2 * m + 1 + 2 * n * α : L) ≠ 0 := fun h0 ↦ by
    have := ((algebraMap_add_algebraMap_mul_eq_zero_iff hns hα (A := 2 * m + 1)
      (B := 2 * n)).mp (by simpa using h0)).1
    norm_cast at this
    omega
  rw [← hβ] at huv
  rcases huv with hs | hs
  · exact ⟨Units.mk0 _ (hne u v), u, v, rfl, Units.isSquare_coe_iff.mp (by simpa using hs)⟩
  · -- The factor `b` is odd, so it can be absorbed.
    obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j + 1 := ⟨b / 2, by omega⟩
    refine ⟨Units.mk0 _ (hne ((2 * j + 1) * u + j) ((2 * j + 1) * v)), _, _, rfl,
      Units.isSquare_coe_iff.mp ?_⟩
    convert hs using 1
    simp only [Units.val_mul, Units.val_mk0]
    push_cast
    ring

/-- The arithmetic behind
`TauCeti.IsConicFieldOf.even_padicValRat_two_of_isTwoMinimalAt`: the hypotheses `h1` and `h2`
are the coordinates of `ε (2x + 2z √b) ((2u + 1) + 2v √b) = (p + q √b)²`. -/
private theorem even_padicValRat_two_of_coord {ε u v : ℤ} {p q : ℚ} (ha : a % 8 = 5) (hb : Odd b)
    (hε : Odd ε) (hy : y ≠ 0) (hz0 : z ≠ 0) (hpt : x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0)
    (h1 : ε * (2 * x * (2 * u + 1) + 4 * v * z * b) - (p ^ 2 + b * q ^ 2) = 0)
    (h2 : ε * (4 * v * x + 2 * z * (2 * u + 1)) - 2 * p * q = 0) : Even (padicValRat 2 z) := by
  have hε0 : (ε : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; simp at hε)
  -- The norms show that `a N` is a square for `N = (2u + 1)² - 4 b v²`, so `v` is odd.
  set N : ℤ := (2 * u + 1) ^ 2 - 4 * b * v ^ 2 with hN
  have hsq : IsSquare (a * N) := by
    rw [← Rat.isSquare_intCast_iff]
    refine ⟨(p ^ 2 - b * q ^ 2) / (2 * ε * y), ?_⟩
    rw [hN]
    push_cast
    field_simp
    linear_combination (p ^ 2 + b * q ^ 2 + ε * (2 * x * (2 * u + 1) + 4 * v * z * b)) * h1 -
      b * (2 * p * q + ε * (4 * v * x + 2 * z * (2 * u + 1))) * h2 -
      4 * ε ^ 2 * ((2 * u + 1) ^ 2 - 4 * b * v ^ 2) * hpt
  have hNodd : Odd N := by
    rw [hN, show (4 : ℤ) * b * v ^ 2 = 2 * (2 * b * v ^ 2) by ring]
    exact (odd_two_mul_add_one u).pow.sub_even (even_two_mul _)
  have hv : Odd v := by
    have hodd8 {n : ℤ} (hn : Odd n) : n ^ 2 % 8 = 1 := by
      have := Int.eight_dvd_sq_sub_one_of_odd hn
      omega
    obtain ⟨m, hm⟩ := hsq
    have hm8 := hodd8 (Int.odd_mul.mp (hm ▸ (Int.odd_iff.mpr (by omega)).mul hNodd)).1
    rw [sq, ← hm, Int.mul_emod, ha] at hm8
    by_contra hv
    obtain ⟨k, rfl⟩ := Int.not_odd_iff_even.mp hv
    have hN8 : N = (2 * u + 1) ^ 2 - 8 * (2 * b * k ^ 2) := by rw [hN]; ring
    have := hodd8 (odd_two_mul_add_one u)
    omega
  -- The coordinates give `ε N z` as a value of a form with odd coefficients.
  have hz : ((ε * N : ℤ) : ℚ) * z =
      ((-v : ℤ) : ℚ) * p ^ 2 + ((2 * u + 1 : ℤ) : ℚ) * (p * q) + ((-v * b : ℤ) : ℚ) * q ^ 2 := by
    rw [hN]
    push_cast
    linear_combination (2 * u + 1) / 2 * h2 - v * h1
  have hεN : Odd (ε * N) := hε.mul hNodd
  have hval := even_padicValRat_two_of_odd hv.neg (odd_two_mul_add_one u) (hv.neg.mul hb)
    (p := p) (q := q)
  rwa [← hz, padicValRat.mul (Int.cast_ne_zero.mpr (by rintro h; simp [h] at hεN))
    hz0, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd
      (by exact_mod_cast Int.two_dvd_ne_zero.mpr (Int.odd_iff.mp hεN)), Nat.cast_zero,
    zero_add] at hval

/-- Let `a ≡ 5 mod 8`, let `b` be odd and not a square, and let a conic field of `(a, b)` at
`(x, y, z)` be two-minimal for `(b, a)`. Then `z` has even valuation at `2`. In `ℚ(√b)`, the element
`2x + 2z √b` of norm `4 a y²` is, up to a factor `a`, a square times some `(2u + 1) + 2v √b`.
Comparing norms gives `v` odd, and then `z` is, up to an odd integer, a value of a binary quadratic
form with odd coefficients. -/
theorem IsConicFieldOf.even_padicValRat_two_of_isTwoMinimalAt
    (hF : IsConicFieldOf (a : ℚ) b x y z F) (hnsb : ¬IsSquare (b : ℚ)) (hmin : IsTwoMinimalAt b a F)
    (ha : a % 8 = 5) (hb : Odd b) : Even (padicValRat 2 z) := by
  have hns : ¬IsSquare (a : ℚ) := by
    rw [Rat.isSquare_intCast_iff]
    rintro ⟨m, rfl⟩
    have := Int.eight_dvd_sq_sub_one_of_odd
      (Int.odd_mul.mp (Int.odd_iff.mpr (by omega : m * m % 2 = 1))).1
    rw [sq] at this
    omega
  have hF' := hF.swap hns hnsb
  have := hF.numberField
  obtain rfl : ‹Algebra ℚ F› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨-, -, -, sb, -, -, hsb, -⟩ := isConicFieldOf_iff.mp hF
  have hg : AdjoinSimple.gen ℚ sb ^ 2 = algebraMap ℚ ℚ⟮sb⟯ b :=
    _root_.IntermediateField.AdjoinSimple.gen_pow_eq_algebraMap_iff.mpr hsb
  set g := AdjoinSimple.gen ℚ sb
  have hgtop : adjoin ℚ {g} = ⊤ := _root_.IntermediateField.adjoin_adjoinSimple_gen_eq_top sb
  obtain ⟨u, v, huv⟩ := hF'.exists_isSquare_mul_of_isTwoMinimalAt hnsb hmin hg hgtop
  -- So `ε (2x + 2z √b) ((2u + 1) + 2v √b) = (p + q √b)²` with `ε = 1` or `ε = a`.
  obtain ⟨ε, p, q, hε, h⟩ : ∃ (ε : ℤ) (p q : ℚ), (ε = 1 ∨ ε = a) ∧
      algebraMap ℚ ℚ⟮sb⟯ ε * ((algebraMap ℚ _ (2 * x) + algebraMap ℚ _ (2 * z) * g) *
        (2 * u + 1 + 2 * v * g)) = (algebraMap ℚ _ p + algebraMap ℚ _ q * g) ^ 2 := by
    have hrep (s : ℚ⟮sb⟯) : ∃ p q : ℚ, s = algebraMap ℚ _ p + algebraMap ℚ _ q * g := by
      have hs : s ∈ (⊥ : IntermediateField ℚ ℚ⟮sb⟯) ⊔ adjoin ℚ {g} := by simp [hgtop]
      obtain ⟨p, q, hp, hq, rfl⟩ := TauCeti.IntermediateField.exists_add_mul_of_mem_sup_adjoin_sq
        (hg ▸ IntermediateField.algebraMap_mem _ _) hs
      obtain ⟨p, rfl⟩ := IntermediateField.mem_bot.mp hp
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hq
      exact ⟨p, q, rfl⟩
    rcases huv with ⟨s, hs⟩ | ⟨s, hs⟩ <;> obtain ⟨p, q, rfl⟩ := hrep s
    · exact ⟨1, p, q, .inl rfl, by simpa [sq] using hs⟩
    · exact ⟨a, p, q, .inr rfl, by simpa [sq] using hs⟩
  -- Compare coordinates.
  obtain ⟨h1, h2⟩ := (algebraMap_add_algebraMap_mul_eq_zero_iff hnsb hg
    (A := ε * (2 * x * (2 * u + 1) + 4 * v * z * b) - (p ^ 2 + b * q ^ 2))
    (B := ε * (4 * v * x + 2 * z * (2 * u + 1)) - 2 * p * q)).mp (by
      simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_one, map_intCast] at h hg ⊢
      linear_combination h - (4 * ε * v * algebraMap ℚ ℚ⟮sb⟯ z - algebraMap ℚ ℚ⟮sb⟯ q ^ 2) * hg)
  have hεodd : Odd ε := by
    rcases hε with rfl | rfl
    exacts [odd_one, Int.odd_iff.mpr (by omega)]
  exact even_padicValRat_two_of_coord ha hb hεodd (hF.y_ne_zero hnsb) (hF.z_ne_zero hns)
    (isConicFieldOf_iff.mp hF).2.1 h1 h2

end TauCeti
