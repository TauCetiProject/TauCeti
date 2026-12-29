/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.KummerExtension

/-!
# Towers of radical extensions of prime degree

Fix `m : ℕ`. An intermediate field `E` of `K / F` is the top of a radical tower of exponent `m` if
it is obtained from `F` by successively adjoining elements `d` with `d ^ ℓ` in the previous field,
for prime divisors `ℓ` of `m`. These are finite extensions of `F`, and the compositum of two of them
is another one.

If `F` contains the `ℓ`-th roots of unity for the primes `ℓ` dividing `m`, then every step of the
tower is trivial or a cyclic extension of prime degree `ℓ`. The union of all the towers in a
separable closure of `F` is a field in which every element is an `m`-th power, if `m ≠ 0` in `F`.
So a statement about fields with `m`-th roots, such as those on differential symbols in
characteristic `p` with `m = p - 1`, descends to `F` through cyclic extensions of prime degree.

## Main definitions

* `IntermediateField.IsRadicalTower m E`: the intermediate field `E` is the top of a radical tower
  of exponent `m`.

## Main results

* `IntermediateField.IsRadicalTower.sup`: composites of radical towers are radical towers.
* `IntermediateField.isGalois_and_finrank_eq_of_pow_eq`,
  `IntermediateField.isGalois_and_finrank_eq_of_eq_sup`: the steps of a radical tower are trivial or
  Galois of prime degree, in the presence of roots of unity.
* `IntermediateField.exists_forall_mem_isRadicalTower_and_exists_pow_eq`: a separable extension
  with `m`-th roots that is the union of its radical towers.
-/

public section

open Module Polynomial

namespace IntermediateField

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {m : ℕ}

/-- `E.IsRadicalTower m` means that `E` is obtained from `F` by finitely many steps `E' ⊆ E'(d)`
with `d ^ ℓ ∈ E'` for a prime divisor `ℓ` of `m`. -/
inductive IsRadicalTower (m : ℕ) : IntermediateField F K → Prop
  | bot : IsRadicalTower m ⊥
  | sup_adjoin {E : IntermediateField F K} (hE : IsRadicalTower m E) {ℓ : ℕ} (hℓ : ℓ.Prime)
      (hm : ℓ ∣ m) {d : K} (hd : d ^ ℓ ∈ E) : IsRadicalTower m (E ⊔ F⟮d⟯)

namespace IsRadicalTower

variable {E E' : IntermediateField F K}

/-- The top of a radical tower is a finite extension. -/
theorem finiteDimensional (hE : E.IsRadicalTower m) : FiniteDimensional F E := by
  induction hE with
  | bot => infer_instance
  | @sup_adjoin E _ ℓ hℓ _ d hd ih =>
    have hE' : IsIntegral F (d ^ ℓ) := by
      simpa using (Algebra.IsIntegral.isIntegral (R := F) (⟨_, hd⟩ : E)).map E.val
    have := adjoin.finiteDimensional (hE'.of_pow hℓ.pos)
    infer_instance

/-- The compositum of two radical towers is a radical tower. -/
protected theorem sup (hE : E.IsRadicalTower m) (hE' : E'.IsRadicalTower m) :
    (E ⊔ E').IsRadicalTower m := by
  induction hE' with
  | bot => simpa using hE
  | sup_adjoin _ hℓ hm hd ih =>
    exact sup_assoc E _ _ ▸ ih.sup_adjoin hℓ hm (le_sup_right (a := E) hd)

/-- Finitely many elements that lie in radical towers lie in a common one. -/
theorem exists_forall_mem {s : List K} (hs : ∀ x ∈ s, ∃ E : IntermediateField F K,
    E.IsRadicalTower m ∧ x ∈ E) :
    ∃ E : IntermediateField F K, E.IsRadicalTower m ∧ ∀ x ∈ s, x ∈ E := by
  induction s with
  | nil => exact ⟨⊥, .bot, by simp⟩
  | cons a s ih =>
    obtain ⟨E, hE, h⟩ := ih fun x hx ↦ hs x (List.mem_cons_of_mem a hx)
    obtain ⟨E', hE', h'⟩ := hs a List.mem_cons_self
    refine ⟨E ⊔ E', hE.sup hE', fun x hx ↦ ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_sup_right (a := E) h'
    · exact le_sup_left (b := E') (h x hx)

/-- A radical tower contained in an intermediate field `L` is a radical tower of `L`. -/
private theorem exists_lift_eq (hE : E.IsRadicalTower m) {L : IntermediateField F K}
    (hL : E ≤ L) : ∃ E' : IntermediateField F L, E'.IsRadicalTower m ∧ lift E' = E := by
  induction hE with
  | bot => exact ⟨⊥, .bot, lift_bot F L⟩
  | @sup_adjoin E hE ℓ hℓ hm d hd ih =>
    obtain ⟨E', hE', rfl⟩ := ih (le_sup_left.trans hL)
    have hdL : d ∈ L := hL (le_sup_right (a := lift E') (mem_adjoin_simple_self F d))
    refine ⟨E' ⊔ F⟮(⟨d, hdL⟩ : L)⟯, hE'.sup_adjoin hℓ hm ((mem_lift _).1 hd), ?_⟩
    rw [lift_sup, lift_adjoin_simple]

end IsRadicalTower

/-- **The steps of a radical tower.** Let `ℓ` be a prime and suppose that `F` contains a primitive
`ℓ`-th root of unity. If `K = F(d)` with `d ^ ℓ ∈ F` and `d ∉ F`, then `K / F` is Galois of degree
`ℓ`. -/
theorem isGalois_and_finrank_eq_of_pow_eq {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : F}
    (hζ : IsPrimitiveRoot ζ ℓ) {d : K} {a : F} (hd : d ^ ℓ = algebraMap F K a)
    (hdF : d ∉ (algebraMap F K).range) (htop : F⟮d⟯ = ⊤) :
    IsGalois F K ∧ finrank F K = ℓ := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hint : IsIntegral F d := .of_pow hℓ.pos (hd ▸ isIntegral_algebraMap)
  have hirr : Irreducible (X ^ ℓ - C a) := by
    refine irreducible_X_pow_sub_C_of_prime hℓ fun b hb ↦ hdF ?_
    -- Otherwise `d` is the product of an `ℓ`-th root of `a` in `F` and a root of unity.
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [← hb, zero_pow hℓ.ne_zero, map_zero, pow_eq_zero_iff hℓ.ne_zero] at hd
      exact ⟨0, by rw [hd, map_zero]⟩
    have hb0' : algebraMap F K b ≠ 0 := (_root_.map_ne_zero _).2 hb0
    obtain ⟨i, -, hi⟩ := (hζ.map_of_injective (algebraMap F K).injective).eq_pow_of_pow_eq_one
      (show (d / algebraMap F K b) ^ ℓ = 1 by
        rw [div_pow, hd, ← hb, map_pow, div_self (pow_ne_zero ℓ hb0')])
    exact ⟨ζ ^ i * b, by rw [map_mul, map_pow, hi, div_mul_cancel₀ _ hb0']⟩
  have hmin : minpoly F d = X ^ ℓ - C a :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [hd]) (monic_X_pow_sub_C a hℓ.ne_zero)).symm
  have hfin : finrank F K = ℓ := by
    rw [← finrank_top', ← htop, adjoin.finrank hint, hmin, natDegree_X_pow_sub_C]
  have : FiniteDimensional F K := .of_finrank_pos (hfin ▸ hℓ.pos)
  have hsplit := isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top (a := a)
    ⟨ζ, by rw [hfin, mem_primitiveRoots hℓ.pos]; exact hζ⟩ (hfin ▸ hd) htop
  rw [hfin] at hsplit
  exact ⟨isGalois_of_isSplittingField_X_pow_sub_C ⟨ζ, by rwa [mem_primitiveRoots hℓ.pos]⟩ hirr _,
    hfin⟩

/-- If `L = E ⊔ F(d)` for intermediate fields of `K / F`, then `d` generates `L` over `E`. -/
theorem adjoin_simple_eq_top_of_eq_sup {E L : IntermediateField F K} [Algebra E L]
    (hEL : ∀ x : E, (algebraMap E L x : K) = x) (d : L) (hL : L = E ⊔ F⟮(d : K)⟯) :
    E⟮d⟯ = ⊤ := by
  have : IsScalarTower F E L := .of_algebraMap_eq fun x ↦
    Subtype.ext (hEL (algebraMap F E x)).symm
  have h : L ≤ lift (E⟮d⟯.restrictScalars F) := by
    conv_lhs => rw [hL]
    refine sup_le (fun x hx ↦ ?_) (adjoin_simple_le_iff.2 ((mem_lift d).2 ?_))
    · have h := (mem_lift (E := E⟮d⟯.restrictScalars F) (algebraMap E L ⟨x, hx⟩)).2
        (algebraMap_mem E⟮d⟯ _)
      rwa [hEL] at h
    · exact mem_adjoin_simple_self E d
  exact eq_top_iff.2 fun x _ ↦ (mem_lift (E := E⟮d⟯.restrictScalars F) x).1 (h x.property)

/-- One step of a radical tower inside `K / F`: let `ℓ` be a prime and suppose that `E` contains a
primitive `ℓ`-th root of unity. If `L = E ⊔ F(d)` with `d ^ ℓ ∈ E` and `d ∉ E`, then `L / E` is
Galois of degree `ℓ`. -/
theorem isGalois_and_finrank_eq_of_eq_sup {E L : IntermediateField F K} [Algebra E L]
    (hEL : ∀ x : E, (algebraMap E L x : K) = x) {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : E}
    (hζ : IsPrimitiveRoot ζ ℓ) {d : L} (hd : (d : K) ^ ℓ ∈ E) (hdE : (d : K) ∉ E)
    (hL : L = E ⊔ F⟮(d : K)⟯) : IsGalois E L ∧ finrank E L = ℓ := by
  refine isGalois_and_finrank_eq_of_pow_eq hℓ hζ (a := ⟨_, hd⟩) (Subtype.ext (hEL ⟨_, hd⟩).symm) ?_
    (adjoin_simple_eq_top_of_eq_sup hEL d hL)
  rintro ⟨x, rfl⟩
  exact hdE (hEL x ▸ x.property)

variable (F) in
/-- **The union of the radical towers.** If `m ≠ 0` in `F`, then `F` has a separable algebraic
extension `K` that is the union of its radical towers of exponent `m`, and in which every element
is an `m`-th power. -/
theorem exists_forall_mem_isRadicalTower_and_exists_pow_eq (hm : (m : F) ≠ 0) :
    ∃ K : IntermediateField F (SeparableClosure F),
      (∀ x : K, ∃ E : IntermediateField F K, E.IsRadicalTower m ∧ x ∈ E) ∧
        ∀ c : K, ∃ d, d ^ m = c := by
  let M := SeparableClosure F
  let ι := {E : IntermediateField F M // E.IsRadicalTower m}
  have : Nonempty ι := ⟨⟨⊥, .bot⟩⟩
  have hdir : Directed (· ≤ ·) (Subtype.val : ι → IntermediateField F M) := fun E E' ↦
    ⟨⟨_, E.property.sup E'.property⟩, le_sup_left, le_sup_right⟩
  have hmem {x : M} :
      x ∈ ⨆ E : ι, E.val ↔ ∃ E : IntermediateField F M, E.IsRadicalTower m ∧ x ∈ E := by
    rw [← SetLike.mem_coe, coe_iSup_of_directed hdir]
    simp [ι]
  refine ⟨⨆ E : ι, E.val, fun x ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨E, hE, hx⟩ := hmem.1 x.property
    obtain ⟨E', hE', h⟩ := hE.exists_lift_eq (le_iSup (Subtype.val : ι → _) ⟨E, hE⟩)
    exact ⟨E', hE', (mem_lift x).1 (h ▸ hx)⟩
  · -- Extract the roots of prime order one after the other.
    have key (n : ℕ) (hn : n ∣ m) (x : M) (hx : x ^ n ∈ ⨆ E : ι, E.val) :
        x ∈ ⨆ E : ι, E.val := by
      induction n using induction_on_primes generalizing x with
      | zero => simp [zero_dvd_iff.1 hn] at hm
      | one => simpa using hx
      | prime_mul ℓ n hℓ ih =>
        refine ih ((Dvd.intro_left ℓ rfl).trans hn) x ?_
        rw [mul_comm, pow_mul] at hx
        obtain ⟨E, hE, h⟩ := hmem.1 hx
        exact hmem.2 ⟨_, hE.sup_adjoin hℓ ((Dvd.intro n rfl).trans hn) h,
          le_sup_right (a := E) (mem_adjoin_simple_self F _)⟩
    have : NeZero (m : M) := ⟨by rwa [← map_natCast (algebraMap F M), Ne, map_eq_zero]⟩
    obtain ⟨d, hd⟩ := IsSepClosed.exists_pow_nat_eq (c : M) m
    exact ⟨⟨d, key m dvd_rfl d (hd ▸ c.property)⟩, Subtype.ext hd⟩

end IntermediateField
