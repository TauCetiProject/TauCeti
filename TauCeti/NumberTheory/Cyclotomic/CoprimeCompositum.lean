/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import TauCeti.FieldTheory.Galois.FiberProduct
public import TauCeti.NumberTheory.Cyclotomic.Basic
public import TauCeti.RingTheory.Cyclotomic.ComplexField

/-!
# Cyclotomic fields of coprime orders

Let `F₁` and `F₂` be an `m`-th and an `n`-th cyclotomic extension of `ℚ` inside a field `K` of
characteristic zero, with `m` and `n` coprime. Their compositum `F₁ ⊔ F₂` is an `mn`-th
cyclotomic extension. For nonzero `m` and `n` it has degree `φ(mn) = φ(m) φ(n)`, so `F₁` and `F₂`
are linearly disjoint and `F₁ ⊓ F₂ = ℚ`; if `m = 0` or `n = 0`, coprimality forces the other
order to be `1`, and both fields are `ℚ`. Every pair of automorphisms of `F₁` and `F₂` extends to
a unique automorphism of the compositum: the restriction map
`Gal(F₁ ⊔ F₂ / ℚ) → Gal(F₁/ℚ) × Gal(F₂/ℚ)` is injective, and for nonzero `m` and `n` both sides
have `φ(m) φ(n)` elements (Glauberman 1968, Lemma 1, p. 1469).

For the cyclotomic fields `ℚ(ζ_m) = TauCeti.Cyclotomic.complexField m` of `ℂ` this reads
`ℚ(ζ_m) ⊓ ℚ(ζ_n) = ℚ` and `ℚ(ζ_m) ⊔ ℚ(ζ_n) = ℚ(ζ_{mn})`. Coprimality is needed:
`ℚ(ζ₄) ⊓ ℚ(ζ₈) = ℚ(ζ₄) = ℚ(i)`.

## Main results

* `IsCyclotomicExtension.linearDisjoint_of_coprime`, `IsCyclotomicExtension.inf_eq_bot_of_coprime`:
  cyclotomic fields of coprime orders are linearly disjoint and meet in `ℚ`.
* `IntermediateField.isCyclotomicExtension_sup_of_coprime` (in
  `TauCeti.NumberTheory.Cyclotomic.Basic`, over any base field): their compositum is cyclotomic
  of order `mn`.
* `IsCyclotomicExtension.restrictNormalHomSupProd_bijective_of_coprime`: automorphisms of the two
  factors extend uniquely to the compositum.
* `IsCyclotomicExtension.fixingSubgroupRestrictEquivOfCoprime`: for subfields `S` and `B` of
  cyclotomic fields of coprime orders, restriction identifies the subgroup of `Gal(S ⊔ B / ℚ)`
  fixing `B` with `Gal(S/ℚ)`.
* `IntermediateField.finrank_sup_sup_of_le_cyclotomic_of_coprime`: the degree formula for
  composita of three subfields of cyclotomic fields of pairwise coprime levels.
* `TauCeti.Cyclotomic.complexField_inf_eq_bot`, `TauCeti.Cyclotomic.complexField_sup_eq`: the
  statements for `ℚ(ζ_m) ⊆ ℂ`.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), Lemma 1, p. 1469.
-/

public section

open IntermediateField Module

namespace IsCyclotomicExtension

variable {K : Type*} [Field K] [CharZero K] {F₁ F₂ : IntermediateField ℚ K} {m n : ℕ}
  [IsCyclotomicExtension {m} ℚ F₁] [IsCyclotomicExtension {n} ℚ F₂]

/-- **Cyclotomic fields of coprime orders are linearly disjoint**: an `m`-th and an `n`-th
cyclotomic extension of `ℚ` with `m` and `n` coprime are linearly disjoint over `ℚ`. -/
theorem linearDisjoint_of_coprime (h : m.Coprime n) : F₁.LinearDisjoint F₂ := by
  rcases eq_or_ne m 0 with rfl | hm
  · obtain rfl := (Nat.coprime_zero_left n).mp h
    rw [eq_bot_of_isCyclotomicExtension_one F₂]
    exact .bot_right _
  rcases eq_or_ne n 0 with rfl | hn
  · obtain rfl := (Nat.coprime_zero_right m).mp h
    rw [eq_bot_of_isCyclotomicExtension_one F₁]
    exact .bot_left _ _ _
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  have := isCyclotomicExtension_sup_of_coprime (F₁ := F₁) (F₂ := F₂) h
  have : FiniteDimensional ℚ F₁ := finite_of_singleton m ℚ F₁
  have : FiniteDimensional ℚ F₂ := finite_of_singleton n ℚ F₂
  refine LinearDisjoint.of_finrank_sup ?_
  rw [Rat.finrank (m * n), Rat.finrank m, Rat.finrank n, Nat.totient_mul h]

/-- **Cyclotomic fields of coprime orders meet in `ℚ`** (Glauberman 1968, Lemma 1, p. 1469). -/
theorem inf_eq_bot_of_coprime (h : m.Coprime n) : F₁ ⊓ F₂ = ⊥ :=
  (linearDisjoint_of_coprime h).inf_eq_bot

/-- **Automorphisms of cyclotomic fields of coprime orders extend to the compositum.** The
restriction map `Gal(F₁ ⊔ F₂ / ℚ) → Gal(F₁/ℚ) × Gal(F₂/ℚ)` is bijective, so every pair of
automorphisms of `F₁` and `F₂` is the pair of restrictions of exactly one automorphism of
`F₁ ⊔ F₂` (Glauberman 1968, Lemma 1, p. 1469). -/
theorem restrictNormalHomSupProd_bijective_of_coprime (h : m.Coprime n) :
    haveI : IsGalois ℚ F₁ := isGalois {m} ℚ F₁
    haveI : IsGalois ℚ F₂ := isGalois {n} ℚ F₂
    Function.Bijective (restrictNormalHomSupProd F₁ F₂) := by
  have : IsGalois ℚ F₁ := isGalois {m} ℚ F₁
  have : IsGalois ℚ F₂ := isGalois {n} ℚ F₂
  have : FiniteDimensional ℚ F₁ := IsCyclotomicExtension.finite {m} ℚ F₁
  have : FiniteDimensional ℚ F₂ := IsCyclotomicExtension.finite {n} ℚ F₂
  exact restrictNormalHomSupProd_bijective_of_inf_eq_bot F₁ F₂ (inf_eq_bot_of_coprime h)

section FixingSubgroupRestrict

variable {S B : IntermediateField ℚ K}

/-- **Restriction on the subgroup fixing a coprime cyclotomic factor.** If `S ≤ F₁` and
`B ≤ F₂` lie in cyclotomic fields of coprime orders, restriction to `S` identifies the subgroup
of `Gal(S ⊔ B / ℚ)` fixing `B` with `Gal(S/ℚ)`. For a cyclic CM host, `S` is the
base-and-dyadic compositum and `B` is the compositum of its auxiliary quadratic fields, so the
size of this subgroup is controlled before the auxiliary primes are chosen (compare Levent
Alpöge's `UpperTheory.Top.IsChiField`). -/
noncomputable def fixingSubgroupRestrictEquivOfCoprime (hS : S ≤ F₁) (hB : B ≤ F₂)
    (h : m.Coprime n) : (B.restrict (le_sup_right : B ≤ S ⊔ B)).fixingSubgroup ≃* Gal(S/ℚ) :=
  haveI := isAbelianGalois {m} ℚ F₁
  haveI := isAbelianGalois {n} ℚ F₂
  haveI := IsAbelianGalois.of_algHom (inclusion hS)
  haveI := IsAbelianGalois.of_algHom (inclusion hB)
  fixingSubgroupRestrictEquiv
    (le_bot_iff.mp ((inf_le_inf hS hB).trans (inf_eq_bot_of_coprime h).le))

/-- `IsCyclotomicExtension.fixingSubgroupRestrictEquivOfCoprime` acts on `S` by restricting the
given automorphism. -/
@[simp] theorem inclusion_fixingSubgroupRestrictEquivOfCoprime_apply (hS : S ≤ F₁) (hB : B ≤ F₂)
    (h : m.Coprime n) (σ : (B.restrict (le_sup_right : B ≤ S ⊔ B)).fixingSubgroup) (x : S) :
    inclusion le_sup_left (fixingSubgroupRestrictEquivOfCoprime hS hB h σ x) =
      (σ : Gal(↑(S ⊔ B)/ℚ)) (inclusion le_sup_left x) := by
  have := isAbelianGalois {m} ℚ F₁
  have := isAbelianGalois {n} ℚ F₂
  have := IsAbelianGalois.of_algHom (inclusion hS)
  have := IsAbelianGalois.of_algHom (inclusion hB)
  exact inclusion_fixingSubgroupRestrictEquiv_apply _ σ x

end FixingSubgroupRestrict

end IsCyclotomicExtension

namespace IntermediateField

/-- Three subfields of cyclotomic fields of pairwise coprime levels have compositum degree
 equal to the product of their degrees, whether or not the subfields are cyclotomic. -/
theorem finrank_sup_sup_of_le_cyclotomic_of_coprime {K : Type*} [Field K] [CharZero K]
    {A B C F G H : IntermediateField ℚ K} {m n l : ℕ}
    [IsCyclotomicExtension {m} ℚ F] [IsCyclotomicExtension {n} ℚ G]
    [IsCyclotomicExtension {l} ℚ H]
    (hA : A ≤ F) (hB : B ≤ G) (hC : C ≤ H) (hmn : m.Coprime n)
    (hl : (m * n).Coprime l) :
    finrank ℚ ↥(A ⊔ B ⊔ C) = finrank ℚ A * finrank ℚ B * finrank ℚ C := by
  have hFG : F.LinearDisjoint G := IsCyclotomicExtension.linearDisjoint_of_coprime hmn
  have := isCyclotomicExtension_sup_of_coprime (F₁ := F) (F₂ := G) hmn
  have hFGH : (F ⊔ G).LinearDisjoint H := IsCyclotomicExtension.linearDisjoint_of_coprime hl
  rw [(hFGH.of_le (sup_le_sup hA hB) hC).finrank_sup, (hFG.of_le hA hB).finrank_sup]

end IntermediateField

namespace TauCeti.Cyclotomic

variable {m n : ℕ}

/-- `ℚ(ζ_m) ⊓ ℚ(ζ_n) = ℚ` in `ℂ` for coprime `m` and `n`. -/
theorem complexField_inf_eq_bot (h : m.Coprime n) : complexField m ⊓ complexField n = ⊥ := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [(Nat.coprime_zero_left n).mp h, complexField_one, inf_bot_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [(Nat.coprime_zero_right m).mp h, complexField_one, bot_inf_eq]
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  exact IsCyclotomicExtension.inf_eq_bot_of_coprime h

/-- `ℚ(ζ_m) ⊔ ℚ(ζ_n) = ℚ(ζ_{mn})` in `ℂ` for coprime `m` and `n`. -/
theorem complexField_sup_eq (h : m.Coprime n) :
    complexField m ⊔ complexField n = complexField (m * n) := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [(Nat.coprime_zero_left n).mp h, complexField_one, sup_bot_eq, zero_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [(Nat.coprime_zero_right m).mp h, complexField_one, bot_sup_eq, mul_zero]
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  have := isCyclotomicExtension_sup_of_coprime (F₁ := complexField m) (F₂ := complexField n) h
  exact isCyclotomicExtension_eq (S := {m * n}) (K := ℚ) (L := ℂ) _ _

end TauCeti.Cyclotomic
