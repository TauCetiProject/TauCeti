/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.TotallyComplex
public import TauCeti.RingTheory.ClassGroup.ElementaryTwoQuotient

/-!
# The elementary-2 quotient of the narrow class group

For a number field `K`, genus theory computes the maximal elementary-2 quotient

```text
Cl⁺(K) / Cl⁺(K)²
```

of the narrow class group. This quotient, rather than the ordinary class-group quotient, is the
object whose dimension is `t - 1` for a real quadratic field with `t` ramified rational primes.
For a totally complex field the positivity condition is vacuous, so the narrow and ordinary
elementary-2 quotients are linearly equivalent and their 2-ranks agree.

The underlying construction is the general `TauCeti.ElementaryTwoQuotient`. This file specializes
it to the finite group `NarrowClassGroup K`, records its induced map to
`ClassGroup.ElementaryTwoQuotient (𝓞 K)`, and exposes the rank statements used in genus
theory.

## Main definitions and results

* `NumberField.NarrowClassGroup.ElementaryTwoQuotient`: the quotient
  `Cl⁺(K) / Cl⁺(K)²`.
* `NumberField.NarrowClassGroup.toClassGroupElementaryTwoQuotient`: the surjective linear
  map to `Cl(K) / Cl(K)²` induced by forgetting positivity.
* `NumberField.NarrowClassGroup.twoRank` and
  `NumberField.NarrowClassGroup.card_elementaryTwoQuotient_eq_two_pow_twoRank`: the
  `ZMod 2`-dimension of the quotient, with cardinality `2 ^ twoRank K`.
* `NumberField.NarrowClassGroup.card_eq_two_pow_twoRank_of_classNumber_eq_one`: when the
  ordinary class number is one, the narrow class group is its own elementary-`2` quotient.
* `NumberField.NarrowClassGroup.classGroupTwoRank_le_twoRank`: the ordinary class-group
  2-rank is at most the narrow class-group 2-rank.
* `NumberField.NarrowClassGroup.ker_toClassGroupElementaryTwoQuotient`: the kernel of
  `Cl⁺(K) / Cl⁺(K)² → Cl(K) / Cl(K)²` is spanned by the narrow principal classes, and
  `NumberField.NarrowClassGroup.classGroupTwoRank_add_finrank_ker_toClassGroupElementaryTwoQuotient`
  gives its dimension as the difference of the two 2-ranks.
* `NumberField.NarrowClassGroup.toClassGroupElementaryTwoQuotientEquiv`: for a totally
  complex field, the linear equivalence with the ordinary class-group quotient.
* `NumberField.NarrowClassGroup.twoRank_eq_classGroupTwoRank_of_injective` and
  `NumberField.NarrowClassGroup.twoRank_eq_classGroupTwoRank`: the narrow and ordinary
  class-group 2-ranks agree whenever forgetting positivity is injective, in particular for a
  totally complex field.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §6.A.
* F. Lemmermeyer, *Reciprocity Laws: From Euler to Eisenstein*, §2.2.
-/

public section

open NumberField

namespace NumberField.NarrowClassGroup

variable (K : Type*) [Field K] [NumberField K]

/-- **The maximal elementary-2 quotient of the narrow class group**,
`Cl⁺(K) / Cl⁺(K)²`. This is a finite-dimensional vector space over `ZMod 2`. -/
abbrev ElementaryTwoQuotient : Type _ :=
  TauCeti.ElementaryTwoQuotient (NarrowClassGroup K)

/-- Forgetting positivity induces a `ZMod 2`-linear map
`Cl⁺(K) / Cl⁺(K)² → Cl(K) / Cl(K)²`. -/
noncomputable def toClassGroupElementaryTwoQuotient :
    ElementaryTwoQuotient K →ₗ[ZMod 2] ClassGroup.ElementaryTwoQuotient (𝓞 K) :=
  TauCeti.elementaryTwoQuotientMap (toClassGroup (K := K))

/-- The map on elementary-2 quotients induced by forgetting positivity sends the class of `C` to
the square class of its image in the ordinary class group. -/
@[simp] theorem toClassGroupElementaryTwoQuotient_mk (C : NarrowClassGroup K) :
    toClassGroupElementaryTwoQuotient K (TauCeti.elementaryTwoQuotientMk C) =
      TauCeti.elementaryTwoQuotientMk (toClassGroup C) :=
  TauCeti.elementaryTwoQuotientMap_mk (toClassGroup (K := K)) C

/-- The induced map `Cl⁺(K) / Cl⁺(K)² → Cl(K) / Cl(K)²` is surjective. -/
theorem toClassGroupElementaryTwoQuotient_surjective :
    Function.Surjective (toClassGroupElementaryTwoQuotient K) :=
  TauCeti.elementaryTwoQuotientMap_surjective
    (toClassGroup (K := K)) toClassGroup_surjective

/-- **The narrow class-group 2-rank**: the dimension over `ZMod 2` of
`Cl⁺(K) / Cl⁺(K)²`. -/
noncomputable def twoRank : ℕ :=
  TauCeti.twoRank (NarrowClassGroup K)

/-- The narrow class-group 2-rank is the dimension of its maximal elementary-2 quotient. -/
@[simp] theorem twoRank_def :
    twoRank K = Module.finrank (ZMod 2) (ElementaryTwoQuotient K) :=
  TauCeti.twoRank_def (NarrowClassGroup K)

/-- The maximal elementary-2 quotient of the narrow class group has `2 ^ twoRank K` elements. -/
theorem card_elementaryTwoQuotient_eq_two_pow_twoRank :
    Nat.card (ElementaryTwoQuotient K) = 2 ^ twoRank K :=
  TauCeti.card_elementaryTwoQuotient_eq_two_pow_twoRank (NarrowClassGroup K)

/-- **A class-number-one field has narrow class number `2` to the narrow `2`-rank.** When the
ordinary class group is trivial, every narrow class lies in the kernel of `Cl⁺(K) → Cl(K)` and
hence has square one. Thus `Cl⁺(K)` is its own maximal elementary-`2` quotient. -/
theorem card_eq_two_pow_twoRank_of_classNumber_eq_one
    (hclass : NumberField.classNumber K = 1) :
    Nat.card (NarrowClassGroup K) = 2 ^ twoRank K := by
  have _ : Subsingleton (ClassGroup (𝓞 K)) :=
    Fintype.card_le_one_iff_subsingleton.mp hclass.le
  have hsq : ∀ C : NarrowClassGroup K, C ^ 2 = 1 := by
    intro C
    apply sq_eq_one_of_mem_ker_toClassGroup
    exact MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
  have hbot : Subgroup.square (NarrowClassGroup K) = ⊥ := by
    ext C
    simp only [Subgroup.mem_square, Subgroup.mem_bot]
    refine ⟨?_, fun h => h ▸ IsSquare.one⟩
    rintro ⟨r, rfl⟩
    rw [← pow_two]
    exact hsq r
  have hcard := card_elementaryTwoQuotient_eq_two_pow_twoRank K
  rw [TauCeti.card_elementaryTwoQuotient_eq_index_square, hbot, Subgroup.index_bot] at hcard
  simpa using hcard

/-- The ordinary class-group 2-rank is at most the narrow class-group 2-rank. The inequality can
be strict for real fields because forgetting positivity is only a surjection. -/
theorem classGroupTwoRank_le_twoRank :
    ClassGroup.twoRank (𝓞 K) ≤ twoRank K := by
  rw [ClassGroup.twoRank_def, ← TauCeti.twoRank_def]
  exact TauCeti.twoRank_le_twoRank_of_surjective
    (toClassGroup (K := K)) toClassGroup_surjective

/-- **Exactness at `Cl⁺(K) / Cl⁺(K)²`.** The kernel of the map induced by forgetting positivity is
the image of `Kˣ / (Kˣ)²` under the narrow principal class map: it is spanned by the narrow classes
of principal ideals. -/
theorem ker_toClassGroupElementaryTwoQuotient :
    LinearMap.ker (toClassGroupElementaryTwoQuotient K) =
      LinearMap.range (TauCeti.elementaryTwoQuotientMap (mkPrincipal (K := K))) := by
  refine le_antisymm (fun e he ↦ ?_) ?_
  · obtain ⟨g, hg, rfl⟩ := (toClassGroup (K := K)).exists_mem_ker_elementaryTwoQuotientMk_eq
      toClassGroup_surjective (LinearMap.mem_ker.mp he)
    obtain ⟨x, rfl⟩ := toClassGroup_ker (K := K) ▸ hg
    exact ⟨TauCeti.elementaryTwoQuotientMk x, TauCeti.elementaryTwoQuotientMap_mk _ x⟩
  · rintro _ ⟨e, rfl⟩
    obtain ⟨x, rfl⟩ := TauCeti.elementaryTwoQuotientMk_surjective e
    rw [LinearMap.mem_ker, TauCeti.elementaryTwoQuotientMap_mk,
      toClassGroupElementaryTwoQuotient_mk, toClassGroup_mkPrincipal,
      TauCeti.elementaryTwoQuotientMk_one]

/-- **The narrow 2-rank exceeds the ordinary one by the dimension of the kernel.** The 2-rank of
the class group plus the dimension of the kernel of `Cl⁺(K) / Cl⁺(K)² → Cl(K) / Cl(K)²` is the
2-rank of the narrow class group. -/
theorem classGroupTwoRank_add_finrank_ker_toClassGroupElementaryTwoQuotient :
    ClassGroup.twoRank (𝓞 K) +
        Module.finrank (ZMod 2) (LinearMap.ker (toClassGroupElementaryTwoQuotient K)) =
      twoRank K := by
  rw [ClassGroup.twoRank_def, ← TauCeti.twoRank_def]
  exact MonoidHom.twoRank_add_finrank_ker_elementaryTwoQuotientMap _ toClassGroup_surjective

/-- For a totally complex field, the elementary-2 quotients of the narrow and ordinary class
groups are linearly equivalent over `ZMod 2`. -/
noncomputable def toClassGroupElementaryTwoQuotientEquiv [IsTotallyComplex K] :
    ElementaryTwoQuotient K ≃ₗ[ZMod 2] ClassGroup.ElementaryTwoQuotient (𝓞 K) :=
  TauCeti.elementaryTwoQuotientCongr (toClassGroupEquiv (K := K))

/-- For a totally complex field, the elementary-2 quotient equivalence is the linear map induced
by forgetting positivity. -/
@[simp] theorem toClassGroupElementaryTwoQuotientEquiv_apply [IsTotallyComplex K]
    (x : ElementaryTwoQuotient K) :
    toClassGroupElementaryTwoQuotientEquiv K x = toClassGroupElementaryTwoQuotient K x := by
  obtain ⟨C, rfl⟩ := TauCeti.elementaryTwoQuotientMk_surjective (G := NarrowClassGroup K) x
  rw [toClassGroupElementaryTwoQuotient_mk]
  dsimp only [toClassGroupElementaryTwoQuotientEquiv]
  rw [TauCeti.elementaryTwoQuotientCongr_mk, toClassGroupEquiv_apply]

/-- **An injective forgetful map makes the narrow and ordinary class-group 2-ranks agree.** Since
forgetting positivity is always surjective, injectivity makes it an isomorphism `Cl⁺(K) ≃ Cl(K)`,
and isomorphic groups have the same 2-rank. -/
theorem twoRank_eq_classGroupTwoRank_of_injective
    (h : Function.Injective (toClassGroup (K := K))) :
    twoRank K = ClassGroup.twoRank (𝓞 K) := by
  rw [ClassGroup.twoRank_def, ← TauCeti.twoRank_def]
  exact TauCeti.twoRank_eq_of_mulEquiv
    (MulEquiv.ofBijective (toClassGroup (K := K)) ⟨h, toClassGroup_surjective⟩)

/-- **For a totally complex field, the narrow and ordinary class-group 2-ranks agree.** The
totally complex case of `twoRank_eq_classGroupTwoRank_of_injective`, where positivity is vacuous. -/
theorem twoRank_eq_classGroupTwoRank [IsTotallyComplex K] :
    twoRank K = ClassGroup.twoRank (𝓞 K) :=
  twoRank_eq_classGroupTwoRank_of_injective K toClassGroup_injective

end NumberField.NarrowClassGroup
