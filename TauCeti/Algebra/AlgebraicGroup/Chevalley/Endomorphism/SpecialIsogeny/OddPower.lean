/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Bruhat.Generation
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.SpecialIsogeny.B2.Datum
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.SpecialIsogeny.F4.Datum
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.SpecialIsogeny.G2.Basic

/-!
# Odd powers of the exceptional isogenies

Let `K` be a field of characteristic `p` and `τ` the exceptional isogeny of the elementary
subgroup `E(K)` of a Chevalley group of type `B₂` or `F₄` (with `p = 2`) or of type `G₂` (with
`p = 3`), the endomorphism exchanging long and short root subgroups whose square is the Frobenius
`Frob_p`. When `K` is an algebraic closure of `𝔽_p`, the Steinberg endomorphisms whose fixed points
are the Suzuki groups `²B₂(2 ^ (2m+1))` and the Ree groups `²F₄(2 ^ (2m+1))` and `²G₂(3 ^ (2m+1))`
are not Frobenius maps but the odd powers `F = τ ^ (2 * m + 1)`. This file proves, over any field
`K` of characteristic `p`, the following properties of these odd powers, which over an algebraic
closure of `𝔽_p` are part of the conditions asked of a Steinberg endomorphism:

* a power of `F` is a Frobenius: `F (F g) = Frob_{p ^ (2 * m + 1)} g`, and more generally
  `τ ^ (2 * n) = Frob_{p ^ n}` on `E(K)`;
* `F` acts on the torus of `G_sc` through the same odd power of the special isogeny of the root
  datum, whose weight map is `p ^ m` times that of the special isogeny;
* for `B₂` and `F₄`, `F (x_γ(u)) = x_{γ'}(u ^ (q(γ) * 2 ^ m))` on every root subgroup, where
  `γ ↦ γ'` is the length-exchanging permutation of the roots and `q(γ)` is `1` on long and `2` on
  short roots; since `γ ↦ γ'` preserves positivity, `F` carries positive root subgroups into
  positive root subgroups and so maps the positive unipotent elements of `E(K)` to positive
  unipotent elements.

Not proved here: the based property on all points (`F` standard, mapping each positive root
subgroup of the group of points *onto* a positive root subgroup), and, for `G₂`, the formula for
`F` on the root subgroups of non-simple roots and the preservation of the positive unipotent
elements.

The first and third points are specialisations of the generic statements for a self-map `τ` of
the elementary subgroup of a Chevalley datum over a ring of exponential characteristic `p` whose
square is the `p ^ k`-power Frobenius, in
`TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.Perfect`
(`TauCeti.DynkinType.ChevalleyDatum.coe_iterate_apply_iterate_apply_of_apply_apply_eq_frobenius`
and
`TauCeti.DynkinType.ChevalleyDatum.iterate_two_mul_add_one_rootSubgroupPoints_of_apply_apply_eq_frobenius`),
and of the criterion
`TauCeti.DynkinType.ChevalleyDatum.coe_iterate_apply_mem_positivePoints_of_rootSubgroupPoints_mem`
for the powers of an endomorphism of `E(A)` to preserve the positive unipotent elements, in
`TauCeti.Algebra.AlgebraicGroup.Chevalley.Bruhat.Generation`.

## Main results

* `ChevalleyDatum.b2ElementarySpecialIsogeny_iterate_apply_iterate_apply`,
  `ChevalleyDatum.f4ElementarySpecialIsogeny_iterate_apply_iterate_apply` and
  `TauCeti.DynkinType.g2ChevalleySpecialIsogeny_iterate_apply_iterate_apply`: the square of
  `τ ^ n` is `Frob_{p ^ n}`.
* `TauCeti.DynkinType.isCharacterMap_b2ChevalleySpecialIsogeny_pow` and its `F₄` and `G₂`
  counterparts: the character map of `τ ^ n` is the weight map of the `n`-th power of the special
  isogeny of the root datum.
* `ChevalleyDatum.b2ElementarySpecialIsogeny_iterate_two_mul_add_one_rootSubgroupPoints` and its
  `F₄` counterpart: `τ ^ (2 * m + 1)` on every root subgroup.
* `ChevalleyDatum.coe_b2ElementarySpecialIsogeny_iterate_apply_mem_positivePoints` and its `F₄`
  counterpart: the powers of `τ` preserve the positive unipotent elements.

## Implementation notes

The pointwise statements are about the iterates `τ^[n]`, the `simp` normal form of the powers of
`τ` in `Monoid.End` (`Monoid.End.coe_pow`). The character maps are stated for those powers, since
a character map belongs to a homomorphism.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series 66 (2016),
  Chapter 10, Theorem 28, and Chapter 11.
* R. Steinberg, *Endomorphisms of linear algebraic groups*, Mem. Amer. Math. Soc. **80** (1968),
  §11.
* R. W. Carter, *Simple Groups of Lie Type*, Wiley (1972), §§13.4 and 14.4.
-/

public section

open Multiplicative

namespace TauCeti.DynkinType

universe u

namespace ChevalleyDatum

/-! ## Type `B₂` -/

section B2

variable {ht : (B 2).Valid} (D : ChevalleyDatum (B 2) ht) (K : Type u) [Field K] [CharP K 2]

/-- **The square of a power of the exceptional isogeny of type `B₂` is a Frobenius**: `τ ^ n`
applied twice is the `2 ^ n`-power Frobenius, over any field of characteristic `2`. Over an
algebraic closure of `𝔽_2` and for odd `n`, `F = τ ^ n` is the Steinberg endomorphism of the
Suzuki group `²B₂(2 ^ n)`, and this is the relation `F ^ 2 = Frob_{2 ^ n}`. -/
@[simp]
theorem b2ElementarySpecialIsogeny_iterate_apply_iterate_apply (n : ℕ)
    (g : D.elementarySubgroup K) :
    ((⇑(D.b2ElementarySpecialIsogeny K))^[n] ((⇑(D.b2ElementarySpecialIsogeny K))^[n] g) :
        D.points K) =
      D.frobenius 2 n K g := by
  simpa only [one_mul] using coe_iterate_apply_iterate_apply_of_apply_apply_eq_frobenius
    (D.b2ElementarySpecialIsogeny_apply_apply K) n g

/-- **The odd powers of the exceptional isogeny of type `B₂` on root elements**:
`τ ^ (2 * m + 1) (x_γ(u)) = x_{γ'}(u ^ (q(γ) * 2 ^ m))`, where `γ ↦ γ'` exchanges long and short
roots and `q(γ)` is `1` on long and `2` on short roots. -/
theorem b2ElementarySpecialIsogeny_iterate_two_mul_add_one_rootSubgroupPoints (m : ℕ)
    (γ : Fin (B 2).numRoots) (u : K) :
    (⇑(D.b2ElementarySpecialIsogeny K))^[2 * m + 1]
        ⟨D.rootSubgroupPoints γ K (ofAdd u), D.rootSubgroupPoints_mem_elementarySubgroup K γ _⟩ =
      ⟨D.rootSubgroupPoints (b2SpecialRootPerm γ) K
          (ofAdd (u ^ (b2SpecialRootExponent γ * 2 ^ m))),
        D.rootSubgroupPoints_mem_elementarySubgroup K _ _⟩ := by
  rw [iterate_two_mul_add_one_rootSubgroupPoints_of_apply_apply_eq_frobenius
    (D.b2ElementarySpecialIsogeny_apply_apply K)
    (D.b2ElementarySpecialIsogeny_rootSubgroupPoints K γ u) m, one_mul, ← pow_mul]

/-- **The powers of the exceptional isogeny of type `B₂` preserve the positive unipotent
elements**: `τ ^ n` maps `E(K) ∩ U(K)` into `U(K)`, since `τ` carries each positive root subgroup
into a positive root subgroup. -/
theorem coe_b2ElementarySpecialIsogeny_iterate_apply_mem_positivePoints (n : ℕ)
    {g : D.elementarySubgroup K} (hg : (g : D.points K) ∈ D.positivePoints K) :
    ((⇑(D.b2ElementarySpecialIsogeny K))^[n] g : D.points K) ∈ D.positivePoints K := by
  refine coe_iterate_apply_mem_positivePoints_of_rootSubgroupPoints_mem (fun γ hγ u => ?_) n hg
  rw [← ofAdd_toAdd u, D.b2ElementarySpecialIsogeny_rootSubgroupPoints K]
  exact D.rootSubgroupPoints_mem_positivePoints K ((b2SpecialRootPerm_mem_posRoots_iff ht).mpr hγ) _

end B2

/-! ## Type `F₄` -/

section F4

variable {ht : F4.Valid} (D : ChevalleyDatum F4 ht) (K : Type) [Field K] [CharP K 2]

/-- **The square of a power of the exceptional isogeny of type `F₄` is a Frobenius**: `τ ^ n`
applied twice is the `2 ^ n`-power Frobenius, over any field of characteristic `2`. Over an
algebraic closure of `𝔽_2` and for odd `n`, `F = τ ^ n` is the Steinberg endomorphism of the
Ree group `²F₄(2 ^ n)`, and this is the relation `F ^ 2 = Frob_{2 ^ n}`. -/
@[simp]
theorem f4ElementarySpecialIsogeny_iterate_apply_iterate_apply (n : ℕ)
    (g : D.elementarySubgroup K) :
    ((⇑(D.f4ElementarySpecialIsogeny K))^[n] ((⇑(D.f4ElementarySpecialIsogeny K))^[n] g) :
        D.points K) =
      D.frobenius 2 n K g := by
  simpa only [one_mul] using coe_iterate_apply_iterate_apply_of_apply_apply_eq_frobenius
    (D.f4ElementarySpecialIsogeny_apply_apply K) n g

/-- **The odd powers of the exceptional isogeny of type `F₄` on root elements**:
`τ ^ (2 * m + 1) (x_γ(u)) = x_{γ'}(u ^ (q(γ) * 2 ^ m))`, where `γ ↦ γ'` exchanges long and short
roots and `q(γ)` is `1` on long and `2` on short roots. -/
theorem f4ElementarySpecialIsogeny_iterate_two_mul_add_one_rootSubgroupPoints (m : ℕ)
    (γ : Fin F4.numRoots) (u : K) :
    (⇑(D.f4ElementarySpecialIsogeny K))^[2 * m + 1]
        ⟨D.rootSubgroupPoints γ K (ofAdd u), D.rootSubgroupPoints_mem_elementarySubgroup K γ _⟩ =
      ⟨D.rootSubgroupPoints (f4SpecialRootPerm γ) K
          (ofAdd (u ^ (f4SpecialRootExponent γ * 2 ^ m))),
        D.rootSubgroupPoints_mem_elementarySubgroup K _ _⟩ := by
  rw [iterate_two_mul_add_one_rootSubgroupPoints_of_apply_apply_eq_frobenius
    (D.f4ElementarySpecialIsogeny_apply_apply K)
    (D.f4ElementarySpecialIsogeny_rootSubgroupPoints K γ u) m, one_mul, ← pow_mul]

/-- **The powers of the exceptional isogeny of type `F₄` preserve the positive unipotent
elements**: `τ ^ n` maps `E(K) ∩ U(K)` into `U(K)`, since `τ` carries each positive root subgroup
into a positive root subgroup. -/
theorem coe_f4ElementarySpecialIsogeny_iterate_apply_mem_positivePoints (n : ℕ)
    {g : D.elementarySubgroup K} (hg : (g : D.points K) ∈ D.positivePoints K) :
    ((⇑(D.f4ElementarySpecialIsogeny K))^[n] g : D.points K) ∈ D.positivePoints K := by
  refine coe_iterate_apply_mem_positivePoints_of_rootSubgroupPoints_mem (fun γ hγ u => ?_) n hg
  rw [← ofAdd_toAdd u, D.f4ElementarySpecialIsogeny_rootSubgroupPoints K]
  exact D.rootSubgroupPoints_mem_positivePoints K ((f4SpecialRootPerm_mem_posRoots_iff ht).mpr hγ) _

end F4

end ChevalleyDatum

/-! ## Character maps on the simply connected groups -/

section CharacterMap

-- In the statements below, the `show` types the exceptional isogeny in `Monoid.End`, whose powers
-- are iterates, as in `exists_pow_chevalleyGraphAut_comp_frobenius_eq_frobenius`.

/-- **The character map of a power of the exceptional isogeny of type `B₂`**: on the torus of
`G_sc(B₂)`, `τ ^ n` pulls characters back by the weight map of the `n`-th power of the special
isogeny `TauCeti.DynkinType.b2SpecialIsogeny` of the root datum. For odd `n = 2 * m + 1` that
weight map is `2 ^ m` times the weight map of the special isogeny
(`TauCeti.RootPairingIsogeny.weightMap_pow_two_mul_add_one`). -/
theorem isCharacterMap_b2ChevalleySpecialIsogeny_pow (ht : (B 2).Valid) (K : Type u) [Field K]
    [CharP K 2] (n : ℕ) :
    IsCharacterMap ((B 2).scElementaryTorusPoints ht K)
      ((show Monoid.End _ from b2ChevalleySpecialIsogeny ht K) ^ n)
      (b2SpecialIsogeny ^ n).weightMap := by
  rw [RootPairingIsogeny.weightMap_pow]
  exact (isCharacterMap_b2ChevalleySpecialIsogeny ht K).pow n

/-- **The character map of a power of the exceptional isogeny of type `F₄`**: on the torus of
`G_sc(F₄)`, `τ ^ n` pulls characters back by the weight map of the `n`-th power of the special
isogeny `TauCeti.DynkinType.f4SpecialIsogeny` of the root datum. For odd `n = 2 * m + 1` that
weight map is `2 ^ m` times the weight map of the special isogeny
(`TauCeti.RootPairingIsogeny.weightMap_pow_two_mul_add_one`). -/
theorem isCharacterMap_f4ChevalleySpecialIsogeny_pow (ht : F4.Valid) (K : Type) [Field K]
    [CharP K 2] (n : ℕ) :
    IsCharacterMap (F4.scElementaryTorusPoints ht K)
      ((show Monoid.End _ from f4ChevalleySpecialIsogeny ht K) ^ n)
      (f4SpecialIsogeny ^ n).weightMap := by
  rw [RootPairingIsogeny.weightMap_pow]
  exact (isCharacterMap_f4ChevalleySpecialIsogeny ht K).pow n

/-- **The character map of a power of the exceptional isogeny of type `G₂`**: on the torus of
`G_sc(G₂)`, `τ ^ n` pulls characters back by the weight map of the `n`-th power of the special
isogeny `TauCeti.DynkinType.g2SpecialIsogeny` of the root datum. For odd `n = 2 * m + 1` that
weight map is `3 ^ m` times the weight map of the special isogeny
(`TauCeti.RootPairingIsogeny.weightMap_pow_two_mul_add_one`). -/
theorem isCharacterMap_g2ChevalleySpecialIsogeny_pow (ht : G2.Valid) (K : Type u) [Field K]
    [CharP K 3] (n : ℕ) :
    IsCharacterMap (G2.scElementaryTorusPoints ht K)
      ((show Monoid.End _ from g2ChevalleySpecialIsogeny ht K) ^ n)
      (g2SpecialIsogeny ^ n).weightMap := by
  rw [RootPairingIsogeny.weightMap_pow]
  exact (isCharacterMap_g2ChevalleySpecialIsogeny ht K).pow n

end CharacterMap

/-! ## The square of the odd powers in type `G₂` -/

/-- **The square of a power of the exceptional isogeny of type `G₂` is a Frobenius**: `τ ^ n`
applied twice is the `3 ^ n`-power Frobenius, over any field of characteristic `3`. Over an
algebraic closure of `𝔽_3` and for odd `n`, `F = τ ^ n` is the Steinberg endomorphism of the
Ree group `²G₂(3 ^ n)`, and this is the relation `F ^ 2 = Frob_{3 ^ n}`. -/
@[simp]
theorem g2ChevalleySpecialIsogeny_iterate_apply_iterate_apply (ht : G2.Valid) (K : Type u)
    [Field K] [CharP K 3] (n : ℕ) (g : (G2.scChevalleyDatum ht).elementarySubgroup K) :
    ((⇑(g2ChevalleySpecialIsogeny ht K))^[n] ((⇑(g2ChevalleySpecialIsogeny ht K))^[n] g) :
        (G2.scChevalleyDatum ht).points K) =
      (G2.scChevalleyDatum ht).frobenius 3 n K g := by
  simpa only [one_mul] using
    ChevalleyDatum.coe_iterate_apply_iterate_apply_of_apply_apply_eq_frobenius
      (g2ChevalleySpecialIsogeny_apply_apply ht K) n g

end TauCeti.DynkinType
