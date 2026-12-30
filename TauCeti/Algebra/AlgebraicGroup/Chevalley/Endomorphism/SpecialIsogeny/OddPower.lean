/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.SpecialIsogeny.B2.Datum
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.SpecialIsogeny.F4.Datum
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.SpecialIsogeny.G2.Basic

/-!
# Odd powers of the exceptional isogenies

Let `K` be a field of characteristic `p` and `τ` the exceptional isogeny of the elementary
subgroup `E(K)` of a Chevalley group of type `B₂` or `F₄` (with `p = 2`) or of type `G₂` (with
`p = 3`), the endomorphism exchanging long and short root subgroups whose square is the Frobenius
`Frob_p`. The Steinberg endomorphisms whose fixed points are the Suzuki groups `²B₂(2 ^ (2m+1))`
and the Ree groups `²F₄(2 ^ (2m+1))` and `²G₂(3 ^ (2m+1))` are not Frobenius maps but the odd
powers `F = τ ^ (2 * m + 1)`. This file records the properties of these odd powers that make them
Steinberg endomorphisms:

* a power of `F` is a Frobenius: `F (F g) = Frob_{p ^ (2 * m + 1)} g`, and more generally
  `τ ^ (2 * n) = Frob_{p ^ n}` on `E(K)`;
* `F` acts on the torus of `G_sc` through the same odd power of the special isogeny of the root
  datum, whose weight map is `p ^ m` times that of the special isogeny;
* for `B₂` and `F₄`, `F (x_γ(u)) = x_{γ'}(u ^ (q(γ) * 2 ^ m))` on every root subgroup, where
  `γ ↦ γ'` is the length-exchanging permutation of the roots and `q(γ)` is `1` on long and `2` on
  short roots; since `γ ↦ γ'` preserves positivity, `F` carries positive root subgroups into
  positive root subgroups and so maps the positive unipotent elements of `E(K)` to positive
  unipotent elements.

The first and third points are proved once, for an arbitrary endomorphism `τ` of the elementary
subgroup of a Chevalley datum over a ring of exponential characteristic `p` whose square is the
`p ^ k`-power Frobenius, and then specialised.

## Main results

In the namespace `TauCeti.DynkinType.ChevalleyDatum`, for an endomorphism `τ` of `E(A)` whose
square is a Frobenius:

* `coe_iterate_two_mul_apply_of_apply_apply_eq_frobenius` and
  `coe_iterate_apply_iterate_apply_of_apply_apply_eq_frobenius`: `τ ^ (2 * n)` and the square of
  `τ ^ n` are Frobenius maps.
* `iterate_two_mul_add_one_rootSubgroupPoints_of_apply_apply_eq_frobenius`: the odd powers of `τ`
  on a root element that `τ` sends to a root element.
* `coe_apply_mem_positivePoints_of_rootSubgroupPoints_mem`: an endomorphism of `E(A)` sending
  positive root elements into `U(A)` maps `E(A) ∩ U(A)` into `U(A)`.

For the exceptional isogenies:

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

universe u v

namespace ChevalleyDatum

/-! ## Square roots of the Frobenius -/

section SquareRoot

variable {t : DynkinType} {ht : t.Valid} {D : ChevalleyDatum t ht} {p k : ℕ} {A : Type v}
  [CommRing A] [ExpChar A p] {τ : D.elementarySubgroup A →* D.elementarySubgroup A}

/-- **The even powers of a square root of the Frobenius are Frobenius maps.** If `τ (τ g)` is the
`p ^ k`-power Frobenius of `g` for every `g ∈ E(A)`, then `τ ^ (2 * n)` is the `p ^ (k * n)`-power
Frobenius on `E(A)`. -/
theorem coe_iterate_two_mul_apply_of_apply_apply_eq_frobenius
    (h : ∀ g, (τ (τ g) : D.points A) = D.frobenius p k A g) (n : ℕ)
    (g : D.elementarySubgroup A) :
    ((⇑τ)^[2 * n] g : D.points A) = D.frobenius p (k * n) A g := by
  induction n generalizing g with
  | zero => simp [frobenius_zero]
  | succ n ih =>
    rw [mul_add, mul_one, Function.iterate_add_apply, ih, Function.iterate_succ_apply,
      Function.iterate_one, mul_add, mul_one, frobenius_add, MonoidHom.comp_apply, h]

/-- **The square of a power of a square root of the Frobenius is a Frobenius map.** If `τ (τ g)`
is the `p ^ k`-power Frobenius of `g` for every `g ∈ E(A)`, then `τ ^ n` applied twice is the
`p ^ (k * n)`-power Frobenius on `E(A)`. For odd `n` this is the relation
`F ^ 2 = Frob_{p ^ (k * n)}` that makes `F = τ ^ n` a Steinberg endomorphism. -/
theorem coe_iterate_apply_iterate_apply_of_apply_apply_eq_frobenius
    (h : ∀ g, (τ (τ g) : D.points A) = D.frobenius p k A g) (n : ℕ)
    (g : D.elementarySubgroup A) :
    ((⇑τ)^[n] ((⇑τ)^[n] g) : D.points A) = D.frobenius p (k * n) A g := by
  rw [← coe_iterate_two_mul_apply_of_apply_apply_eq_frobenius h n g, two_mul,
    Function.iterate_add_apply]

/-- **The odd powers of a square root of the Frobenius on a root element.** If `τ (τ g)` is the
`p ^ k`-power Frobenius of `g` for every `g ∈ E(A)` and `τ (x_γ(u)) = x_β(u ^ e)`, then
`τ ^ (2 * m + 1) (x_γ(u)) = x_β(u ^ (e * p ^ (k * m)))`. -/
theorem iterate_two_mul_add_one_rootSubgroupPoints_of_apply_apply_eq_frobenius
    (h : ∀ g, (τ (τ g) : D.points A) = D.frobenius p k A g) {γ β : Fin t.numRoots} {e : ℕ}
    (hγ : ∀ u : A, τ ⟨D.rootSubgroupPoints γ A (ofAdd u),
        D.rootSubgroupPoints_mem_elementarySubgroup A γ _⟩ =
      ⟨D.rootSubgroupPoints β A (ofAdd (u ^ e)),
        D.rootSubgroupPoints_mem_elementarySubgroup A β _⟩)
    (m : ℕ) (u : A) :
    (⇑τ)^[2 * m + 1]
        ⟨D.rootSubgroupPoints γ A (ofAdd u), D.rootSubgroupPoints_mem_elementarySubgroup A γ _⟩ =
      ⟨D.rootSubgroupPoints β A (ofAdd (u ^ (e * p ^ (k * m)))),
        D.rootSubgroupPoints_mem_elementarySubgroup A β _⟩ := by
  apply Subtype.ext
  rw [Function.iterate_succ_apply, hγ u, coe_iterate_two_mul_apply_of_apply_apply_eq_frobenius h m,
    frobenius_rootSubgroupPoints, ← pow_mul]

end SquareRoot

/-! ## Endomorphisms preserving the positive unipotent elements -/

section Positive

variable {t : DynkinType} {ht : t.Valid} {D : ChevalleyDatum t ht} {A : Type v} [CommRing A]

/-- **An endomorphism of `E(A)` sending positive root elements into `U(A)` preserves the positive
unipotent elements.** If `F (x_γ(u)) ∈ U(A)` for every positive root `γ` and every `u`, then
`F g ∈ U(A)` for every `g ∈ E(A) ∩ U(A)`; here `U(A)` is `D.positivePoints A`, generated by the
positive root subgroups. -/
theorem coe_apply_mem_positivePoints_of_rootSubgroupPoints_mem
    {F : D.elementarySubgroup A →* D.elementarySubgroup A}
    (hF : ∀ γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht), ∀ u,
      (F ⟨D.rootSubgroupPoints γ A u, D.rootSubgroupPoints_mem_elementarySubgroup A γ u⟩ :
        D.points A) ∈ D.positivePoints A)
    {g : D.elementarySubgroup A} (hg : (g : D.points A) ∈ D.positivePoints A) :
    (F g : D.points A) ∈ D.positivePoints A := by
  -- The elements of `E(A)` that `F` maps into `U(A)` form a subgroup of `E(A)`; viewed inside the
  -- points it contains every positive root element, hence all of `U(A)`.
  let P : Subgroup (D.points A) :=
    (((D.positivePoints A).subgroupOf (D.elementarySubgroup A)).comap F).map
      (D.elementarySubgroup A).subtype
  have hU : D.positivePoints A ≤ P := D.positivePoints_le_iff.mpr fun γ hγ u =>
    ⟨⟨D.rootSubgroupPoints γ A u, D.rootSubgroupPoints_mem_elementarySubgroup A γ u⟩,
      Subgroup.mem_subgroupOf.mpr (hF γ hγ u), rfl⟩
  obtain ⟨g', hg', hgg'⟩ := hU hg
  obtain rfl : g' = g := Subtype.ext hgg'
  exact Subgroup.mem_subgroupOf.mp hg'

end Positive

/-! ## Type `B₂` -/

section B2

variable {ht : (B 2).Valid} (D : ChevalleyDatum (B 2) ht) (K : Type u) [Field K] [CharP K 2]

/-- **The square of a power of the exceptional isogeny of type `B₂` is a Frobenius**: `τ ^ n`
applied twice is the `2 ^ n`-power Frobenius. For odd `n` this is the Steinberg endomorphism of the
Suzuki group `²B₂(2 ^ n)`. -/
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
  simpa only [one_mul] using iterate_two_mul_add_one_rootSubgroupPoints_of_apply_apply_eq_frobenius
    (D.b2ElementarySpecialIsogeny_apply_apply K)
    (D.b2ElementarySpecialIsogeny_rootSubgroupPoints K γ) m u

/-- **The powers of the exceptional isogeny of type `B₂` preserve the positive unipotent
elements**: `τ ^ n` maps `E(K) ∩ U(K)` into `U(K)`, since `τ` carries each positive root subgroup
into a positive root subgroup. -/
theorem coe_b2ElementarySpecialIsogeny_iterate_apply_mem_positivePoints (n : ℕ)
    {g : D.elementarySubgroup K} (hg : (g : D.points K) ∈ D.positivePoints K) :
    ((⇑(D.b2ElementarySpecialIsogeny K))^[n] g : D.points K) ∈ D.positivePoints K := by
  have hτ : Set.MapsTo (D.b2ElementarySpecialIsogeny K) {g | (g : D.points K) ∈ D.positivePoints K}
      {g | (g : D.points K) ∈ D.positivePoints K} := fun _ hg' =>
    coe_apply_mem_positivePoints_of_rootSubgroupPoints_mem (fun γ hγ u => by
      rw [← ofAdd_toAdd u, D.b2ElementarySpecialIsogeny_rootSubgroupPoints K]
      exact D.rootSubgroupPoints_mem_positivePoints K
        ((b2SpecialRootPerm_mem_posRoots_iff ht).mpr hγ) _) hg'
  exact hτ.iterate n hg

end B2

/-! ## Type `F₄` -/

section F4

variable {ht : F4.Valid} (D : ChevalleyDatum F4 ht) (K : Type) [Field K] [CharP K 2]

/-- **The square of a power of the exceptional isogeny of type `F₄` is a Frobenius**: `τ ^ n`
applied twice is the `2 ^ n`-power Frobenius. For odd `n` this is the Steinberg endomorphism of the
Ree group `²F₄(2 ^ n)`. -/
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
  simpa only [one_mul] using iterate_two_mul_add_one_rootSubgroupPoints_of_apply_apply_eq_frobenius
    (D.f4ElementarySpecialIsogeny_apply_apply K)
    (D.f4ElementarySpecialIsogeny_rootSubgroupPoints K γ) m u

/-- **The powers of the exceptional isogeny of type `F₄` preserve the positive unipotent
elements**: `τ ^ n` maps `E(K) ∩ U(K)` into `U(K)`, since `τ` carries each positive root subgroup
into a positive root subgroup. -/
theorem coe_f4ElementarySpecialIsogeny_iterate_apply_mem_positivePoints (n : ℕ)
    {g : D.elementarySubgroup K} (hg : (g : D.points K) ∈ D.positivePoints K) :
    ((⇑(D.f4ElementarySpecialIsogeny K))^[n] g : D.points K) ∈ D.positivePoints K := by
  have hτ : Set.MapsTo (D.f4ElementarySpecialIsogeny K) {g | (g : D.points K) ∈ D.positivePoints K}
      {g | (g : D.points K) ∈ D.positivePoints K} := fun _ hg' =>
    coe_apply_mem_positivePoints_of_rootSubgroupPoints_mem (fun γ hγ u => by
      rw [← ofAdd_toAdd u, D.f4ElementarySpecialIsogeny_rootSubgroupPoints K]
      exact D.rootSubgroupPoints_mem_positivePoints K
        ((f4SpecialRootPerm_mem_posRoots_iff ht).mpr hγ) _) hg'
  exact hτ.iterate n hg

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
applied twice is the `3 ^ n`-power Frobenius. For odd `n` this is the Steinberg endomorphism of the
Ree group `²G₂(3 ^ n)`. -/
theorem g2ChevalleySpecialIsogeny_iterate_apply_iterate_apply (ht : G2.Valid) (K : Type u)
    [Field K] [CharP K 3] (n : ℕ) (g : (G2.scChevalleyDatum ht).elementarySubgroup K) :
    ((⇑(g2ChevalleySpecialIsogeny ht K))^[n] ((⇑(g2ChevalleySpecialIsogeny ht K))^[n] g) :
        (G2.scChevalleyDatum ht).points K) =
      (G2.scChevalleyDatum ht).frobenius 3 n K g := by
  simpa only [one_mul] using
    ChevalleyDatum.coe_iterate_apply_iterate_apply_of_apply_apply_eq_frobenius
      (g2ChevalleySpecialIsogeny_apply_apply ht K) n g

end TauCeti.DynkinType
