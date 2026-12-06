/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Hom.TameOrder
public import TauCeti.GroupTheory.Index.PrimeQuotient

/-!
# Pullbacks of cyclic images and prime-quotient dichotomy

For a commutative group `G` with an integer grading `ord : G →* Multiplicative ℤ` and a
homomorphism `φ : G →* M`:

* `MonoidHom.range_powMonoidHom_le_comap_zpowers`: if `φ` kills `d`-th powers on `ord.ker` and
  `ord x = ofAdd (k : ℤ)`, then `(k * d)`-th powers lie in `(Subgroup.zpowers (φ x)).comap φ`.
* `MonoidHom.natAbs_toAdd_eq_one_and_ker_le_or_exists_surjective_hom_zmod`:
  when `ord` is surjective and `D = (Subgroup.zpowers ((ord.prod φ) x)).comap (ord.prod φ)` has
  finite index, either `(toAdd (ord x)).natAbs = 1 ∧ ord.ker ≤ φ.ker` or some prime `p ∣ D.index`
  admits a surjective homomorphism `χ : G →* Multiplicative (ZMod p)` with `D ≤ χ.ker`.

## Provenance

Adapted and generalized from `New.IsIwahoriEigen.finiteIndex_comap_zpowers` and
`New.IsIwahoriEigen.order_eq_one_and_unramified` in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace MonoidHom

/-- For commutative `G`, tame `φ` of exponent `d` on `ord.ker`, and `ord x = ofAdd (k : ℤ)`,
`(k * d)`-th powers lie in `(Subgroup.zpowers (φ x)).comap φ`. -/
theorem range_powMonoidHom_le_comap_zpowers {G M : Type*} [CommGroup G] [Group M]
    (ord : G →* Multiplicative ℤ) (φ : G →* M) {d k : ℕ}
    (h_tame : ∀ u ∈ ord.ker, φ u ^ d = 1) {x : G} (hx : ord x = Multiplicative.ofAdd (k : ℤ)) :
    (powMonoidHom (α := G) (k * d)).range ≤ (Subgroup.zpowers (φ x)).comap φ := by
  rintro _ ⟨y, rfl⟩
  refine ⟨Multiplicative.toAdd (ord y) * (d : ℤ), ?_⟩
  have h := zpow_mul_eq_zpow_of_apply_ker_pow_eq_one ord φ h_tame
    (Commute.map (Commute.all y x) φ)
  simpa [hx, powMonoidHom_apply, map_pow, ← zpow_natCast] using h.symm

/-- Dichotomy for a finite-index pullback `D = (Subgroup.zpowers ((ord.prod φ) x)).comap
(ord.prod φ)` on a commutative group `G` with surjective `ord`: either `ord x` has absolute value
`1` and `ord.ker ≤ φ.ker`, or some prime `p ∣ D.index` admits a surjective homomorphism
`G →* Multiplicative (ZMod p)` trivial on `D`. -/
theorem natAbs_toAdd_eq_one_and_ker_le_or_exists_surjective_hom_zmod
    {G M : Type*} [CommGroup G] [Group M] (ord : G →* Multiplicative ℤ)
    (hord : Function.Surjective ord) (φ : G →* M) (x : G)
    [((Subgroup.zpowers ((ord.prod φ) x)).comap (ord.prod φ)).FiniteIndex] :
    ((Multiplicative.toAdd (ord x)).natAbs = 1 ∧ ord.ker ≤ φ.ker) ∨
      ∃ p : ℕ, p.Prime ∧ p ∣ ((Subgroup.zpowers ((ord.prod φ) x)).comap (ord.prod φ)).index ∧
        ∃ χ : G →* Multiplicative (ZMod p), Function.Surjective χ ∧
          (Subgroup.zpowers ((ord.prod φ) x)).comap (ord.prod φ) ≤ χ.ker := by
  set D := (Subgroup.zpowers ((ord.prod φ) x)).comap (ord.prod φ)
  by_cases hD : D = ⊤
  · refine Or.inl (natAbs_toAdd_eq_one_and_ker_le_ker_of_range_le_zpowers ord hord φ ?_)
    rintro _ ⟨y, rfl⟩
    exact hD.ge (Subgroup.mem_top y)
  · have h_ne_one : D.index ≠ 1 := fun h1 ↦ hD (Subgroup.index_eq_one.mp h1)
    obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd h_ne_one
    exact Or.inr ⟨p, hp, hp_dvd, D.exists_surjective_hom_zmod_of_prime_dvd_index hp hp_dvd⟩

end MonoidHom
