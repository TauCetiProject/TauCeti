/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Hom.TameOrder
public import TauCeti.GroupTheory.Index.PrimeQuotient

/-!
# Prime-quotient dichotomy for cyclic-image pullbacks

For a commutative group `G` with a surjective integer grading `ord : G →* Multiplicative ℤ` and a
homomorphism `φ : G →* M`:

* `MonoidHom.natAbs_toAdd_eq_one_and_ker_le_ker_or_exists_surjective_hom_zmod`:
  when `D = (Subgroup.zpowers ((ord.prod φ) x)).comap (ord.prod φ)` has finite index, either
  `(toAdd (ord x)).natAbs = 1 ∧ ord.ker ≤ φ.ker` or some prime `p ∣ D.index` admits a surjective
  homomorphism `χ : G →* Multiplicative (ZMod p)` with `D ≤ χ.ker`.

## Provenance

Adapted and generalized from `New.IsIwahoriEigen.order_eq_one_and_unramified` in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace MonoidHom

/-- Dichotomy for a finite-index pullback `D = (Subgroup.zpowers ((ord.prod φ) x)).comap
(ord.prod φ)` on a commutative group `G` with surjective `ord`: either `ord x` has absolute value
`1` and `ord.ker ≤ φ.ker`, or some prime `p ∣ D.index` admits a surjective homomorphism
`G →* Multiplicative (ZMod p)` trivial on `D`. -/
theorem natAbs_toAdd_eq_one_and_ker_le_ker_or_exists_surjective_hom_zmod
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
    exact Subgroup.mem_comap.mp (hD.ge (Subgroup.mem_top y))
  · have h_ne_one : D.index ≠ 1 := fun h1 ↦ hD (Subgroup.index_eq_one.mp h1)
    obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd h_ne_one
    exact Or.inr ⟨p, hp, hp_dvd, D.exists_surjective_hom_zmod_of_prime_dvd_index hp hp_dvd⟩

end MonoidHom
