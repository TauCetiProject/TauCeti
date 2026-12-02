/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Data.ZMod.MonoidHomEquiv

/-!
# Prime-order quotients of finite abelian groups and finite-index subgroups

Let `A` be a finite commutative group and `p` a prime dividing `Nat.card A`. Since every
commutative group is nilpotent, `Group.IsNilpotent.exists_normal_index_eq_of_dvd_card` provides a
subgroup `H ≤ A` of index `p`; the quotient `A ⧸ H` has prime cardinality `p`, hence is cyclic and
isomorphic to `Multiplicative (ZMod p)`, yielding a surjective homomorphism
`A →* Multiplicative (ZMod p)`.

Applying this to the quotient `G ⧸ D` of a normal finite-index subgroup `D ≤ G` with commutative
quotient yields a surjective homomorphism `G →* Multiplicative (ZMod p)` trivial on `D`, and
composing with `TauCeti.zmodLift` produces a homomorphism `G →* M` trivial on `D` hitting any
`p`-torsion element `ζ` of a monoid `M`.

## Main results

* `TauCeti.exists_surjective_hom_zmod_of_prime_dvd_card`: if a prime `p` divides the cardinality
  of a finite commutative group `A`, there is a surjective homomorphism
  `A →* Multiplicative (ZMod p)`.
* `Subgroup.exists_surjective_hom_zmod_of_prime_dvd_index`: if a prime `p` divides the finite index
  of a normal subgroup `D ≤ G` with commutative quotient, there is a surjective homomorphism
  `G →* Multiplicative (ZMod p)` whose kernel contains `D`.
* `Subgroup.exists_hom_of_prime_dvd_index`: under the same hypotheses, for any `ζ : M` in a monoid
  with `ζ ^ p = 1`, there exist `χ : G →* M` and `x₀ : G` with `χ x₀ = ζ`, `χ y ^ p = 1`
  for all `y : G`, and `D ≤ χ.ker`.

## Provenance

Adapted and generalized from `New.exists_char_trivial_of_prime_dvd_index` in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

/-- If a prime `p` divides the cardinality of a finite commutative group `A`, then there exists a
surjective homomorphism `χ : A →* Multiplicative (ZMod p)`. -/
theorem TauCeti.exists_surjective_hom_zmod_of_prime_dvd_card {A : Type*} [CommGroup A] [Finite A]
    {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ Nat.card A) :
    ∃ χ : A →* Multiplicative (ZMod p), Function.Surjective χ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨H, hH_idx, _⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card (G := A) hp_dvd
  have hcard : Nat.card (A ⧸ H) = p := by rwa [← H.index_eq_card]
  have : IsCyclic (A ⧸ H) := isCyclic_of_prime_card hcard
  let e : (A ⧸ H) ≃* Multiplicative (ZMod p) := mulEquivOfCyclicCardEq (by simp [hcard])
  exact ⟨e.toMonoidHom.comp (QuotientGroup.mk' H),
    e.surjective.comp (QuotientGroup.mk'_surjective H)⟩

open scoped IsMulCommutative in
/-- If a prime `p` divides the finite index of a normal subgroup `D ≤ G` with commutative quotient
`G ⧸ D`, then there exists a surjective homomorphism `χ : G →* Multiplicative (ZMod p)` whose
kernel contains `D`. -/
theorem Subgroup.exists_surjective_hom_zmod_of_prime_dvd_index {G : Type*} [Group G]
    (D : Subgroup G) [D.Normal] [IsMulCommutative (G ⧸ D)] [D.FiniteIndex] {p : ℕ}
    (hp : p.Prime) (hp_dvd : p ∣ D.index) :
    ∃ χ : G →* Multiplicative (ZMod p), Function.Surjective χ ∧ D ≤ χ.ker := by
  have : Finite (G ⧸ D) := D.finite_quotient_of_finiteIndex
  obtain ⟨ψ, hψ⟩ := TauCeti.exists_surjective_hom_zmod_of_prime_dvd_card (A := G ⧸ D) hp
    (by rwa [← D.index_eq_card])
  refine ⟨ψ.comp (QuotientGroup.mk' D), hψ.comp (QuotientGroup.mk'_surjective D), fun y hy ↦ ?_⟩
  simp [MonoidHom.mem_ker, (QuotientGroup.eq_one_iff y).mpr hy]

/-- If a prime `p` divides the finite index of a normal subgroup `D ≤ G` with commutative quotient
`G ⧸ D`, and `ζ` is an element of a monoid `M` with `ζ ^ p = 1`, then there exist a homomorphism
`χ : G →* M` and `x₀ : G` such that `χ x₀ = ζ`, `χ y ^ p = 1` for all `y : G`, and
`D ≤ χ.ker`. -/
theorem Subgroup.exists_hom_of_prime_dvd_index {G M : Type*} [Group G] [Monoid M] (D : Subgroup G)
    [D.Normal] [IsMulCommutative (G ⧸ D)] [D.FiniteIndex] {p : ℕ} (hp : p.Prime)
    (hp_dvd : p ∣ D.index) {ζ : M} (hζ : ζ ^ p = 1) :
    ∃ (χ : G →* M) (x₀ : G), χ x₀ = ζ ∧ (∀ y : G, χ y ^ p = 1) ∧ D ≤ χ.ker := by
  obtain ⟨φ, hφ_surj, hφ_ker⟩ := D.exists_surjective_hom_zmod_of_prime_dvd_index hp hp_dvd
  let ι : Multiplicative (ZMod p) →* M := TauCeti.zmodLift ζ hζ (absurd · hp.ne_zero)
  obtain ⟨x₀, hx₀⟩ := hφ_surj (.ofAdd (1 : ZMod p))
  refine ⟨ι.comp φ, x₀, ?_, fun y ↦ ?_, fun y hy ↦ ?_⟩
  · simp [ι, hx₀]
  · have : NeZero p := ⟨hp.ne_zero⟩
    have hpow : φ y ^ p = 1 := by simpa using pow_card_eq_one' (x := φ y)
    rw [MonoidHom.comp_apply, ← map_pow, hpow, map_one]
  · simp [MonoidHom.mem_ker, MonoidHom.mem_ker.mp (hφ_ker hy)]
