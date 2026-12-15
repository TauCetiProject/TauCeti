/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.GroupTheory.PGroup
public import Mathlib.RingTheory.IntegralDomain
import Mathlib.Data.Nat.Factorization.Basic
import TauCeti.Algebra.Group.PowerClassGroup.Card

/-!
# The maximal `p`-quotient of a commutative group

For a commutative group `G` and a natural number `p`, `TauCeti.MaximalPQuotient G p` is the
quotient of `G` by its `ordProj[p] #G`-th powers, where `ordProj[p] #G` is the full power of `p`
dividing the order `#G`. When `G` is finite and `p` is prime this is the maximal `p`-quotient of
`G`: it is a `p`-group of order `ordProj[p] #G`, and every homomorphism from `G` to a `p`-group
factors through it (`TauCeti.MaximalPQuotient.lift`). When `G` is infinite (`#G = 0`) or `p` is not
prime, `ordProj[p] #G = 1` and the quotient is trivial.

The main example is the unit group `k(v)ˣ` of the residue field at a finite place `v` of a number
field: its maximal `p`-quotient `Δ_v` is the group through which, at an auxiliary prime `v` of the
Taylor–Wiles method, the inertia characters of a deformation factor. The unit group of a finite
domain is cyclic, so its maximal `p`-quotient is cyclic too.

## Main definitions

* `TauCeti.MaximalPQuotient G p`: the quotient `G ⧸ G^(ordProj[p] #G)`, a commutative group.
* `TauCeti.MaximalPQuotient.of`: the quotient map `G →* MaximalPQuotient G p`.
* `TauCeti.MaximalPQuotient.lift`: for finite `G` and prime `p`, a homomorphism from `G` to a
  `p`-group factors through `MaximalPQuotient G p`.

## Main results

* `TauCeti.MaximalPQuotient.ker_of`: the kernel of the quotient map is the subgroup of
  `ordProj[p] #G`-th powers.
* `TauCeti.MaximalPQuotient.natCard_eq`: `MaximalPQuotient G p` has `ordProj[p] #G` elements.
* `TauCeti.MaximalPQuotient.isPGroup`: `MaximalPQuotient G p` is a `p`-group.
* The instances: `MaximalPQuotient G p` is finite, cyclic when `G` is, and cyclic when `G` is the
  unit group of a domain.
-/

public section

namespace TauCeti

variable (G : Type*) [CommGroup G] (p : ℕ)

/-- **The maximal `p`-quotient** of a commutative group `G`: the quotient of `G` by its
`ordProj[p] #G`-th powers, `ordProj[p] #G` being the full power of `p` dividing `#G`. For finite
`G` and prime `p` it is the largest quotient of `G` that is a `p`-group
(`TauCeti.MaximalPQuotient.lift`); for infinite `G` or non-prime `p` it is trivial. -/
@[expose] def MaximalPQuotient : Type _ :=
  G ⧸ (powMonoidHom (ordProj[p] (Nat.card G)) : G →* G).range

namespace MaximalPQuotient

noncomputable instance : CommGroup (MaximalPQuotient G p) :=
  QuotientGroup.Quotient.commGroup _

/-- The quotient map from `G` onto its maximal `p`-quotient. -/
noncomputable def of : G →* MaximalPQuotient G p :=
  QuotientGroup.mk' _

/-- The quotient map onto the maximal `p`-quotient is surjective. -/
theorem of_surjective : Function.Surjective (of G p) :=
  QuotientGroup.mk'_surjective _

/-- The kernel of the quotient map onto the maximal `p`-quotient is the subgroup of
`ordProj[p] #G`-th powers. -/
@[simp]
theorem ker_of : (of G p).ker = (powMonoidHom (ordProj[p] (Nat.card G)) : G →* G).range :=
  QuotientGroup.ker_mk' _

/-- An element of `G` maps to `1` in the maximal `p`-quotient exactly when it is an
`ordProj[p] #G`-th power. -/
theorem of_eq_one_iff {g : G} : of G p g = 1 ↔ ∃ h : G, h ^ ordProj[p] (Nat.card G) = g := by
  rw [← MonoidHom.mem_ker, ker_of]
  simp

variable {G p}

/-- Two homomorphisms out of the maximal `p`-quotient that agree on the image of `G` are equal. -/
@[ext]
theorem hom_ext {M : Type*} [Monoid M] {f g : MaximalPQuotient G p →* M}
    (h : f.comp (of G p) = g.comp (of G p)) : f = g :=
  QuotientGroup.monoidHom_ext _ h

/-- **The universal property of the maximal `p`-quotient.** For a finite commutative group `G` and
a prime `p`, every homomorphism from `G` to a `p`-group `P` factors through
`MaximalPQuotient G p`. -/
noncomputable def lift [Finite G] [hp : Fact p.Prime] {P : Type*} [Group P] (hP : IsPGroup p P)
    (f : G →* P) : MaximalPQuotient G p →* P :=
  QuotientGroup.lift _ f <| by
    rintro _ ⟨g, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow, ← orderOf_dvd_iff_pow_eq_one]
    -- The order of `f g` is a power of `p` dividing `#G`, so it divides `ordProj[p] #G`.
    obtain ⟨k, hk⟩ := hP (f g)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one hk)
    have hdvd : p ^ j ∣ Nat.card G := hj ▸ (orderOf_map_dvd f g).trans (orderOf_dvd_natCard g)
    rw [hj]
    exact pow_dvd_pow p ((hp.out.pow_dvd_iff_le_factorization Nat.card_pos.ne').1 hdvd)

@[simp]
theorem lift_of [Finite G] [Fact p.Prime] {P : Type*} [Group P] (hP : IsPGroup p P) (f : G →* P)
    (g : G) : lift hP f (of G p g) = f g :=
  QuotientGroup.lift_mk' _ _ g

@[simp]
theorem lift_comp_of [Finite G] [Fact p.Prime] {P : Type*} [Group P] (hP : IsPGroup p P)
    (f : G →* P) : (lift hP f).comp (of G p) = f :=
  MonoidHom.ext (lift_of hP f)

variable (G p)

/-- **The order of the maximal `p`-quotient** is `ordProj[p] #G`, the full power of `p` dividing
`#G`. -/
theorem natCard_eq : Nat.card (MaximalPQuotient G p) = ordProj[p] (Nat.card G) := by
  rw [MaximalPQuotient, ← Subgroup.index_eq_card]
  exact index_range_powMonoidHom_ordProj G p

instance : Finite (MaximalPQuotient G p) :=
  Nat.finite_of_card_ne_zero <| (natCard_eq G p).trans_ne (Nat.ordProj_pos _ p).ne'

/-- The maximal `p`-quotient is a `p`-group. -/
theorem isPGroup : IsPGroup p (MaximalPQuotient G p) :=
  .of_card (natCard_eq G p)

instance [IsCyclic G] : IsCyclic (MaximalPQuotient G p) :=
  isCyclic_of_surjective (of G p) (of_surjective G p)

/-- The maximal `p`-quotient of the unit group of a domain is cyclic: for a finite domain the unit
group is cyclic, and for an infinite one the maximal `p`-quotient is trivial. -/
instance isCyclic_units (R : Type*) [CommRing R] [IsDomain R] :
    IsCyclic (MaximalPQuotient Rˣ p) := by
  rcases finite_or_infinite Rˣ with _ | _
  · infer_instance
  · -- `#Rˣ = 0`, so the maximal `p`-quotient has `ordProj[p] 0 = 1` element.
    have h : Nat.card (MaximalPQuotient Rˣ p) = 1 := by
      rw [natCard_eq, Nat.card_eq_zero_of_infinite, Nat.factorization_zero, Finsupp.zero_apply,
        pow_zero]
    have := (Nat.card_eq_one_iff_unique.1 h).1
    exact isCyclic_of_subsingleton

end MaximalPQuotient

end TauCeti
