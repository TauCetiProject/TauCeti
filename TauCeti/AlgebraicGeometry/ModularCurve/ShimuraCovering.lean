/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Algebra.Group.Subgroup.ZPowers

/-!
# The diamond subgroup defining the Shimura covering

For prime level `N ≥ 5`, the effective diamond group on the modular curve `X₁(N)` is
`G = (ℤ/Nℤ)ˣ/{±1}`. The intermediate curve `X₂(N)` is the quotient by the unique subgroup
of order `gcd(N - 1, 12) / 2`. This subgroup is exactly the six-torsion of `G`, or, before
dividing out by signs, the twelve-torsion of the units.

We compute the order of the cyclic residual group and characterize when its action on
an orbit has trivial stabilizer. In particular the inertia orders one, two and three
all give trivial residual stabilizers. This is the group calculation in Mazur,
*Modular curves and the Eisenstein ideal*, II, Corollary 2.3.
-/

public section

namespace TauCeti.AlgebraicGeometry

open _root_.MulAction

local notation "Δ" N:max => (ZMod N)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod N)ˣ)

/-- The subgroup of diamond operators modulo sign defining the Shimura covering. -/
def shimuraCoveringSubgroup (N : ℕ) : Subgroup (Δ N) :=
  (powMonoidHom (α := Δ N) 6).ker

variable {N : ℕ}

@[simp]
theorem mem_shimuraCoveringSubgroup {a : Δ N} :
    a ∈ shimuraCoveringSubgroup N ↔ a ^ 6 = 1 := by
  rw [shimuraCoveringSubgroup, MonoidHom.mem_ker, powMonoidHom_apply]

/-- The diamond group at prime level is cyclic. -/
instance isCyclic_diamondGroup (N : ℕ) [Fact N.Prime] : IsCyclic (Δ N) :=
  isCyclic_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)

/-- The residual diamond group acting on the intermediate curve is cyclic. -/
instance isCyclic_quotient_shimuraCoveringSubgroup (N : ℕ) [Fact N.Prime] :
    IsCyclic ((Δ N) ⧸ shimuraCoveringSubgroup N) :=
  isCyclic_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)

/-- The subgroup acting on the marked point before passing to diamonds modulo sign. -/
theorem comap_shimuraCoveringSubgroup (N : ℕ) [Fact N.Prime] :
    (shimuraCoveringSubgroup N).comap (QuotientGroup.mk' (Subgroup.zpowers (-1))) =
      (powMonoidHom 12 : (ZMod N)ˣ →* (ZMod N)ˣ).ker := by
  ext a
  rw [Subgroup.mem_comap, mem_shimuraCoveringSubgroup, ← map_pow,
    QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_zpowers_neg_one_iff,
    MonoidHom.mem_ker, powMonoidHom_apply, show 12 = 6 * 2 by decide, pow_mul]
  simpa only [one_pow] using (Units.sq_eq_sq_iff_eq_or_eq_neg (a := a ^ 6) (b := 1)).symm

variable [Fact N.Prime]

/-- The effective diamond group has half as many elements as the group of units. -/
theorem two_mul_card_diamondGroup (hN : 2 < N) :
    2 * Nat.card (Δ N) = N - 1 := by
  have : Fact (2 < N) := ⟨hN⟩
  have hne : (-1 : (ZMod N)ˣ) ≠ 1 := fun h ↦ ZMod.neg_one_ne_one (congrArg Units.val h)
  rw [← Subgroup.index, ← Subgroup.card_zpowers_neg_one_of_neg_one_ne_one hne,
    Subgroup.card_mul_index, Nat.card_eq_fintype_card, ZMod.card_units]

/-- The order of the subgroup defining `X₂(N)`. -/
theorem card_shimuraCoveringSubgroup (hN : 2 < N) :
    Nat.card (shimuraCoveringSubgroup N) = (N - 1).gcd 12 / 2 := by
  rw [shimuraCoveringSubgroup, IsCyclic.card_powMonoidHom_ker, ← two_mul_card_diamondGroup hN,
    show 12 = 2 * 6 by decide, Nat.gcd_mul_left, Nat.mul_div_cancel_left _ (by decide)]

/-- The order uniquely specifies the intermediate diamond subgroup. -/
theorem eq_shimuraCoveringSubgroup_iff (hN : 2 < N) {H : Subgroup (Δ N)} :
    H = shimuraCoveringSubgroup N ↔ Nat.card H = (N - 1).gcd 12 / 2 := by
  rw [IsCyclic.subgroup_eq_iff_card_eq, card_shimuraCoveringSubgroup hN]

/-- The order of the residual diamond group, the numerator of `(N - 1) / 12`. -/
theorem card_quotient_shimuraCoveringSubgroup (N : ℕ) [Fact N.Prime] :
    Nat.card ((Δ N) ⧸ shimuraCoveringSubgroup N) = (N - 1) / (N - 1).gcd 12 := by
  rw [← Subgroup.index, ← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _),
    comap_shimuraCoveringSubgroup, IsCyclic.index_powMonoidHom_ker,
    Nat.card_eq_fintype_card, ZMod.card_units]

/-- A subgroup of effective diamonds is killed exactly when its order divides six. -/
theorem le_shimuraCoveringSubgroup_iff {H : Subgroup (Δ N)} :
    H ≤ shimuraCoveringSubgroup N ↔ Nat.card H ∣ 6 := by
  rw [IsCyclic.subgroup_le_iff_card_dvd, shimuraCoveringSubgroup,
    IsCyclic.card_powMonoidHom_ker, Nat.dvd_gcd_iff, and_iff_right H.card_subgroup_dvd_card]

/-- On the intermediate quotient the residual stabilizer is trivial exactly when the
original stabilizer has order dividing six. This applies pointwise, including at free orbits. -/
theorem stabilizer_quotient_shimuraCoveringSubgroup_eq_bot_iff
    {X : Type*} [MulAction (Δ N) X] (x : X) :
    stabilizer ((Δ N) ⧸ shimuraCoveringSubgroup N)
      (Quotient.mk'' x : orbitRel.Quotient (shimuraCoveringSubgroup N) X) = ⊥ ↔
        Nat.card (stabilizer (Δ N) x) ∣ 6 := by
  rw [Subgroup.stabilizer_quotientGroup_orbitRelQuotient_mk, Subgroup.map_eq_bot_iff,
    QuotientGroup.ker_mk', le_shimuraCoveringSubgroup_iff]

end TauCeti.AlgebraicGeometry
