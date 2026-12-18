/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Defs
public import TauCeti.Algebra.Group.PowerClassGroup.Basic
import Mathlib.GroupTheory.Sylow

/-!
# Cardinalities of power class groups

Let `G` be a finite commutative group and `p` a prime. Once `p ^ m` contains the full power of `p`
dividing `#G`, the `p ^ m`-th power map kills exactly the Sylow `p`-subgroup of `G`, so the power
class group `G ⧸ G^(p^m)` has the order of that Sylow subgroup. It is the maximal `p`-quotient of
`G`, and it no longer depends on `m`.

## Main results

* `TauCeti.natCard_powerClassQuotient_prime_pow`: `#(G ⧸ G^(p^m)) = p ^ v_p(#G)` whenever
  `v_p(#G) ≤ m`.
* `TauCeti.index_range_powMonoidHom_ordProj`: the maximal `p`-quotient `G ⧸ G^(ordProj[p] #G)` has
  `ordProj[p] #G` elements, for every commutative group `G` and every natural number `p`.
-/

public section

namespace TauCeti

/-- Every element is a first power, so there is exactly one first power class. -/
theorem natCard_powerClassQuotient_one (G : Type*) [CommGroup G] :
    Nat.card (powerClassQuotient G 1) = 1 := by
  refine Nat.card_eq_one_iff_exists.mpr ⟨1, fun x ↦ ?_⟩
  simpa only [pow_one] using powerClassQuotient_pow_eq_one 1 x

/-- **The `p`-power classes of a finite commutative group.** If `p ^ m` contains the full power
of `p` dividing `#G`, then `G ⧸ G^(p^m)` has order that power of `p`, the order of a Sylow
`p`-subgroup of `G`. -/
theorem natCard_powerClassQuotient_prime_pow (G : Type*) [CommGroup G] [Finite G] {p : ℕ}
    [Fact p.Prime] {m : ℕ} (hm : (Nat.card G).factorization p ≤ m) :
    Nat.card (powerClassQuotient G (p ^ m)) = p ^ (Nat.card G).factorization p := by
  rw [← Subgroup.index, powerSubgroup_eq_range_powMonoidHom, Subgroup.index_range]
  -- The kernel of the `p ^ m`-th power map is a `p`-group containing a Sylow `p`-subgroup.
  have hker : IsPGroup p (powMonoidHom (p ^ m) : G →* G).ker :=
    fun x ↦ ⟨m, Subtype.ext (MonoidHom.mem_ker.1 x.property)⟩
  obtain ⟨Q, hQ⟩ := hker.exists_le_sylow
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  refine le_antisymm ?_ ?_
  · rw [← Sylow.card_eq_multiplicity Q]
    exact Subgroup.card_le_of_le hQ
  · rw [← Sylow.card_eq_multiplicity P]
    refine Subgroup.card_le_of_le fun x hx ↦ ?_
    rw [MonoidHom.mem_ker, powMonoidHom_apply, ← orderOf_dvd_iff_pow_eq_one]
    refine (Subgroup.orderOf_dvd_natCard P hx).trans ?_
    rw [Sylow.card_eq_multiplicity P]
    exact pow_dvd_pow p hm

/-- **The order of the maximal `p`-quotient.** The subgroup of `ordProj[p] #G`-th powers of a
commutative group `G` has index `ordProj[p] #G`, the full power of `p` dividing `#G`. For finite
`G` and prime `p` the quotient is the maximal `p`-quotient of `G`. Otherwise (`G` infinite, so that
`#G = 0`, or `p` not prime) `ordProj[p] #G = 1` and both sides are `1`. -/
theorem index_range_powMonoidHom_ordProj (G : Type*) [CommGroup G] (p : ℕ) :
    (powMonoidHom (ordProj[p] (Nat.card G)) : G →* G).range.index = ordProj[p] (Nat.card G) := by
  by_cases h : p.Prime ∧ Finite G
  · obtain ⟨hp, _⟩ := h
    have := Fact.mk hp
    rw [← powerSubgroup_eq_range_powMonoidHom]
    exact natCard_powerClassQuotient_prime_pow G le_rfl
  · -- Otherwise `v_p(#G) = 0`, so `ordProj[p] #G = 1` and every element is a first power.
    have h0 : (Nat.card G).factorization p = 0 := by
      rcases not_and_or.1 h with hp | hG
      · exact Nat.factorization_eq_zero_of_not_prime _ hp
      · have := not_finite_iff_infinite.1 hG
        simp [Nat.card_eq_zero_of_infinite]
    rw [h0, pow_zero, Subgroup.index_eq_one, MonoidHom.range_eq_top]
    exact fun x ↦ ⟨x, pow_one x⟩

end TauCeti
