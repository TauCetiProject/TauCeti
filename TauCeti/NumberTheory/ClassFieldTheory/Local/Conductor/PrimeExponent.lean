/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.Conductor.UpperNumbering
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Critical
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Local.UnitFiltration

/-!
# Upper ramification groups of prime exponent

Let `L/K` be a Galois extension of local fields. Suppose the upper group `G^i` is killed
by a prime `p` nonzero in `K`. By `normResidue_map_unitFiltration`, finite local reciprocity
sends `Uᵢ` onto the image of this group in the abelianization. Hence the norm conductor
exponent is at most `i + v_K(p)` when `(p - 1)i > v_K(p)`. At equality, if the extension
is abelian, the final possible group `G^{pi}` has order dividing `p`.

For example, in an abelian extension with `G^1` killed by three and `v_K(3) = 1`, the
conductor exponent is at most two.
For `v_K(3) = 2`, the group `G^3` has order one or three and `G^4` is trivial. The
distinction controls the last term of the different in the ramified quadratic case.

## References

* J.-P. Serre, *Local Fields*, Chapter XV, §2, Theorem 1 and Corollary 3.
* I. Fesenko and S. Vostokov, *Local Fields and Their Extensions*, second edition,
  Chapter I, (5.7)–(5.8), and Chapter IV, (3.5).
-/

public section

open TauCeti.LocalFieldsRamification
open scoped IsMulCommutative

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [IsGalois K L]
  {i p : ℕ}

attribute [local instance] finite_of_valuativeExtension

private theorem normResidue_pow_eq_one_of_upperRamificationGroup
    (hG : ∀ σ ∈ upperRamificationGroup K L ⟨i, Nat.cast_mem_ramificationIndexDomain i⟩,
      σ ^ p = 1) (x : Kˣ) (hx : x ∈ unitFiltration K i) :
    normResidue K L (x : Kˣ ⧸ normGroup K L) ^ p = 1 := by
  obtain ⟨σ, hσ, heq⟩ :=
    (normResidue_mk_mem_map_upperRamificationGroup_iff K L i x).2 (Subgroup.mem_sup_left hx)
  rw [← heq, ← map_pow, hG σ hσ, map_one]

/-- If the upper group at `i` is killed by `n` and `i` is beyond the critical depth for
each prime divisor of `n`, the conductor exponent is at most `i + v_K(n)`. -/
theorem conductorExponent_le_add_natCastValuation_of_pow_eq_one {n : ℕ} (hn : (n : K) ≠ 0)
    (hi : ∀ p : ℕ, p.Prime → ∀ hpK : (p : K) ≠ 0, p ∣ n →
      natCastValuation K p hpK < (p - 1) * i)
    (hG : ∀ σ ∈ upperRamificationGroup K L ⟨i, Nat.cast_mem_ramificationIndexDomain i⟩,
      σ ^ n = 1) :
    conductorExponent K L ≤ i + natCastValuation K n hn := by
  rw [conductorExponent_le_iff, ← map_powMonoidHom_unitFiltration hn hi]
  rintro _ ⟨x, hx, rfl⟩
  rw [powMonoidHom_apply, ← normResidue_mk_eq_one_iff, QuotientGroup.mk_pow, map_pow]
  exact normResidue_pow_eq_one_of_upperRamificationGroup hG x hx

/-- For a prime `p` killing the upper group at `i` beyond the critical depth, the conductor
exponent is at most `i + v_K(p)`. -/
theorem conductorExponent_le_add_natCastValuation_of_pow_eq_one_of_prime
    (hp : p.Prime) (hpK : (p : K) ≠ 0) (hi : natCastValuation K p hpK < (p - 1) * i)
    (hG : ∀ σ ∈ upperRamificationGroup K L ⟨i, Nat.cast_mem_ramificationIndexDomain i⟩,
      σ ^ p = 1) :
    conductorExponent K L ≤ i + natCastValuation K p hpK := by
  refine conductorExponent_le_add_natCastValuation_of_pow_eq_one hpK ?_ hG
  intro q hq hqK hqp
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
  exact hi

/-- For an abelian extension `L/K` at the critical depth `v_K(p) = (p - 1)i`, if the upper
group at `i` is killed by `p`, the upper group at `pi` has order dividing `p`, independently
of the residue degree. -/
theorem natCard_upperRamificationGroup_mul_dvd_of_pow_eq_one [IsMulCommutative Gal(L/K)]
    (hp : p.Prime) (hpK : (p : K) ≠ 0) (hi : natCastValuation K p hpK = (p - 1) * i)
    (hG : ∀ σ ∈ upperRamificationGroup K L ⟨i, Nat.cast_mem_ramificationIndexDomain i⟩,
      σ ^ p = 1) :
    Nat.card (upperRamificationGroup K L
      ⟨↑(p * i), Nat.cast_mem_ramificationIndexDomain (p * i)⟩) ∣ p := by
  have h := natCard_map_unitFiltration_dvd_of_pow_eq_one hp hpK hi
    (φ := (normResidue K L).toMonoidHom.comp (QuotientGroup.mk' (normGroup K L)))
    (normResidue_pow_eq_one_of_upperRamificationGroup hG)
  rwa [normResidue_map_unitFiltration,
    Subgroup.card_map_of_injective Group.Abelianization.of_injective] at h

end TauCeti.ClassFieldTheory
