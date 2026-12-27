/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RingTheory.LocalRing.Basic
public import TauCeti.RepresentationTheory.BaseChange
import Mathlib.GroupTheory.Sylow
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.Algebra.MonoidAlgebra.LocalRing
import TauCeti.Algebra.MonoidAlgebra.Projective.Trace
import TauCeti.RepresentationTheory.AsModule.Projective
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.LocalRing.Module

/-!
# Characters of projective representations over a local ring

Let `A` be a commutative local ring in which the prime `p` is not a unit, for instance a complete
discrete valuation ring with residue field `k` of characteristic `p`, or `k` itself. Let `ρ` be a
representation of a finite group `G` on a finitely generated `A`-module `V` such that the
`A[G]`-module of `ρ` is projective. Then:

* the elements of `G` of order divisible by `p` act on `V` with trace zero, so the character of
  every scalar extension of `ρ` vanishes on them;
* the `p`-part of `|G|` divides the rank of `V`, because over a Sylow `p`-subgroup `P` the group
  algebra `A[P]` is local, so that `V` is free over it.

In a `p`-modular system `(K, O, k)`, the lift `Q` to `O[G]` of the projective cover of a simple
`k[G]`-module is such a representation, and `Φ` is the character of `K ⊗ Q`: so `Φ` vanishes on
the `p`-singular elements and `|G|_p` divides `Φ(1)`.

## Main results

* `Representation.trace_eq_zero_of_dvd_orderOf`: the trace of a `p`-singular element is `0`.
* `Representation.character_baseChange_eq_zero_of_dvd_orderOf`: the character of a scalar extension
  vanishes at the `p`-singular elements.
* `Representation.card_dvd_finrank_of_isPGroup`: the order of a `p`-subgroup divides the rank.
* `Representation.ordProj_card_dvd_finrank`: the `p`-part of `|G|` divides the rank.
* `Representation.natCast_card_dvd_natCast_finrank`: the group order divides the rank
  after casting both to the coefficient ring.

## References

* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  Proposition 1.12, p. 5, and Corollary 1.13, p. 6.
-/

public section

open scoped MonoidAlgebra

namespace Representation

variable {A G V : Type*} [CommRing A] [IsLocalRing A] {p : ℕ} [Fact p.Prime] [Group G] [Finite G]
  [AddCommGroup V] [Module A V] [Module.Finite A V] (ρ : Representation A G V)
  [Module.Projective A[G] ρ.asModule]

/-- **Characters of projective representations vanish at `p`-singular elements.** Over a local ring
in which `p` is not a unit, an element of order divisible by `p` acts with trace zero on every
finitely generated projective representation. -/
theorem trace_eq_zero_of_dvd_orderOf (hp : ¬IsUnit (p : A)) {g : G} (hg : p ∣ orderOf g) :
    LinearMap.trace A V (ρ g) = 0 := by
  have : Module.Finite A[G] ρ.asModule := .of_restrictScalars_finite A _ _
  rw [← character, ← ρ.char_ofModule'_asModule, character,
    TauCeti.trace_ofModule'_eq_zero_of_dvd_orderOf ρ.asModule hp hg]

/-- **Projective characters vanish at `p`-singular elements.** If `ρ` is a finitely generated
projective representation over a local ring `A` in which `p` is not a unit, the character of its
extension of scalars to any commutative `A`-algebra `K` vanishes at the elements of order divisible
by `p`. -/
theorem character_baseChange_eq_zero_of_dvd_orderOf (K : Type*) [CommRing K]
    [Algebra A K] (hp : ¬IsUnit (p : A)) {g : G} (hg : p ∣ orderOf g) :
    (baseChange K ρ).character g = 0 := by
  have := ρ.moduleProjective_of_asModule
  have : Module.Free A V := Module.free_of_projective_of_isLocalRing
  rw [character, baseChange_apply, LinearMap.trace_baseChange,
    ρ.trace_eq_zero_of_dvd_orderOf hp hg, map_zero]

include ρ

/-- **The order of a `p`-subgroup divides the rank of a projective representation** over a local
ring in which `p` is not a unit: over the subgroup the representation is free. -/
theorem card_dvd_finrank_of_isPGroup (hp : ¬IsUnit (p : A)) {H : Subgroup G} (hH : IsPGroup p H) :
    Nat.card H ∣ Module.finrank A V := by
  have : IsLocalRing A[H] := (TauCeti.MonoidAlgebra.isLocalRing_iff_isPGroup hp).mpr hH
  let σ : Representation A H V := ρ.comp H.subtype
  let M := σ.asModule
  have : Module.Finite A[H] M := .of_restrictScalars_finite A _ _
  have : Module.Free A[H] M := Module.free_of_projective_of_isLocalRing
  let b := Module.Free.chooseBasis A[H] M
  have := Module.Finite.finite_basis b
  have := Fintype.ofFinite (Module.Free.ChooseBasisIndex A[H] M)
  refine ⟨Fintype.card (Module.Free.ChooseBasisIndex A[H] M), ?_⟩
  rw [← σ.asModuleEquiv.finrank_eq, (b.equivFun.restrictScalars A).finrank_eq,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
    Module.finrank_eq_nat_card_basis (MonoidAlgebra.basis H A)]

/-- **The `p`-part of `|G|` divides the rank of a projective representation** over a local ring in
which `p` is not a unit. For the lift to `O[G]` of the projective cover of a simple `k[G]`-module
this says that `|G|_p` divides the degree of the projective character `Φ`. -/
theorem ordProj_card_dvd_finrank (hp : ¬IsUnit (p : A)) :
    ordProj[p] (Nat.card G) ∣ Module.finrank A V := by
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  rw [← P.card_eq_multiplicity]
  exact ρ.card_dvd_finrank_of_isPGroup hp P.isPGroup

/-- Over a local ring `A`, the image of `|G|` in `A` divides the image of the rank of a finitely
generated projective representation of `G`. -/
theorem natCast_card_dvd_natCast_finrank :
    (Nat.card G : A) ∣ (Module.finrank A V : A) := by
  rcases CharP.char_is_prime_or_zero (IsLocalRing.ResidueField A)
      (ringChar (IsLocalRing.ResidueField A)) with hprime | hzero
  · let p := ringChar (IsLocalRing.ResidueField A)
    have : Fact p.Prime := ⟨hprime⟩
    have hp : ¬ IsUnit (p : A) :=
      (IsLocalRing.mem_maximalIdeal _).mp (IsLocalRing.natCast_ringChar_mem_maximalIdeal A)
    -- The prime-to-p part is a unit in A, and the p-part divides the rank in ℕ.
    obtain ⟨a, ha⟩ := hprime.exists_natCast_mul_eq_prime_pow hp
      (n := Nat.card G) Nat.card_pos.ne' le_rfl
    have hcard : (Nat.card G : A) ∣ (ordProj[p] (Nat.card G) : ℕ) :=
      ⟨a, by simpa only [Nat.cast_pow] using ha.symm⟩
    exact hcard.trans (Nat.cast_dvd_cast (ρ.ordProj_card_dvd_finrank hp))
  · have hunit : IsUnit (Nat.card G : A) := IsLocalRing.isUnit_natCast_iff_not_dvd.mpr
      (by simpa only [hzero, zero_dvd_iff] using (Nat.card_pos (α := G)).ne')
    exact hunit.dvd

end Representation
