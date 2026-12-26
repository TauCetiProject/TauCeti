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
* `Representation.finrank_div_natCard_mem_range`: the rank divided by `|G|` comes from the local
  coefficient ring.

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

/-- The degree of a projective representation divided by the group order comes from the
coefficient ring, since the prime-to-`p` part of the group order is a unit there. -/
theorem finrank_div_natCard_mem_range (K : Type*) [Field K] [Algebra A K]
    [NeZero (Nat.card G : K)] (hp : ¬ IsUnit (p : A)) :
    (Module.finrank A V : K) / (Nat.card G : K) ∈ Set.range (algebraMap A K) := by
  obtain ⟨n, hn⟩ := ρ.ordProj_card_dvd_finrank hp
  let m := ordCompl[p] (Nat.card G)
  have hm : IsUnit (m : A) :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_ordCompl Fact.out Nat.card_pos.ne') |>.symm.isUnit_natCast hp
  let u := hm.unit
  refine ⟨(↑u⁻¹ : A) * n, ?_⟩
  have hmul : algebraMap A K (↑u⁻¹ : A) * (m : K) = 1 := by
    rw [← map_natCast (algebraMap A K), ← map_mul, ← hm.unit_spec]
    simp [u]
  apply (eq_div_iff (NeZero.ne (Nat.card G : K))).2
  have hcard : (Nat.card G : K) = (ordProj[p] (Nat.card G) : K) * (m : K) := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using
      congrArg (Nat.cast : ℕ → K) (Nat.ordProj_mul_ordCompl_eq_self (Nat.card G) p).symm
  rw [hcard, hn, map_mul, map_natCast, Nat.cast_mul]
  push_cast
  linear_combination ((n : K) * (ordProj[p] (Nat.card G) : K)) * hmul

end Representation
