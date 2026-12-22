/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.PGroup
import TauCeti.LinearAlgebra.GeneralLinearGroup.Transvection
import TauCeti.RepresentationTheory.Pseudoreflection
import TauCeti.RepresentationTheory.Unipotent.FinTwo

/-!
# Subgroups of `GL₂(𝔽ₚ)` of order divisible by `p`

Let `V` be a plane over `𝔽ₚ` and `G` a subgroup of `GL(V)` whose order is divisible by `p`. Then
either `G` contains `SL(V)`, or `G` preserves a line of `V`, that is, `G` lies in a Borel subgroup
(Serre's Proposition 15). In particular a subgroup of order divisible by `p` preserving no line
contains `SL(V)`.

The proof follows Serre. An element of order `p` in characteristic `p` fixes exactly one line of
the plane, pointwise (`LinearMap.GeneralLinearGroup.finrank_fixedSubmodule_eq_one_of_orderOf_eq`).
Two elements of order `p` with distinct fixed lines generate `SL(V)`
(`Subgroup.range_toGeneralLinearGroup_le_of_stable_lines`). Otherwise all elements of order `p` of
`G` have the same fixed line, and since conjugating an element of order `p` moves its fixed line by
the conjugating element, `G` preserves that line.

This is the first step in the classification of the subgroups of `GL₂(𝔽ₚ)` that do not contain
`SL₂(𝔽ₚ)`; the subgroups of order prime to `p` are instead classified by their projective images
(Serre's Proposition 16).

## Main results

* `Subgroup.range_toGeneralLinearGroup_le_or_exists_stable_line_of_dvd_natCard`: a subgroup of
  `GL(V)` of order divisible by `p` contains `SL(V)` or preserves a line.
* `Subgroup.range_toGeneralLinearGroup_le_of_dvd_natCard_of_forall_not_stable`: a subgroup of
  `GL(V)` of order divisible by `p` preserving no line contains `SL(V)`.

## References

* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  Invent. Math. 15 (1972), §2.4, Proposition 15, p. 280.
-/

public section

open Module

open LinearMap.GeneralLinearGroup

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- **Serre's Proposition 15.** A subgroup of the general linear group of a plane over `𝔽ₚ` whose
order is divisible by `p` contains the special linear group or preserves a line. -/
theorem Subgroup.range_toGeneralLinearGroup_le_or_exists_stable_line_of_dvd_natCard
    (H : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) V))
    (hd : finrank (ZMod p) V = 2) (hp : p ∣ Nat.card H) :
    (SpecialLinearGroup.toGeneralLinearGroup (R := ZMod p) (V := V)).range ≤ H ∨
      ∃ L : Submodule (ZMod p) V, finrank (ZMod p) L = 1 ∧ ∀ g ∈ H, L.map g.val ≤ L := by
  have : Module.Finite (ZMod p) V := Module.finite_of_finrank_eq_succ hd
  have : Finite V := Module.finite_of_finite (ZMod p)
  have : Finite (V →ₗ[ZMod p] V) := Finite.of_injective _ DFunLike.coe_injective
  obtain ⟨⟨g, hgH⟩, hg⟩ := exists_prime_orderOf_dvd_card' p hp
  rw [Subgroup.orderOf_mk] at hg
  -- The fixed line of an element of order `p` is stable under that element.
  have hstable (x : LinearMap.GeneralLinearGroup (ZMod p) V) :
      (x.val.fixedSubmodule).map x.val ≤ x.val.fixedSubmodule :=
    Submodule.map_le_iff_le_comap.mpr (LinearMap.fixedSubmodule_le_comap_fixedSubmodule _)
  by_cases h : ∃ x ∈ H, orderOf x = p ∧ x.val.fixedSubmodule ≠ g.val.fixedSubmodule
  · -- Two elements of order `p` with distinct fixed lines generate `SL(V)`.
    obtain ⟨x, hxH, hx, hne⟩ := h
    exact Or.inl (H.range_toGeneralLinearGroup_le_of_stable_lines hd hgH hxH hg hx
      (finrank_fixedSubmodule_eq_one_of_orderOf_eq g hd hg)
      (finrank_fixedSubmodule_eq_one_of_orderOf_eq x hd hx) hne.symm (hstable g) (hstable x))
  · -- All elements of order `p` fix the same line, which conjugation by `H` then preserves.
    push Not at h
    refine Or.inr ⟨g.val.fixedSubmodule, finrank_fixedSubmodule_eq_one_of_orderOf_eq g hd hg,
      fun x hxH ↦ ?_⟩
    have hconj : x * g * x⁻¹ ∈ H := H.mul_mem (H.mul_mem hxH hgH) (H.inv_mem hxH)
    have horder : orderOf (x * g * x⁻¹) = p := by
      rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, hg]
    have hmap := Representation.map_fixedSubmodule_conj (Units.coeHom (Module.End (ZMod p) V)) x g
    rw [Units.coeHom_apply, Units.coeHom_apply, Units.coeHom_apply, h _ hconj horder] at hmap
    exact hmap.le

/-- A subgroup of the general linear group of a plane over `𝔽ₚ` whose order is divisible by `p`
and which preserves no line contains the special linear group. -/
theorem Subgroup.range_toGeneralLinearGroup_le_of_dvd_natCard_of_forall_not_stable
    (H : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) V))
    (hd : finrank (ZMod p) V = 2) (hp : p ∣ Nat.card H)
    (hH : ∀ L : Submodule (ZMod p) V, finrank (ZMod p) L = 1 → ∃ g ∈ H, ¬ L.map g.val ≤ L) :
    (SpecialLinearGroup.toGeneralLinearGroup (R := ZMod p) (V := V)).range ≤ H := by
  refine (H.range_toGeneralLinearGroup_le_or_exists_stable_line_of_dvd_natCard hd hp).resolve_right
    fun ⟨L, hL, hs⟩ ↦ ?_
  obtain ⟨g, hg, hgL⟩ := hH L hL
  exact hgL (hs g hg)
