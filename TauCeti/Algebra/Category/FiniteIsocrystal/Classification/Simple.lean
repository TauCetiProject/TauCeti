/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.Classification.Basic
public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.Simple

/-!
# Simple finite isocrystals and block slopes

Let `σ` be an automorphism of a field `L`, and let `π ∈ L`. For `π ≠ 0`, a finite isocrystal over
`σ` with block slopes `S` is the direct sum of the standard blocks `D(q.num, q.den)` for `q ∈ S`.
This file proves that `S` has one element if the isocrystal is simple.

The converse needs more. If `σ` preserves a discrete valuation of rank one on `L` and fixes its
uniformizer `π`, then an isocrystal with block slopes `S` is simple exactly when `S` has one
element. So the simple objects among these isocrystals are then the standard blocks `D(s, r)` with
`s` and `r > 0` coprime.

## Main results

* `TauCeti.FiniteIsocrystal.exists_eq_singleton_of_simple`: if an isocrystal with block slopes `S`
  is simple, then `S = {q}` for some `q`.
* `TauCeti.FiniteIsocrystal.simple_iff_exists_eq_singleton`: if `σ` preserves a discrete valuation
  of rank one and fixes its uniformizer `π`, an isocrystal with block slopes `S` is simple exactly
  when `S = {q}` for some `q`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Definition 8.2.7 and Proposition 8.2.8.
-/

public section
open CategoryTheory Module

universe u

namespace TauCeti.FiniteIsocrystal

variable {E : Type*} {L : Type u} [CommRing E] [Field L] [Algebra E L] {σ : L ≃ₐ[E] L}
  {π : L} {D : FiniteIsocrystal.{u} σ} {S : Multiset ℚ}

/-- If a finite isocrystal with block slopes `S` is simple, then `S` has one element. This holds for
every `π`. -/
theorem exists_eq_singleton_of_simple [Simple D] (h : D.frobenius.HasBlockSlopes π S) :
    ∃ q, S = {q} := by
  classical
  wlog hπ : π ≠ 0 generalizing π
  · exact this ((not_not.1 hπ ▸ h).of_zero D.frobenius_injective 1) one_ne_zero
  obtain ⟨e⟩ := (nonempty_iso_standardBlockSum_iff (hπ := hπ)).2 h
  let B := bicone fun q : S => standardBlock σ hπ (q : ℚ).num (q : ℚ).den
  have : Simple B.pt := Simple.of_iso e.symm
  have hB (q : S) : 𝟙 (standardBlock σ hπ (q : ℚ).num (q : ℚ).den) ≠ 0 := fun h0 => by
    have := (isZero_iff_subsingleton _).1 ((Limits.IsZero.iff_id_eq_zero _).2 h0)
    exact (q : ℚ).den_ne_zero ((finrank_standardBlock σ hπ (q : ℚ).num _).symm.trans
      Module.finrank_zero_of_subsingleton)
  -- Each summand inclusion is a nonzero monomorphism into a simple object, so it is invertible.
  have hι (q : S) : IsIso (B.ι q) := (Simple.mono_isIso_iff_nonzero _).2 fun h0 =>
    hB q (by rw [← Limits.bicone_ι_π_self B q, h0, Limits.zero_comp])
  -- The composite of an inclusion with the projection to another summand is zero.
  have hsub : Subsingleton S := ⟨fun p q => by_contra fun hpq => hB q (by
    rw [← Limits.bicone_ι_π_self B q, (cancel_epi (B.ι p)).1
      ((Limits.bicone_ι_π_ne B hpq).trans Limits.comp_zero.symm), Limits.comp_zero])⟩
  have : Nontrivial D := ((simple_iff D).1 ‹_›).1
  have hS : S ≠ 0 := fun h0 =>
    not_subsingleton D (LinearMap.hasBlockSlopes_zero_iff.1 (h0 ▸ h))
  rw [← Multiset.card_eq_one]
  refine le_antisymm ?_ (Multiset.card_pos.2 hS)
  rw [← Multiset.card_coe]
  exact Fintype.card_le_one_iff_subsingleton.2 hsub

/-- **A finite isocrystal with block slopes `S` is simple exactly when `S` has one element**, if `σ`
fixes a uniformizer `π` of a discrete valuation of rank one which it preserves. -/
theorem simple_iff_exists_eq_singleton {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} [v.IsRankOneDiscrete] (hv : ∀ x, v (σ x) = v x)
    (hπu : v.IsUniformizer π) (hσπ : σ π = π) (h : D.frobenius.HasBlockSlopes π S) :
    Simple D ↔ ∃ q, S = {q} := by
  refine ⟨fun _ => exists_eq_singleton_of_simple h, ?_⟩
  rintro ⟨q, rfl⟩
  obtain ⟨e⟩ := (nonempty_iso_standardBlock_iff (hπ := hπu.ne_zero)).2 h
  have : NeZero q.den := ⟨q.den_ne_zero⟩
  have := simple_standardBlock (hπ := hπu.ne_zero) hv hπu hσπ q.reduced
  exact Simple.of_iso e

end TauCeti.FiniteIsocrystal
