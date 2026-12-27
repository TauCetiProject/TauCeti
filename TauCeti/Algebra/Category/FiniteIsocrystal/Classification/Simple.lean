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

Let `σ` be an automorphism of a field `L`, and let `π ∈ L` be nonzero. A finite isocrystal over `σ`
with block slopes `S` is the direct sum of the standard blocks `D(q.num, q.den)` for `q ∈ S`. This
file proves that it is simple exactly when `S` has one element. So the simple objects among these
isocrystals are the standard blocks `D(s, r)` with `s` and `r > 0` coprime.

## Main results

* `TauCeti.FiniteIsocrystal.exists_hasBlockSlopes_singleton_of_simple`: a simple isocrystal with
  block slopes `S` is one block, and its slope is in `S`.
* `TauCeti.FiniteIsocrystal.simple_iff_exists_eq_singleton`: an isocrystal with block slopes `S` is
  simple exactly when `S = {q}` for some `q`.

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

/-- A simple finite isocrystal with block slopes `S` is one block: its Frobenius has a single block
slope `q`, and `q` is an element of `S`. -/
theorem exists_hasBlockSlopes_singleton_of_simple [Simple D] (hπ : π ≠ 0)
    (h : D.frobenius.HasBlockSlopes π S) : ∃ q ∈ S, D.frobenius.HasBlockSlopes π {q} := by
  classical
  obtain ⟨e⟩ := (nonempty_iso_standardBlockSum_iff (hπ := hπ)).2 h
  have : Nontrivial D := ((simple_iff D).1 ‹_›).1
  obtain ⟨q, hq⟩ : ∃ q, q ∈ S := Multiset.exists_mem_of_ne_zero fun hS =>
    not_subsingleton D (LinearMap.hasBlockSlopes_zero_iff.1 (hS ▸ h))
  let i : S := ⟨q, ⟨0, Multiset.count_pos.2 hq⟩⟩
  have : NeZero q.den := ⟨q.den_ne_zero⟩
  let f : standardBlock σ hπ q.num q.den ⟶ D :=
    piι (fun q : S => standardBlock σ hπ (q : ℚ).num (q : ℚ).den) i ≫ e.inv
  have hf : Function.Injective f.hom := by
    rw [hom_comp, LinearMap.coe_comp, piι_hom]
    exact ((isIso_iff_bijective e.inv).1 inferInstance).injective.comp
      (LinearMap.ker_eq_bot.1 (LinearMap.ker_single _ _ i))
  have hf0 : f ≠ 0 := fun h0 => by
    have h1 : (Pi.single 0 1 : Fin q.den → L) = 0 := hf (by rw [h0]; simp)
    simp at h1
  have := (mono_iff_injective f).2 hf
  have := (Simple.mono_isIso_iff_nonzero f).2 hf0
  exact ⟨q, hq, (nonempty_iso_standardBlock_iff (hπ := hπ)).1 ⟨(asIso f).symm⟩⟩

/-- **A finite isocrystal with block slopes `S` is simple exactly when `S` has one element**, if `σ`
fixes a uniformizer `π` of a discrete valuation of rank one which it preserves. -/
theorem simple_iff_exists_eq_singleton {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} [v.IsRankOneDiscrete] (hv : ∀ x, v (σ x) = v x)
    (hπu : v.IsUniformizer π) (hσπ : σ π = π) (h : D.frobenius.HasBlockSlopes π S) :
    Simple D ↔ ∃ q, S = {q} := by
  have hπ : π ≠ 0 := hπu.ne_zero
  refine ⟨fun _ => ?_, ?_⟩
  · obtain ⟨q, -, hq⟩ := exists_hasBlockSlopes_singleton_of_simple hπ h
    exact ⟨q, h.unique hv hπ hπu.val_lt_one.ne hσπ hq⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨e⟩ := (nonempty_iso_standardBlock_iff (hπ := hπ)).2 h
    have : NeZero q.den := ⟨q.den_ne_zero⟩
    have := simple_standardBlock (hπ := hπ) hv hπu hσπ q.reduced
    exact Simple.of_iso e

end TauCeti.FiniteIsocrystal
