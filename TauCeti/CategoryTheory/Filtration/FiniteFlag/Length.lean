/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Simple
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
public import TauCeti.CategoryTheory.Subobject.Length
import TauCeti.CategoryTheory.Abelian.Length
import TauCeti.CategoryTheory.Abelian.Subobject.JordanHolder

/-!
# Finite flags with simple factors and finite length

In an abelian category, an object admits a finite flag with simple factors if and only if it has
finite length (`TauCeti.ExactStructure.hasFiniteFlag_simple_iff_length_ne_top`). One direction
follows from the additivity of length on short exact sequences; the other turns a composition
series of a Noetherian and Artinian object into a finite flag.
-/

public section

open CategoryTheory CategoryTheory.Limits ZeroObject

namespace TauCeti.ExactStructure

/-- In an abelian category, an object has a finite flag with simple factors if and only if it has
finite length. -/
theorem hasFiniteFlag_simple_iff_length_ne_top {C : Type*} [Category* C] [Abelian C] {X : C} :
    (abelian C).hasFiniteFlag Simple X ↔ length X ≠ ⊤ := by
  constructor
  · intro hX
    refine hX.induction_on (motive := fun Z ↦ length Z ≠ ⊤)
      (fun hZ ↦ by rw [length_eq_zero_iff.mpr hZ]; exact ENat.zero_ne_top)
      (fun {S} hS ih h₃ ↦ ?_)
    rw [length_eq_add_of_shortExact ((abelian_conflation S).mp hS), length_eq_one_iff.mpr h₃]
    exact WithTop.add_ne_top.mpr ⟨ih, WithTop.coe_ne_top⟩
  · intro hX
    have := isNoetherianObject_of_length_ne_top hX
    have := isArtinianObject_of_length_ne_top hX
    have : ObjectProperty.IsClosedUnderIsomorphisms (Simple : ObjectProperty C) :=
      ⟨fun e _ ↦ Simple.of_iso e.symm⟩
    obtain ⟨s, hb, ht⟩ := exists_compositionSeries_of_isNoetherianObject_isArtinianObject X
    let D : Fin (s.length + 1) ⥤ MonoOver X :=
      { obj i := MonoOver.mk (s i).arrow
        map f := MonoOver.homMk (Subobject.ofLE _ _ (s.strictMono.monotone (leOfHom f)))
          (Subobject.ofLE_arrow _) }
    refine (prop_hasFiniteFlag_iff _ _ _).mpr ⟨s.length, FiniteFlag.nonempty_abelian_iff.mpr
      ⟨⟨D⟩, (isZero_zero C).of_iso ((Subobject.isoOfEq (s 0) ⊥
        (by simpa [← RelSeries.apply_zero] using hb)).trans Subobject.botCoeIsoZero),
      (Subobject.isIso_arrow_iff_eq_top (s (Fin.last s.length))).2
        (by simpa [← RelSeries.apply_last] using ht), fun i ↦ ?_⟩⟩
    rw [Filtration.flagStep_mk]
    exact Subobject.simple_cokernel_step s i

end TauCeti.ExactStructure
