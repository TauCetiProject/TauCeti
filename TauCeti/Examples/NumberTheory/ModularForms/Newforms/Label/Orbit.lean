/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Label.Orbit
import TauCeti.Examples.NumberTheory.ModularForms.Newforms.Nebentypus

/-!
# Checks for the labels `N.k.a.x` of newforms

The label prefix `11.2.a` names the new part of `S₂(11, 1)`
(`TauCeti.NewformLabelPrefix.newspace_mk_zero`), which has dimension `1`
(`TauCeti.Examples.Nebentypus.newDimension_eleven`). So exactly one newform `f` has this prefix
(`TauCeti.NewformLabelPrefix.finrank_newspace_eq_one_iff`): it is the only newform of level `11`,
weight `2` and trivial nebentypus. Its Galois conjugates have its prefix, so they are `f`, and its
Galois orbit is `{f}`. So its first trace coefficient is `[K_f : ℚ] = 1`, and its label is
`11.2.a.a`.
-/

public section

open Module HeckeRing.GL2

namespace TauCeti.Examples.NewformLabelOrbit

/-- The newspace named by the label prefix `11.2.a` is the new part of `S₂(11, 1)`, of
dimension `1`. -/
theorem finrank_newspace_eleven :
    finrank ℂ ((⟨11, 2, 0⟩ : NewformLabelPrefix).newspace 11 2) = 1 := by
  rw [NewformLabelPrefix.newspace_mk_zero, ← newDimension_def 11, Nebentypus.newDimension_eleven]

/-- **`11.2.a.a`**: the newspace of `11.2.a` has dimension `1`, so it holds exactly one newform
`f`, the only newform of level `11`, weight `2` and trivial nebentypus. Its Galois conjugates have
its prefix, so `f` is a fixed point and its Galois orbit is `{f}`. So its first trace coefficient
is `[K_f : ℚ] = 1`, and its label is `11.2.a.a`. -/
example : ∃ f : Newform 11 2, (∀ g : Newform 11 2, g.χ = 1 ↔ g = f) ∧ f.traceCoeff 1 = 1 ∧
    toString f.label = "11.2.a.a" := by
  obtain ⟨f, hf, hu⟩ := NewformLabelPrefix.finrank_newspace_eq_one_iff.mp finrank_newspace_eleven
  have hχ : f.χ = 1 := Newform.labelPrefix_eq_mk_zero_iff.mp hf
  -- the Galois conjugates of `f` have its prefix, so they are `f`
  have hfix : f ∈ MulAction.fixedPoints (ℂ ≃ₐ[ℚ] ℂ) (Newform 11 2) :=
    MulAction.mem_fixedPoints.mpr fun σ ↦ hu _ ((Newform.labelPrefix_smul σ f).trans hf)
  have : Fintype (MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) f) := Fintype.ofFinite _
  have horbit : Nat.card (MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) f) = 1 := by
    rw [Nat.card_eq_fintype_card, ← MulAction.mem_fixedPoints_iff_card_orbit_eq_one]
    exact hfix
  refine ⟨f, fun g ↦ ⟨fun hg ↦ hu g (Newform.labelPrefix_eq_mk_zero_iff.mpr hg),
    fun hg ↦ hg ▸ hχ⟩, ?_, ?_⟩
  · rw [Newform.traceCoeff_one, ← Newform.natCard_orbit, horbit, Nat.cast_one]
  · rw [Newform.label_eq_mk_zero_zero_of_chi_eq_one_of_forall_mem_orbit hχ fun g hg ↦ by
      rw [hu g (hg.trans hf)]; exact MulAction.mem_orbit_self f, NewformLabel.toString_eq,
      Nat.letterCode_of_lt (n := 0) (by decide)]
    -- `decide` cannot unfold `Nat.repr`, so the decimal digits come from core's lemmas
    simp only [Nat.toString_eq_repr, Int.toString_eq_repr, Int.repr_eq_ite, Int.reduceLE,
      ite_true, Int.reduceToNat, Nat.repr_eq_repr_append_repr (n := 11) (by decide),
      Nat.repr_of_lt (n := 1) (by decide), Nat.repr_of_lt (n := 2) (by decide),
      Nat.digitChar_eq_one.mpr rfl, Nat.digitChar_eq_two.mpr rfl]
    decide

end TauCeti.Examples.NewformLabelOrbit
