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
(`TauCeti.Examples.Nebentypus.newDimension_eleven`). The newforms with this prefix span it, so
there is exactly one newform `f` of level `11`, weight `2` and trivial nebentypus. Its Galois
orbit is `{f}`, so its first trace coefficient is `[K_f : ℚ] = 1`, and its label is `11.2.a.a`.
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
`f`, the only newform of level `11`, weight `2` and trivial nebentypus. Its Galois orbit is
`{f}`, so its first trace coefficient is `[K_f : ℚ] = 1`, and its label is `11.2.a.a`. -/
example : ∃ f : Newform 11 2, (∀ g : Newform 11 2, g.χ = 1 ↔ g = f) ∧ f.traceCoeff 1 = 1 ∧
    toString f.label = "11.2.a.a" := by
  obtain ⟨⟨f, hf⟩, -⟩ := Nat.card_eq_one_iff_exists.mp
    ((NewformLabelPrefix.finrank_newspace _).symm.trans finrank_newspace_eleven)
  have hp : f.labelPrefix = ⟨11, 2, 0⟩ := NewformLabelPrefix.mem_newforms.mp hf
  have hχ : f.χ = 1 := Newform.labelPrefix_eq_mk_zero_iff.mp hp
  have hu (g : Newform 11 2) (hg : g.labelPrefix = f.labelPrefix) : g = f :=
    Newform.eq_of_finrank_newspace_eq_one (hp ▸ finrank_newspace_eleven) hg
  refine ⟨f, fun g ↦ ⟨fun hg ↦ hu g ((Newform.labelPrefix_eq_mk_zero_iff.mpr hg).trans hp.symm),
    fun hg ↦ hg ▸ hχ⟩, ?_, ?_⟩
  · have horbit : Nat.card (MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) f) = 1 := by
      refine Nat.card_eq_one_iff_unique.mpr
        ⟨⟨fun a b ↦ Subtype.ext ?_⟩, ⟨⟨f, MulAction.mem_orbit_self f⟩⟩⟩
      obtain ⟨σ, hσ⟩ := a.property
      obtain ⟨τ, hτ⟩ := b.property
      rw [← hσ, ← hτ]
      exact (hu _ (Newform.labelPrefix_smul σ f)).trans (hu _ (Newform.labelPrefix_smul τ f)).symm
    rw [Newform.traceCoeff_one, ← Newform.natCard_orbit, horbit, Nat.cast_one]
  rw [Newform.label_eq_of_forall_mem_orbit hχ fun g hg ↦ by
    rw [hu g hg]; exact MulAction.mem_orbit_self f, NewformLabel.toString_eq]
  simp [toString, Nat.letterCode_of_lt, Nat.repr_of_ge, Nat.repr_of_lt, Int.repr_eq_ite,
    Nat.digitChar_eq_one.mpr rfl, Nat.digitChar_eq_two.mpr rfl]

end TauCeti.Examples.NewformLabelOrbit
