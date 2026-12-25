/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
public import TauCeti.Geometry.Manifold.Algebra.Quotient
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Family

/-!
# Translation diffeotopies of discrete quotients

In the quotient of a locally compact real normed space by a discrete submodule, translation by
the class of `b` is the final map of the diffeotopy that translates by the class of `t • b` at
time `t`.

## Main declaration

* `Submodule.exists_diffeotopy_final_apply_eq_add`: every translation of such a quotient is
  smoothly isotopic to the identity.
-/

public section

open TauCeti
open scoped Manifold ContDiff

/-- Every translation of a quotient by a discrete submodule of a locally compact real normed
space is smoothly isotopic to the identity. -/
theorem Submodule.exists_diffeotopy_final_apply_eq_add
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    {R : Type*} [Ring R] [Module R E] (L : Submodule R E) [DiscreteTopology L]
    (p : AddAction.orbitRel.Quotient L E) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, E) ∞ (AddAction.orbitRel.Quotient L E),
      ∀ x, Φ.final x = x + p := by
  have : ProperSpace E := .of_locallyCompactSpace ℝ
  obtain ⟨b, rfl⟩ := _root_.Quotient.mk_surjective p
  let f (z : E) : AddAction.orbitRel.Quotient L E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯
      AddAction.orbitRel.Quotient L E := Diffeomorph.constVAdd 𝓘(ℝ, E) ∞
    (_root_.Quotient.mk (AddAction.orbitRel L E) z)
  have hf : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun q : E × AddAction.orbitRel.Quotient L E ↦ f q.1 q.2) := by
    simp only [f, Diffeomorph.constVAdd_apply, vadd_eq_add]
    exact (isLocalDiffeomorph_addQuotientMk.contMDiff.comp contMDiff_fst).add contMDiff_snd
  obtain ⟨Φ, hΦ⟩ := Diffeotopy.exists_apply_eq_of_contMDiff f hf (by simp)
    (γ := fun t : unitInterval ↦ (t : ℝ) • b)
    (contMDiff_subtypeVal_Icc.smul contMDiff_const) (fun x ↦ by
      simp [f, L.orbitRelQuotient_mk_zero])
  exact ⟨Φ, fun x ↦ by simpa [Diffeotopy.final_apply, f, vadd_eq_add, add_comm] using hΦ (1, x)⟩
