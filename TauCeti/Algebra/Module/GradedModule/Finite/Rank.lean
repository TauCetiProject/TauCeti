/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Module.GradedModule.Internal
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Algebra.DirectSum.Component

/-!
# Ranks and projectivity of graded pieces

The pieces of a finitely generated module with an internal grading are finitely generated. Over a
nontrivial semiring, only finitely many of them have nonzero `Module.finrank`.
The pieces also inherit projectivity from the ambient module without any finiteness assumption.

## Main results

* `TauCeti.InternalGrading.moduleFinite_piece`: the pieces are finitely generated.
* `TauCeti.InternalGrading.projective_piece`: the pieces of a projective module are projective.
* `TauCeti.InternalGrading.finite_support_finrank_piece`: only finitely many have nonzero rank.
* `TauCeti.InternalGrading.moduleFinite_of_piece_eq_bot`: conversely, a module whose pieces are
  finitely generated and vanish outside a finite set of degrees is finitely generated.
-/

public section

namespace TauCeti.InternalGrading

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [DecidableEq ι]

/-- Every piece of a finitely generated internally graded module is finitely generated, being the
image of the module under the projection to that piece. -/
theorem moduleFinite_piece (G : InternalGrading R M ι) [Module.Finite R M] (p : ι) :
    Module.Finite R (G.piece p) :=
  Module.Finite.of_surjective (homogeneousProj G.piece p) fun x ↦
    ⟨x, homogeneousProj_apply_of_mem G.piece x.property⟩

/-- Each piece of an internally graded projective module is projective, since the
homogeneous projection splits its inclusion. -/
theorem projective_piece (G : InternalGrading R M ι) [Module.Projective R M] (p : ι) :
    Module.Projective R (G.piece p) :=
  Module.Projective.of_split (G.piece p).subtype (homogeneousProj G.piece p)
    (homogeneousProj_comp_subtype G.piece p)

/-- Only finitely many pieces of a finitely generated internally graded module over a nontrivial
semiring have nonzero `Module.finrank`. (Over the zero ring, `Module.finrank` is `1`.) -/
theorem finite_support_finrank_piece [Nontrivial R] (G : InternalGrading R M ι)
    [Module.Finite R M] : (Function.support fun p ↦ Module.finrank R (G.piece p)).Finite :=
  G.finite_piece_ne_bot.subset fun p hp hbot ↦ by
    rw [Function.mem_support, hbot, finrank_bot] at hp
    exact hp rfl

/-- An internally graded module whose pieces are finitely generated and vanish outside a finite
set `s` of degrees is finitely generated, being the supremum of the pieces of degrees in `s`. -/
theorem moduleFinite_of_piece_eq_bot (G : InternalGrading R M ι)
    [∀ p, Module.Finite R (G.piece p)] (s : Finset ι) (hs : ∀ p ∉ s, G.piece p = ⊥) :
    Module.Finite R M := by
  rw [Module.finite_def, ← G.isInternal.submodule_iSup_eq_top]
  have h : ⨆ p, G.piece p = ⨆ p ∈ s, G.piece p := by
    refine le_antisymm (iSup_le fun p ↦ ?_) (iSup₂_le fun p _ ↦ le_iSup G.piece p)
    by_cases hp : p ∈ s
    · exact le_biSup G.piece hp
    · rw [hs p hp]
      exact bot_le
  rw [h]
  exact Submodule.fg_biSup s _ fun p _ ↦ Module.Finite.iff_fg.mp inferInstance

end TauCeti.InternalGrading
