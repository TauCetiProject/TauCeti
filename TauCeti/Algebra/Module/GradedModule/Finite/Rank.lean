/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Module.GradedModule.Internal
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Algebra.DirectSum.Component

/-!
# Ranks of the pieces of a finitely generated graded module

The pieces of a finitely generated module with an internal grading are finitely generated. Over a
nontrivial semiring, only finitely many of them have nonzero `Module.finrank`.

## Main results

* `TauCeti.InternalGrading.moduleFinite_piece`: the pieces are finitely generated.
* `TauCeti.InternalGrading.finite_support_finrank_piece`: only finitely many have nonzero rank.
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

/-- Only finitely many pieces of a finitely generated internally graded module over a nontrivial
semiring have nonzero `Module.finrank`. (Over the zero ring, `Module.finrank` is `1`.) -/
theorem finite_support_finrank_piece [Nontrivial R] (G : InternalGrading R M ι)
    [Module.Finite R M] : (Function.support fun p ↦ Module.finrank R (G.piece p)).Finite :=
  G.finite_piece_ne_bot.subset fun p hp hbot ↦ by
    rw [Function.mem_support, hbot, finrank_bot] at hp
    exact hp rfl

end TauCeti.InternalGrading
