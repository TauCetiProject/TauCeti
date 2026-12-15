/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.CategoryTheory.Linear.Free
public import TauCeti.CategoryTheory.Preadditive.ModCat.Bass

import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.CountablyPresented

/-!
# Bass modules over the linearization of a preorder

For any preorder, the Bass module of the arrows `c n ⟶ c (n + 1)` of a strictly increasing
sequence `c` is flat but not projective, since no composite of these arrows factors back through a
later one (`TauCeti.ModCat.not_projective_bassModule_free`). Being countably presented, it has
projective dimension exactly `1` (`TauCeti.ModCat.projectiveDimension_bassModule_free`). For
linear `A_∞`, the linearization `Free k ℕ` of `0 ⟶ 1 ⟶ 2 ⟶ ⋯`, this is the Bass module of the
arrows `n ⟶ n + 1`.

## References

* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), 466–488, Lemma 1.1, for Bass modules.
* C. U. Jensen, *On homological dimensions of rings with countably generated ideals*,
  Math. Scand. 18 (1966), 97–105, Lemma 2, for the projective dimension of countably presented
  flat modules.
-/

public section

open CategoryTheory Limits

universe w u

namespace TauCeti.ModCat

variable (R : Type w) [CommRing R] [Nontrivial R] {α : Type u} [Preorder α]

/-- The Bass module of the arrows `c n ⟶ c (n + 1)` of a strictly increasing sequence in a preorder
is not projective: otherwise the composite `c 0 ⟶ c j` would factor back through the arrow
`c j ⟶ c (j + 1)`, and so vanish, since there are no nonzero morphisms `c (j + 1) ⟶ c j`. -/
theorem not_projective_bassModule_free {c : ℕ → α} (hc : StrictMono c) :
    ¬ Projective (bassModule (fun n ↦ (Free.embedding R α).obj (c n))
      fun n ↦ (Free.embedding R α).map (homOfLE (hc.monotone n.le_succ))) := by
  intro _
  obtain ⟨j, hj, hfac⟩ := Functor.isFactorizable_iff.1
    (isFactorizable_of_projective_bassModule (fun n ↦ (Free.embedding R α).obj (c n))
      fun n ↦ (Free.embedding R α).map (homOfLE (hc.monotone n.le_succ))) 0
  obtain ⟨t, ht⟩ := hfac (j + 1) j.le_succ
  have ht0 : t = 0 := by
    by_contra h
    exact (hc j.lt_succ_self).not_ge (Free.le_of_ne_zero R h)
  rw [ht0, comp_zero] at ht
  exact Free.ofSequence_embedding_map_ne_zero R _ _ ht.symm

/-- The Bass module of the arrows `c n ⟶ c (n + 1)` of a strictly increasing sequence in a preorder
has projective dimension `1`: it is a countably presented flat module, so its projective dimension
is at most `1` by Jensen's lemma, and it is not projective. -/
theorem projectiveDimension_bassModule_free {c : ℕ → α} (hc : StrictMono c) :
    projectiveDimension (bassModule (fun n ↦ (Free.embedding R α).obj (c n))
      fun n ↦ (Free.embedding R α).map (homOfLE (hc.monotone n.le_succ))) = 1 := by
  refine le_antisymm ((projectiveDimension_le_iff _ 1).2 (Flat.hasProjectiveDimensionLE_one _))
    ((projectiveDimension_ge_iff _ 1).2 ?_)
  rw [← projective_iff_hasProjectiveDimensionLT_one]
  exact not_projective_bassModule_free R hc

end TauCeti.ModCat
