/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index

/-!
# The subgroup index under norm pullback

Adapted from the index comparison for
`New.GaloisRep.Attached.local_global_of_eigencharacter_of_pos` in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Subgroup

namespace MonoidHom

/-- A pulled-back character with an injectively rescaled order coordinate gives the preimage
of the cyclic subgroup tested by the original character. -/
theorem comap_zpowers_eq_of_rescale_comp {H G C B : Type*} [Group H] [Group G] [Group C] [Group B]
    (f : G →* C) (g : H →* B) (N : H →* G) (i : B →* C) (hi : Function.Injective i)
    {x : G} {y : H} (hcomp : f.comp N = i.comp g) (hxy : f (N y) = f x) :
    (zpowers (g y)).comap g = ((zpowers (f x)).comap f).comap N := by
  rw [comap_comap, ← hxy]
  have hy : f (N y) = i (g y) := DFunLike.congr_fun hcomp y
  rw [hy, hcomp, ← Subgroup.comap_comap, ← MonoidHom.map_zpowers i (g y),
    Subgroup.comap_map_eq_self_of_injective hi]

end MonoidHom
