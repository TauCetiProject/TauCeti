/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Submodule
public import TauCeti.Order.Essential

/-!
# Essential Lie submodules

A Lie submodule `N` of `M` is essential (`TauCeti.IsEssential`, read in the lattice of Lie
submodules) when it has a nonzero intersection with every nonzero Lie submodule of `M`. This file
proves that the preimage of an essential Lie submodule under a homomorphism of Lie modules is
essential. It is the counterpart for Lie modules of `TauCeti.IsEssential.comap`, which concerns
submodules over a ring.

## Main results

* `TauCeti.IsEssential.comap_lieModuleHom`: the preimage of an essential Lie submodule under a
  homomorphism of Lie modules is essential.
-/

public section

namespace TauCeti

variable {R L M M' : Type*} [CommRing R] [LieRing L]
  [AddCommGroup M] [Module R M] [LieRingModule L M]
  [AddCommGroup M'] [Module R M'] [LieRingModule L M']

/-- **The preimage of an essential Lie submodule under a homomorphism of Lie modules is
essential.** -/
theorem IsEssential.comap_lieModuleHom {N : LieSubmodule R L M'} (hN : IsEssential N)
    (f : M →ₗ⁅R,L⁆ M') : IsEssential (N.comap f) := by
  refine isEssential_iff.mpr fun P hP ↦ ?_
  -- The image of `P` meets `N` only in zero, so it is zero and `P` is contained in the preimage.
  have hP' : P.map f = ⊥ := by
    refine hN.eq_bot_of_inf_eq_bot ((LieSubmodule.eq_bot_iff _).mpr fun y hy ↦ ?_)
    obtain ⟨hyN, hyP⟩ := (LieSubmodule.mem_inf _ _ _).mp hy
    obtain ⟨m, hm, rfl⟩ := (LieSubmodule.mem_map _).mp hyP
    rw [(LieSubmodule.eq_bot_iff _).mp hP m
      ((LieSubmodule.mem_inf _ _ _).mpr ⟨LieSubmodule.mem_comap.mpr hyN, hm⟩), map_zero]
  rw [← hP, right_eq_inf, ← LieSubmodule.map_le_iff_le_comap, hP']
  exact bot_le

end TauCeti
