/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinvariants

/-!
# The coinvariant kernel for a directed union of subgroups

If a subgroup `N` is the union of a directed family of subgroups `K i`, then the coinvariant kernel
for `N` is the union of the coinvariant kernels for the `K i`. This is the algebraic part of
Jacquet's lemma.

## Main results

* `Representation.mem_coinvariantsKer_comp_subtype_iff_exists`: a vector lies in the coinvariant
  kernel for `N` if and only if it lies in that for some `K i`.
-/

public section

namespace Representation

/-- If `N` is the union of a directed family of subgroups `K i`, then a vector lies in the
coinvariant kernel of the restriction of `ρ` to `N` if and only if it lies in that of the
restriction to some `K i`. -/
theorem mem_coinvariantsKer_comp_subtype_iff_exists {k G V ι : Type*} [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] [Nonempty ι] (ρ : Representation k G V) {N : Subgroup G}
    {K : ι → Subgroup G} (hK : Directed (· ≤ ·) K) (hN : N = ⨆ i, K i) {v : V} :
    v ∈ Coinvariants.ker (ρ.comp N.subtype) ↔
      ∃ i, v ∈ Coinvariants.ker (ρ.comp (K i).subtype) := by
  have hdir : Directed (· ≤ ·) fun i ↦ Coinvariants.ker (ρ.comp (K i).subtype) :=
    hK.mono_comp (· ≤ ·) (g := fun H : Subgroup G ↦ Coinvariants.ker (ρ.comp H.subtype))
      fun _ _ h ↦ coinvariantsKer_comp_le (ρ.comp (Subgroup.subtype _)) (Subgroup.inclusion h)
  rw [ρ.coinvariantsKer_comp_subtype_eq_iSup hN, Submodule.mem_iSup_of_directed _ hdir]

end Representation
