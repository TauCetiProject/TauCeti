/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.Algebra.Module.ZMod.Dual.Index

/-!
# Relative indices under cyclic-valued pairings

Under a biadditive pairing into `ZMod n`, suppose a subgroup `U` pairs to zero with every
point common to `H` and `K`. Adjoining `U` to the annihilator of `K` changes that annihilator
by an index dividing `[K : H ∩ K]`. This is the subgroup comparison used for orthogonal local
conditions in finite Tate pairings.

## Main results

* `AddMonoidHom.relIndex_sup_ker_dvd_of_orthogonal_zmod`: the relative-index divisibility for
  a subgroup orthogonal to `H ∩ K`.
-/

public section

namespace AddMonoidHom

/-- If `U` pairs to zero with `H ∩ K`, the index of the annihilator of `K` in its sum with `U`
divides `[K : H ∩ K]`. -/
theorem relIndex_sup_ker_dvd_of_orthogonal_zmod {n : ℕ} {M N : Type*}
    [AddGroup M] [AddCommGroup N] (e : M →+ N →+ ZMod n)
    {H K : AddSubgroup N} {U : AddSubgroup M}
    (hU : ∀ a ∈ U, ∀ b : K, (b : N) ∈ H → e a b = 0) :
    (e.compl₂ K.subtype).ker.relIndex (U ⊔ (e.compl₂ K.subtype).ker) ∣ H.relIndex K := by
  let f := e.compl₂ K.subtype
  let L := H.addSubgroupOf K
  let D := (domRestrictHom L (ZMod n)).ker
  have himage : U.map f ≤ D := by
    rw [AddSubgroup.map_le_iff_le_comap]
    intro a ha
    apply AddSubgroup.mem_comap.mpr
    apply AddMonoidHom.mem_ker.mpr
    ext b
    exact hU a ha b.val b.property
  rw [AddSubgroup.relIndex_sup_right, AddSubgroup.relIndex_ker]
  refine (AddSubgroup.card_dvd_of_le himage).trans ?_
  rw [Nat.card_congr (domRestrictHomKerEquiv (ZMod n) L).toEquiv]
  exact TauCeti.natCard_addMonoidHom_zmod_dvd n (K ⧸ L)

end AddMonoidHom
