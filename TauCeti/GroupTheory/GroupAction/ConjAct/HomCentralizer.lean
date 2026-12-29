/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# The centralizer of the image of a homomorphism as a stabilizer

A group `K` acts on the homomorphisms `ρ : G →* K` by conjugation in the codomain. The stabilizer of
`ρ` is the centralizer of its image. The acting group is the type synonym `ConjAct K`, so the
statement is about the image of the centralizer under `ConjAct.toConjAct`.

## Main results

* `MonoidHom.map_toConjAct_centralizer_range`: the stabilizer of `ρ` is the centralizer of its
  image.
-/

public section

namespace MonoidHom

/-- **The stabilizer of a homomorphism under conjugation is the centralizer of its image.** -/
theorem map_toConjAct_centralizer_range {G K : Type*} [Monoid G] [Group K] (ρ : G →* K) :
    (Subgroup.centralizer (Set.range ρ)).map (ConjAct.toConjAct : K ≃* ConjAct K) =
      MulAction.stabilizer (ConjAct K) ρ := by
  ext k
  simp only [Subgroup.mem_map, Subgroup.mem_centralizer_iff, Set.forall_mem_range,
    MulAction.mem_stabilizer_iff, conjAct_smul_def, MonoidHom.ext_iff, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
  constructor
  · rintro ⟨k, hk, rfl⟩ x
    rw [MonoidHom.coe_ofClass, ConjAct.ofConjAct_toConjAct, hk]
  · exact fun h ↦ ⟨ConjAct.ofConjAct k, fun x ↦ (h x).symm, ConjAct.toConjAct_ofConjAct k⟩

end MonoidHom
