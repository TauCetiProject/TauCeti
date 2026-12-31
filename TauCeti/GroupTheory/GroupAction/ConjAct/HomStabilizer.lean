/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# The stabilizer of a homomorphism under conjugation

A group `G` acts by conjugation on the homomorphisms `Γ → G`, conjugating each value
(`MonoidHom.conjAct_smul_apply`). The stabilizer of `ρ` is the centralizer of its image
(`MonoidHom.mem_stabilizer_conjAct_iff`), so it always contains the centre `Z(G)`
(`MonoidHom.center_le_stabilizer_conjAct`), which acts trivially.

## Main results

* `MonoidHom.conjAct_smul_apply`: `(k • ρ) γ = k ρ(γ) k⁻¹`.
* `ConjAct.mem_center_iff`: the centre of the conjugation copy of `G` is that of `G`.
* `MonoidHom.mem_stabilizer_conjAct_iff`: the stabilizer of `ρ` is the centralizer of its image.
* `MonoidHom.center_le_stabilizer_conjAct`: the centre fixes every homomorphism.
-/

public section

open MulAction

variable {Γ G : Type*} [Group G]

/-- An element of the conjugation copy of `G` is central exactly when the element of `G` is. -/
@[simp]
theorem ConjAct.mem_center_iff {k : ConjAct G} :
    k ∈ Subgroup.center (ConjAct G) ↔ ConjAct.ofConjAct k ∈ Subgroup.center G := by
  simp only [Subgroup.mem_center_iff, ConjAct.forall, ← ConjAct.ofConjAct.injective.eq_iff,
    ConjAct.ofConjAct_mul, ConjAct.ofConjAct_toConjAct]

variable [Monoid Γ]

namespace MonoidHom

/-- Conjugating a homomorphism conjugates each of its values. -/
@[simp]
theorem conjAct_smul_apply (k : ConjAct G) (ρ : Γ →* G) (γ : Γ) :
    (k • ρ) γ = ConjAct.ofConjAct k * ρ γ * (ConjAct.ofConjAct k)⁻¹ := by
  rw [conjAct_smul_def, comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]

/-- **The stabilizer of a homomorphism under conjugation is the centralizer of its image.** -/
theorem mem_stabilizer_conjAct_iff {ρ : Γ →* G} {k : ConjAct G} :
    k ∈ stabilizer (ConjAct G) ρ ↔
      ConjAct.ofConjAct k ∈ Subgroup.centralizer (Set.range ρ) := by
  rw [mem_stabilizer_iff, Subgroup.mem_centralizer_iff, Set.forall_mem_range, MonoidHom.ext_iff]
  refine forall_congr' fun γ ↦ ?_
  rw [conjAct_smul_apply, mul_inv_eq_iff_eq_mul, eq_comm]

/-- The centre fixes every homomorphism. -/
theorem center_le_stabilizer_conjAct (ρ : Γ →* G) :
    Subgroup.center (ConjAct G) ≤ stabilizer (ConjAct G) ρ := fun _ hk ↦
  mem_stabilizer_conjAct_iff.2 <| Subgroup.center_le_centralizer _ (ConjAct.mem_center_iff.1 hk)

end MonoidHom
