/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Homomorphisms whose centralizer is the centre

A group `G` acts by conjugation on the homomorphisms `Γ → G`. The stabilizer of `ρ` is the
centralizer of its image (`MonoidHom.mem_stabilizer_conjAct_iff`), so it always contains the centre
`Z(G)`, which acts trivially. The **good locus** `TauCeti.homGoodLocus` is the set of the `ρ` whose
stabilizer is no larger, that is, whose image has centralizer `Z(G)`. On it all stabilizers are
equal, and the faithful quotient `G / Z(G)` acts freely.

Johnson and Millson call a representation in a reductive algebraic group good if moreover its orbit
is closed. For a compact group `G` all orbits are closed, so the notions agree.

## Main definitions

* `TauCeti.homGoodLocus`: the homomorphisms whose image has centralizer `Z(G)`, as a
  conjugation-invariant subset of `Γ →* G`.

## Main results

* `MonoidHom.mem_stabilizer_conjAct_iff`: the stabilizer of `ρ` is the centralizer of its image.
* `TauCeti.mem_homGoodLocus_iff_stabilizer_eq`: `ρ` is in the good locus exactly when its
  stabilizer is the centre.
* `TauCeti.comp_mem_homGoodLocus_iff`: the good locus depends only on the image.
* `TauCeti.homGoodLocus_eq_top`: for commutative `G` every homomorphism is in the good locus.
* `TauCeti.stabilizer_conjAct_homGoodLocus_eq_ker`: on the good locus every stabilizer is the
  kernel of the action.

## References

* D. Johnson and J. J. Millson, *Deformation spaces associated to compact hyperbolic manifolds*, in
  Discrete Groups in Geometry and Analysis, Progress in Mathematics 67, Birkhäuser, 1987, 48–106.
* A. S. Sikora, *Character varieties*, Trans. Amer. Math. Soc. 364 (2012), 5173–5208.
-/

public section

open Function MulAction

section Conjugation

variable {Γ G : Type*} [Group G]

/-- An element of the conjugation copy of `G` is central exactly when the element of `G` is. -/
theorem ConjAct.mem_center_iff {k : ConjAct G} :
    k ∈ Subgroup.center (ConjAct G) ↔ ConjAct.ofConjAct k ∈ Subgroup.center G := by
  simp only [Subgroup.mem_center_iff, ConjAct.forall, ← ConjAct.ofConjAct.injective.eq_iff,
    ConjAct.ofConjAct_mul, ConjAct.ofConjAct_toConjAct]

variable [Monoid Γ]

namespace MonoidHom

/-- **The stabilizer of a homomorphism under conjugation is the centralizer of its image.** -/
theorem mem_stabilizer_conjAct_iff {ρ : Γ →* G} {k : ConjAct G} :
    k ∈ stabilizer (ConjAct G) ρ ↔
      ConjAct.ofConjAct k ∈ Subgroup.centralizer (Set.range ρ) := by
  rw [mem_stabilizer_iff, Subgroup.mem_centralizer_iff, Set.forall_mem_range, MonoidHom.ext_iff]
  refine forall_congr' fun γ ↦ ?_
  rw [conjAct_smul_def, comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    mul_inv_eq_iff_eq_mul, eq_comm]

/-- The centre fixes every homomorphism. -/
theorem center_le_stabilizer_conjAct (ρ : Γ →* G) :
    Subgroup.center (ConjAct G) ≤ stabilizer (ConjAct G) ρ := fun _ hk ↦
  mem_stabilizer_conjAct_iff.2 <| Subgroup.center_le_centralizer _ (ConjAct.mem_center_iff.1 hk)

end MonoidHom

end Conjugation

namespace TauCeti

variable {G Γ : Type*} [Group G] [Monoid Γ] {ρ : Γ →* G}

variable (G Γ) in
/-- The **good locus** of the homomorphisms `Γ → G`: those whose image has centralizer the centre
of `G`, the smallest possible. It is invariant under conjugation. -/
def homGoodLocus : SubMulAction (ConjAct G) (Γ →* G) where
  carrier := {ρ | stabilizer (ConjAct G) ρ = Subgroup.center (ConjAct G)}
  smul_mem' k ρ hρ := by
    rw [Set.mem_ofPred_eq] at hρ ⊢
    rw [stabilizer_smul_eq_stabilizer_map_conj, hρ]
    exact Subgroup.Normal.map_conj_eq _ _

/-- **A homomorphism is in the good locus exactly when its stabilizer is the centre.** -/
theorem mem_homGoodLocus_iff_stabilizer_eq :
    ρ ∈ homGoodLocus G Γ ↔ stabilizer (ConjAct G) ρ = Subgroup.center (ConjAct G) :=
  Iff.rfl

/-- **A homomorphism is in the good locus exactly when every element commuting with its image is
central.** -/
theorem mem_homGoodLocus_iff :
    ρ ∈ homGoodLocus G Γ ↔ Subgroup.centralizer (Set.range ρ) ≤ Subgroup.center G := by
  rw [mem_homGoodLocus_iff_stabilizer_eq, ← (ρ.center_le_stabilizer_conjAct).ge_iff_eq',
    IsMemLE.le_iff_mem_imp_mem, IsMemLE.le_iff_mem_imp_mem, ConjAct.forall]
  simp only [MonoidHom.mem_stabilizer_conjAct_iff, ConjAct.mem_center_iff,
    ConjAct.ofConjAct_toConjAct]

/-- **The good locus depends only on the image**: precomposition with a surjective homomorphism
preserves and reflects membership. -/
@[simp]
theorem comp_mem_homGoodLocus_iff {Γ' : Type*} [Monoid Γ'] {α : Γ' →* Γ} (hα : Surjective α) :
    ρ.comp α ∈ homGoodLocus G Γ' ↔ ρ ∈ homGoodLocus G Γ := by
  rw [mem_homGoodLocus_iff, mem_homGoodLocus_iff, MonoidHom.coe_comp, hα.range_comp]

variable (G Γ) in
/-- **For a commutative target every homomorphism is in the good locus.** -/
@[simp]
theorem homGoodLocus_eq_top [IsMulCommutative G] : homGoodLocus G Γ = ⊤ :=
  SetLike.ext fun _ ↦ iff_of_true (mem_homGoodLocus_iff.2 fun _ _ ↦
    Subgroup.mem_center_iff.2 fun _ ↦ mul_comm' _ _) trivial

/-- Every stabilizer of the action on the good locus is the centre. -/
@[simp]
theorem stabilizer_conjAct_homGoodLocus (ρ : homGoodLocus G Γ) :
    stabilizer (ConjAct G) ρ = Subgroup.center (ConjAct G) :=
  (SubMulAction.stabilizer_of_subMul ρ).trans (mem_homGoodLocus_iff_stabilizer_eq.1 ρ.property)

/-- The kernel of the action on a nonempty good locus is the centre. -/
@[simp]
theorem ker_toPermHom_conjAct_homGoodLocus [Nonempty (homGoodLocus G Γ)] :
    (toPermHom (ConjAct G) (homGoodLocus G Γ)).ker = Subgroup.center (ConjAct G) := by
  ext k
  simp only [MonoidHom.mem_ker, Equiv.ext_iff, toPermHom_apply, toPerm_apply, Equiv.Perm.one_apply,
    ← mem_stabilizer_iff, stabilizer_conjAct_homGoodLocus, forall_const]

/-- **On the good locus every stabilizer is the kernel of the action.** -/
theorem stabilizer_conjAct_homGoodLocus_eq_ker (ρ : homGoodLocus G Γ) :
    stabilizer (ConjAct G) ρ = (toPermHom (ConjAct G) (homGoodLocus G Γ)).ker := by
  have : Nonempty (homGoodLocus G Γ) := ⟨ρ⟩
  rw [stabilizer_conjAct_homGoodLocus, ker_toPermHom_conjAct_homGoodLocus]

end TauCeti
