/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.Generators
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Basic facts about free bases

Elementary consequences of the universal property of a free basis `b : FreeGroupBasis ι H`.

A free basis can also be given as a generating family `P : Group.Generators G ι` for which `P.lift`
is injective. Such a family defines an isomorphism from the free group to `G`.

## Main definitions

* `FreeGroupBasis.mulAutEquiv`: the automorphisms of `H` correspond to the free bases of `H`
  indexed by `ι`, via `γ ↦ b.map γ`.
* `Group.Generators.mulEquivOfLiftInjective`: the isomorphism from the free group that a generating
  family with injective `P.lift` defines.

## Main results

* `FreeGroupBasis.closure_range_eq_top`: a free basis generates the group.
* `FreeGroupBasis.injective_lift_comp`: if `FreeGroup α` surjects onto `H`, a function on the
  basis `ι` is determined by the values of its extension to `H` on the images of the elements
  of `α`.
* `FreeGroupBasis.nontrivial_of_not_commute`: a free basis of a group containing two
  noncommuting elements has at least two elements.
* `FreeGroupBasis.exists_comp_eq_of_surjective`: a homomorphism out of a group with a free basis
  lifts through every surjective homomorphism.
-/

public section

namespace FreeGroupBasis

variable {ι H : Type*} [Group H]

/-- The standard basis of the free group is the identity coordinate system. -/
@[simp]
theorem ofFreeGroup_repr : (ofFreeGroup ι).repr = MulEquiv.refl (FreeGroup ι) :=
  (rfl)

/-- A free basis generates the group. -/
@[simp]
theorem closure_range_eq_top (b : FreeGroupBasis ι H) : Subgroup.closure (Set.range b) = ⊤ := by
  have : FreeGroup.lift b = b.repr.symm.toMonoidHom :=
    FreeGroup.ext_hom _ _ fun i => b.repr.injective (by simp)
  rw [← FreeGroup.lift_surjective_iff_closure_range_eq_top, this]
  exact b.repr.symm.surjective

/-- A homomorphism is surjective exactly when the images of a free basis generate the target. -/
theorem surjective_iff_closure_range_eq_top {G : Type*} [Group G] (b : FreeGroupBasis ι H)
    (f : H →* G) : Function.Surjective f ↔ Subgroup.closure (Set.range (f ∘ b)) = ⊤ := by
  rw [Set.range_comp, ← MonoidHom.map_closure, b.closure_range_eq_top, ← MonoidHom.range_eq_map,
    MonoidHom.range_eq_top]

/-- If `f : FreeGroup α →* H` is surjective, a function on the basis `ι`, extended to a
homomorphism on `H`, is determined by its values on the images of the elements of `α`. -/
theorem injective_lift_comp {α : Type*} {f : FreeGroup α →* H} (b : FreeGroupBasis ι H)
    {M : Type*} [Group M] (hf : Function.Surjective f) :
    Function.Injective fun (v : ι → M) (a : α) => b.lift v (f (FreeGroup.of a)) := by
  intro v w hvw
  have hcomp : (b.lift v).comp f = (b.lift w).comp f := by
    ext a
    exact congr_fun hvw a
  exact b.lift.injective ((MonoidHom.cancel_right hf).mp hcomp)

/-- A free basis of a group containing two noncommuting elements has at least two elements:
a free group on at most one generator is commutative. -/
theorem nontrivial_of_not_commute (b : FreeGroupBasis ι H) {x y : H} (h : ¬Commute x y) :
    Nontrivial ι := by
  by_contra hι
  have : IsMulCommutative (FreeGroup ι) :=
    FreeGroup.isMulCommutative_iff_subsingleton.mpr (not_nontrivial_iff_subsingleton.mp hι)
  have : IsMulCommutative H := b.repr.symm.surjective.isMulCommutative
  exact h (this.is_comm.comm x y)

/-- **Free groups are projective**: a homomorphism `π` out of a group with a free basis lifts
through every surjective homomorphism `p`, by lifting the image of each basis element. -/
theorem exists_comp_eq_of_surjective (b : FreeGroupBasis ι H) {E G : Type*} [Group E] [Group G]
    {p : E →* G} (hp : Function.Surjective p) (π : H →* G) : ∃ ψ : H →* E, p.comp ψ = π :=
  ⟨b.lift fun i ↦ (hp (π (b i))).choose, b.ext_hom _ _ fun i ↦ by
    simpa using (hp (π (b i))).choose_spec⟩

/-- The automorphisms of a group `H` with a free basis `b` correspond to the free bases of `H`
indexed by the same type, through `γ ↦ b.map γ`. -/
def mulAutEquiv (b : FreeGroupBasis ι H) : MulAut H ≃ FreeGroupBasis ι H where
  toFun γ := b.map γ
  invFun c := b.repr.trans c.repr.symm
  left_inv γ := MulEquiv.toMonoidHom_injective <| b.ext_hom _ _ fun i => by
    have h := (b.map γ).repr_apply_coe i
    rw [map_apply] at h
    simp [MulEquiv.symm_apply_eq, h]
  right_inv c := DFunLike.ext _ _ fun i => by
    simp [MulEquiv.symm_apply_eq]

/-- The basis attached to an automorphism `γ` is `b.map γ`. -/
theorem mulAutEquiv_apply (b : FreeGroupBasis ι H) (γ : MulAut H) : b.mulAutEquiv γ = b.map γ :=
  (rfl)

/-- The automorphism attached to a basis `c` is `b.repr.trans c.repr.symm`. -/
theorem mulAutEquiv_symm_apply (b c : FreeGroupBasis ι H) :
    b.mulAutEquiv.symm c = b.repr.trans c.repr.symm :=
  (rfl)

/-- The basis attached to an automorphism `γ` sends `i` to `γ (b i)`; for the standard basis of a
free group this is `i ↦ γ (FreeGroup.of i)`. -/
@[simp]
theorem mulAutEquiv_apply_apply (b : FreeGroupBasis ι H) (γ : MulAut H) (i : ι) :
    b.mulAutEquiv γ i = γ (b i) := by
  rw [mulAutEquiv_apply, map_apply]

/-- The automorphism attached to a basis `c` sends `b i` to `c i`. -/
@[simp]
theorem mulAutEquiv_symm_apply_apply (b c : FreeGroupBasis ι H) (i : ι) :
    b.mulAutEquiv.symm c (b i) = c i := by
  simp [mulAutEquiv_symm_apply, MulEquiv.symm_apply_eq]

end FreeGroupBasis

namespace Group.Generators

variable {G ι : Type*} [Group G]

/-- The isomorphism from the free group to `G` defined by a free basis `P` of `G`, that is, by a
generating family for which `P.lift` is injective. -/
noncomputable def mulEquivOfLiftInjective (P : Generators G ι) (hP : Function.Injective P.lift) :
    FreeGroup ι ≃* G :=
  .ofBijective P.lift ⟨hP, P.lift_surjective⟩

@[simp]
theorem mulEquivOfLiftInjective_apply (P : Generators G ι) (hP : Function.Injective P.lift)
    (w : FreeGroup ι) : P.mulEquivOfLiftInjective hP w = P.lift w :=
  (rfl)

@[simp]
theorem mulEquivOfLiftInjective_symm_lift (P : Generators G ι) (hP : Function.Injective P.lift)
    (w : FreeGroup ι) : (P.mulEquivOfLiftInjective hP).symm (P.lift w) = w := by
  simp [MulEquiv.symm_apply_eq]

/-- The inverse of the isomorphism defined by a free basis sends each basis element to the
corresponding free generator. -/
@[simp]
theorem mulEquivOfLiftInjective_symm_val (P : Generators G ι) (hP : Function.Injective P.lift)
    (i : ι) : (P.mulEquivOfLiftInjective hP).symm (P.val i) = .of i := by
  simp [MulEquiv.symm_apply_eq]

end Group.Generators
