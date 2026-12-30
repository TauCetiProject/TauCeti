/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Topology
public import TauCeti.GroupTheory.CrossedCocycle.Continuous

/-!
# Continuous crossed cocycles with values in a diagonalizable group

Let `Γ` act on a commutative group `G` through `β`, and hence on the diagonalizable group `D(G)`
over `R`. The points of `D(G)` with values in an `R`-algebra `A` are the homomorphisms `G →* Aˣ`. If
`A` has a topology for which addition and the multiplication by each scalar of `R` are continuous,
then the continuous crossed cocycles of `Γ` with values in the points are the crossed cocycles
`c : Γ → (G →* Aˣ)` for the dual action such that `γ ↦ c γ g` is continuous for all `g`. If `A` is a
topological semiring, then for the trivial action on `𝔾ₘ = D(ℤ)` they are the continuous characters
`Γ → Aˣ`.

## Main definitions

* `TauCeti.DiagonalizableGroup.continuousCocycleEquiv`: continuous crossed cocycles with values in
  the points of `D(G)`, in terms of characters.
* `TauCeti.DiagonalizableGroup.unitsContinuousCocycleEquiv`: for the trivial action on `𝔾ₘ`, the
  continuous crossed cocycles are the continuous characters.
-/

public section

noncomputable section

open CategoryTheory TauCeti.CommHopfAlgCat

namespace TauCeti.DiagonalizableGroup

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [TopologicalSpace A]
  {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

section Dual

variable [ContinuousAdd A] [ContinuousConstSMul R A] {G : Type*} [CommGroup G] {β : Γ →* MulAut G}

variable (R A β) in
/-- **Continuous crossed cocycles with values in a diagonalizable group.** They are the crossed
cocycles `c` with values in the homomorphisms `G →* Aˣ`, such that `γ ↦ c γ g` is continuous for
every `g`. -/
def continuousCocycleEquiv :
    {a : CrossedCocycle (pointsAction (β.diagonalizableAction R) A) // Continuous a} ≃
      {c : CrossedCocycle (β.dualAction Aˣ) // ∀ g, Continuous fun γ ↦ c γ g} :=
  (CrossedCocycle.mapEquiv pointsMulEquiv
      (β.pointsMulEquiv_pointsAction_diagonalizableAction R)).subtypeEquiv fun a ↦ by
    simp only [continuous_iff_pointsMulEquiv, CrossedCocycle.mapEquiv_apply]

/-- The cocycle of characters is the pointwise character of the cocycle of points. -/
@[simp]
theorem continuousCocycleEquiv_apply
    (a : {a : CrossedCocycle (pointsAction (β.diagonalizableAction R) A) // Continuous a})
    (γ : Γ) : (continuousCocycleEquiv R A β a).val γ = pointsMulEquiv (a.val γ) := by
  rw [continuousCocycleEquiv, Equiv.subtypeEquiv_apply, CrossedCocycle.mapEquiv_apply]

/-- The cocycle of points is the pointwise point of the cocycle of characters. -/
@[simp]
theorem continuousCocycleEquiv_symm_apply
    (c : {c : CrossedCocycle (β.dualAction Aˣ) // ∀ g, Continuous fun γ ↦ c γ g}) (γ : Γ) :
    ((continuousCocycleEquiv R A β).symm c).val γ = (pointsMulEquiv (R := R)).symm (c.val γ) := by
  rw [MulEquiv.eq_symm_apply, ← continuousCocycleEquiv_apply, Equiv.apply_symm_apply]

end Dual

section Units

variable [IsTopologicalSemiring A]

variable (R A Γ) in
/-- For the trivial action on `𝔾ₘ = D(ℤ)`, the continuous crossed cocycles are the continuous
characters `Γ → Aˣ`. -/
def unitsContinuousCocycleEquiv :
    {a : CrossedCocycle (pointsAction (1 : Γ →* Aut (_root_.CommHopfAlgCat.of R
      (MonoidAlgebra R (Multiplicative ℤ)))) A) // Continuous a} ≃ (Γ →ₜ* Aˣ) :=
  ((CrossedCocycle.mapEquiv (α' := (1 : Γ →* MulAut Aˣ)) (unitsContinuousMulEquiv R A).toMulEquiv
      fun _ _ ↦ by simp only [pointsAction_one, _root_.one_apply, MulAut.one_apply]).subtypeEquiv
        fun _ ↦ by
          refine (CrossedCocycle.continuous_mapEquiv_iff _ ?_ ?_).symm
          exacts [(unitsContinuousMulEquiv R A).continuous,
            (unitsContinuousMulEquiv R A).symm.continuous]).trans
    CrossedCocycle.equivContinuousMonoidHom

/-- The character of a cocycle takes the units of its values. -/
@[simp]
theorem unitsContinuousCocycleEquiv_apply
    (a : {a : CrossedCocycle (pointsAction (1 : Γ →* Aut (_root_.CommHopfAlgCat.of R
      (MonoidAlgebra R (Multiplicative ℤ)))) A) // Continuous a}) (γ : Γ) :
    unitsContinuousCocycleEquiv R A Γ a γ = unitsContinuousMulEquiv R A (a.val γ) := by
  simp [unitsContinuousCocycleEquiv, -coe_unitsContinuousMulEquiv_apply]

/-- The cocycle of a character takes the points of its values. -/
@[simp]
theorem unitsContinuousCocycleEquiv_symm_apply (χ : Γ →ₜ* Aˣ) (γ : Γ) :
    ((unitsContinuousCocycleEquiv R A Γ).symm χ).val γ =
      (unitsContinuousMulEquiv R A).symm (χ γ) := by
  rw [ContinuousMulEquiv.eq_symm_apply, ← unitsContinuousCocycleEquiv_apply, Equiv.apply_symm_apply]

end Units

end TauCeti.DiagonalizableGroup
