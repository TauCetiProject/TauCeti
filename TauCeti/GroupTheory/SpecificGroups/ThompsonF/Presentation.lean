/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import TauCeti.GroupTheory.SpecificGroups.ThompsonF.NormalForm
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.PresentedGroup
import TauCeti.GroupTheory.SpecificGroups.ThompsonF.Generation

/-!
# Presentations of Thompson's group `F`

Thompson's group `F` is presented by the generators `x 0, x 1, x 2, …` and the relations
`(x k)⁻¹ * x n * x k = x (n + 1)` for `k < n`: in the presented group every element has a normal
form, and the normal form of its image in `F` is unique. In other words, homomorphisms from `F` to a
group `G` are the same as sequences in `G` that satisfy the relations.

All these relations follow from two of them, if one defines
`x (n + 1) = (x 0)⁻¹ ^ n * x 1 * x 0 ^ n`. So `F` is presented by two generators `u`, `v` and the
two relators `⁅u * v⁻¹, u⁻¹ * v * u⁆` and `⁅u * v⁻¹, u⁻¹ ^ 2 * v * u ^ 2⁆`. In particular `F` is
finitely presented.

## Main definitions

* `TauCeti.ThompsonF.relators`: the relators `(yₖ)⁻¹ * yₙ * yₖ * (yₙ₊₁)⁻¹` for `k < n`.
* `TauCeti.ThompsonF.presentedGroupEquiv`: the isomorphism from the group with generators `yₙ` and
  these relators to `F` that sends `yₙ` to `x n`.
* `TauCeti.ThompsonF.lift`: the homomorphism from `F` to a group `G` that sends `x n` to `y n`, for
  a sequence `y` in `G` that satisfies the relations.
* `TauCeti.ThompsonF.liftOfCommute`: the homomorphism from `F` to `G` that sends `x 0` to `u` and
  `x 1` to `v`, if `u * v⁻¹` commutes with `u⁻¹ * v * u` and with `u⁻¹ ^ 2 * v * u ^ 2`.
* `TauCeti.ThompsonF.finiteRelators`: the relators `⁅u * v⁻¹, u⁻¹ * v * u⁆` and
  `⁅u * v⁻¹, u⁻¹ ^ 2 * v * u ^ 2⁆`.
* `TauCeti.ThompsonF.finitePresentedGroupEquiv`: the isomorphism from the group with generators
  `u`, `v` and these two relators to `F` that sends `u` to `x 0` and `v` to `x 1`.

## Main results

* `TauCeti.ThompsonF.hom_ext`: a homomorphism from `F` is determined by the images of `x 0` and
  `x 1`.
* `TauCeti.ThompsonF.instIsFinitelyPresented`: `F` is finitely presented.

## References

* J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on Richard Thompson's groups*,
  Enseign. Math. 42 (1996), 215–256, §3, Theorem 3.4.
* M. Clay and D. Margalit (eds.), *Office Hours with a Geometric Group Theorist*, Princeton
  University Press (2017), Office Hour 16 (S. Cleary, *Thompson's group*), §16.3.
-/

public section

noncomputable section

open FreeGroup (of)
open scoped commutatorElement

namespace TauCeti

namespace ThompsonF

variable {G : Type*} [Group G]

/-! ### The infinite presentation -/

/-- The relators `(yₖ)⁻¹ * yₙ * yₖ * (yₙ₊₁)⁻¹`, for `k < n`, of the infinite presentation of
Thompson's group `F` with generators `y₀, y₁, y₂, …`. -/
def relators : Set (FreeGroup ℕ) :=
  {r | ∃ k n, k < n ∧ (.of k)⁻¹ * .of n * .of k * (.of (n + 1))⁻¹ = r}

theorem mem_relators {r : FreeGroup ℕ} :
    r ∈ relators ↔ ∃ k n, k < n ∧ (.of k)⁻¹ * .of n * .of k * (.of (n + 1))⁻¹ = r :=
  Iff.rfl

/-- A sequence satisfies the relations of `F` if and only if it sends all relators to `1`. -/
theorem satisfiesRelations_iff_lift_eq_one {y : ℕ → G} :
    SatisfiesRelations y ↔ ∀ r ∈ relators, FreeGroup.lift y r = 1 := by
  constructor
  · rintro hy _ ⟨k, n, hkn, rfl⟩
    simp [satisfiesRelations_iff.1 hy hkn]
  · refine fun h ↦ satisfiesRelations_iff.2 fun k n hkn ↦ mul_inv_eq_one.1 ?_
    simpa using h _ ⟨k, n, hkn, rfl⟩

/-- The generators of the infinite presentation satisfy the relations of `F`. -/
theorem satisfiesRelations_of :
    SatisfiesRelations (PresentedGroup.of : ℕ → PresentedGroup relators) :=
  satisfiesRelations_iff_lift_eq_one.2 fun r hr ↦ by simpa using PresentedGroup.one_of_mem hr

/-- **The infinite presentation of Thompson's group `F`**: the group with generators
`y₀, y₁, y₂, …` and relators `(yₖ)⁻¹ * yₙ * yₖ * (yₙ₊₁)⁻¹` for `k < n` is isomorphic to `F`, by the
homomorphism that sends `yₙ` to `x n`. -/
def presentedGroupEquiv : PresentedGroup relators ≃* ThompsonF :=
  MulEquiv.ofBijective
    (PresentedGroup.toGroup (satisfiesRelations_iff_lift_eq_one.1 satisfiesRelations_x)) <| by
    refine ⟨satisfiesRelations_of.injective_of_map_eq_x (PresentedGroup.closure_range_of _) _
      fun n ↦ PresentedGroup.toGroup.of _, ?_⟩
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_range_x_eq_top, Subgroup.closure_le]
    rintro _ ⟨n, rfl⟩
    exact ⟨.of n, PresentedGroup.toGroup.of _⟩

@[simp]
theorem presentedGroupEquiv_of (n : ℕ) : presentedGroupEquiv (.of n) = x n :=
  PresentedGroup.toGroup.of (satisfiesRelations_iff_lift_eq_one.1 satisfiesRelations_x)

@[simp]
theorem presentedGroupEquiv_symm_x (n : ℕ) : presentedGroupEquiv.symm (x n) = .of n := by
  rw [MulEquiv.symm_apply_eq, presentedGroupEquiv_of]

/-- The homomorphism from Thompson's group `F` to a group `G` that sends the generators `x n` to
`y n`, for a sequence `y` in `G` that satisfies the relations. -/
def lift (y : ℕ → G) (hy : SatisfiesRelations y) : ThompsonF →* G :=
  (PresentedGroup.toGroup (satisfiesRelations_iff_lift_eq_one.1 hy)).comp
    presentedGroupEquiv.symm.toMonoidHom

@[simp]
theorem lift_x (y : ℕ → G) (hy : SatisfiesRelations y) (n : ℕ) : lift y hy (x n) = y n := by
  simp [lift]

/-- Two homomorphisms from Thompson's group `F` are equal if they agree on `x 0` and `x 1`. -/
@[ext]
theorem hom_ext {M : Type*} [Monoid M] {φ ψ : ThompsonF →* M} (h₀ : φ (x 0) = ψ (x 0))
    (h₁ : φ (x 1) = ψ (x 1)) : φ = ψ :=
  MonoidHom.eq_of_eqOn_dense closure_x_zero_x_one_eq_top <| by
    rintro _ (rfl | rfl)
    exacts [h₀, h₁]

/-! ### The finite presentation -/

/-- The sequence `u, v, u⁻¹ * v * u, u⁻¹ ^ 2 * v * u ^ 2, …`. -/
private def conjSeq (u v : G) : ℕ → G
  | 0 => u
  | n + 1 => u⁻¹ ^ n * v * u ^ n

private theorem satisfiesRelations_conjSeq {u v : G} (h₂ : Commute (u * v⁻¹) (u⁻¹ * v * u))
    (h₃ : Commute (u * v⁻¹) (u⁻¹ ^ 2 * v * u ^ 2)) : SatisfiesRelations (conjSeq u v) :=
  satisfiesRelations_of_commute (fun n ↦ by simp [conjSeq]) (by simpa [conjSeq] using h₂)
    (by simpa [conjSeq] using h₃)

/-- The homomorphism from Thompson's group `F` to a group `G` that sends `x 0` to `u` and `x 1` to
`v`, for elements `u` and `v` of `G` such that `u * v⁻¹` commutes with `u⁻¹ * v * u` and with
`u⁻¹ ^ 2 * v * u ^ 2`. -/
def liftOfCommute {u v : G} (h₂ : Commute (u * v⁻¹) (u⁻¹ * v * u))
    (h₃ : Commute (u * v⁻¹) (u⁻¹ ^ 2 * v * u ^ 2)) : ThompsonF →* G :=
  lift (conjSeq u v) (satisfiesRelations_conjSeq h₂ h₃)

@[simp]
theorem liftOfCommute_x_zero {u v : G} (h₂ : Commute (u * v⁻¹) (u⁻¹ * v * u))
    (h₃ : Commute (u * v⁻¹) (u⁻¹ ^ 2 * v * u ^ 2)) : liftOfCommute h₂ h₃ (x 0) = u := by
  simp [liftOfCommute, conjSeq]

@[simp]
theorem liftOfCommute_x_one {u v : G} (h₂ : Commute (u * v⁻¹) (u⁻¹ * v * u))
    (h₃ : Commute (u * v⁻¹) (u⁻¹ ^ 2 * v * u ^ 2)) : liftOfCommute h₂ h₃ (x 1) = v := by
  simp [liftOfCommute, conjSeq]

/-- The relators `⁅u * v⁻¹, u⁻¹ * v * u⁆` and `⁅u * v⁻¹, u⁻¹ ^ 2 * v * u ^ 2⁆` of the finite
presentation of Thompson's group `F` with the two generators `u = of 0` and `v = of 1`. -/
def finiteRelators : Set (FreeGroup (Fin 2)) :=
  {⁅of (0 : Fin 2) * (of 1)⁻¹, (of (0 : Fin 2))⁻¹ * of 1 * of 0⁆,
    ⁅of (0 : Fin 2) * (of 1)⁻¹, (of (0 : Fin 2))⁻¹ ^ 2 * of 1 * of 0 ^ 2⁆}

theorem mem_finiteRelators {r : FreeGroup (Fin 2)} :
    r ∈ finiteRelators ↔
      r = ⁅of (0 : Fin 2) * (of 1)⁻¹, (of (0 : Fin 2))⁻¹ * of 1 * of 0⁆ ∨
        r = ⁅of (0 : Fin 2) * (of 1)⁻¹, (of (0 : Fin 2))⁻¹ ^ 2 * of 1 * of 0 ^ 2⁆ :=
  Iff.rfl

theorem finite_finiteRelators : finiteRelators.Finite := by
  simp [finiteRelators]

/-- Two elements of a group send both relators of the finite presentation to `1` if and only if they
satisfy the two commutation relations. -/
theorem forall_finiteRelators_lift_eq_one_iff {g : Fin 2 → G} :
    (∀ r ∈ finiteRelators, FreeGroup.lift g r = 1) ↔
      Commute (g 0 * (g 1)⁻¹) ((g 0)⁻¹ * g 1 * g 0) ∧
        Commute (g 0 * (g 1)⁻¹) ((g 0)⁻¹ ^ 2 * g 1 * g 0 ^ 2) := by
  simp [mem_finiteRelators, map_commutatorElement, commutatorElement_eq_one_iff_commute]

/-- The generators of the finite presentation satisfy the two commutation relations. -/
private theorem commute_of_finiteRelators :
    Commute (PresentedGroup.of (rels := finiteRelators) 0 * (.of 1)⁻¹)
        ((.of 0)⁻¹ * .of 1 * .of 0) ∧
      Commute (PresentedGroup.of (rels := finiteRelators) 0 * (.of 1)⁻¹)
        ((.of 0)⁻¹ ^ 2 * .of 1 * .of 0 ^ 2) :=
  forall_finiteRelators_lift_eq_one_iff.1 fun r hr ↦ by simpa using PresentedGroup.one_of_mem hr

/-- **The finite presentation of Thompson's group `F`**: the group with two generators `u`, `v` and
the relators `⁅u * v⁻¹, u⁻¹ * v * u⁆` and `⁅u * v⁻¹, u⁻¹ ^ 2 * v * u ^ 2⁆` is isomorphic to `F`, by
the homomorphism that sends `u` to `x 0` and `v` to `x 1`. -/
def finitePresentedGroupEquiv : PresentedGroup finiteRelators ≃* ThompsonF :=
  MonoidHom.toMulEquiv
    (PresentedGroup.toGroup (f := ![x 0, x 1]) <| forall_finiteRelators_lift_eq_one_iff.2 <| by
      simpa [x_succ_eq 1, x_succ_eq 2] using
        And.intro (commute_x_zero_mul_inv_x_one le_rfl)
          (commute_x_zero_mul_inv_x_one (Nat.le_succ 2)))
    (liftOfCommute commute_of_finiteRelators.1 commute_of_finiteRelators.2)
    (PresentedGroup.ext fun i ↦ by fin_cases i <;> simp)
    (by ext1 <;> simp)

@[simp]
theorem finitePresentedGroupEquiv_of_zero : finitePresentedGroupEquiv (.of 0) = x 0 := by
  simp [finitePresentedGroupEquiv]

@[simp]
theorem finitePresentedGroupEquiv_of_one : finitePresentedGroupEquiv (.of 1) = x 1 := by
  simp [finitePresentedGroupEquiv]

@[simp]
theorem finitePresentedGroupEquiv_symm_x_zero : finitePresentedGroupEquiv.symm (x 0) = .of 0 := by
  rw [MulEquiv.symm_apply_eq, finitePresentedGroupEquiv_of_zero]

@[simp]
theorem finitePresentedGroupEquiv_symm_x_one : finitePresentedGroupEquiv.symm (x 1) = .of 1 := by
  rw [MulEquiv.symm_apply_eq, finitePresentedGroupEquiv_of_one]

/-- **Thompson's group `F` is finitely presented.** -/
instance instIsFinitelyPresented : Group.IsFinitelyPresented ThompsonF :=
  have := finite_finiteRelators.to_subtype
  .equiv finitePresentedGroupEquiv

end ThompsonF

end TauCeti
