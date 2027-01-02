/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Data.Matrix.Block
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Subgroup.Saturated
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.Group.Submonoid.Finiteness
import TauCeti.Algebra.Group.Submonoid.NSMulSaturation
import TauCeti.Algebra.Order.Monoid.MaximalSupport

/-!
# The monoid of natural solutions of a linear homogeneous Diophantine system

For an integer matrix `Φ` with finitely many columns, the vectors `α : ι → ℕ` with `Φ α = 0` form
an additive monoid `E_Φ`, the object enumerated by Stanley's theory of linear homogeneous
Diophantine systems. We define it, prove that it is saturated and finitely generated, and show
that either it has an element with all coordinates positive or one coordinate vanishes on all of
it.

A system of equations and inequalities `Φ α = 0`, `Ψ α ≥ 0` is reduced to a system of equations by
adding one *slack variable* `γ_l = (Ψ α)_l` for each inequality: the solutions form a monoid
isomorphic to `E` of the block matrix `[[Φ, 0], [Ψ, -1]]`, and the solutions with all coordinates
positive correspond to the positive vectors satisfying the strict inequalities.

## Main definitions

* `Matrix.solutionMonoid`: the monoid `E_Φ`.
* `Matrix.positiveSolutions`: the set of its elements with all coordinates positive.
* `Matrix.inequalitySolutionMonoid`: the monoid of the `α` with `Φ α = 0` and `Ψ α ≥ 0`.
* `Matrix.slackEquiv`: the introduction of slack variables.

## Main statements

* `Matrix.nsmulSaturated_solutionMonoid`, `Matrix.fg_solutionMonoid`.
* `Matrix.positiveSolutions_nonempty_iff`: there is a positive solution exactly when no coordinate
  vanishes on all solutions.
* `Matrix.mem_positiveSolutions_iff_exists_one_add_eq`: if the vector with all coordinates `1` is a
  solution, the positive solutions are its sums with the solutions.
* `Matrix.mem_solutionMonoid_fromBlocks_neg_one`: the solutions of the system with slack variables.
* `Matrix.mem_positiveSolutions_iff_slackEquiv`: positivity under `Matrix.slackEquiv`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., Cambridge University Press, 2012,
  §4.5.
* M. Beck and S. Robins, *Computing the Continuous Discretely*, 2nd ed., Springer, 2015, §§3.2–3.3.
* C. Defant, the repository `AxiomMath/EnumerativeCombinatorics`
  (<https://github.com/AxiomMath/EnumerativeCombinatorics>), commit `21382f1`, Apache-2.0. Its file
  `EnumerativeCombinatorics/Polyhedral/SolutionMonoid.lean` also proves that some coordinate
  vanishes on all solutions when there is no positive one, and the bijection given by slack
  variables (`exists_forall_solMonoid_eq_zero_of_not_isPositiveMonoid`,
  `bijOn_solMonoid_slackMatrix`).
-/

public section

namespace Matrix

variable {κ ι l : Type*} [Fintype ι]

/-! ### The solution monoid -/

/-- The monoid `E_Φ` of the vectors `α : ι → ℕ` with `Φ α = 0`. -/
def solutionMonoid (Φ : Matrix κ ι ℤ) : AddSubmonoid (ι → ℕ) :=
  AddMonoidHom.mker (Φ.mulVecLin.toAddMonoidHom.comp ((Nat.castAddMonoidHom ℤ).compLeft ι))

@[simp]
theorem mem_solutionMonoid {Φ : Matrix κ ι ℤ} {α : ι → ℕ} :
    α ∈ Φ.solutionMonoid ↔ Φ *ᵥ (fun i => (α i : ℤ)) = 0 :=
  Iff.rfl

/-- The solutions of `Φ α = 0` in natural numbers with all coordinates positive. -/
def positiveSolutions (Φ : Matrix κ ι ℤ) : Set (ι → ℕ) :=
  {α | α ∈ Φ.solutionMonoid ∧ ∀ i, 0 < α i}

@[simp]
theorem mem_positiveSolutions {Φ : Matrix κ ι ℤ} {α : ι → ℕ} :
    α ∈ Φ.positiveSolutions ↔ α ∈ Φ.solutionMonoid ∧ ∀ i, 0 < α i :=
  Iff.rfl

/-- The positive solutions are the solutions `α` with `1 ≤ α` in the pointwise order. -/
theorem mem_positiveSolutions_iff_one_le {Φ : Matrix κ ι ℤ} {α : ι → ℕ} :
    α ∈ Φ.positiveSolutions ↔ α ∈ Φ.solutionMonoid ∧ 1 ≤ α := by
  simp only [mem_positiveSolutions, Pi.le_def, Pi.one_apply, Nat.one_le_iff_ne_zero,
    Nat.pos_iff_ne_zero]

theorem positiveSolutions_subset_solutionMonoid (Φ : Matrix κ ι ℤ) :
    Φ.positiveSolutions ⊆ Φ.solutionMonoid :=
  fun _ h => h.1

/-- The sum of a solution and a positive solution is a positive solution. -/
theorem add_mem_positiveSolutions {Φ : Matrix κ ι ℤ} {α β : ι → ℕ} (hα : α ∈ Φ.solutionMonoid)
    (hβ : β ∈ Φ.positiveSolutions) : α + β ∈ Φ.positiveSolutions :=
  ⟨add_mem hα hβ.1, fun i => Nat.add_pos_right _ (hβ.2 i)⟩

/-- The solution monoid is saturated: it contains a vector as soon as it contains a positive
multiple of it. -/
@[simp]
theorem nsmulSaturated_solutionMonoid (Φ : Matrix κ ι ℤ) : Φ.solutionMonoid.NSMulSaturated :=
  -- `E_Φ` is the preimage of the kernel of `Φ` under the inclusion of `ι → ℕ` into `ι → ℤ`.
  (AddSubmonoid.ker_saturated Φ.mulVecLin.toAddMonoidHom).comap
    ((Nat.castAddMonoidHom ℤ).compLeft ι)

/-- **Gordan's lemma** for the solution monoid: it is finitely generated. -/
theorem fg_solutionMonoid (Φ : Matrix κ ι ℤ) : Φ.solutionMonoid.FG := by
  rw [solutionMonoid, ← AddMonoidHom.comap_bot']
  exact AddSubmonoid.FG.bot.comap _

/-- If a solution plus a vector is a solution, then the vector is a solution. -/
theorem mem_solutionMonoid_of_add_mem {Φ : Matrix κ ι ℤ} {α β : ι → ℕ}
    (hα : α ∈ Φ.solutionMonoid) (h : α + β ∈ Φ.solutionMonoid) : β ∈ Φ.solutionMonoid := by
  rw [mem_solutionMonoid] at *
  have hsum : (fun i => ((α + β) i : ℤ)) = (fun i => (α i : ℤ)) + fun i => (β i : ℤ) := by
    ext; simp
  rwa [hsum, mulVec_add, hα, zero_add] at h

/-- The difference `β - α` of two solutions with `α ≤ β` is a solution. -/
theorem tsub_mem_solutionMonoid {Φ : Matrix κ ι ℤ} {α β : ι → ℕ} (hα : α ∈ Φ.solutionMonoid)
    (hβ : β ∈ Φ.solutionMonoid) (h : α ≤ β) : β - α ∈ Φ.solutionMonoid :=
  mem_solutionMonoid_of_add_mem hα (by rwa [show α + (β - α) = β from funext fun i =>
    Nat.add_sub_cancel' (h i)])

/-- The vector with all coordinates equal to `1` is a positive solution as soon as it is a
solution. -/
theorem one_mem_positiveSolutions_iff {Φ : Matrix κ ι ℤ} :
    1 ∈ Φ.positiveSolutions ↔ 1 ∈ Φ.solutionMonoid := by
  rw [mem_positiveSolutions_iff_one_le, and_iff_left le_rfl]

/-- If the vector with all coordinates equal to `1` is a solution, then the positive solutions are
its sums with the solutions. -/
theorem mem_positiveSolutions_iff_exists_one_add_eq {Φ : Matrix κ ι ℤ} {α : ι → ℕ}
    (h : 1 ∈ Φ.solutionMonoid) : α ∈ Φ.positiveSolutions ↔ ∃ β ∈ Φ.solutionMonoid, 1 + β = α := by
  rw [mem_positiveSolutions_iff_one_le]
  constructor
  · rintro ⟨hα, h1⟩
    obtain ⟨β, rfl⟩ := exists_add_of_le h1
    exact ⟨β, mem_solutionMonoid_of_add_mem h hα, rfl⟩
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨add_mem h hβ, le_self_add⟩

/-- There is a positive solution exactly when no coordinate vanishes on all solutions. -/
theorem positiveSolutions_nonempty_iff {Φ : Matrix κ ι ℤ} :
    Φ.positiveSolutions.Nonempty ↔ ∀ i, ∃ α ∈ Φ.solutionMonoid, α i ≠ 0 := by
  refine ⟨fun ⟨α, hα⟩ i => ⟨α, hα.1, (hα.2 i).ne'⟩, fun h => ?_⟩
  obtain ⟨α, hα, hsupp⟩ := Φ.solutionMonoid.exists_mem_forall_support_subset fun _ _ => zero_le
  exact ⟨α, hα, fun i => let ⟨β, hβ, hi⟩ := h i; Nat.pos_of_ne_zero (hsupp β hβ hi)⟩

/-- If there is no positive solution, then some coordinate vanishes on all solutions. -/
theorem exists_forall_mem_solutionMonoid_apply_eq_zero {Φ : Matrix κ ι ℤ}
    (h : Φ.positiveSolutions = ∅) :
    ∃ i, ∀ α ∈ Φ.solutionMonoid, α i = 0 := by
  by_contra! h'
  exact (positiveSolutions_nonempty_iff.2 h').ne_empty h

/-! ### Inequalities and slack variables -/

/-- The monoid of the vectors `α : ι → ℕ` with `Φ α = 0` and `Ψ α ≥ 0`. -/
def inequalitySolutionMonoid (Φ : Matrix κ ι ℤ) (Ψ : Matrix l ι ℤ) : AddSubmonoid (ι → ℕ) :=
  Φ.solutionMonoid ⊓ (AddSubmonoid.nonneg (l → ℤ)).comap
    (Ψ.mulVecLin.toAddMonoidHom.comp ((Nat.castAddMonoidHom ℤ).compLeft ι))

@[simp]
theorem mem_inequalitySolutionMonoid {Φ : Matrix κ ι ℤ} {Ψ : Matrix l ι ℤ} {α : ι → ℕ} :
    α ∈ Φ.inequalitySolutionMonoid Ψ ↔
      Φ *ᵥ (fun i => (α i : ℤ)) = 0 ∧ 0 ≤ Ψ *ᵥ fun i => (α i : ℤ) :=
  Iff.rfl

variable [Fintype l] [DecidableEq l]

/-- A vector solves the system with slack variables exactly when its first part solves the
equations and its slack part is the value of the inequalities. -/
theorem mem_solutionMonoid_fromBlocks_neg_one {Φ : Matrix κ ι ℤ} {Ψ : Matrix l ι ℤ}
    {x : ι ⊕ l → ℕ} :
    x ∈ (fromBlocks Φ 0 Ψ (-1 : Matrix l l ℤ)).solutionMonoid ↔
      Φ *ᵥ (fun i => (x (.inl i) : ℤ)) = 0 ∧
        Ψ *ᵥ (fun i => (x (.inl i) : ℤ)) = fun j => (x (.inr j) : ℤ) := by
  rw [mem_solutionMonoid, fromBlocks_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff]
  simp [Function.comp_def, neg_mulVec, add_neg_eq_zero]

/-- **Slack variables.** Forgetting the slack variables is an isomorphism from the solution monoid
of the block matrix `[[Φ, 0], [Ψ, -1]]` onto the monoid of the `α` with `Φ α = 0` and `Ψ α ≥ 0`. -/
def slackEquiv (Φ : Matrix κ ι ℤ) (Ψ : Matrix l ι ℤ) :
    (fromBlocks Φ 0 Ψ (-1 : Matrix l l ℤ)).solutionMonoid ≃+ Φ.inequalitySolutionMonoid Ψ where
  toFun x := ⟨fun i => x.val (.inl i), by
    obtain ⟨h, h'⟩ := mem_solutionMonoid_fromBlocks_neg_one.1 x.property
    exact mem_inequalitySolutionMonoid.2 ⟨h, h' ▸ fun j => Int.natCast_nonneg _⟩⟩
  invFun α := ⟨Sum.elim α.val fun j => ((Ψ *ᵥ fun i => (α.val i : ℤ)) j).toNat, by
    obtain ⟨h, h'⟩ := mem_inequalitySolutionMonoid.1 α.property
    exact mem_solutionMonoid_fromBlocks_neg_one.2
      ⟨h, funext fun j => (Int.toNat_of_nonneg (h' j)).symm⟩⟩
  left_inv x := by
    have h := (mem_solutionMonoid_fromBlocks_neg_one.1 x.property).2
    ext (i | j) <;> simp [h]
  right_inv α := rfl
  map_add' x y := rfl

@[simp]
theorem coe_slackEquiv_apply (Φ : Matrix κ ι ℤ) (Ψ : Matrix l ι ℤ)
    (x : (fromBlocks Φ 0 Ψ (-1 : Matrix l l ℤ)).solutionMonoid) (i : ι) :
    (Φ.slackEquiv Ψ x : ι → ℕ) i = (x : ι ⊕ l → ℕ) (.inl i) :=
  (rfl)

@[simp]
theorem coe_slackEquiv_symm_apply_inl (Φ : Matrix κ ι ℤ) (Ψ : Matrix l ι ℤ)
    (α : Φ.inequalitySolutionMonoid Ψ) (i : ι) :
    ((Φ.slackEquiv Ψ).symm α : ι ⊕ l → ℕ) (.inl i) = (α : ι → ℕ) i :=
  (rfl)

/-- The slack variables are the values of the inequalities. -/
@[simp]
theorem coe_slackEquiv_symm_apply_inr (Φ : Matrix κ ι ℤ) (Ψ : Matrix l ι ℤ)
    (α : Φ.inequalitySolutionMonoid Ψ) (j : l) :
    (((Φ.slackEquiv Ψ).symm α : ι ⊕ l → ℕ) (.inr j) : ℤ) =
      (Ψ *ᵥ fun i => ((α : ι → ℕ) i : ℤ)) j :=
  Int.toNat_of_nonneg ((mem_inequalitySolutionMonoid.1 α.property).2 j)

/-- The positive solutions of the system with slack variables correspond to the positive vectors
satisfying the strict inequalities. -/
theorem mem_positiveSolutions_iff_slackEquiv {Φ : Matrix κ ι ℤ} {Ψ : Matrix l ι ℤ}
    (x : (fromBlocks Φ 0 Ψ (-1 : Matrix l l ℤ)).solutionMonoid) :
    (x : ι ⊕ l → ℕ) ∈ (fromBlocks Φ 0 Ψ (-1 : Matrix l l ℤ)).positiveSolutions ↔
      (∀ i, 0 < (Φ.slackEquiv Ψ x : ι → ℕ) i) ∧
        ∀ j, 0 < (Ψ *ᵥ fun i => ((Φ.slackEquiv Ψ x : ι → ℕ) i : ℤ)) j := by
  have h := (mem_solutionMonoid_fromBlocks_neg_one.1 x.property).2
  rw [mem_positiveSolutions, and_iff_right x.property]
  simp only [Sum.forall, coe_slackEquiv_apply, h, Int.natCast_pos]

end Matrix
