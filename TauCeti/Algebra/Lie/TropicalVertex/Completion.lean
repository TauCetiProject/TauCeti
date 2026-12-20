/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Filtered.BCH
public import TauCeti.Algebra.Lie.TropicalVertex.FilteredAction
public import TauCeti.Algebra.Lie.TropicalVertex.Group

/-!
# Completed tropical vertex actions

The monomial filtration of the coefficient algebra is measured by increments in the positive
degree monoid. The tropical vertex Lie action raises this filtration and integrates to an
action of the completed BCH group by algebra automorphisms. For coefficients in the positive
monoid itself, rationally spanning spatial exponents detect every Lie character, so the
completed action is faithful.

Use `open scoped TauCeti.TropicalVertex` to select the Lie module and rational Lie algebra
instances.

Adapted from [Mei](https://github.com/yuma-mizuno-lean/Mei) at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0), in
`Mei/Algebra/Lie/Logarithmic/Faithful.lean`.
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.
See T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
Example 2.1(i).
-/

public noncomputable section

open AddMonoidAlgebra
open scoped TensorProduct

namespace TauCeti.TropicalVertex

section Construction

variable {R Γ Λ : Type*} [CommRing R] [AddCommMonoid Γ] [AddCommMonoid Λ]
variable (d : PositiveDegrees Γ) (ρ : Γ →+ Λ) (Q : AddSubmonoid Γ)

variable [DecidableEq Γ] [Algebra ℚ R]

local notation "ℒ" => grading (R := R) d ρ

/-- The order-`k` BCH group acts on the matching coefficient quotient by algebra
automorphisms. -/
def truncatedAction (hQ : d.monoid ≤ Q) (k : ℕ) :
    BCHGroup (d.truncatedLie (R := ℚ) (fun n => (grading (R := R) d ρ n).restrictScalars ℚ) k) →*
      ((R[Q] ⧸ (d.coefficientFiltration Q R).ideal (k + 1)) ≃ₐ[R]
        (R[Q] ⧸ (d.coefficientFiltration Q R).ideal (k + 1))) :=
  letI : Fact (d.monoid ≤ Q) := ⟨hQ⟩
  (d.coefficientFiltration Q R).truncatedBCHAction d ℒ k

/-- The finite tropical vertex action is the exponential of the order-`k` logarithm
on the coefficient quotient. -/
@[simp]
theorem truncatedAction_apply [hQ : Fact (d.monoid ≤ Q)] (k : ℕ)
    (g : BCHGroup (d.truncatedLie (R := ℚ) (fun n => (ℒ n).restrictScalars ℚ) k))
    (f : R[Q] ⧸ (d.coefficientFiltration Q R).ideal (k + 1)) :
    truncatedAction d ρ Q hQ.out k g f =
      (d.coefficientFiltration Q R).truncatedExpLieAction d ℒ k
        (d.truncatedRestrictScalarsEquiv (R := ℚ) ℒ k (BCHGroup.log g)) f :=
  (d.coefficientFiltration Q R).truncatedBCHAction_apply d ℒ k g f

/-- The exponential of a field acts at order `k` by exponentiating its induced derivation
on the coefficient quotient. -/
@[simp]
theorem truncatedAction_exp_mk [hQ : Fact (d.monoid ≤ Q)] (k : ℕ)
    (x : tropicalVertexLieAlgebra R d ρ) :
    truncatedAction d ρ Q hQ.out k (BCHGroup.exp (LieSubmodule.Quotient.mk x)) =
      (d.coefficientFiltration Q R).quotientExpLieAction d ℒ k x := by
  apply AlgEquiv.ext
  intro f
  simp only [truncatedAction_apply, BCHGroup.log_exp,
    PositiveDegrees.truncatedRestrictScalarsEquiv_mk, AlgFiltration.truncatedExpLieAction_mk]

/-- The finite tropical vertex actions commute with truncation of both the wall label
and the coefficient. -/
theorem factor_truncatedAction (hQ : d.monoid ≤ Q) {k l : ℕ} (h : k ≤ l)
    (g : BCHGroup (d.truncatedLie (R := ℚ) (fun n => (ℒ n).restrictScalars ℚ) l))
    (f : R[Q] ⧸ (d.coefficientFiltration Q R).ideal (l + 1)) :
    Ideal.Quotient.factor ((d.coefficientFiltration Q R).antitone (Nat.add_le_add_right h 1))
        (truncatedAction d ρ Q hQ l g f) =
      truncatedAction d ρ Q hQ k
        (BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) h g)
        (Ideal.Quotient.factor ((d.coefficientFiltration Q R).antitone
          (Nat.add_le_add_right h 1)) f) := by
  let : Fact (d.monoid ≤ Q) := ⟨hQ⟩
  exact (d.coefficientFiltration Q R).factor_truncatedBCHAction d ℒ h g f

/-- Integration of the tropical vertex Lie action on the completion of the coefficient algebra. -/
def completedAction (hQ : d.monoid ≤ Q) :
    tropicalVertexGroup (R := R) d ρ →*
      ((d.coefficientFiltration Q R).completion ≃ₐ[R] (d.coefficientFiltration Q R).completion) :=
  letI : Fact (d.monoid ≤ Q) := ⟨hQ⟩
  (d.coefficientFiltration Q R).completedBCHAction d ℒ

/-- With the coefficient inclusion available as a fact, the tropical vertex action agrees
with the filtered BCH action on the coefficient algebra. -/
theorem completedAction_eq_completedBCHAction (hQ : d.monoid ≤ Q) [Fact (d.monoid ≤ Q)] :
    completedAction (R := R) d ρ Q hQ = (d.coefficientFiltration Q R).completedBCHAction d ℒ :=
  (rfl)

/-- At each cutoff the tropical vertex action is the finite BCH action on the coefficient
quotient. -/
@[simp]
theorem projection_completedAction (hQ : d.monoid ≤ Q) (g : tropicalVertexGroup (R := R) d ρ)
    (f : (d.coefficientFiltration Q R).completion) (k : ℕ) :
    (d.coefficientFiltration Q R).projection k (completedAction d ρ Q hQ g f) =
      truncatedAction d ρ Q hQ k (CompletedGroup.projection k g)
        ((d.coefficientFiltration Q R).projection k f) := by
  let : Fact (d.monoid ≤ Q) := ⟨hQ⟩
  exact (d.coefficientFiltration Q R).projection_completedBCHAction d ℒ g f k

end Construction

section Faithfulness

variable {R Γ Λ : Type*} [CommRing R] [Algebra ℚ R] [AddCancelCommMonoid Γ] [AddCommGroup Λ]
variable (d : PositiveDegrees Γ) (ρ : Γ →+ Λ)

local notation "ℒ" => grading (R := R) d ρ

local instance : Fact (d.monoid ≤ d.monoid) := ⟨le_rfl⟩

/-- The completed tropical vertex group acts faithfully on the completed positive monoid algebra
if the positive spatial exponents span the rational tangent space. -/
theorem completedAction_injective [DecidableEq Γ]
    (hspan : Submodule.span ℚ ((fun p : Γ => (1 : ℚ) ⊗ₜ[ℤ] ρ p) '' d.monoid) = ⊤) :
    Function.Injective (completedAction (R := R) d ρ d.monoid le_rfl) := by
  let := isFiltrationDetected (R := R) d ρ hspan
  exact (d.coefficientFiltration d.monoid R).completedBCHAction_injective d ℒ

end Faithfulness

end TauCeti.TropicalVertex
