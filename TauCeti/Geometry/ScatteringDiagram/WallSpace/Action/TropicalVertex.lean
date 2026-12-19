/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Action.Basic
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.TropicalVertex
public import TauCeti.Algebra.Lie.TropicalVertex.Completion

/-!
# Tropical vertex wall actions on coefficients

For any coefficient monoid `Q` with `d.monoid ≤ Q`, the tropical vertex Lie action on `R[Q]`
satisfies the graded-action condition (`SetLike.GradedBracket`) over any commutative ring `R` and
wall annihilation (`TauCeti.IsWallAnnihilating`) for `TauCeti.TropicalVertex.wallSpaces` with
respect to `AddMonoidAlgebra.gradeBy R Q.subtype`, even when the coefficient action is not
faithful. Consequently, tropical vertex wall-group elements fix the completion images of tangent
homogeneous coefficients and monomials under `TauCeti.TropicalVertex.completedAction`.

Use `open scoped TauCeti.TropicalVertex` with `[Fact (d.monoid ≤ Q)]` to select these scoped
instances alongside the coefficient Lie action.

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  arXiv:1503.06183v5, §2.1, Definition 2.10, and Example 2.1(i), for the tropical vertex action
  and tangent annihilation.

## Attribution

Adapted from `Mei/Geometry/ScatteringDiagram/WallSpace/Logarithmic/Action.lean` and
`Mei/Algebra/Lie/Logarithmic/Coefficient.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.
-/

public section

noncomputable section

namespace TauCeti.TropicalVertex

open AddMonoidAlgebra
open scoped TauCeti.TropicalVertex

variable {R Γ Λ : Type*} [CommRing R] [AddCommMonoid Λ]

section GradedAndAnnihilation

variable [AddCommMonoid Γ] (d : PositiveDegrees Γ) (ρ : Γ →+ Λ) (Q : AddSubmonoid Γ)
  [Fact (d.monoid ≤ Q)]

/-- Homogeneous tropical vertex fields shift the ambient `Γ`-degree of coefficients in `R[Q]`
additively. -/
scoped instance instGradedBracketCoefficient :
    SetLike.GradedBracket (grading (R := R) d ρ) (gradeBy R Q.subtype) where
  bracket_mem {n p x a} hx ha := by
    by_cases hn : n ∈ d.monoid
    · obtain ⟨m, rfl⟩ := (mem_grading_iff d ρ).mp hx
      rw [lie_eq_action, action_single_of_mem d ρ Q Fact.out ((Fact.out : d.monoid ≤ Q) hn),
        ← sum_coeff_single a, Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun q hq => ?_
      have hqp : (q : Γ) = p := ha q hq
      rw [monomialDerivation_single]
      simpa only [AddMonoidHom.comp_apply, AddSubmonoid.subtype_apply, AddSubmonoid.coe_add,
        hqp, vadd_eq_add] using single_mem_gradeBy (R := R) Q.subtype
          (⟨n, (Fact.out : d.monoid ≤ Q) hn⟩ + q) (m.val (ρ q.val) * a.coeff q)
    · have hx0 : x = 0 := by
        simpa only [IsPositiveGrading.eq_bot (d := d) (ℒ := grading (R := R) d ρ) n (Or.inl hn),
          Submodule.mem_bot] using hx
      simp [hx0]

/-- Tropical vertex wall fields annihilate every homogeneous coefficient in `R[Q]` tangent to
their integral normal, including when the coefficient action is not faithful. -/
scoped instance instIsWallAnnihilating [Algebra ℚ R] :
    IsWallAnnihilating (wallSpaces (R := R) d ρ) (gradeBy R Q.subtype) where
  lie_eq_zero {n p m x a} hx ha hp := by
    by_cases h : (n ∈ d.monoid ∧ n ≠ 0) ∧ m (ρ n) = 0
    · obtain ⟨⟨hn, hn₀⟩, hm⟩ := h
      rw [wallSpaces_wall_eq_span d ρ hn hn₀ m hm, Submodule.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      rw [smul_lie, lie_eq_action,
        action_single_of_mem d ρ Q Fact.out ((Fact.out : d.monoid ≤ Q) hn),
        ← sum_coeff_single a, Finsupp.sum, map_sum, Finset.sum_eq_zero fun q hq => by
          simp only [monomialDerivation_single, AddMonoidHom.comp_apply,
            integralCharacter_apply, ha q hq, hp, Int.cast_zero, zero_mul, single_zero], smul_zero]
    · by_cases hn : n ∈ d.monoid ∧ n ≠ 0
      · rw [(wallSpaces (R := R) d ρ).nontangent n m (fun hm => h ⟨hn, hm⟩),
          Submodule.mem_bot] at hx
        simp [hx]
      · have hmem := (wallSpaces (R := R) d ρ).wall_le_piece n m hx
        have hor : n ∉ d.monoid ∨ n = 0 := by simpa only [not_not] using not_and_or.mp hn
        rw [IsPositiveGrading.eq_bot (d := d) (ℒ := grading (R := R) d ρ) n hor,
          Submodule.mem_bot] at hmem
        simp [hmem]

end GradedAndAnnihilation

section Completed

variable [AddCommGroup Γ] [DecidableEq Γ] [Algebra ℚ R]
  (d : PositiveDegrees Γ) (ρ : Γ →+ Λ) (Q : AddSubmonoid Γ) (hQ : d.monoid ≤ Q)

/-- Completed tropical vertex wall-group elements fix the completion image of every homogeneous
coefficient in `R[Q]` tangent to their normal. -/
theorem completedAction_toCompletion_eq_self_of_normal_eq_zero
    {w : SupportedRay d} {m : Λ →+ ℤ} {g : tropicalVertexGroup (R := R) d ρ}
    (hg : g ∈ ((wallSpaces (R := R) d ρ).restrictScalars ℚ).wallGroup d w m)
    {p : Γ} {a : R[Q]} (ha : a ∈ gradeBy R Q.subtype p) (hm : m (ρ p) = 0) :
    completedAction d ρ Q hQ g ((d.coefficientFiltration Q R).toCompletion a) =
      (d.coefficientFiltration Q R).toCompletion a := by
  let : Fact (d.monoid ≤ Q) := ⟨hQ⟩
  have hact : completedAction d ρ Q hQ =
      (d.coefficientFiltration Q R).completedBCHAction d (grading (R := R) d ρ) :=
    (d.coefficientFiltration Q R).completedBCHAction_unique d (grading (R := R) d ρ)
      (completedAction d ρ Q hQ) fun g' _ k => by
        rw [projection_completedAction]
        let gk : BCHGroup (d.truncatedLie
            (fun n => (grading (R := R) d ρ n).restrictScalars ℚ) k) :=
          CompletedGroup.projection k g'
        exact (truncatedAction_apply d ρ Q k gk _).trans
          ((d.coefficientFiltration Q R).truncatedBCHAction_apply d (grading (R := R) d ρ) k
            gk _).symm
  rw [hact]
  exact (wallSpaces (R := R) d ρ).completedBCHAction_toCompletion_eq_self_of_normal_eq_zero
    (gradeBy R Q.subtype) (d.coefficientFiltration Q R) hg ha hm

/-- Completed tropical vertex wall-group elements fix the completion image of every monomial
whose geometric direction is annihilated by the wall normal. -/
theorem completedAction_toCompletion_single_eq_self_of_normal_eq_zero
    {w : SupportedRay d} {m : Λ →+ ℤ} {g : tropicalVertexGroup (R := R) d ρ}
    (hg : g ∈ ((wallSpaces (R := R) d ρ).restrictScalars ℚ).wallGroup d w m)
    {q : Q} (r : R) (hm : m (ρ q.val) = 0) :
    completedAction d ρ Q hQ g
        ((d.coefficientFiltration Q R).toCompletion (AddMonoidAlgebra.single q r)) =
      (d.coefficientFiltration Q R).toCompletion (AddMonoidAlgebra.single q r) :=
  completedAction_toCompletion_eq_self_of_normal_eq_zero d ρ Q hQ hg
    (single_mem_gradeBy (R := R) Q.subtype q r) hm

end Completed

end TauCeti.TropicalVertex
