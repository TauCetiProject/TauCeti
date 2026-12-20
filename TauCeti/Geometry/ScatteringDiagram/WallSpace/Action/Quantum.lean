/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Action.Basic
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Quantum
public import TauCeti.Algebra.QuantumTorus.Completion

/-!
# Quantum torus wall actions on coefficients

The strictly positive quantum Lie algebra `TauCeti.QuantumTorus.strictlyPositiveSubmodule d u β`
acts by associative commutators on itself, on `TauCeti.QuantumTorus.positiveSubalgebra`, and on
the full based quantum torus `TauCeti.QuantumTorus R L u β`. Using the graded actions
from `TauCeti.Algebra.QuantumTorus.Positive`, this module proves `TauCeti.IsWallAnnihilating` for
`TauCeti.QuantumTorus.wallSpaces` on all three modules over any commutative ring `R`.
The positive algebra uses `positiveGrading`. Use `open scoped TauCeti.QuantumTorus` for the
commutator action on the full torus and its graded bracket instances.

Over a `ℚ`-algebra, quantum wall-group elements consequently fix the completion images of tangent
positive coefficients and monomials under `TauCeti.QuantumTorus.completedConjugationAction`.

Use `open scoped TauCeti.QuantumTorus` to select the scoped commutator actions, graded-action
instances, and wall-annihilation instances on `positiveSubalgebra` and `QuantumTorus`.

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  arXiv:1503.06183v5, §2.1, Definition 2.10, and Example 2.1(iii), for the quantum torus inner
  action and tangent annihilation.

## Attribution

Adapted from `Mei/Geometry/ScatteringDiagram/WallSpace/Quantum/Action.lean` and
`Mei/Algebra/QuantumMonoidAlgebra/Lie.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.
-/

public section

noncomputable section

namespace TauCeti.QuantumTorus

open scoped TauCeti.QuantumTorus

section QuantumTorusAction

variable {R L : Type*} [CommRing R] [AddCommGroup L]
  (d : PositiveDegrees L) (u : Rˣ) (β : LinearMap.BilinForm ℤ L)

/-- Quantum wall elements commute with every homogeneous element of the full quantum torus whose
exponent is annihilated by the wall normal, including at specializations of `u`. -/
scoped instance instIsWallAnnihilatingQuantumTorus (hβ : β.IsAlt) :
    IsWallAnnihilating (wallSpaces (R := R) d u β hβ) (grade R L u β) where
  lie_eq_zero {n p m x a} hx ha hm := by
    by_cases h : (n ∈ d.monoid ∧ n ≠ 0) ∧ β.IsEligibleNormal n m
    · obtain ⟨⟨hn, hn₀⟩, hmel⟩ := h
      rw [wallSpaces_wall_eq_span d u β hβ hn hn₀ hmel, Submodule.mem_span_singleton] at hx
      rw [grade_eq_span_singleton, Submodule.mem_span_singleton] at ha
      obtain ⟨r, rfl⟩ := hx
      obtain ⟨s, rfl⟩ := ha
      have hnp : β n p = 0 := by rw [← hβ.neg_eq p n, (hmel.apply_eq_zero_iff p).mp hm, neg_zero]
      rw [smul_lie, lie_smul, strictlyPositiveSubmodule_lie_quantumTorus_eq,
        val_positiveLieMonomial, coe_positiveMonomial, monomial_mul_sub_mul_monomial hβ n p, hnp]
      simp
    · by_cases hn : n ∈ d.monoid ∧ n ≠ 0
      · rw [wallSpaces_wall_eq_bot_of_not_isEligibleNormal d u β hβ n (fun hmel => h ⟨hn, hmel⟩),
          Submodule.mem_bot] at hx
        simp [hx]
      · have hor : n ∉ d.monoid ∨ n = 0 := by simpa only [not_not] using not_and_or.mp hn
        rw [wallSpaces_wall_eq_bot_of_notMem_or_eq_zero d u β hβ hor m, Submodule.mem_bot] at hx
        simp [hx]

/-- Quantum wall elements annihilate every homogeneous positive coefficient whose exponent is
tangent to their normal. -/
scoped instance instIsWallAnnihilatingPositive (hβ : β.IsAlt) :
    IsWallAnnihilating (wallSpaces (R := R) d u β hβ) (positiveGrading d.monoid u β) where
  lie_eq_zero hx ha hm := Subtype.ext <|
    IsWallAnnihilating.lie_eq_zero (H := wallSpaces (R := R) d u β hβ) (𝒜 := grade R L u β)
      hx ((mem_positiveGrading_iff _ _).mp ha) hm

/-- In the adjoint representation, quantum wall elements commute with every homogeneous strictly
positive Lie element whose degree is tangent to their normal. -/
instance instIsWallAnnihilatingStrictlyPositive (hβ : β.IsAlt) :
    IsWallAnnihilating (wallSpaces (R := R) d u β hβ) (strictlyPositiveGrading d u β) where
  lie_eq_zero hx ha hm := by
    rw [mem_strictlyPositiveGrading_iff] at ha
    exact Subtype.ext (Subtype.ext (IsWallAnnihilating.lie_eq_zero
      (H := wallSpaces (R := R) d u β hβ) (𝒜 := grade R L u β) hx ha hm))

end QuantumTorusAction

section Completed

variable {R L : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup L] [DecidableEq L]
  (d : PositiveDegrees L) (u : Rˣ) (β : LinearMap.BilinForm ℤ L)

/-- Completed quantum wall-group elements fix the completion image of every homogeneous positive
coefficient whose exponent is annihilated by the wall normal. -/
theorem completedConjugationAction_toCompletion_eq_self_of_normal_eq_zero (hβ : β.IsAlt)
    {w : SupportedRay d} {m : L →+ ℤ}
    {g : d.completedBCHGroup (fun n ↦ (strictlyPositiveGrading d u β n).restrictScalars ℚ)}
    (hg : g ∈ ((wallSpaces (R := R) d u β hβ).restrictScalars ℚ).wallGroup d w m)
    {p : L} {a : positiveSubalgebra d.monoid u β}
    (ha : a ∈ positiveGrading d.monoid u β p) (hm : m p = 0) :
    completedConjugationAction d u β g ((positiveFiltration d u β).toCompletion a) =
      (positiveFiltration d u β).toCompletion a := by
  have hact : completedConjugationAction d u β =
      (positiveFiltration d u β).completedBCHAction d (strictlyPositiveGrading d u β) :=
    (positiveFiltration d u β).completedBCHAction_unique d (strictlyPositiveGrading d u β)
      (completedConjugationAction d u β) (projection_completedConjugationAction d u β)
  rw [hact]
  exact (wallSpaces (R := R) d u β hβ).completedBCHAction_toCompletion_eq_self_of_normal_eq_zero
    (positiveGrading d.monoid u β) (positiveFiltration d u β) hg ha hm

/-- A positive monomial tangent to the normal is fixed by the completed quantum wall action. -/
theorem completedConjugationAction_toCompletion_positiveMonomial_eq_self_of_normal_eq_zero
    (hβ : β.IsAlt) {w : SupportedRay d} {m : L →+ ℤ}
    {g : d.completedBCHGroup (fun n ↦ (strictlyPositiveGrading d u β n).restrictScalars ℚ)}
    (hg : g ∈ ((wallSpaces (R := R) d u β hβ).restrictScalars ℚ).wallGroup d w m)
    {p : L} (hp : p ∈ d.monoid) (hm : m p = 0) :
    completedConjugationAction d u β g
        ((positiveFiltration d u β).toCompletion (positiveMonomial d.monoid u β p hp)) =
      (positiveFiltration d u β).toCompletion (positiveMonomial d.monoid u β p hp) :=
  completedConjugationAction_toCompletion_eq_self_of_normal_eq_zero d u β hβ hg
    (positiveMonomial_mem_positiveGrading hp) hm

end Completed

end TauCeti.QuantumTorus
