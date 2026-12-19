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
the full based quantum torus `TauCeti.QuantumTorus R L u β`. This module defines the inherited
`L`-grading `TauCeti.QuantumTorus.positiveGrading`, provides the scoped commutator action on the
full quantum torus, and proves both `SetLike.GradedBracket` and `TauCeti.IsWallAnnihilating` for
`TauCeti.QuantumTorus.wallSpaces` on all three modules over any commutative ring `R`.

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

section PositiveGrading

variable {R L : Type*} [CommSemiring R] [AddCommGroup L]
  (P : AddSubmonoid L) (u : Rˣ) (β : LinearMap.BilinForm ℤ L)

/-- The `L`-grading on `positiveSubalgebra P u β`, induced from `QuantumTorus.grade`. -/
def positiveGrading (p : L) : Submodule R (positiveSubalgebra P u β) :=
  (grade R L u β p).comap (positiveSubalgebra P u β).val.toLinearMap

variable {P u β}

/-- Membership in a graded piece of the positive subalgebra is homogeneity in the ambient torus. -/
@[simp]
theorem mem_positiveGrading_iff (p : L) (a : positiveSubalgebra P u β) :
    a ∈ positiveGrading P u β p ↔ (a.val : QuantumTorus R L u β) ∈ grade R L u β p :=
  Iff.rfl

/-- Every positive monomial lies in the homogeneous piece of its exponent. -/
theorem positiveMonomial_mem_positiveGrading {p : L} (hp : p ∈ P) :
    positiveMonomial P u β p hp ∈ positiveGrading P u β p := by
  rw [mem_positiveGrading_iff, coe_positiveMonomial]
  exact monomial_mem_grade p

/-- The decomposition of `positiveSubalgebra P u β` into its exponent pieces. -/
instance instDecompositionPositiveGrading [DecidableEq L] :
    DirectSum.Decomposition (positiveGrading P u β) :=
  TauCeti.DirectSum.Decomposition.restrict (grade R L u β) (positiveGrading P u β)
    (positiveSubalgebra P u β).val.toLinearMap Subtype.val_injective
    (fun p a ↦ mem_positiveGrading_iff p a)
    fun p a ↦ by
      refine ⟨⟨DirectSum.decompose (grade R L u β) a.val p,
        (mem_positiveSubalgebra_iff _).mpr fun q hq ↦ ?_⟩, rfl⟩
      have hq' : q = p ∧ q ∈ ((basis u β).repr a.val).support := by
        simpa [basis_repr_decompose_grade] using hq
      exact (mem_positiveSubalgebra_iff a.val).mp a.property q hq'.2

end PositiveGrading

section QuantumTorusAction

variable {R L : Type*} [CommRing R] [AddCommGroup L]
  (d : PositiveDegrees L) (u : Rˣ) (β : LinearMap.BilinForm ℤ L)

/-- The commutator action `⁅x, a⁆ = x * a - a * x` of the strictly positive quantum Lie algebra
on the full based quantum torus, including negative exponents. -/
scoped instance instLieRingModuleQuantumTorus :
    LieRingModule (strictlyPositiveSubmodule d u β) (QuantumTorus R L u β) where
  bracket x a := x.val.val * a - a * x.val.val
  add_lie _ _ _ := by simp only [Submodule.coe_add, Subalgebra.coe_add, add_mul, mul_add]; abel
  lie_add _ _ _ := by simp only [add_mul, mul_add]; abel
  leibniz_lie _ _ _ := by
    simp only [val_lie_strictlyPositiveSubmodule, Subalgebra.coe_sub, Subalgebra.coe_mul,
      mul_sub, sub_mul, mul_assoc]; abel

/-- The commutator action on the full quantum torus evaluates as `x * a - a * x`. -/
theorem strictlyPositiveSubmodule_lie_quantumTorus_eq (x : strictlyPositiveSubmodule d u β)
    (a : QuantumTorus R L u β) : ⁅x, a⁆ = x.val.val * a - a * x.val.val := (rfl)

/-- `R`-linearity of the commutator action on the full quantum torus. -/
scoped instance instLieModuleQuantumTorus :
    LieModule R (strictlyPositiveSubmodule d u β) (QuantumTorus R L u β) where
  smul_lie _ _ _ := by
    simp only [strictlyPositiveSubmodule_lie_quantumTorus_eq, Submodule.coe_smul_of_tower,
      Subalgebra.coe_smul, smul_mul_assoc, mul_smul_comm, smul_sub]
  lie_smul _ _ _ := by
    simp only [strictlyPositiveSubmodule_lie_quantumTorus_eq, mul_smul_comm, smul_mul_assoc,
      smul_sub]

/-- The commutator action on the full quantum torus is a derivation action. -/
scoped instance instIsDerivationActionQuantumTorus :
    IsDerivationAction (strictlyPositiveSubmodule d u β) (QuantumTorus R L u β) where
  lie_mul _ _ _ := by
    simp only [strictlyPositiveSubmodule_lie_quantumTorus_eq, mul_sub, sub_mul, mul_assoc]; abel

/-- The commutator action on the full quantum torus adds exponent degrees. -/
scoped instance instGradedBracketQuantumTorus :
    SetLike.GradedBracket (strictlyPositiveGrading d u β) (grade R L u β) where
  bracket_mem {n p x a} hx ha := by
    rw [mem_strictlyPositiveGrading_iff] at hx
    rw [strictlyPositiveSubmodule_lie_quantumTorus_eq]
    exact (grade R L u β (n + p)).sub_mem (SetLike.GradedMul.mul_mem hx ha)
      (by simpa only [vadd_eq_add, add_comm p n] using SetLike.GradedMul.mul_mem ha hx)

/-- The commutator action on the positive subalgebra adds exponent degrees. -/
scoped instance instGradedBracketPositive :
    SetLike.GradedBracket (strictlyPositiveGrading d u β) (positiveGrading d.monoid u β) where
  bracket_mem {n p x a} hx ha := by
    rw [mem_positiveGrading_iff, strictlyPositiveSubmodule_lie_eq, Subalgebra.coe_sub,
      Subalgebra.coe_mul, Subalgebra.coe_mul]
    exact SetLike.GradedBracket.bracket_mem
      (ℒ := strictlyPositiveGrading d u β) (ℳ := grade R L u β) hx ha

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
      hx ha hm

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

end Completed

end TauCeti.QuantumTorus
