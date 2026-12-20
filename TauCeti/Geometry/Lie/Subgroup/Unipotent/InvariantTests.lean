/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Evaluation.BoundedDegree
public import TauCeti.Algebra.MvPolynomial.Invariant.Separation
public import TauCeti.Geometry.Lie.Subgroup.Unipotent.Algebraic
import TauCeti.LinearAlgebra.Dual.Interpolation

/-!
# Interpolation for invariant polynomial tests

Right multiplication by the normalizer preserves the space of invariant
polynomial tests. Use a basis of point evaluations that includes the identity.
For any degree bound, the tests separate the cosets and recover all invariant
polynomial functions of at most that degree.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §5, pp. 359–362.
-/

public section

open Matrix Set MvPolynomial

namespace TauCeti

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι] {U : Subgroup G}

section

variable {K : Type*} [Field K] {ρ : G →* GeneralLinearGroup ι K} {d : ℕ}

/-- A family of polynomial tests on cosets of U with k interpolation points.
The number d bounds the degrees for which interpolation is required. -/
@[ext] structure InvariantTests (ρ : G →* GeneralLinearGroup ι K) (U : Subgroup G) (d k : ℕ) where
  /-- Interpolation points. -/
  x : Fin k → G
  /-- Polynomial basis dual to the point evaluations. -/
  b : Fin k → G → K
  /-- One interpolation point is the identity. -/
  one_mem : 1 ∈ range x
  /-- The matrix of basis values at the interpolation points is the identity. -/
  values : ∀ i j, b j (x i) = if i = j then 1 else 0
  /-- Each basis function is polynomial in the matrix entries. -/
  poly : ∀ j, ∃ p : MvPolynomial (ι × ι) K, ∀ g, b j g = eval (matrixCoordinates ρ g) p
  /-- Each basis function is constant on each coset of U. -/
  invariant : ∀ j g, ∀ u ∈ U, b j (g * u) = b j g
  /-- The basis functions distinguish the cosets gU. -/
  separates : ∀ g h, (∀ j, b j g = b j h) → g⁻¹ * h ∈ U
  /-- The tests recover each invariant polynomial function of degree at most d. -/
  recover : ∀ {f}, f ∈ polynomialsDegLEVia (matrixCoordinates ρ) d →
    (∀ g, ∀ u ∈ U, f (g * u) = f g) → ∀ z, f z = ∑ i, b i z * f (x i)
  /-- The interpolation formula holds after right translation by a normalizer element. -/
  translate : ∀ j, ∀ h ∈ Subgroup.normalizer (U : Set G), ∀ z,
    b j (z * h) = ∑ i, b i z * b j (x i * h)

/-- Equality of all tests is equivalent to membership in the same coset. -/
theorem InvariantTests.forall_eq_iff {k : ℕ} (T : InvariantTests ρ U d k) (g h : G) :
    (∀ j, T.b j g = T.b j h) ↔ g⁻¹ * h ∈ U := by
  refine ⟨T.separates g h, fun hg j ↦ ?_⟩
  simpa only [mul_inv_cancel_left] using (T.invariant j g _ hg).symm

private def testSpace (ρ : G →* GeneralLinearGroup ι K) (U : Subgroup G) (d : ℕ) :
    Submodule K (G → K) where
  carrier := {f | f ∈ polynomialsDegLEVia (matrixCoordinates ρ) d ∧
    ∀ g, ∀ u ∈ U, f (g * u) = f g}
  zero_mem' := ⟨(polynomialsDegLEVia _ _).zero_mem, fun _ _ _ ↦ rfl⟩
  add_mem' := fun {f h} hf hh ↦ ⟨(polynomialsDegLEVia _ _).add_mem hf.1 hh.1, fun g u hu ↦
    by simp only [Pi.add_apply, hf.2 g u hu, hh.2 g u hu]⟩
  smul_mem' := fun r f hf ↦ ⟨(polynomialsDegLEVia _ _).smul_mem r hf.1, fun g u hu ↦
    by simp only [Pi.smul_apply, hf.2 g u hu]⟩

/-- Interpolate all tests up to a prescribed degree and enough tests to
separate the cosets of the algebraic unipotent subgroup. -/
theorem exists_invariantTests [CharZero K] (hU : IsAlgebraicSet (matrixCoordinates ρ) (U : Set G))
    (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1)) (d : ℕ) :
    ∃ k : ℕ, Nonempty (InvariantTests ρ U d k) := by
  classical
  obtain ⟨s, hi, hs⟩ := exists_finite_separating_invariant_polynomials hU hn
  let D := fun p : MvPolynomial (ι × ι) K ↦ p.totalDegree
  have hD (p : MvPolynomial (ι × ι) K) := p.eval_mem_polynomialsDegLEVia (matrixCoordinates ρ)
  let e := max d (s.sup D)
  let V := testSpace ρ U e
  have hle : V ≤ polynomialsDegLEVia (matrixCoordinates ρ) e := fun {_} h ↦ h.1
  have : Module.Finite K V := Module.Finite.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective _)
  have h1 : (fun _ ↦ (1 : K)) ∈ V :=
    ⟨const_mem_polynomialsDegLEVia 1, fun _ _ _ ↦ rfl⟩
  obtain ⟨k, x, b, hx, hb, he⟩ :=
    V.exists_interpolation_at (y := 1) ⟨⟨_, h1⟩, one_ne_zero⟩
  refine ⟨k, ⟨x, fun j ↦ (b j).val, hx, hb, ?_, fun j ↦ (b j).property.2, ?_, ?_, ?_⟩⟩
  · intro j
    obtain ⟨p, -, hp⟩ := mem_polynomialsDegLEVia_iff.mp (b j).property.1
    exact ⟨p, fun g ↦ (hp g).symm⟩
  · intro g h hgh
    apply (hs g h).mp
    intro p hp
    have hmem : (fun x ↦ eval (matrixCoordinates ρ x) p) ∈ V :=
      ⟨polynomialsDegLEVia_mono (matrixCoordinates ρ)
        ((Finset.le_sup (f := D) hp).trans (le_max_right _ _)) (hD p), hi p hp⟩
    exact (he ⟨_, hmem⟩ g).trans ((Finset.sum_congr rfl fun i _ ↦
      congrArg (· * _) (hgh i)).trans (he ⟨_, hmem⟩ h).symm)
  · intro f hf hfi
    exact he ⟨f, polynomialsDegLEVia_mono _ (le_max_left _ _) hf, hfi⟩
  · intro j h hh
    have hf : (fun g ↦ (b j).val (g * h)) ∈ V := by
      refine ⟨rightTranslate_mem_polynomialsDegLEVia (b j).property.1 h, fun g u hu ↦ ?_⟩
      have hu' := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hh) u).mp hu
      simpa only [inv_inv, ← mul_assoc, mul_inv_cancel_right] using
        (b j).property.2 (g * h) _ hu'
    exact he ⟨_, hf⟩

end

variable {ρ : G →* GeneralLinearGroup ι ℝ}

open scoped Matrix.Norms.Operator in
/-- Under a closed embedding, a closed connected subgroup with unipotent image
has tests that separate its cosets and recover invariant polynomials of any
prescribed bounded degree. -/
theorem exists_invariantTests_of_closed_unipotent [TopologicalSpace G] [ConnectedSpace U]
    (hρ : Topology.IsClosedEmbedding ρ) (hU : IsClosed (U : Set G))
    (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1)) (d : ℕ) :
    ∃ k : ℕ, Nonempty (InvariantTests ρ U d k) :=
  exists_invariantTests (Subgroup.isAlgebraicSet_of_closed_unipotent hρ hU hn) hn d

end TauCeti
