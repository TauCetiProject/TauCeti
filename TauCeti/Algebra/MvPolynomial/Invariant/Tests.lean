/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Evaluation.BoundedDegree
public import TauCeti.Analysis.Polynomial.Matrix.Flow
public import TauCeti.Topology.Algebra.Group.MatrixCoordinates
import TauCeti.Algebra.MvPolynomial.Invariant.Separation
public import TauCeti.Geometry.Lie.Subgroup.Unipotent.Algebraic
import TauCeti.LinearAlgebra.Dual.Interpolation

/-!
# Interpolation for invariant polynomial tests

Right multiplication by the normalizer preserves the space of invariant
polynomial tests. Use a basis of point evaluations that includes the identity.
The degree bound can be as large as needed to include determinant tests.
-/

@[expose] public section

open Matrix Set MvPolynomial

namespace TauCeti

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
  {ρ : G →* GeneralLinearGroup ι ℝ} {U : Subgroup G} {d : ℕ} {f : G → ℝ}

theorem leftTranslate_mem_polynomialsDegLEVia (hf : f ∈ polynomialsDegLEVia (matrixCoordinates ρ) d)
    (a : G) : (fun g ↦ f (a * g)) ∈ polynomialsDegLEVia (matrixCoordinates ρ) d := by
  rw [← Nat.mul_one d]
  apply comp_mem_polynomialsDegLEVia (e := 1) hf (a * ·)
  rintro ⟨i, j⟩
  simp only [matrixCoordinates_def, Function.uncurry, map_mul, Units.val_mul, Matrix.mul_apply]
  rw [← Finset.sum_fn]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  refine (polynomialsDegLEVia (matrixCoordinates ρ) 1).smul_mem ((ρ a).val i k) ?_
  simpa only [matrixCoordinates_apply] using
    coord_mem_polynomialsDegLEVia (c := matrixCoordinates ρ) (k, j)

theorem rightTranslate_mem_polynomialsDegLEVia
    (hf : f ∈ polynomialsDegLEVia (matrixCoordinates ρ) d)
    (a : G) : (fun g ↦ f (g * a)) ∈ polynomialsDegLEVia (matrixCoordinates ρ) d := by
  rw [← Nat.mul_one d]
  apply comp_mem_polynomialsDegLEVia (e := 1) hf (· * a)
  rintro ⟨i, j⟩
  simp only [matrixCoordinates_def, Function.uncurry, map_mul, Units.val_mul, Matrix.mul_apply]
  rw [← Finset.sum_fn]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  simp_rw [mul_comm _ ((ρ a).val k j)]
  refine (polynomialsDegLEVia (matrixCoordinates ρ) 1).smul_mem ((ρ a).val k j) ?_
  simpa only [matrixCoordinates_apply] using
    coord_mem_polynomialsDegLEVia (c := matrixCoordinates ρ) (i, k)

/-- Point evaluations and the associated interpolation functions. The matrix
of values is the identity. The functions distinguish right translates by `U`. -/
structure InvariantTests (ρ : G →* GeneralLinearGroup ι ℝ) (U : Subgroup G) (d k : ℕ) where
  /-- Interpolation points. -/
  x : Fin k → G
  /-- Polynomial basis dual to the point evaluations. -/
  b : Fin k → G → ℝ
  one_mem : 1 ∈ range x
  values : ∀ i j, b j (x i) = if i = j then 1 else 0
  poly : ∀ j, ∃ p : MvPolynomial (ι × ι) ℝ, ∀ g, b j g = eval (matrixCoordinates ρ g) p
  invariant : ∀ j g, ∀ u ∈ U, b j (g * u) = b j g
  separates : ∀ g h, (∀ j, b j g = b j h) → g⁻¹ * h ∈ U
  recover : ∀ {f}, f ∈ polynomialsDegLEVia (matrixCoordinates ρ) d →
    (∀ g, ∀ u ∈ U, f (g * u) = f g) → ∀ z, f z = ∑ i, b i z * f (x i)
  translate : ∀ j, ∀ h ∈ Subgroup.normalizer (U : Set G), ∀ z,
    b j (z * h) = ∑ i, b i z * b j (x i * h)

private def testSpace (ρ : G →* GeneralLinearGroup ι ℝ) (U : Subgroup G) (d : ℕ) :
    Submodule ℝ (G → ℝ) where
  carrier := {f | f ∈ polynomialsDegLEVia (matrixCoordinates ρ) d ∧
    ∀ g, ∀ u ∈ U, f (g * u) = f g}
  zero_mem' := ⟨(polynomialsDegLEVia _ _).zero_mem, fun _ _ _ ↦ rfl⟩
  add_mem' := fun {f h} hf hh ↦ ⟨(polynomialsDegLEVia _ _).add_mem hf.1 hh.1, fun g u hu ↦
    by simp only [Pi.add_apply, hf.2 g u hu, hh.2 g u hu]⟩
  smul_mem' := fun r f hf ↦ ⟨(polynomialsDegLEVia _ _).smul_mem r hf.1, fun g u hu ↦
    by simp only [Pi.smul_apply, hf.2 g u hu]⟩

/-- Interpolate all tests up to a prescribed degree and enough tests to
separate the cosets of the algebraic unipotent subgroup. -/
theorem exists_invariantTests (hU : IsAlgebraicSet (matrixCoordinates ρ) (U : Set G))
    (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1)) (d : ℕ) :
    ∃ k : ℕ, Nonempty (InvariantTests ρ U d k) := by
  classical
  obtain ⟨s, hi, hs⟩ := exists_finite_separating_invariant_polynomials hU hn
  let D := fun p : MvPolynomial (ι × ι) ℝ ↦ p.totalDegree
  have hD (p : MvPolynomial (ι × ι) ℝ) := p.eval_mem_polynomialsDegLEVia (matrixCoordinates ρ)
  let e := max d (s.sup D)
  let V := testSpace ρ U e
  have hle : V ≤ polynomialsDegLEVia (matrixCoordinates ρ) e := fun {_} h ↦ h.1
  have : Module.Finite ℝ V := Module.Finite.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective _)
  have h1 : (fun _ ↦ (1 : ℝ)) ∈ V :=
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

open scoped Matrix.Norms.Operator in
/-- A closed connected unipotent subgroup admits finite invariant tests at every
degree bound. The logarithm gives the algebraic equations for this subgroup. -/
theorem exists_invariantTests_of_closed_unipotent [TopologicalSpace G] [ConnectedSpace U]
    (hρ : Topology.IsClosedEmbedding ρ) (hU : IsClosed (U : Set G))
    (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1)) (d : ℕ) :
    ∃ k : ℕ, Nonempty (InvariantTests ρ U d k) :=
  exists_invariantTests (algebraicSet_of_closed_unipotent hρ hU hn) hn d

end TauCeti
