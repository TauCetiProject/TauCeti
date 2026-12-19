/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Analysis.Fourier.Torus.Projection
public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Monomial

/-!
# Fourier modes on a lattice quotient

A lattice basis identifies the quotient by the lattice with the unit torus. Pulling back its
Fourier modes gives the characters of the lattice quotient. In an inner product space, the
frequency of a mode is the adjoint of the real coordinate map applied to its integer index:
if the columns of the lattice basis form a matrix `A`, this is `A⁻ᵀ n`.

Circle coordinates preserve Haar probability, so finite Fourier sums have precisely their
usual torus norms. This transports multiplier estimates without covolume factors.
-/

public noncomputable section

open MeasureTheory UnitAddTorus
open scoped ENNReal NNReal RealInnerProductSpace Real FourierTransform

namespace Module.Basis

variable {d E : Type*} [Fintype d]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L] [IsZLattice ℝ L.toIntSubmodule]
  (b : Basis d ℤ L.toIntSubmodule)

/-- The Fourier mode indexed by `n` on the quotient by a full period lattice. -/
def latticeFourier (n : d → ℤ) : C(E ⧸ L, ℂ) :=
  (mFourier n).comp b.quotientLatticeEquiv.toHomeomorph.toContinuousMap

/-- A lattice Fourier mode is the corresponding torus mode in circle coordinates. -/
theorem latticeFourier_apply (n : d → ℤ) (q : E ⧸ L) :
    b.latticeFourier n q = mFourier n (b.quotientLatticeEquiv q) :=
  (rfl)

/-- The zero-frequency lattice mode is constant one. -/
@[simp]
theorem latticeFourier_zero : b.latticeFourier 0 = 1 := by
  ext q
  simp [latticeFourier_apply, mFourier_zero]

/-- Adding integer indices multiplies lattice Fourier modes. -/
theorem latticeFourier_add (n m : d → ℤ) (q : E ⧸ L) :
    b.latticeFourier (n + m) q = b.latticeFourier n q * b.latticeFourier m q := by
  simp only [latticeFourier_apply, mFourier_add]

/-- Reversing the frequency conjugates a lattice Fourier mode. -/
theorem latticeFourier_neg (n : d → ℤ) (q : E ⧸ L) :
    b.latticeFourier (-n) q = star (b.latticeFourier n q) := by
  simp only [latticeFourier_apply, mFourier_neg, starRingEnd_apply]

/-- Every lattice Fourier mode has modulus one. -/
@[simp]
theorem norm_latticeFourier (n : d → ℤ) (q : E ⧸ L) : ‖b.latticeFourier n q‖ = 1 := by
  simp only [latticeFourier_apply, UnitAddTorus.norm_mFourier_apply]

variable [MeasurableSpace (E ⧸ L)] [BorelSpace (E ⧸ L)]

/-- Lattice circle coordinates preserve Haar probability. -/
theorem measurePreserving_quotientLatticeEquiv
    {μ : Measure (E ⧸ L)} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] :
    MeasurePreserving b.quotientLatticeEquiv μ volume :=
  b.quotientLatticeEquiv.toAddMonoidHom.measurePreserving
    b.quotientLatticeEquiv.continuous b.quotientLatticeEquiv.surjective (by
      rw [measure_univ, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
      simp)

/-- Finite Fourier sums on a lattice quotient and in circle coordinates have equal `Lᵖ`
seminorms, with Haar probability on both quotients. -/
theorem eLpNorm_sum_latticeFourier_smul {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {μ : Measure (E ⧸ L)} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (p : ℝ≥0∞) (s : Finset (d → ℤ)) (c : (d → ℤ) → X) :
    eLpNorm (fun q ↦ ∑ n ∈ s, b.latticeFourier n q • c n) p μ =
      eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume := by
  have hc : Continuous (fun t ↦ ∑ n ∈ s, mFourier n t • c n) := by fun_prop
  exact eLpNorm_comp_measurePreserving hc.aestronglyMeasurable
    b.measurePreserving_quotientLatticeEquiv

end Module.Basis

namespace Module.Basis

variable {d E : Type*} [Fintype d]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L] [IsZLattice ℝ L.toIntSubmodule]
  (b : Basis d ℤ L.toIntSubmodule)

/-- The dual-lattice frequency of an integer Fourier index. It is the inverse transpose of
the period basis applied to that index. -/
def dualLatticePoint (n : d → ℤ) : E :=
  ((b.ofZLatticeBasis ℝ L.toIntSubmodule).equivFunL.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : d ↦ ℝ)).symm).adjointEquiv (TauCeti.latticePoint n)

/-- The dual frequency is obtained by applying the adjoint of the real coordinate map. -/
theorem dualLatticePoint_def (n : d → ℤ) :
    b.dualLatticePoint n =
      ((b.ofZLatticeBasis ℝ L.toIntSubmodule).equivFunL.trans
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : d ↦ ℝ)).symm).adjointEquiv
          (TauCeti.latticePoint n) :=
  (rfl)

/-- A lattice Fourier mode lifted to Euclidean space is the plane wave at its dual-lattice
frequency. -/
@[simp]
theorem latticeFourier_mk (n : d → ℤ) (x : E) :
    b.latticeFourier n (QuotientAddGroup.mk x) =
      (𝐞 ⟪x, b.dualLatticePoint n⟫ : ℂ) := by
  let A := (b.ofZLatticeBasis ℝ L.toIntSubmodule).equivFunL.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : d ↦ ℝ)).symm
  have he : b.quotientLatticeEquiv (QuotientAddGroup.mk x) =
      TauCeti.UnitAddTorus.proj (A x) := by
    ext i
    simp [A]
  rw [latticeFourier_apply, he, TauCeti.UnitAddTorus.mFourier_proj]
  congr 2
  simpa only [A, dualLatticePoint, ContinuousLinearEquiv.adjointEquiv_apply,
    ContinuousLinearEquiv.coe_coe] using
    (ContinuousLinearMap.adjoint_inner_right (A : E →L[ℝ] EuclideanSpace ℝ d) x
    (TauCeti.latticePoint n)).symm

end Module.Basis
