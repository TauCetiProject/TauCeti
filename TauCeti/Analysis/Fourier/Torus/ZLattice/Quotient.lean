/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Analysis.Fourier.Torus.Projection
public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Basis
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Monomial

/-!
# Fourier modes on a lattice quotient

A lattice basis identifies the quotient by the lattice with the unit torus. Pulling back its
Fourier modes gives the characters of the lattice quotient. In an inner product space, the
frequency of a mode is the adjoint of the real coordinate map applied to its integer index:
if the columns of the lattice basis form a matrix `A`, this is `A⁻ᵀ n`. These frequencies range
over exactly `ZLattice.dual L.toIntSubmodule`.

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

/-- Lattice circle coordinates are the projection of the real period coordinates. -/
theorem quotientLatticeEquiv_mk_eq_proj (x : E) :
    b.quotientLatticeEquiv (QuotientAddGroup.mk x) =
      TauCeti.UnitAddTorus.proj ((b.ofZLatticeBasis ℝ L.toIntSubmodule).euclideanEquivL x) := by
  ext i
  simp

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
  (b.ofZLatticeBasis ℝ L.toIntSubmodule).euclideanEquivL.adjointEquiv (TauCeti.latticePoint n)

/-- The dual frequency is obtained by applying the adjoint of the real coordinate map. -/
theorem dualLatticePoint_def (n : d → ℤ) :
    b.dualLatticePoint n =
      (b.ofZLatticeBasis ℝ L.toIntSubmodule).euclideanEquivL.adjointEquiv
        (TauCeti.latticePoint n) :=
  (rfl)

/-- Pairing with a dual frequency reads the integer frequency in real period coordinates. -/
theorem inner_dualLatticePoint (x : E) (n : d → ℤ) :
    ⟪x, b.dualLatticePoint n⟫ =
      ⟪(b.ofZLatticeBasis ℝ L.toIntSubmodule).euclideanEquivL x, TauCeti.latticePoint n⟫ := by
  rw [dualLatticePoint_def, ContinuousLinearEquiv.adjointEquiv_apply,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearEquiv.coe_coe]

/-- The period basis and the dual frequencies have the prescribed integer pairings. -/
@[simp]
theorem inner_coe_basis_dualLatticePoint (i : d) (n : d → ℤ) :
    ⟪(b i : E), b.dualLatticePoint n⟫ = n i := by
  classical
  rw [inner_dualLatticePoint, ← b.ofZLatticeBasis_apply ℝ L.toIntSubmodule i,
    euclideanEquivL_basis]
  simp [EuclideanSpace.inner_single_left]

/-- Every integer Fourier index gives a point of the dual period lattice. -/
theorem dualLatticePoint_mem_dual (n : d → ℤ) :
    b.dualLatticePoint n ∈ ZLattice.dual L.toIntSubmodule := by
  classical
  refine ZLattice.mem_dual.mpr fun y hy ↦ ?_
  let z : L.toIntSubmodule := ⟨y, hy⟩
  refine ⟨∑ i, b.repr z i * n i, ?_⟩
  rw [real_inner_comm]
  have hz := congrArg (fun v : L.toIntSubmodule ↦ ⟪(v : E), b.dualLatticePoint n⟫)
    (b.sum_repr z)
  simpa only [Submodule.coe_sum, Submodule.coe_smul, sum_inner,
    inner_smul_left_eq_smul, inner_coe_basis_dualLatticePoint, zsmul_eq_mul,
    Int.cast_sum, Int.cast_mul] using hz.symm

/-- Every point of the dual period lattice is the frequency of an integer Fourier index. -/
theorem exists_dualLatticePoint_eq {x : E} (hx : x ∈ ZLattice.dual L.toIntSubmodule) :
    ∃ n : d → ℤ, b.dualLatticePoint n = x := by
  classical
  have hn : ∀ i, ∃ n : ℤ, ⟪(b i : E), x⟫ = n := fun i ↦ by
    simpa only [real_inner_comm] using ZLattice.mem_dual.mp hx (b i) (b i).property
  choose n hn using hn
  refine ⟨n, ext_inner_left ℝ fun v ↦ ?_⟩
  rw [← (b.ofZLatticeBasis ℝ L.toIntSubmodule).sum_repr v, sum_inner, sum_inner]
  simp only [real_inner_smul_left, ofZLatticeBasis_apply,
    inner_coe_basis_dualLatticePoint, hn]

/-- The dual frequency of the zero integer index is zero. -/
@[simp]
theorem dualLatticePoint_zero : b.dualLatticePoint 0 = 0 := by
  simp [dualLatticePoint_def]

/-- Negating an integer index negates its dual frequency. -/
@[simp]
theorem dualLatticePoint_neg (n : d → ℤ) :
    b.dualLatticePoint (-n) = -b.dualLatticePoint n := by
  simp [dualLatticePoint_def, TauCeti.latticePoint_neg]

/-- Adding integer indices adds their dual frequencies. -/
@[simp]
theorem dualLatticePoint_add (n m : d → ℤ) :
    b.dualLatticePoint (n + m) = b.dualLatticePoint n + b.dualLatticePoint m := by
  simp only [dualLatticePoint_def, ← map_add]
  congr 1
  ext i
  simp

/-- A lattice Fourier mode lifted to Euclidean space is the plane wave at its dual-lattice
frequency. -/
@[simp]
theorem latticeFourier_mk (n : d → ℤ) (x : E) :
    b.latticeFourier n (QuotientAddGroup.mk x) =
      (𝐞 ⟪x, b.dualLatticePoint n⟫ : ℂ) := by
  rw [latticeFourier_apply, quotientLatticeEquiv_mk_eq_proj,
    TauCeti.UnitAddTorus.mFourier_proj, inner_dualLatticePoint]

end Module.Basis
