/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Basic
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# The lattice `2ℤ × ℤ`

The lattice `2ℤ × ℤ` of the Euclidean plane (`TauCeti.twoZTimesZ`) is the `ℤ`-span of `(2, 0)`
and `(0, 1)`. It lies in the integer lattice `ℤ²` (`TauCeti.twoZTimesZ_le_lattice`), its
covolume is `2` (`TauCeti.covolume_twoZTimesZ`) and its shortest nonzero vector is `(0, 1)`, so
its first successive minimum is `1` (`TauCeti.successiveMin_twoZTimesZ`). Its lattice torus is
studied in `TauCeti.Dynamics.HardSphere.PositionSpace.Torus.Rectangular`.
-/

public noncomputable section

open Module Set MeasureTheory

namespace TauCeti

local notation "E[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The basis `(2, 0)`, `(0, 1)` of the Euclidean plane. -/
def twoZTimesZBasis : Basis (Fin 2) ℝ E[2] :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.isUnitSMul (w := ![2, 1])
    (by intro i; fin_cases i <;> simp)

/-- The first vector of `twoZTimesZBasis` is `(2, 0)`. -/
@[simp]
theorem twoZTimesZBasis_zero : twoZTimesZBasis 0 = EuclideanSpace.single 0 2 := by
  simp only [twoZTimesZBasis, Basis.isUnitSMul_apply]
  ext i
  fin_cases i <;> simp

/-- The second vector of `twoZTimesZBasis` is `(0, 1)`. -/
@[simp]
theorem twoZTimesZBasis_one : twoZTimesZBasis 1 = EuclideanSpace.single 1 1 := by
  simp [twoZTimesZBasis, Basis.isUnitSMul_apply]

/-- The first coordinate of a vector in the basis `twoZTimesZBasis` is half its first entry. -/
@[simp]
theorem twoZTimesZBasis_repr_zero (x : E[2]) : twoZTimesZBasis.repr x 0 = 2⁻¹ * x 0 := by
  simp [twoZTimesZBasis, Basis.repr_isUnitSMul, Units.smul_def]

/-- The second coordinate of a vector in the basis `twoZTimesZBasis` is its second entry. -/
@[simp]
theorem twoZTimesZBasis_repr_one (x : E[2]) : twoZTimesZBasis.repr x 1 = x 1 := by
  simp [twoZTimesZBasis, Basis.repr_isUnitSMul]

/-- The lattice `2ℤ × ℤ` of the Euclidean plane: the `ℤ`-span of `(2, 0)` and `(0, 1)`. -/
def twoZTimesZ : Submodule ℤ E[2] :=
  Submodule.span ℤ (range twoZTimesZBasis)

/-- The `ℤ`-span of `twoZTimesZBasis` is the lattice `2ℤ × ℤ`. -/
theorem span_twoZTimesZBasis : Submodule.span ℤ (range twoZTimesZBasis) = twoZTimesZ := by
  rw [twoZTimesZ]

instance instDiscreteTopologyTwoZTimesZ : DiscreteTopology twoZTimesZ :=
  inferInstanceAs (DiscreteTopology (Submodule.span ℤ (range twoZTimesZBasis)))

instance instIsZLatticeTwoZTimesZ : IsZLattice ℝ twoZTimesZ :=
  inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (range twoZTimesZBasis)))

/-- A vector of the plane lies in `2ℤ × ℤ` exactly when its first coordinate is an even integer
and its second coordinate is an integer. -/
theorem mem_twoZTimesZ_iff {x : E[2]} :
    x ∈ twoZTimesZ ↔ (∃ k : ℤ, x 0 = 2 * k) ∧ ∃ k : ℤ, x 1 = k := by
  rw [twoZTimesZ, Basis.mem_span_iff_repr_mem, Fin.forall_fin_two, twoZTimesZBasis_repr_zero,
    twoZTimesZBasis_repr_one, algebraMap_int_eq, Int.coe_castRingHom]
  constructor <;> rintro ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ <;> exact ⟨⟨k, by linarith⟩, ⟨m, hm.symm⟩⟩

/-- The lattice `2ℤ × ℤ` has covolume `2`. -/
@[simp]
theorem covolume_twoZTimesZ : ZLattice.covolume twoZTimesZ volume = 2 := by
  rw [← span_twoZTimesZBasis, ZLattice.covolume_eq_measure_fundamentalDomain _ _
    (ZSpan.isAddFundamentalDomain twoZTimesZBasis volume),
    ZSpan.measureReal_fundamentalDomain _ _ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    OrthonormalBasis.volume_real_fundamentalDomain, twoZTimesZBasis, Basis.det_isUnitSMul]
  simp [Fin.prod_univ_two]

/-- The vector `(0, 1)` lies in `2ℤ × ℤ`. -/
theorem single_one_mem_twoZTimesZ : EuclideanSpace.single 1 (1 : ℝ) ∈ twoZTimesZ :=
  mem_twoZTimesZ_iff.2 ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩

/-- The lattice `2ℤ × ℤ` is contained in the integer lattice `ℤ²`. -/
theorem twoZTimesZ_le_lattice : twoZTimesZ ≤ FlatTorus.lattice 2 := fun x hx ↦ by
  obtain ⟨⟨k, hk⟩, hm⟩ := mem_twoZTimesZ_iff.1 hx
  exact FlatTorus.mem_lattice_iff.2
    (Fin.forall_fin_two.2 ⟨⟨2 * k, by rw [hk]; push_cast; ring⟩, hm⟩)

/-- A nonzero vector of `2ℤ × ℤ` has norm at least one. -/
theorem one_le_norm_of_mem_twoZTimesZ {x : E[2]} (hx : x ∈ twoZTimesZ) (hx0 : x ≠ 0) :
    1 ≤ ‖x‖ :=
  FlatTorus.one_le_norm_of_mem_lattice (twoZTimesZ_le_lattice hx) hx0

/-- The first successive minimum of `2ℤ × ℤ` for the closed unit ball is `1`, attained at
`(0, 1)`. -/
theorem successiveMin_twoZTimesZ :
    ZLattice.successiveMin twoZTimesZ (ConvexBody.closedUnitBall E[2]) ⟨0, by simp⟩ = 1 := by
  have h : 0 < finrank ℝ E[2] := by simp
  refine le_antisymm ?_ (ZLattice.le_firstMinimum_of_forall_le_norm twoZTimesZ h
    fun _ hx hx0 ↦ one_le_norm_of_mem_twoZTimesZ hx hx0)
  simpa using ZLattice.firstMinimum_le_norm twoZTimesZ h single_one_mem_twoZTimesZ
    (by simp)

end TauCeti
