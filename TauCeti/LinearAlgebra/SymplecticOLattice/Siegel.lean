/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.SymplecticOLattice.Basic
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# The Siegel lattice

For a finite type `ι` of cardinality `g`, the *Siegel lattice* `ℤ^{ι ⊕ ι} ⊆ ℚ^{ι ⊕ ι}` has the
standard basis `e_i = Pi.single (.inl i) 1`, `f_i = Pi.single (.inr i) 1` and the alternating
pairing `ψ` with Gram matrix `Matrix.J ι ℚ`, so that `ψ(e_i, f_i) = -1`. It is a symplectic integer
lattice, and it is self-dual, of dual index one.

With `J e_i = -f_i` and `J f_i = e_i`, that is with `J` the matrix `-Matrix.J ι ℚ`, the form
`ψ(v, J v) = ∑ (v_{e_i}² + v_{f_i}²)` is positive definite. The lattice and `J` make up the
principal Siegel datum of genus `g`, `TauCeti.IntegralPELDatum.siegel`.

## Main definitions

* `TauCeti.SymplecticOLattice.siegelPairing ι`: the alternating form with Gram matrix `Matrix.J`.
* `TauCeti.SymplecticOLattice.siegel ι`: the Siegel lattice.
* `TauCeti.SymplecticOLattice.siegelComplexStructure ι`: the complex structure `-Matrix.J`.

## Main results

* `TauCeti.SymplecticOLattice.dual_siegel`, `TauCeti.SymplecticOLattice.dualIndex_siegel`: the
  Siegel lattice is self-dual.
* `TauCeti.SymplecticOLattice.siegelPairing_siegelComplexStructure_self`: `ψ(v, J v)` is the sum
  of the squares of the coordinates of `v`.

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, §1.2.1.
* J. S. Milne, *Introduction to Shimura varieties*, §6.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

namespace SymplecticOLattice

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- The standard alternating form on `ℚ^{ι ⊕ ι}`, with Gram matrix `Matrix.J ι ℚ`. -/
def siegelPairing : LinearMap.BilinForm ℚ (ι ⊕ ι → ℚ) :=
  (Matrix.J ι ℚ).toBilin'

variable (ι) in
/-- The Siegel pairing is the bilinear form of `Matrix.J ι ℚ`. -/
theorem siegelPairing_def : siegelPairing ι = (Matrix.J ι ℚ).toBilin' :=
  (rfl)

theorem siegelPairing_apply (v w : ι ⊕ ι → ℚ) :
    siegelPairing ι v w = ∑ i, (v (.inr i) * w (.inl i) - v (.inl i) * w (.inr i)) :=
  Matrix.toBilin'_J_apply v w

/-- `ψ(e_i, f_i) = -1`. -/
theorem siegelPairing_single_inl_single_inr (i : ι) :
    siegelPairing ι (Pi.single (.inl i) 1) (Pi.single (.inr i) 1) = -1 := by
  simp [siegelPairing_apply, Pi.single_apply]

variable (ι) in
/-- The **Siegel lattice**: the integer points of `ℚ^{ι ⊕ ι}`, with the alternating pairing of
Gram matrix `Matrix.J ι ℚ`, as a symplectic integer lattice. -/
def siegel : SymplecticOLattice ℤ (ι ⊕ ι → ℚ) where
  toSubmodule := Submodule.pi Set.univ fun _ ↦ 1
  isFullLattice := by
    have h : (1 : Submodule ℤ ℚ).IsFullLattice ℚ := by
      rw [Submodule.one_eq_span]
      exact Submodule.isFullLattice_span (Set.finite_singleton 1) (by simp)
    exact Submodule.IsFullLattice.pi _
  pairing := siegelPairing ι
  isAlt := Matrix.isAlt_toBilin'_J ι ℚ
  nondegenerate := Matrix.nondegenerate_toBilin'_J ι ℚ
  integral v hv w hw := by
    choose a ha using fun k ↦ Submodule.mem_one.mp (hv k trivial)
    choose b hb using fun k ↦ Submodule.mem_one.mp (hw k trivial)
    refine Submodule.mem_one.mpr ⟨∑ i, (a (.inr i) * b (.inl i) - a (.inl i) * b (.inr i)), ?_⟩
    simp [siegelPairing_apply, ← ha, ← hb]
  adjoint a v w := by rw [star_trivial, map_zsmul, map_zsmul, LinearMap.smul_apply]

@[simp]
theorem mem_siegel {v : ι ⊕ ι → ℚ} :
    v ∈ (siegel ι).toSubmodule ↔ ∀ k, v k ∈ (1 : Submodule ℤ ℚ) := by
  simp [siegel, Submodule.mem_pi]

@[simp]
theorem pairing_siegel : (siegel ι).pairing = siegelPairing ι :=
  (rfl)

/-- The standard basis vectors lie in the Siegel lattice. -/
theorem single_one_mem_siegel (k : ι ⊕ ι) : Pi.single k (1 : ℚ) ∈ (siegel ι).toSubmodule := by
  rw [mem_siegel]
  intro k'
  rw [Pi.single_apply]
  split_ifs
  exacts [Submodule.mem_one.mpr ⟨1, map_one _⟩, zero_mem _]

/-- **The Siegel lattice is self-dual.** -/
@[simp]
theorem dual_siegel : (siegel ι).dual = (siegel ι).toSubmodule := by
  refine le_antisymm (fun v hv ↦ ?_) (siegel ι).le_dual
  rw [SymplecticOLattice.mem_dual] at hv
  rw [mem_siegel]
  rintro (i | i)
  · simpa [siegelPairing_apply, Pi.single_apply] using
      neg_mem (hv _ (single_one_mem_siegel (.inr i)))
  · simpa [siegelPairing_apply, Pi.single_apply] using hv _ (single_one_mem_siegel (.inl i))

/-- **The Siegel lattice has dual index one.** -/
@[simp]
theorem dualIndex_siegel : (siegel ι).dualIndex = 1 :=
  (siegel ι).dualIndex_eq_one_iff.mpr dual_siegel

/-! ### The complex structure -/

variable (ι) in
/-- The complex structure `J = -Matrix.J ι ℚ` on `ℚ^{ι ⊕ ι}`: `J e_i = -f_i` and `J f_i = e_i`. -/
def siegelComplexStructure : (ι ⊕ ι → ℚ) →ₗ[ℚ] ι ⊕ ι → ℚ :=
  Matrix.toLin' (-Matrix.J ι ℚ)

variable (ι) in
/-- The Siegel complex structure is the linear map of `-Matrix.J ι ℚ`. -/
theorem siegelComplexStructure_def : siegelComplexStructure ι = Matrix.toLin' (-Matrix.J ι ℚ) :=
  (rfl)

@[simp]
theorem siegelComplexStructure_apply_inl (v : ι ⊕ ι → ℚ) (i : ι) :
    siegelComplexStructure ι v (.inl i) = v (.inr i) := by
  simp [siegelComplexStructure, J_mulVec_apply_inl]

@[simp]
theorem siegelComplexStructure_apply_inr (v : ι ⊕ ι → ℚ) (i : ι) :
    siegelComplexStructure ι v (.inr i) = -v (.inl i) := by
  simp [siegelComplexStructure, J_mulVec_apply_inr]

/-- `J e_i = -f_i`. -/
theorem siegelComplexStructure_single_inl (i : ι) :
    siegelComplexStructure ι (Pi.single (.inl i) 1) = -Pi.single (.inr i) 1 := by
  rw [siegelComplexStructure, toLin'_apply', mulVecLin_apply, neg_mulVec, J_mulVec_single_inl]

/-- `J f_i = e_i`. -/
theorem siegelComplexStructure_single_inr (i : ι) :
    siegelComplexStructure ι (Pi.single (.inr i) 1) = Pi.single (.inl i) 1 := by
  rw [siegelComplexStructure, toLin'_apply', mulVecLin_apply, neg_mulVec, J_mulVec_single_inr,
    neg_neg]

theorem siegelComplexStructure_siegelComplexStructure (v : ι ⊕ ι → ℚ) :
    siegelComplexStructure ι (siegelComplexStructure ι v) = -v := by
  ext (i | i) <;> simp

/-- The complex structure preserves the Siegel pairing. -/
theorem siegelPairing_siegelComplexStructure_siegelComplexStructure (v w : ι ⊕ ι → ℚ) :
    siegelPairing ι (siegelComplexStructure ι v) (siegelComplexStructure ι w) =
      siegelPairing ι v w := by
  simp only [siegelPairing_apply, siegelComplexStructure_apply_inl,
    siegelComplexStructure_apply_inr]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `ψ(v, J v)` is the sum of the squares of the coordinates of `v`. -/
theorem siegelPairing_siegelComplexStructure_self (v : ι ⊕ ι → ℚ) :
    siegelPairing ι v (siegelComplexStructure ι v) = ∑ k, v k ^ 2 := by
  simp only [siegelPairing_apply, siegelComplexStructure_apply_inl,
    siegelComplexStructure_apply_inr, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Positivity**: `ψ(v, J v) > 0` for `v ≠ 0`. -/
theorem siegelPairing_siegelComplexStructure_self_pos {v : ι ⊕ ι → ℚ} (hv : v ≠ 0) :
    0 < siegelPairing ι v (siegelComplexStructure ι v) := by
  rw [siegelPairing_siegelComplexStructure_self]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨k, Finset.mem_univ _, sq_pos_iff.mpr hk⟩

end SymplecticOLattice

end TauCeti
