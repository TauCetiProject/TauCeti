/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.SymplecticOLattice.IntegralPELDatum
import TauCeti.Algebra.Group.Submonoid.MulAction
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# The Siegel lattice and its integral PEL datum

For a finite type `ι` of cardinality `g`, the *Siegel lattice* `ℤ^{ι ⊕ ι} ⊆ ℚ^{ι ⊕ ι}` has the
standard basis `e_i = Pi.single (.inl i) 1`, `f_i = Pi.single (.inr i) 1` and the alternating
pairing `ψ` with Gram matrix `Matrix.J ι ℚ`, so that `ψ(e_i, f_i) = -1`. It is a symplectic lattice
over the integer order `ℤ ⊆ ℚ` (`TauCeti.StarOrder.int`), and it is self-dual, of dual index one.

With `J e_i = -f_i` and `J f_i = e_i`, that is with `J` the matrix `-Matrix.J ι ℚ`, the form
`ψ(v, J v) = ∑ (v_{e_i}² + v_{f_i}²)` is positive definite, so `J` is the complex structure of an
integral PEL datum (`TauCeti.IntegralPELDatum.siegel`): the principal Siegel datum of genus `g`.
Its similitude group is `GSp_{2g}`, and it indexes the moduli of principally polarized abelian
schemes of dimension `g`.

## Main definitions

* `TauCeti.SymplecticOLattice.siegelPairing ι`: the alternating form with Gram matrix `Matrix.J`.
* `TauCeti.SymplecticOLattice.siegel ι`: the Siegel lattice.
* `TauCeti.SymplecticOLattice.siegelComplexStructure ι`: the complex structure `-Matrix.J`.
* `TauCeti.IntegralPELDatum.siegel ι`: the principal Siegel datum.

## Main results

* `TauCeti.SymplecticOLattice.dual_siegel`, `TauCeti.SymplecticOLattice.dualIndex_siegel`: the
  Siegel lattice is self-dual.
* `TauCeti.SymplecticOLattice.siegelPairing_siegelComplexStructure_self`: `ψ(v, J v)` is the sum
  of the squares of the coordinates of `v`.
* `TauCeti.IntegralPELDatum.h_I_siegel_tmul_single_inl`,
  `TauCeti.IntegralPELDatum.h_I_siegel_tmul_single_inr`: for the Siegel datum, `h(√−1)` sends
  `1 ⊗ e_i` to `-(1 ⊗ f_i)` and `1 ⊗ f_i` to `1 ⊗ e_i`.

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, §1.2.1.
* J. S. Milne, *Introduction to Shimura varieties*, §6.
-/

public section

noncomputable section

open Matrix
open scoped TensorProduct

namespace TauCeti

variable {ι : Type*}

namespace SymplecticOLattice

variable (ι) in
/-- The integer points of `ℚ^{ι ⊕ ι}`, as a module over the integer order of `ℚ`. -/
private def siegelSubmodule : Submodule StarOrder.int (ι ⊕ ι → ℚ) where
  carrier := {v | ∀ k, v k ∈ StarOrder.int}
  add_mem' hv hw k := add_mem (hv k) (hw k)
  zero_mem' _ := zero_mem _
  smul_mem' a _ hv k := mul_mem a.property (hv k)

/-- Over `ℤ`, the integer points are the `ℤ`-span of the standard basis. -/
private theorem restrictScalars_siegelSubmodule [Finite ι] :
    (siegelSubmodule ι).restrictScalars ℤ =
      Submodule.span ℤ (Set.range (Pi.basisFun ℚ (ι ⊕ ι))) := by
  ext v
  rw [Module.Basis.mem_span_iff_repr_mem]
  simp [siegelSubmodule, StarOrder.mem_int]

variable [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- The standard alternating form on `ℚ^{ι ⊕ ι}`, with Gram matrix `Matrix.J ι ℚ`. -/
def siegelPairing : LinearMap.BilinForm ℚ (ι ⊕ ι → ℚ) :=
  (Matrix.J ι ℚ).toBilin'

theorem siegelPairing_apply (v w : ι ⊕ ι → ℚ) :
    siegelPairing ι v w = ∑ i, (v (.inr i) * w (.inl i) - v (.inl i) * w (.inr i)) :=
  Matrix.toBilin'_J_apply v w

/-- `ψ(e_i, f_i) = -1`. -/
theorem siegelPairing_single_inl_single_inr (i : ι) :
    siegelPairing ι (Pi.single (.inl i) 1) (Pi.single (.inr i) 1) = -1 := by
  simp [siegelPairing_apply, Pi.single_apply]

variable (ι) in
/-- The **Siegel lattice**: the integer points of `ℚ^{ι ⊕ ι}`, with the alternating pairing of
Gram matrix `Matrix.J ι ℚ`, as a symplectic lattice over the integer order of `ℚ`. -/
def siegel : SymplecticOLattice StarOrder.int (ι ⊕ ι → ℚ) where
  toSubmodule := siegelSubmodule ι
  isFullLattice := restrictScalars_siegelSubmodule (ι := ι) ▸
    Submodule.isFullLattice_span (Set.finite_range _) (Pi.basisFun ℚ _).span_eq
  pairing := siegelPairing ι
  isAlt := Matrix.isAlt_toBilin'_J ι ℚ
  nondegenerate := Matrix.nondegenerate_toBilin'_J ι ℚ
  integral v hv w hw := by
    obtain ⟨m, hm⟩ := StarOrder.mem_int.mp <| show siegelPairing ι v w ∈ StarOrder.int by
      rw [siegelPairing_apply]
      exact sum_mem fun i _ ↦ sub_mem (mul_mem (hv _) (hw _)) (mul_mem (hv _) (hw _))
    exact Submodule.mem_one.mpr ⟨m, by simpa using hm⟩
  adjoint a v w := by
    have ha : ((star a : StarOrder.int) : ℚ) = a := by rw [StarMemClass.coe_star, star_trivial]
    simp only [siegelPairing_apply, Pi.smul_apply, setLike_smul_def StarOrder.int, ha, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
theorem mem_siegel {v : ι ⊕ ι → ℚ} : v ∈ (siegel ι).toSubmodule ↔ ∀ k, v k ∈ StarOrder.int :=
  Iff.rfl

@[simp]
theorem pairing_siegel : (siegel ι).pairing = siegelPairing ι :=
  (rfl)

/-- The standard basis vectors lie in the Siegel lattice. -/
theorem single_one_mem_lattice_siegel (k : ι ⊕ ι) : Pi.single k (1 : ℚ) ∈ (siegel ι).lattice := by
  rw [mem_lattice, mem_siegel]
  intro k'
  rw [Pi.single_apply]
  split_ifs
  exacts [one_mem _, zero_mem _]

/-- **The Siegel lattice is self-dual.** -/
@[simp]
theorem dual_siegel : (siegel ι).dual = (siegel ι).toSubmodule := by
  refine le_antisymm (fun v hv ↦ ?_) (siegel ι).le_dual
  rw [SymplecticOLattice.mem_dual] at hv
  have hint (k) : siegelPairing ι v (Pi.single k 1) ∈ StarOrder.int := by
    obtain ⟨m, hm⟩ :=
      Submodule.mem_one.mp (hv _ ((siegel ι).mem_lattice.mp (single_one_mem_lattice_siegel k)))
    exact StarOrder.mem_int.mpr ⟨m, by simpa using hm⟩
  intro k
  rcases k with i | i
  · simpa [siegelPairing_apply, Pi.single_apply] using neg_mem (hint (.inr i))
  · simpa [siegelPairing_apply, Pi.single_apply] using hint (.inl i)

/-- **The Siegel lattice has dual index one.** -/
@[simp]
theorem dualIndex_siegel : (siegel ι).dualIndex = 1 :=
  (siegel ι).dualIndex_eq_one_iff.mpr dual_siegel

/-! ### The complex structure -/

variable (ι) in
/-- The complex structure `J = -Matrix.J ι ℚ` on `ℚ^{ι ⊕ ι}`: `J e_i = -f_i` and `J f_i = e_i`. -/
def siegelComplexStructure : (ι ⊕ ι → ℚ) →ₗ[ℚ] ι ⊕ ι → ℚ :=
  Matrix.toLin' (-Matrix.J ι ℚ)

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

namespace IntegralPELDatum

open SymplecticOLattice

variable [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- The **principal Siegel datum** of genus `|ι|`: the Siegel lattice, over the integer order of
`ℚ` with the identity involution, with the complex structure `J e_i = -f_i`, `J f_i = e_i`. -/
def siegel : IntegralPELDatum (siegel ι) :=
  ofRatComplexStructure (fun x hx ↦ by simpa [Algebra.trace_self_apply] using mul_self_pos.2 hx)
    (siegelComplexStructure ι) siegelComplexStructure_siegelComplexStructure
    (fun a v ↦ by simp only [setLike_smul_def StarOrder.int, map_smul])
    siegelPairing_siegelComplexStructure_siegelComplexStructure
    fun _ hv ↦ siegelPairing_siegelComplexStructure_self_pos hv

/-- The complex structure of the Siegel datum is the real extension of `-Matrix.J ι ℚ`. -/
theorem baseChangeEquiv_J_siegel (x : ℝ ⊗[ℤ] (SymplecticOLattice.siegel ι).lattice) :
    (SymplecticOLattice.siegel ι).baseChangeEquiv ℝ ((siegel ι).J x) =
      (siegelComplexStructure ι).baseChange ℝ ((SymplecticOLattice.siegel ι).baseChangeEquiv ℝ x) :=
  baseChangeEquiv_J_ofRatComplexStructure ..

/-- For the Siegel datum, `h(√−1) e_i = -f_i`. -/
@[simp]
theorem h_I_siegel_tmul_single_inl (i : ι) :
    (siegel ι).h Complex.I (1 ⊗ₜ ⟨Pi.single (.inl i) 1, single_one_mem_lattice_siegel _⟩) =
      -(1 ⊗ₜ ⟨Pi.single (.inr i) 1, single_one_mem_lattice_siegel _⟩) := by
  refine ((SymplecticOLattice.siegel ι).baseChangeEquiv ℝ).injective ?_
  rw [← J_apply, baseChangeEquiv_J_siegel, baseChangeEquiv_tmul, LinearMap.baseChange_tmul,
    siegelComplexStructure_single_inl, map_neg, baseChangeEquiv_tmul, TensorProduct.tmul_neg]

/-- For the Siegel datum, `h(√−1) f_i = e_i`. -/
@[simp]
theorem h_I_siegel_tmul_single_inr (i : ι) :
    (siegel ι).h Complex.I (1 ⊗ₜ ⟨Pi.single (.inr i) 1, single_one_mem_lattice_siegel _⟩) =
      1 ⊗ₜ ⟨Pi.single (.inl i) 1, single_one_mem_lattice_siegel _⟩ := by
  refine ((SymplecticOLattice.siegel ι).baseChangeEquiv ℝ).injective ?_
  rw [← J_apply, baseChangeEquiv_J_siegel, baseChangeEquiv_tmul, LinearMap.baseChange_tmul,
    siegelComplexStructure_single_inr, baseChangeEquiv_tmul]

end IntegralPELDatum

end TauCeti
