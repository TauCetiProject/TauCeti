/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.PiDegree
public import TauCeti.Algebra.Homology.SquareZero.Graded
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Differential

/-!
# Mod-two Floer cohomology in the cochain grading

Let `H` be a time-dependent Hamiltonian on a symplectic vector space `(V, ω)` of dimension `2n`, let
`J` be a family of almost complex structures, and let `B` be a set containing finitely many
one-periodic orbits of `H`. The pair-of-pants product
(`TauCeti.SymplecticForm.pairOfPantsProduct`) and the unit chain
(`TauCeti.SymplecticForm.pssUnitChain`) consist of chains `a` on these orbits, on which the Floer
differential acts by `∂a = M *ᵥ a`, for the matrix `M = TauCeti.SymplecticForm.floerMatrix`. This
differential goes from the orbit at the positive end of a trajectory to the orbit at its negative
end, and lowers the degree `TauCeti.SymplecticForm.floerDegree` by one.

This file defines the cohomology of these chains, graded so that the product has degree zero:

* `TauCeti.SymplecticForm.floerCochainGrading`: the chains of cochain degree `i`, which are those
  supported on the orbits of degree `n - i`. The differential raises the cochain degree by one
  (`TauCeti.SymplecticForm.floerMatrix_mulVec_mem_floerCochainGrading`).
* `TauCeti.SymplecticForm.floerCohomology`: the cocycles of cochain degree `i` modulo the
  coboundaries of chains of cochain degree `i - 1`. It is the degree-wise cohomology
  `LinearMap.cohomology` of the differential, so that the results on products of
  `TauCeti.Algebra.Homology.SquareZero.Graded` apply to it.

The complex `TauCeti.SymplecticForm.floerComplex` reads the same matrix by rows,
`∂x = ∑ y, M x y • y`, so its differential is the transpose of the one used here.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.2, on the Floer complex.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  products on Floer cohomology.
-/

public section

noncomputable section

open Function Matrix

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {B : Set V}
  {hH : ContDiff ℝ 2 (uncurry H)} {i : ℤ} {a : ω.periodicOrbitsIn H B → ZMod 2}

variable (B) in
/-- **The chains of cochain degree `i`** on the one-periodic orbits in `B`: those supported on the
orbits of degree `n - i`, where `n` is half the dimension of `V`. -/
def floerCochainGrading (hH : ContDiff ℝ 2 (uncurry H)) (i : ℤ) :
    Submodule (ZMod 2) (ω.periodicOrbitsIn H B → ZMod 2) :=
  piDegreePiece (ZMod 2) (fun _ ↦ ZMod 2)
    (fun x ↦ ((Module.finrank ℝ V / 2 : ℕ) : ℤ) - floerDegree hH x) i

/-- A chain has cochain degree `i` exactly when every orbit at which it does not vanish has degree
`n - i`. -/
theorem mem_floerCochainGrading : a ∈ floerCochainGrading B hH i ↔
    ∀ x, a x ≠ 0 → floerDegree hH x + i = (Module.finrank ℝ V / 2 : ℕ) := by
  rw [floerCochainGrading, mem_piDegreePiece_iff]
  exact forall_congr' fun _ ↦ not_imp_comm.trans (imp_congr_right fun _ ↦ by omega)

/-- An orbit `x`, as a chain, has cochain degree `i` exactly when its degree is `n - i`. -/
@[simp]
theorem single_one_mem_floerCochainGrading_iff [DecidableEq (ω.periodicOrbitsIn H B)]
    {x : ω.periodicOrbitsIn H B} : Pi.single x 1 ∈ floerCochainGrading B hH i ↔
      floerDegree hH x + i = (Module.finrank ℝ V / 2 : ℕ) := by
  refine mem_floerCochainGrading.trans ⟨fun h ↦ h x (by simp), fun h y hy ↦ ?_⟩
  obtain rfl : y = x := by_contra fun hne ↦ hy (Pi.single_eq_of_ne hne 1)
  exact h

variable [Fintype (ω.periodicOrbitsIn H B)]

/-- **The Floer differential raises the cochain degree by one.** -/
theorem floerMatrix_mulVec_mem_floerCochainGrading (ha : a ∈ floerCochainGrading B hH i) :
    ω.floerMatrix J B hH *ᵥ a ∈ floerCochainGrading B hH (i + 1) := by
  rw [mem_floerCochainGrading] at ha ⊢
  intro x hx
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have h₁ := floerDegree_eq_add_one_of_floerMatrix_ne_zero (left_ne_zero_of_mul hy)
  have h₂ := ha y (right_ne_zero_of_mul hy)
  omega

variable (J B) in
/-- **Mod-two Floer cohomology** in cochain degree `i`: the chains `a` on the one-periodic orbits in
`B` of cochain degree `i` with `M *ᵥ a = 0`, for the Floer matrix `M`, modulo the chains `M *ᵥ c`
with `c` of cochain degree `i - 1`. It is meaningful if `M` squares to zero, as it does for regular
data that satisfy an a priori bound (`TauCeti.SymplecticForm.floerMatrix_mul_self_eq_zero`). The
definition is reducible, so that the results on `LinearMap.cohomology` apply to it. -/
abbrev floerCohomology (hH : ContDiff ℝ 2 (uncurry H)) (i : ℤ) : Type _ :=
  (ω.floerMatrix J B hH).mulVecLin.cohomology (floerCochainGrading B hH) i

/-- The Floer coboundaries are cocycles, if the Floer matrix squares to zero. -/
theorem coboundaries_floerMatrix_le_cocycles
    (hDD : ω.floerMatrix J B hH * ω.floerMatrix J B hH = 0) :
    (ω.floerMatrix J B hH).mulVecLin.coboundaries (floerCochainGrading B hH) i ≤
      (ω.floerMatrix J B hH).mulVecLin.cocycles (floerCochainGrading B hH) i :=
  LinearMap.coboundaries_le_cocycles
    (fun a _ ↦ by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hDD, zero_mulVec])
    fun _ ha ↦ sub_add_cancel i 1 ▸ floerMatrix_mulVec_mem_floerCochainGrading ha

/-- If the Floer matrix vanishes, the class of a cocycle in Floer cohomology is zero exactly when
the cocycle is zero. -/
theorem floerCohomology_mk_eq_zero_iff_of_floerMatrix_eq_zero (h0 : ω.floerMatrix J B hH = 0)
    {a : (ω.floerMatrix J B hH).mulVecLin.cocycles (floerCochainGrading B hH) i} :
    (Submodule.Quotient.mk a : ω.floerCohomology J B hH i) = 0 ↔ a = 0 := by
  rw [LinearMap.cohomology_mk_eq_zero_iff, LinearMap.mem_coboundaries_iff]
  refine ⟨fun ⟨c, _, hc⟩ ↦ Subtype.ext ?_, fun h ↦ ⟨0, zero_mem _, by simp [h]⟩⟩
  rw [← hc, h0, mulVecLin_zero, LinearMap.zero_apply, ZeroMemClass.coe_zero]

end TauCeti.SymplecticForm
