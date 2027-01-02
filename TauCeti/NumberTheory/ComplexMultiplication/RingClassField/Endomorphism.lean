/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ComplexMultiplication.RingClassField.CMPoint
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Descent
public import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass

/-!
# Endomorphisms over the Hilbert class field

For an imaginary quadratic field `K ⊆ ℂ` with canonical CM point `τ_D`, every elliptic curve
with invariant `j(τ_D)` over a field containing `K` has all its complex endomorphisms defined
over that field. In particular this holds for Mathlib's model with that invariant over
`K(j(τ_D))`, the embedded Hilbert class field.

The multiplier order of its complex period lattice is the image of `𝓞 K`. Each multiplier
therefore lies in the field of definition and descends by the differential-scalar criterion.
This supplies algebraic endomorphisms over a number field for the multiplication maps on
`ℤ τ_D + ℤ`, so their arithmetic can be studied by reduction at finite primes. Both exceptional
unit groups, at discriminants `-3` and `-4`, are included.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, §II.2,
  Proposition 2.2.
* D. A. Cox, *Primes of the Form x² + ny²*, 2nd ed., §11.
-/

public noncomputable section

open scoped IntermediateField
open NumberField TauCeti.Isogeny WeierstrassCurve.Affine
open TauCeti.BinaryQuadraticForm

namespace TauCeti.ClassFieldTheory

variable {K : IntermediateField ℚ ℂ} [NumberField K] [IsTotallyComplex K]

/-- Every complex endomorphism of a model of the maximal-order CM invariant descends to
its field of definition, provided that field contains the imaginary quadratic field. -/
theorem map_endomorphism_surjective_of_j_eq_cmPoint (hK : Module.finrank ℚ K = 2)
    (F : IntermediateField K ℂ) (W : WeierstrassCurve F) [W.IsElliptic]
    (hj : (W⁄ℂ).j = ModularForm.j (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK))) :
    Function.Surjective (fun f : Hom W.toAffine W.toAffine ↦ f.map (algebraMap F ℂ)) := by
  let τ := cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)
  have horder : (W⁄ℂ).periodLattice.leftOrder = τ.periodPair.lattice.leftOrder := by
    rw [← τ.periodPair.periodLattice_weierstrassCurve]
    apply WeierstrassCurve.leftOrder_periodLattice_eq_of_j_eq
    exact hj.trans τ.weierstrassCurve_j_periodPair.symm
  apply W.map_endomorphism_surjective_iff.mpr
  intro α
  have hα : (α : ℂ) ∈ τ.periodPair.lattice.leftOrder := horder ▸ α.property
  have h1 : (1 : ℂ) ∈ τ.periodPair.lattice := by
    rw [PeriodPair.mem_lattice]
    exact ⟨0, 1, by simp⟩
  have hmem : (α : ℂ) ∈ τ.periodPair.lattice := by
    simpa only [mul_one] using (Submodule.mem_leftOrder_iff.mp hα) 1 h1
  obtain ⟨s, t, hst⟩ := PeriodPair.mem_lattice.mp hmem
  obtain ⟨x, hx⟩ := (exists_map_ringOfIntegers_eq_iff hK
    (IsTotallyComplex.discr_lt_zero hK) K.val.toRingHom α).mpr
      ⟨s, t, by simpa only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂,
        mul_one, add_comm] using hst⟩
  exact ⟨algebraMap K F (x : K),
    (IsScalarTower.algebraMap_apply K F ℂ (x : K)).symm.trans hx⟩

/-- Mathlib's model with invariant `j(τ_D)` over the image of the Hilbert class field has all
of its complex endomorphisms defined over that number field, for every embedding of `H_K`. -/
theorem map_endomorphism_ofJ_cmPoint_surjective (hK : Module.finrank ℚ K = 2)
    (e : hilbertClassField K →ₐ[K] ℂ) :
    let j := ModularForm.j (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK))
    let W := WeierstrassCurve.ofJ (⟨j, by
      rw [← adjoin_j_cmPoint_eq_hilbertClassField_fieldRange hK e]
      exact IntermediateField.mem_adjoin_simple_self K j⟩ : e.fieldRange)
    Function.Surjective
      (fun f : Hom W.toAffine W.toAffine ↦ f.map (algebraMap e.fieldRange ℂ)) := by
  dsimp only
  apply map_endomorphism_surjective_of_j_eq_cmPoint hK
  rw [WeierstrassCurve.baseChange_j, WeierstrassCurve.ofJ_j]
  rfl -- The algebra map from the embedded field is its inclusion in `ℂ`.

end TauCeti.ClassFieldTheory
