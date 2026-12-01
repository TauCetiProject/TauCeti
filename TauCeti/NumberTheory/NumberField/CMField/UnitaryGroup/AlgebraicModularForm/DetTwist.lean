/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.DetTwist

/-!
# Integral Weyl evaluations at finite adelic points

For the standard Hermitian space over a CM field, a matrix of rational columns in the lattice
of a finite adelic point gives integral Weyl evaluations in the coordinates at that point.
The determinant correction works for both signs of the weight: CM conjugation inverts the
unitary determinant and preserves integral adeles. Thus one rational frame serves at all
finite places, including pairs of split places.
-/

public section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped MatrixGroups NumberField.AdeleRing

namespace TauCeti.DualWeylModule

/-- In the standard Hermitian space, rational columns in the lattice at `g` give
integral determinant-corrected Weyl coefficients after applying the inverse Schur action at `g`.
The test array is over the ring of integers; neither it nor the matrix of columns needs to be
invertible for the integrality assertion. -/
theorem schurRep_inv_mulVec_detTwistEvalVector_mem_integralAdeles
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {N n : ℕ} (μ : YoungDiagram)
    [DecidableEq (BoundedSSYT N μ)] (e : ℤ) (hμ : μ.colLen 0 ≤ n)
    (g : finiteAdelicUnitaryGroup E (Fin N)) {Y : Matrix (Fin N) (Fin N) E}
    (hY : ∀ j, (algebraMap E 𝔸ᶠ[E] ∘ Y.col j) ∈
      (FramedHermitianSpace.standard E (Fin N)).finiteLattice g)
    (Z : Matrix (Fin N) (Fin n) (𝓞 E)) (T : BoundedSSYT N μ) :
    ((schurRep μ e (g : GL (Fin N) 𝔸ᶠ[E])⁻¹ : Matrix _ _ 𝔸ᶠ[E]) *ᵥ
      (algebraMap E 𝔸ᶠ[E] ∘ detTwistEvalVector μ e hμ Y (Z.map (algebraMap (𝓞 E) E)))) T ∈
        FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  let f := algebraMap E 𝔸ᶠ[E]
  rw [← detTwistEvalVector_map μ f e hμ Y _ (algebraMap_star_comm Y.det)]
  have hg := det_of_mem_unitary (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp g.property)
  refine schurRep_inv_mulVec_detTwistEvalVector_mem μ _ (fun _ ↦
    star_mem_integralAdeles_iff.mpr) e hμ _ hg ?_ ?_ T
  · intro i j
    have h := ((FramedHermitianSpace.standard E (Fin N)).mem_finiteLattice_iff g _).mp (hY j) i
    simpa only [FramedHermitianSpace.frame_standard, Prod.snd_one, one_mul, mulVec,
      dotProduct, Function.comp_apply, Matrix.col_apply, Matrix.mul_apply, Matrix.map_apply, f]
      using h
  · intro i j
    exact (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff _).2 ⟨Z i j, rfl⟩

end TauCeti.DualWeylModule
