/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.GluedLattice
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice.Basic
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Grade projections on a glued lattice

When a framed Hermitian space spans a glued lattice, its finite adelic lattice at the identity
is preserved by projection onto each grade. In the odd case the last definite vector and the
middle string vector are both of grade zero, so the gluing preserves the grading.

The result corresponds to `New.Grading.SpansLattice.isGraded` in
`grh/src/New/UpperBound/Seesaw/StandardLines.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`).
-/

public section

open IsDedekindDomain Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} {V : FramedHermitianSpace E s}
  {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ} {N c : E}
  {Y : V.gram.Grading (X ⊕ Unit) m N c}
  {u : unitary 𝔸ᶠ[E]} {a π : 𝔸ᶠ[E]ˣ}

/-- In a framed Hermitian space over a CM number field that spans the glued lattice, the
projection onto any grade sends the finite adelic lattice at the identity into itself. -/
theorem SpansGluedLattice.mapsTo_indicator_finiteLattice_one
    (hV : V.SpansGluedLattice Y u a π) (p : ℤ) :
    Set.MapsTo (fun v ↦ (Y.grade ⁻¹' {p}).indicator v)
      (V.finiteLattice 1 : Set (ι → 𝔸ᶠ[E])) (V.finiteLattice 1) := by
  let B := gradedGluedBasis X m u a π
  have hB : IsUnit B.det := (isUnit_iff_isUnit_det B).mp (isUnit_gradedGluedBasis u a π)
  have hmem (v : ι → 𝔸ᶠ[E]) :
      v ∈ V.finiteLattice 1 ↔ ∀ i, (B⁻¹ *ᵥ (v ∘ Y.indexEquiv.symm)) i ∈
        FiniteAdeleRing.integralAdeles (𝓞 E) E := by
    rw [V.mem_finiteLattice_iff]
    simpa only [OneMemClass.coe_one, mul_one] using
      hV.forall_inv_frame_snd_mulVec_mem_integralAdeles_iff (vec := v)
  intro v hv
  have hint := (hmem v).mp hv
  apply (hmem _).mpr
  let S := gradedGrade (X ⊕ Unit) m ⁻¹' ({p} : Set ℤ)
  have hpreimage : (Y.indexEquiv.symm : _ → ι) ⁻¹' (Y.grade ⁻¹' {p}) = S := by
    ext i
    simp only [S, Set.mem_preimage, Grading.grade_def, Function.comp_apply, Equiv.apply_symm_apply]
  have hreindex : ((Y.grade ⁻¹' {p}).indicator v) ∘ Y.indexEquiv.symm =
      S.indicator (v ∘ Y.indexEquiv.symm) := by
    funext i
    simpa only [Function.comp_apply, hpreimage] using
      (Set.indicator_comp_right Y.indexEquiv.symm (s := Y.grade ⁻¹' {p}) (g := v) (x := i)).symm
  let w := B⁻¹ *ᵥ (v ∘ Y.indexEquiv.symm)
  have hw : B *ᵥ w = v ∘ Y.indexEquiv.symm := mulVec_nonsing_inv_mulVec hB _
  have hproj : B *ᵥ S.indicator w = S.indicator (v ∘ Y.indexEquiv.symm) :=
    (gradedGluedBasis_mulVec_indicator u a π p w).trans (congrArg (S.indicator) hw)
  intro i
  rw [hreindex, ← hproj, nonsing_inv_mulVec_mulVec hB]
  by_cases hi : i ∈ S
  · rw [Set.indicator_of_mem hi]
    exact hint i
  · rw [Set.indicator_of_notMem hi]
    exact zero_mem _

end TauCeti.FramedHermitianSpace
