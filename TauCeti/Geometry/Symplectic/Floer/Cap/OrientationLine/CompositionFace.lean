/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearHomComplex.StableSplitting
public import TauCeti.Algebra.Homology.LinearHomComplex.TensorEvaluation
public import TauCeti.Geometry.Symplectic.Floer.Cap.OrientationLine.PlaneReadout
import TauCeti.Algebra.Homology.Monoidal.Preadditive
import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# The composition face of a positive and a negative plane through the Morse complex

The comparison between the Floer complex `CF` of a closed symplectic manifold of dimension `2n` and
its Morse complex `M` composes the positive-plane map `G : CF ⟶ M` with the negative-plane map
`F : M ⟶ CF`. In the one-parameter family of plane pairs joined by a gradient segment of length
`L`, the end `L = 0` is the nodal map `𝒩`, and the end `L → ∞` is the composite `FG`: the segment
breaks at a critical point `q`, leaving a positive plane from the orbit `x` to `q` and a negative
plane from `q` to the orbit `y`. This file computes the orientation readout of that broken end, on
the orientation lines alone.

Let `o` and `o'` be the orientation lines of the orbits `x` and `y`, `λ` a line paired with `λ'`
into the complex orientation line `V` of the tangent space at the node, a line of even degree `2n`,
`U` the oriented Morse complex and `S = U∨ ⊗ V` its stable complex. The kernels of the two planes
and of the family are those of `TauCeti.Geometry.Symplectic.Floer.Cap.OrientationLine.PlaneReadout`
and `TauCeti.Geometry.Symplectic.Floer.Cap.OrientationLine.NodalReadout`:

* the positive plane, `E_G = (o ⊗ λ) ⊗ (S ⊗ V∨)`, read as an operator `o ⟶ m` into the shifted
  Morse complex `m = U ⊗ λ∨` (`TauCeti.Floer.positivePlaneOperator`);
* the negative plane, `E_F = U ⊗ (λ' ⊗ o'∨) ⊗ V∨`, read as an operator `m ⟶ o'`
  (`TauCeti.Floer.negativePlaneOperator`);
* the family, with the nodal kernel `C⁺ ⊗ C⁻ ⊗ V∨`, `C⁺ = o ⊗ λ` and `C⁻ = λ' ⊗ o'∨`, read as an
  operator `o ⟶ o'` through the negative-plane readout with input `C⁺` and the positive
  identification `o ≅ (o ⊗ λ) ⊗ λ∨` given by the coevaluation of `λ`.

At the broken end the gradient segment becomes the negative-gradient graph through `q`, oriented by
its first projection, so its orientation line is `V`; it meets the two planes in two matching
constraints instead of the single one at the node. Its orientation line is split into the stable
and the unstable parts at `q` by the stable/unstable splitting `χ_M : V ⟶ S ⊗ U`. The
**composition-face functional** (`TauCeti.Floer.fgCompositionFunctional`) inserts the coevaluation
of `V` split by `χ_M`, the split coevaluation `R[0] ⟶ (S ⊗ V∨) ⊗ U`
(`TauCeti.linearHomComplexSplitCoevaluation`), between `C⁺` and `C⁻ ⊗ V∨`, and applies the count
functionals of the two planes: the new constraint `V∨` goes to the positive plane, the nodal one to
the negative plane.

**The composition face.** Read through the family readout, the composition-face functional is
`(-1)^n` times the composite of the plane operators
(`TauCeti.Floer.rightUnitor_inv_comp_negativePlaneOperator_fgCompositionFunctional`), for `λ` of
degree `n`. With the fixed factor `(-1)^n` of the family readout, the face is the positive
composite `F ∘ G`, just as the nodal end, read with the same factor, is the identity on the
stationary fibre
(`rightUnitor_inv_comp_negativePlaneOperator_stationaryNodalFunctional_of_line`, in the namespace
`TauCeti.Floer`).

The proof reads the split coevaluation as the coevaluation of an exact pairing of `S ⊗ V∨` with
`U`: contracting `V ⊗ V∨` gives the coevaluation of the braided pairing `(U∨, U)`
(`TauCeti.linearHomComplexSplitCoevaluation_comp_whiskerRight`). So the functional is a sewing
(`CategoryTheory.ExactPairing.sewing`), and writing the positive-plane functional as an operator
`T : o ⊗ λ ⟶ U` followed by the evaluation of that pairing makes it `T` followed by the
negative-plane functional. It remains to read the positive-plane operator of such a functional: it
is `(-1)^n` times `T` precomposed with the coevaluation of `λ`
(`TauCeti.Floer.positivePlaneOperator_whiskerRight_comp`), the sign `(-1)^n` coming from the
positive bidual map `b_λ = (-1)^n j` and the rest from the zigzag identity of `λ`, through the
evaluation of the dual of `m`
(`TauCeti.whiskerLeft_bidualHom_dualDistrib_comp_linearHomComplexRightEvaluation`).

These are identities between the orientation lines alone. Realizing them on the determinant lines
of the actual Fredholm operators at the broken end, through the gluing of the planes, is a separate
matter, not treated here.

## Main definitions

* `TauCeti.Floer.fgCompositionFunctional`: the functional on the nodal kernel of the broken end of
  the family, glued from the count functionals of a positive and a negative plane.

## Main results

* `TauCeti.Floer.positivePlaneOperator_whiskerRight_comp`: the positive-plane operator of the
  functional of an operator `o ⊗ λ ⟶ U`.
* `TauCeti.Floer.rightUnitor_inv_comp_negativePlaneOperator_fgCompositionFunctional`: the readout of
  the composition-face functional is `(-1)^n` times the composite of the plane operators.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, Publ. Newton Inst. 8 (1996), on the PSS maps and their composites.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition,
  AMS Colloquium Publications 52, 2012, on the determinant lines of Fredholm operators.
* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 2.10, on exact pairings and their zigzag identities.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory CochainComplex CochainComplex.HomComplex

namespace TauCeti.Floer

universe v

variable {R : Type v} [CommRing R]

section PositiveOperator

variable {L V : CochainComplex (ModuleCat.{v} R) ℤ} [∀ p, Module.IsReflexive R (L.X p)]
  [IsIso (linearHomComplexDualTensor R L L)]
  {U O : CochainComplex (ModuleCat.{v} R) ℤ} [IsIso (linearHomComplexDualTensor R U U)]
  [IsIso (linearHomComplexRightEvaluation R V)]
  [IsIso (linearHomComplexDualDistrib R U (linearDual R L))] (n : ℤ)
  [∀ p, Module.IsReflexive R ((U ⊗ linearDual R L).X p)]

/-- **The positive-plane operator of the functional of an operator.** Let `T : o ⊗ λ ⟶ U`, and
read the positive-plane kernel `(o ⊗ λ) ⊗ (U∨ ⊗ V) ⊗ V∨` by applying `T`, contracting `V ⊗ V∨` and
taking the right evaluation of `U`. The operator `o ⟶ U ⊗ λ∨` of this functional is `(-1)^n` times
the insertion of the coevaluation of `λ`, `o ≅ o ⊗ R[0] ⟶ o ⊗ (λ ⊗ λ∨) ≅ (o ⊗ λ) ⊗ λ∨`, followed by
`T ▷ λ∨`. -/
theorem positivePlaneOperator_whiskerRight_comp (T : O ⊗ L ⟶ U) :
    positivePlaneOperator n (T ▷ ((linearDual R U ⊗ V) ⊗ linearDual R V) ≫
        U ◁ ((α_ _ V _).hom ≫ linearDual R U ◁ linearHomComplexRightEvaluation R V ≫
          (ρ_ _).hom) ≫ linearHomComplexRightEvaluation R U) =
      n.negOnePow • ((ρ_ O).inv ≫ O ◁ linearHomComplexCoevaluation R L ≫
        (α_ O L (linearDual R L)).inv ≫ T ▷ linearDual R L) := by
  rw [positivePlaneOperator_def, ← Equiv.eq_symm_apply,
    linearHomComplexTensorDualHomEquiv_symm_apply_eq_whiskerRight_comp, Iso.inv_comp_eq,
    positivePlaneReadout_hom, ← whisker_exchange_assoc, Category.assoc]
  -- Both sides begin by contracting `V ⊗ V∨`.
  congr 1
  rw [Category.assoc, whisker_exchange_assoc (W := O) (Z := linearDual R (U ⊗ linearDual R L))
    (g := ((CochainComplex.positiveBidualIso L n).hom ▷ linearDual R U ≫
      linearHomComplexDualDistrib R U (linearDual R L))), CochainComplex.positiveBidualIso_hom]
  -- The two signs `(-1)^n` cancel.
  simp only [Units.smul_def, zsmul_whiskerRight, Preadditive.zsmul_comp, whiskerLeft_zsmul,
    Preadditive.comp_zsmul, smul_smul]
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul,
    whiskerLeft_bidualHom_dualDistrib_comp_linearHomComplexRightEvaluation]
  have hz : linearHomComplexCoevaluation R L ▷ L ⊗≫ L ◁ linearHomComplexEvaluation R L =
      ⊗𝟙.hom :=
    @ExactPairing.evaluation_coevaluation'' _ _ _ L _ (exactPairingLinearHomComplex L)
  -- Move `T` past the contraction of `λ∨ ⊗ λ`; the zigzag identity of `λ` remains.
  symm
  calc
    _ = 𝟙 _ ⊗≫ (O ◁ linearHomComplexCoevaluation R L) ▷ L ▷ linearDual R U ⊗≫
          (T ▷ ((linearHomComplex R L (𝟙_ _) ⊗ L) ⊗ linearDual R U) ≫
            U ◁ (linearHomComplexEvaluation R L ▷ linearDual R U)) ⊗≫
              linearHomComplexRightEvaluation R U := by
      monoidal
    _ = 𝟙 _ ⊗≫ (O ◁ linearHomComplexCoevaluation R L) ▷ L ▷ linearDual R U ⊗≫
          ((O ⊗ L) ◁ (linearHomComplexEvaluation R L ▷ linearDual R U) ≫
            T ▷ (𝟙_ _ ⊗ linearDual R U)) ⊗≫ linearHomComplexRightEvaluation R U := by
      rw [← whisker_exchange T (linearHomComplexEvaluation R L ▷ linearDual R U)]
    _ = 𝟙 _ ⊗≫ (O ◁ (linearHomComplexCoevaluation R L ▷ L ⊗≫
          L ◁ linearHomComplexEvaluation R L)) ▷ linearDual R U ⊗≫ T ▷ linearDual R U ⊗≫
            linearHomComplexRightEvaluation R U := by
      monoidal
    _ = _ := by
      rw [hz]
      monoidal

end PositiveOperator

section Composition

variable {L L' V : CochainComplex (ModuleCat.{v} R) ℤ} (U O O' : CochainComplex (ModuleCat.{v} R) ℤ)
  [IsIso (linearHomComplexDualTensor R U U)] [IsIso (linearHomComplexDualTensor R V V)]

/-- The **composition-face functional** on the nodal kernel `(o ⊗ λ) ⊗ (λ' ⊗ o'∨) ⊗ V∨`, glued from
a count functional `G` on the positive-plane kernel `(o ⊗ λ) ⊗ (U∨ ⊗ V) ⊗ V∨` and a count
functional `F` on the negative-plane kernel `U ⊗ (λ' ⊗ o'∨) ⊗ V∨`: insert the split coevaluation
`R[0] ⟶ ((U∨ ⊗ V) ⊗ V∨) ⊗ U` of `V` between `o ⊗ λ` and the rest, and apply `G ⊗ F`. -/
noncomputable def fgCompositionFunctional
    (G : (O ⊗ L) ⊗ ((linearDual R U ⊗ V) ⊗ linearDual R V) ⟶ 𝟙_ _)
    (F : U ⊗ ((L' ⊗ linearDual R O') ⊗ linearDual R V) ⟶ 𝟙_ _) :
    (O ⊗ L) ⊗ ((L' ⊗ linearDual R O') ⊗ linearDual R V) ⟶ 𝟙_ _ :=
  (ρ_ (O ⊗ L)).inv ▷ ((L' ⊗ linearDual R O') ⊗ linearDual R V) ⊗≫
    ((O ⊗ L) ◁ linearHomComplexSplitCoevaluation U V) ▷ ((L' ⊗ linearDual R O') ⊗ linearDual R V) ⊗≫
      (G ⊗ₘ F) ≫ (λ_ _).hom

/-- The composition-face functional inserts the split coevaluation and applies `G ⊗ F`. -/
theorem fgCompositionFunctional_def
    (G : (O ⊗ L) ⊗ ((linearDual R U ⊗ V) ⊗ linearDual R V) ⟶ 𝟙_ _)
    (F : U ⊗ ((L' ⊗ linearDual R O') ⊗ linearDual R V) ⟶ 𝟙_ _) :
    fgCompositionFunctional U O O' G F =
      (ρ_ (O ⊗ L)).inv ▷ ((L' ⊗ linearDual R O') ⊗ linearDual R V) ⊗≫
        ((O ⊗ L) ◁ linearHomComplexSplitCoevaluation U V) ▷
          ((L' ⊗ linearDual R O') ⊗ linearDual R V) ⊗≫ (G ⊗ₘ F) ≫ (λ_ _).hom :=
  (rfl)

variable [IsIso (linearHomComplexDualTensor R L L)] (P : TwistedPairing L L' V)
  (hV : linearHomComplexCoevaluation R V ≫ linearHomComplexRightEvaluation R V = 𝟙 _)
  [∀ p, Module.IsReflexive R (O'.X p)] [∀ p, Module.IsReflexive R (L.X p)]
  [IsIso (linearHomComplexRightEvaluation R V)]
  [IsIso (linearHomComplexDualDistrib R U (linearDual R L))] (n : ℤ)
  [∀ p, Module.IsReflexive R ((U ⊗ linearDual R L).X p)]

/-- **The composition face is the composite of the plane operators.** Read through the
negative-plane readout with input `o ⊗ λ` and the positive identification `o ≅ (o ⊗ λ) ⊗ λ∨`, the
composition-face functional of `G` and `F` is `(-1)^n` times the positive-plane operator of `G`
followed by the negative-plane operator of `F`. With the fixed factor `(-1)^n` of the family
readout, the face is the composite itself. -/
theorem rightUnitor_inv_comp_negativePlaneOperator_fgCompositionFunctional
    (G : (O ⊗ L) ⊗ ((linearDual R U ⊗ V) ⊗ linearDual R V) ⟶ 𝟙_ _)
    (F : U ⊗ ((L' ⊗ linearDual R O') ⊗ linearDual R V) ⟶ 𝟙_ _) :
    (ρ_ O).inv ≫ O ◁ linearHomComplexCoevaluation R L ≫ (α_ O L (linearDual R L)).inv ≫
        negativePlaneOperator P hV (fgCompositionFunctional U O O' G F) =
      n.negOnePow • (positivePlaneOperator n G ≫ negativePlaneOperator P hV F) := by
  -- The contraction of the stable complex with its constraint, an isomorphism onto `U∨`.
  let c : (linearDual R U ⊗ V) ⊗ linearDual R V ⟶ linearDual R U :=
    (α_ _ V _).hom ≫ linearDual R U ◁ linearHomComplexRightEvaluation R V ≫ (ρ_ _).hom
  let := exactPairingLinearHomComplex U
  let := exactPairing_swap U (linearDual R U)
  -- The pairing of `(U∨ ⊗ V) ⊗ V∨` with `U` whose coevaluation is the split coevaluation.
  let p : ExactPairing ((linearDual R U ⊗ V) ⊗ linearDual R V) U := exactPairingCongrLeft (asIso c)
  have hη :
      η_ ((linearDual R U ⊗ V) ⊗ linearDual R V) U = linearHomComplexSplitCoevaluation U V := by
    have h : linearHomComplexSplitCoevaluation U V =
        (linearHomComplexCoevaluation R U ≫ (β_ (linearDual R U) U).inv) ≫ (asIso c).inv ▷ U := by
      rw [← linearHomComplexSplitCoevaluation_comp_whiskerRight U V hV, Category.assoc,
        ← comp_whiskerRight, asIso_inv, IsIso.hom_inv_id, id_whiskerRight, Category.comp_id]
    rw [exactPairingCongrLeft_coevaluation, exactPairing_swap_coevaluation, h]
    rfl
  -- Write `G` as the functional of an operator `T : o ⊗ λ ⟶ U`; the face is then a sewing.
  obtain ⟨T, rfl⟩ := ExactPairing.exists_eq_whiskerRight_comp_evaluation
    (X := U) (Y := (linearDual R U ⊗ V) ⊗ linearDual R V) G
  have hfg : fgCompositionFunctional U O O'
        (T ▷ _ ≫ ε_ ((linearDual R U ⊗ V) ⊗ linearDual R V) U) F =
      ExactPairing.sewing (T ▷ _ ≫ ε_ ((linearDual R U ⊗ V) ⊗ linearDual R V) U) F := by
    rw [fgCompositionFunctional_def, ExactPairing.sewing_def, hη]
    monoidal
  rw [hfg, ExactPairing.sewing_whiskerRight_comp_evaluation,
    negativePlaneOperator_whiskerRight_comp, exactPairingCongrLeft_evaluation,
    exactPairing_swap_evaluation_eq_linearHomComplexRightEvaluation, asIso_hom,
    positivePlaneOperator_whiskerRight_comp, Linear.units_smul_comp, smul_smul,
    Int.units_mul_self, one_smul]
  simp only [Category.assoc]

end Composition

end TauCeti.Floer
