/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearHomComplex.Dimension
public import TauCeti.CategoryTheory.Monoidal.Rigid.Untwist
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate

/-!
# The vector readouts of the plane kernels

The PSS maps between the Morse complex of a closed symplectic manifold of dimension `2n` and its
Floer complex count planes with one marked point. The negative-plane map `F : M ⟶ CF` and the
positive-plane map `G : CF ⟶ M` are oriented through their raw external kernels

`E_F = U ⊗ C⁻ ⊗ V∨` and `E_G = C⁺ ⊗ S ⊗ V∨`,

where `U` is the oriented Morse complex before its degree shift, `o` the orientation line of a
capped orbit, `λ` a fixed line of degree `n`, `C⁺ = o ⊗ λ` and `C⁻ = λ' ⊗ o∨` the cap lines of
`TauCeti.Geometry.Symplectic.Floer.Cap.OrientationLine.Basic`, `V` the complex orientation line of
the tangent space at the marked point, a line of even degree `2n`, and `S = U∨ ⊗ V` the stable
complex of `TauCeti.Algebra.Homology.LinearHomComplex.StableSplitting`. The shifted Morse complex is
`m = U ⊗ λ∨`. A count on such a kernel is a functional, and it becomes an ordinary operator only
after the kernel has been identified with the input-first kernel `m ⊗ o∨` of an operator `m ⟶ o`,
or `o ⊗ m∨` of an operator `o ⟶ m`. This file constructs these two identifications, the **vector
readouts**, as isomorphisms of complexes of modules, so that they commute with the differentials,
and computes the coefficient of the resulting operators.

**The negative-plane readout.** Let `P` be a pairing of `λ` and `λ'` twisted by `V`, with evaluation
`λ' ⊗ λ ⟶ V`, as in the cap pairing. When `V` has dimension one, as a line of even degree does
(`TauCeti.linearHomComplexCoevaluation_comp_linearHomComplexRightEvaluation_of_even`), `P` untwists
into an exact pairing of `λ` and `λ' ⊗ V∨` (`TauCeti.TwistedPairing.untwist`), and comparing the two
right duals of `λ` gives the line readout `λ' ⊗ V∨ ≅ λ∨`
(`TauCeti.Floer.negativePlaneLineReadout`). It is characterized by its pairing with `λ`
(`TauCeti.Floer.eq_negativePlaneLineReadout_hom`): the form it assigns to `e' ⊗ ψ` takes the value
`(-1)^(c w) ψ(P(e' ⊗ x))` at `x`, for `e'` and `ψ` of degrees `c` and `w`
(`TauCeti.Floer.linearHomComplexEvaluation_negativePlaneLineReadout_hom_f_apply`), so `ψ(P(e' ⊗ x))`
when `ψ` has even degree. In particular, when `P(e' ⊗ e) = v` for positive basis vectors `e'`, `e`
and `v`, it sends `e' ⊗ v*` to the dual basis vector `e*`: it is positive. Moving `o∨` past the
even line `V∨` and applying it gives the readout `E_F ≅ m ⊗ o∨`
(`TauCeti.Floer.negativePlaneReadout`), which sends `u ⊗ (e' ⊗ φ) ⊗ ψ` to `(u ⊗ ξ) ⊗ φ` for `ξ` the
form read off `e' ⊗ ψ` (`TauCeti.Floer.negativePlaneReadout_hom_f_apply`).

**The positive-plane readout.** The positive-plane kernel is contracted by the even evaluation
`V ⊗ V∨ ⟶ R[0]` of the line `V`, the right evaluation, which is invertible for a line of even
degree (`TauCeti.isIso_linearHomComplexRightEvaluation_of_even`). The remaining factor `λ ⊗ U∨` is
identified with the dual `m∨ = (U ⊗ λ∨)∨` through the positive bidual map
`b_λ = (-1)^n j : λ ⟶ λ∨∨` (`TauCeti.Floer.positiveBidualIso`), which sends `e` in the degree `-n`
of `λ` to the unsigned evaluation `ξ ↦ ξ(e)`, and the comparison `λ∨∨ ⊗ U∨ ⟶ (U ⊗ λ∨)∨`,
`(g ⊗ f)(u ⊗ ξ) = f(u) g(ξ)`, which carries no sign (`TauCeti.linearHomComplexDualDistrib`). This
is the readout `E_G ≅ o ⊗ m∨` (`TauCeti.Floer.positivePlaneReadout`): it sends
`(x ⊗ e) ⊗ (f ⊗ y) ⊗ ψ` to `(-1)^r ψ(y)` times `x ⊗ (b_λ e ⊗ f)`, for `y` of degree `r`
(`TauCeti.Floer.positivePlaneReadout_hom_f_apply`), so with coefficient `ψ(y)` on the even line.

**The operator coefficients.** A degree-zero count functional on `E_F` or `E_G`, transported along
the readout, is read as an operator `m ⟶ o` (`TauCeti.Floer.negativePlaneOperator`) or `o ⟶ m`
(`TauCeti.Floer.positivePlaneOperator`) by `TauCeti.linearHomComplexTensorDualHomEquiv`. On the
positive bases its coefficient is `(-1)^p` times the value of the count, where `p` is the cochain
degree of the input (`TauCeti.Floer.linearDualXEquiv_negativePlaneOperator_f_apply` and
`TauCeti.Floer.linearDualXEquiv_positivePlaneOperator_f_apply`). For `F` the output `o` has
homological degree `μ`, so the coefficient is `(-1)^μ`; for `G` the output generator `u_q ⊗ e*` of
`m` has homological degree `ind(q) - n`, so the coefficient is `(-1)^(ind(q) - n)`.

## Main definitions

* `TauCeti.Floer.negativePlaneLineReadout`: the line readout `λ' ⊗ V∨ ≅ λ∨`.
* `TauCeti.Floer.negativePlaneReadout` and `TauCeti.Floer.positivePlaneReadout`: the vector
  readouts `E_F ≅ m ⊗ o∨` and `E_G ≅ o ⊗ m∨`.
* `TauCeti.Floer.positiveBidualIso`: the positive bidual map `λ ≅ λ∨∨`.
* `TauCeti.Floer.negativePlaneOperator` and `TauCeti.Floer.positivePlaneOperator`: the operators
  `m ⟶ o` and `o ⟶ m` of count functionals on `E_F` and `E_G`.

## Main results

* `TauCeti.Floer.linearHomComplexEvaluation_negativePlaneLineReadout_hom_f_apply_of_even`: the
  line readout is positive.
* `TauCeti.Floer.negativePlaneReadout_hom_f_apply` and
  `TauCeti.Floer.positivePlaneReadout_hom_f_apply`: the vector readouts on pure tensors.
* `TauCeti.Floer.linearDualXEquiv_negativePlaneOperator_f_apply` and
  `TauCeti.Floer.linearDualXEquiv_positivePlaneOperator_f_apply`: the operator coefficients
  `(-1)^p` of count functionals.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, Publ. Newton Inst. 8 (1996), on the PSS maps.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition,
  AMS Colloquium Publications 52, 2012, on the determinant lines of Fredholm operators.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory CochainComplex CochainComplex.HomComplex
open scoped TensorProduct

namespace TauCeti.Floer

universe v

variable {R : Type v} [CommRing R]

section Negative

variable {L L' V : CochainComplex (ModuleCat.{v} R) ℤ} (P : TwistedPairing L L' V)
  [IsIso (linearHomComplexDualTensor R L L)] [IsIso (linearHomComplexDualTensor R V V)]
  (hV : linearHomComplexCoevaluation R V ≫ linearHomComplexRightEvaluation R V = 𝟙 _)

include hV in
/-- The dimension-one condition on `V` in the form required to untwist a pairing. -/
private theorem coevaluation_comp_braiding_comp_evaluation :
    @ExactPairing.coevaluation _ _ _ V (linearDual R V) (exactPairingLinearHomComplex V) ≫
        (β_ V (linearDual R V)).hom ≫
          @ExactPairing.evaluation _ _ _ V (linearDual R V) (exactPairingLinearHomComplex V) =
      𝟙 _ := by
  rw [linearHomComplexRightEvaluation_def,
    ← exactPairing_coevaluation_eq_linearHomComplexCoevaluation,
    ← exactPairing_evaluation_eq_linearHomComplexEvaluation] at hV
  exact hV

/-- The **negative-plane line readout** `λ' ⊗ V∨ ≅ λ∨`: for a pairing `P` of `λ` and `λ'` twisted
by a line `V` of dimension one, the comparison of the right dual `λ' ⊗ V∨` of `λ` given by the
untwisted pairing (`TauCeti.TwistedPairing.untwist`) with the dual complex `λ∨`. -/
noncomputable def negativePlaneLineReadout : L' ⊗ linearDual R V ≅ linearDual R L :=
  rightDualIso (@TwistedPairing.untwist _ _ _ _ _ _ _ P (linearDual R V)
    (exactPairingLinearHomComplex V) (coevaluation_comp_braiding_comp_evaluation hV))
    (exactPairingLinearHomComplex L)

/-- The negative-plane line readout followed by the evaluation of `λ` is the evaluation of the
untwisted pairing: interchange `λ'` and `V∨`, evaluate `P` and evaluate `V∨ ⊗ V`. -/
@[reassoc]
theorem negativePlaneLineReadout_hom_whiskerRight_comp_linearHomComplexEvaluation :
    (negativePlaneLineReadout P hV).hom ▷ L ≫ linearHomComplexEvaluation R L =
      (β_ L' (linearDual R V)).hom ▷ L ≫ (α_ (linearDual R V) L' L).hom ≫
        linearDual R V ◁ P.evaluation ≫ linearHomComplexEvaluation R V :=
  (ExactPairing.rightDualIso_hom_whiskerRight_evaluation _ _).trans <| by
    rw [TwistedPairing.untwist_evaluation]
    rfl

/-- **The negative-plane line readout is characterized by its pairing with `λ`.** A morphism
`g : λ' ⊗ V∨ ⟶ λ∨` is the negative-plane line readout as soon as `g` followed by the evaluation of
`λ` is the evaluation of the untwisted pairing. -/
theorem eq_negativePlaneLineReadout_hom {g : L' ⊗ linearDual R V ⟶ linearDual R L}
    (hg : g ▷ L ≫ linearHomComplexEvaluation R L =
      (β_ L' (linearDual R V)).hom ▷ L ≫ (α_ (linearDual R V) L' L).hom ≫
        linearDual R V ◁ P.evaluation ≫ linearHomComplexEvaluation R V) :
    g = (negativePlaneLineReadout P hV).hom :=
  @ExactPairing.rightHom_ext _ _ _ L (linearDual R L) _ (exactPairingLinearHomComplex L) _ _
    (hg.trans (negativePlaneLineReadout_hom_whiskerRight_comp_linearHomComplexEvaluation P hV).symm)

/-- **The negative-plane line readout on pure tensors.** For `e'` of degree `c` in `λ'`, `ψ` of
degree `w` in `V∨` and `x` in `λ`, the form read off `e' ⊗ ψ` takes the value
`(-1)^(c w) ψ(P(e' ⊗ x))` at `x`. -/
theorem linearHomComplexEvaluation_negativePlaneLineReadout_hom_f_apply {c w p : ℤ}
    (e' : L'.X c) (ψ : (linearDual R V).X w) (x : L.X p) (h : c + w + p = 0) :
    ((linearHomComplexEvaluation R L).f 0).hom
        ((HomologicalComplex.ιTensorObj (linearDual R L) L (c + w) p 0 h).hom
          (((negativePlaneLineReadout P hV).hom.f (c + w)).hom
            ((HomologicalComplex.ιTensorObj L' (linearDual R V) c w (c + w) rfl).hom (e' ⊗ₜ ψ)) ⊗ₜ
            x)) =
      (c * w).negOnePow • ((linearHomComplexEvaluation R V).f 0).hom
        ((HomologicalComplex.ιTensorObj (linearDual R V) V w (c + p) 0 (by omega)).hom
          (ψ ⊗ₜ (P.evaluation.f (c + p)).hom
            ((HomologicalComplex.ιTensorObj L' L c p (c + p) rfl).hom (e' ⊗ₜ x)))) := by
  have h₁ := congrArg (fun g => (g.f 0).hom ((HomologicalComplex.ιTensorObj (L' ⊗ linearDual R V) L
    (c + w) p 0 h).hom ((HomologicalComplex.ιTensorObj L' (linearDual R V) c w (c + w) rfl).hom
      (e' ⊗ₜ ψ) ⊗ₜ x)))
    (negativePlaneLineReadout_hom_whiskerRight_comp_linearHomComplexEvaluation P hV)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    HomologicalComplex.whiskerRight_f_ιTensorObj_tmul] at h₁
  rw [h₁, braiding_eq_tensorBraiding, HomologicalComplex.tensorBraiding_hom_f_ιTensorObj_tmul,
    ComplexShape.σ_up_ℤ, Units.smul_def, ← TensorProduct.smul_tmul', map_zsmul, map_zsmul,
    map_zsmul, HomologicalComplex.associator_hom_f_ιTensorObj_tmul (linearDual R V) L' L w c p
      (c + w) (c + p) 0 (by omega) rfl h (by omega),
    HomologicalComplex.whiskerLeft_f_ιTensorObj_tmul, map_zsmul, Units.smul_def]

/-- **The negative-plane line readout is positive.** When `ψ` has even degree, as a form on the
complex orientation line `V` does, the form on `λ` read off `e' ⊗ ψ` takes the value `ψ(P(e' ⊗ x))`
at `x`, with no sign. -/
theorem linearHomComplexEvaluation_negativePlaneLineReadout_hom_f_apply_of_even {c w p : ℤ}
    (hw : Even w) (e' : L'.X c) (ψ : (linearDual R V).X w) (x : L.X p) (h : c + w + p = 0) :
    ((linearHomComplexEvaluation R L).f 0).hom
        ((HomologicalComplex.ιTensorObj (linearDual R L) L (c + w) p 0 h).hom
          (((negativePlaneLineReadout P hV).hom.f (c + w)).hom
            ((HomologicalComplex.ιTensorObj L' (linearDual R V) c w (c + w) rfl).hom (e' ⊗ₜ ψ)) ⊗ₜ
            x)) =
      ((linearHomComplexEvaluation R V).f 0).hom
        ((HomologicalComplex.ιTensorObj (linearDual R V) V w (c + p) 0 (by omega)).hom
          (ψ ⊗ₜ (P.evaluation.f (c + p)).hom
            ((HomologicalComplex.ιTensorObj L' L c p (c + p) rfl).hom (e' ⊗ₜ x)))) := by
  rw [linearHomComplexEvaluation_negativePlaneLineReadout_hom_f_apply,
    Int.negOnePow_even _ (hw.mul_left c), one_smul]

variable (U O : CochainComplex (ModuleCat.{v} R) ℤ)

/-- The **negative-plane readout** `E_F = U ⊗ (λ' ⊗ o∨) ⊗ V∨ ≅ (U ⊗ λ∨) ⊗ o∨ = m ⊗ o∨`: move
`o∨` past `V∨` and apply the negative-plane line readout to `λ' ⊗ V∨`. -/
noncomputable def negativePlaneReadout :
    U ⊗ ((L' ⊗ linearDual R O) ⊗ linearDual R V) ≅ (U ⊗ linearDual R L) ⊗ linearDual R O :=
  whiskerLeftIso U (α_ L' (linearDual R O) (linearDual R V) ≪≫
      whiskerLeftIso L' (β_ (linearDual R O) (linearDual R V)) ≪≫
        (α_ L' (linearDual R V) (linearDual R O)).symm ≪≫
          whiskerRightIso (negativePlaneLineReadout P hV) (linearDual R O)) ≪≫
    (α_ U (linearDual R L) (linearDual R O)).symm

/-- The negative-plane readout moves `o∨` past `V∨` and applies the negative-plane line readout. -/
theorem negativePlaneReadout_hom :
    (negativePlaneReadout P hV U O).hom =
      U ◁ ((α_ L' (linearDual R O) (linearDual R V)).hom ≫
        L' ◁ (β_ (linearDual R O) (linearDual R V)).hom ≫
          (α_ L' (linearDual R V) (linearDual R O)).inv ≫
            (negativePlaneLineReadout P hV).hom ▷ linearDual R O) ≫
        (α_ U (linearDual R L) (linearDual R O)).inv := by
  simp [negativePlaneReadout]

variable {U O}

/-- **The negative-plane readout on pure tensors.** It sends `u ⊗ (e' ⊗ φ) ⊗ ψ` to
`(-1)^(m w) (u ⊗ ξ) ⊗ φ`, where `ξ` is the form read off `e' ⊗ ψ` by the line readout and `m`, `w`
are the degrees of `φ` and `ψ`. -/
theorem negativePlaneReadout_hom_f_apply {a c m w j : ℤ} (h : a + (c + m + w) = j)
    (u : U.X a) (e' : L'.X c) (φ : (linearDual R O).X m) (ψ : (linearDual R V).X w) :
    ((negativePlaneReadout P hV U O).hom.f j).hom
        ((HomologicalComplex.ιTensorObj U _ a (c + m + w) j h).hom (u ⊗ₜ
          (HomologicalComplex.ιTensorObj (L' ⊗ linearDual R O) (linearDual R V) (c + m) w
            (c + m + w) rfl).hom
            ((HomologicalComplex.ιTensorObj L' (linearDual R O) c m (c + m) rfl).hom (e' ⊗ₜ φ) ⊗ₜ
              ψ))) =
      (m * w).negOnePow • (HomologicalComplex.ιTensorObj (U ⊗ linearDual R L) (linearDual R O)
        (a + (c + w)) m j (by omega)).hom
          ((HomologicalComplex.ιTensorObj U (linearDual R L) a (c + w) (a + (c + w)) rfl).hom
            (u ⊗ₜ ((negativePlaneLineReadout P hV).hom.f (c + w)).hom
              ((HomologicalComplex.ιTensorObj L' (linearDual R V) c w (c + w) rfl).hom
                (e' ⊗ₜ ψ))) ⊗ₜ φ) := by
  rw [negativePlaneReadout_hom, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply, HomologicalComplex.whiskerLeft_f_ιTensorObj_tmul]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [HomologicalComplex.associator_hom_f_ιTensorObj_tmul L' (linearDual R O) (linearDual R V) c m
      w (c + m) (m + w) (c + m + w) rfl rfl rfl (by omega),
    HomologicalComplex.whiskerLeft_f_ιTensorObj_tmul, braiding_eq_tensorBraiding,
    HomologicalComplex.tensorBraiding_hom_f_ιTensorObj_tmul, ComplexShape.σ_up_ℤ, Units.smul_def,
    TensorProduct.tmul_smul, map_zsmul, map_zsmul,
    HomologicalComplex.associator_inv_f_ιTensorObj_tmul L' (linearDual R V) (linearDual R O) c w m
      (c + w) (m + w) (c + m + w) rfl (by omega) (by omega) (by omega),
    map_zsmul, HomologicalComplex.whiskerRight_f_ιTensorObj_tmul, TensorProduct.tmul_smul,
    map_zsmul, map_zsmul, HomologicalComplex.associator_inv_f_ιTensorObj_tmul U (linearDual R L)
      (linearDual R O) a (c + w) m (a + (c + w)) (c + m + w) j rfl (by omega) (by omega) h,
    Units.smul_def]

variable [∀ p, Module.IsReflexive R (O.X p)]

/-- The **operator `m ⟶ o` of a count functional** `F` on the negative-plane kernel `E_F`: the
functional transported to `m ⊗ o∨` along the negative-plane readout, read as an operator by
`TauCeti.linearHomComplexTensorDualHomEquiv`. -/
noncomputable def negativePlaneOperator
    (F : U ⊗ ((L' ⊗ linearDual R O) ⊗ linearDual R V) ⟶ 𝟙_ _) : U ⊗ linearDual R L ⟶ O :=
  linearHomComplexTensorDualHomEquiv R (U ⊗ linearDual R L) O
    ((negativePlaneReadout P hV U O).inv ≫ F)

/-- **The coefficient of the negative-plane operator.** For `u`, `e'` and `ψ` of degrees `a`,
`c` and `w` in `U`, `λ'` and `V∨`, with `w` even, and a form `φ` of degree `-p` on `o`, where
`p = a + c + w` is the degree of the input `u ⊗ ξ` and `ξ` the form read off `e' ⊗ ψ`, the
operator `T` of `F` satisfies
`φ(T(u ⊗ ξ)) = (-1)^p F(u ⊗ (e' ⊗ φ) ⊗ ψ)`. On a positive basis with `o` in homological degree `μ`,
so `p = -μ`, this is the coefficient `(-1)^μ`. -/
theorem linearDualXEquiv_negativePlaneOperator_f_apply
    (F : U ⊗ ((L' ⊗ linearDual R O) ⊗ linearDual R V) ⟶ 𝟙_ _) {a c w : ℤ} (hw : Even w)
    (u : U.X a) (e' : L'.X c) (ψ : (linearDual R V).X w)
    (φ : (linearDual R O).X (-(a + (c + w)))) :
    linearDualXEquiv O (add_neg_cancel _) φ (((negativePlaneOperator P hV F).f (a + (c + w))).hom
        ((HomologicalComplex.ιTensorObj U (linearDual R L) a (c + w) (a + (c + w)) rfl).hom
          (u ⊗ₜ ((negativePlaneLineReadout P hV).hom.f (c + w)).hom
            ((HomologicalComplex.ιTensorObj L' (linearDual R V) c w (c + w) rfl).hom
              (e' ⊗ₜ ψ))))) =
      (a + (c + w)).negOnePow •
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).hom.hom
          ((F.f 0).hom ((HomologicalComplex.ιTensorObj U _ a (c + -(a + (c + w)) + w) 0
            (by omega)).hom (u ⊗ₜ
              (HomologicalComplex.ιTensorObj (L' ⊗ linearDual R O) (linearDual R V)
                (c + -(a + (c + w))) w _ rfl).hom
                ((HomologicalComplex.ιTensorObj L' (linearDual R O) c (-(a + (c + w))) _ rfl).hom
                  (e' ⊗ₜ φ) ⊗ₜ ψ)))) := by
  have hz := negativePlaneReadout_hom_f_apply P hV (j := 0) (by omega) u e' φ ψ
  rw [Int.negOnePow_even _ (hw.mul_left _), one_smul] at hz
  rw [negativePlaneOperator, linearDualXEquiv_linearHomComplexTensorDualHomEquiv_f_apply]
  congr 2
  rw [← hz, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  congr 1
  exact Iso.hom_inv_id_apply (HomologicalComplex.Hom.isoApp (negativePlaneReadout P hV U O) 0) _

end Negative

section Positive

variable (L : CochainComplex (ModuleCat.{v} R) ℤ) [∀ p, Module.IsReflexive R (L.X p)]

/-- The **positive bidual map** `b = (-1)^n j : λ ≅ λ∨∨`, the chain-compatible bidual map
`CochainComplex.bidualHom` times `(-1)^n`, for a complex of reflexive modules. On an element of
degree `-n`, such as a basis vector of a line of homological degree `n`, it is the unsigned
evaluation `ξ ↦ ξ(e)` (`TauCeti.Floer.linearDualXEquiv_positiveBidualIso_hom_f_apply`). -/
noncomputable def positiveBidualIso (n : ℤ) : L ≅ linearDual R (linearDual R L) where
  hom := n.negOnePow • bidualHom L
  inv := n.negOnePow • inv (bidualHom L)
  hom_inv_id := by
    rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul,
      IsIso.hom_inv_id]
  inv_hom_id := by
    rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul,
      IsIso.inv_hom_id]

/-- The positive bidual map is `(-1)^n` times the chain-compatible bidual map. -/
theorem positiveBidualIso_hom (n : ℤ) :
    (positiveBidualIso L n).hom = n.negOnePow • bidualHom L :=
  (rfl)

variable {L} in
/-- The positive bidual map sends `x` of degree `p` to the form `ξ ↦ (-1)^(n + p) ξ(x)`, which is
`ξ ↦ ξ(x)` when `p = -n`. -/
theorem linearDualXEquiv_positiveBidualIso_hom_f_apply (n : ℤ) {p q : ℤ} (h' : q + p = 0)
    (x : L.X p) (f : (linearDual R L).X q) :
    linearDualXEquiv (linearDual R L) h' (((positiveBidualIso L n).hom.f p).hom x) f =
      (n + p).negOnePow • linearDualXEquiv L (by omega) f x := by
  rw [positiveBidualIso_hom, Units.smul_def, HomologicalComplex.zsmul_f_apply, ModuleCat.hom_zsmul,
    LinearMap.smul_apply, map_zsmul, LinearMap.smul_apply, linearDualXEquiv_bidualHom_f_apply,
    Units.smul_def, Units.smul_def, smul_smul, Int.negOnePow_add, Units.val_mul]

variable {L} {V : CochainComplex (ModuleCat.{v} R) ℤ} (U O : CochainComplex (ModuleCat.{v} R) ℤ)
  [IsIso (linearHomComplexRightEvaluation R V)]
  [IsIso (linearHomComplexDualDistrib R U (linearDual R L))] (n : ℤ)

/-- The **positive-plane readout** `E_G = (o ⊗ λ) ⊗ (U∨ ⊗ V) ⊗ V∨ ≅ o ⊗ (U ⊗ λ∨)∨ = o ⊗ m∨`,
for a line `V` with invertible right evaluation: contract `V ⊗ V∨` by the right evaluation, apply
the positive bidual map to `λ`, and identify `λ∨∨ ⊗ U∨` with `(U ⊗ λ∨)∨`. -/
noncomputable def positivePlaneReadout :
    (O ⊗ L) ⊗ ((linearDual R U ⊗ V) ⊗ linearDual R V) ≅ O ⊗ linearDual R (U ⊗ linearDual R L) :=
  whiskerLeftIso (O ⊗ L) (α_ (linearDual R U) V (linearDual R V) ≪≫
      whiskerLeftIso (linearDual R U) (asIso (linearHomComplexRightEvaluation R V)) ≪≫
        ρ_ (linearDual R U)) ≪≫
    α_ O L (linearDual R U) ≪≫
      whiskerLeftIso O (whiskerRightIso (positiveBidualIso L n) (linearDual R U) ≪≫
        asIso (linearHomComplexDualDistrib R U (linearDual R L)))

/-- The positive-plane readout contracts `V ⊗ V∨`, applies the positive bidual map to `λ` and
identifies `λ∨∨ ⊗ U∨` with `(U ⊗ λ∨)∨`. -/
theorem positivePlaneReadout_hom :
    (positivePlaneReadout U O n).hom =
      (O ⊗ L) ◁ ((α_ (linearDual R U) V (linearDual R V)).hom ≫
        linearDual R U ◁ linearHomComplexRightEvaluation R V ≫ (ρ_ (linearDual R U)).hom) ≫
        (α_ O L (linearDual R U)).hom ≫
          O ◁ ((positiveBidualIso L n).hom ▷ linearDual R U ≫
            linearHomComplexDualDistrib R U (linearDual R L)) := by
  simp [positivePlaneReadout]

variable {U O}

/-- **The positive-plane readout on pure tensors.** It sends `(x ⊗ e) ⊗ (f ⊗ y) ⊗ ψ` to
`(-1)^r ψ(y)` times `x ⊗ (b e ⊗ f)`, where `y` has degree `r`, `b` is the positive bidual map, and
`b e ⊗ f` is read in `(U ⊗ λ∨)∨`. -/
theorem positivePlaneReadout_hom_f_apply {p l k r s m j : ℤ} (hs : r + s = 0)
    (hm : l + k = m) (h : p + l + k = j) (x : O.X p) (e : L.X l) (f : (linearDual R U).X k)
    (y : V.X r) (ψ : (linearDual R V).X s) :
    ((positivePlaneReadout U O n).hom.f j).hom
        ((HomologicalComplex.ιTensorObj (O ⊗ L) _ (p + l) k j h).hom
          ((HomologicalComplex.ιTensorObj O L p l (p + l) rfl).hom (x ⊗ₜ e) ⊗ₜ
            (HomologicalComplex.ιTensorObj (linearDual R U ⊗ V) (linearDual R V) (k + r) s k
              (by omega)).hom
              ((HomologicalComplex.ιTensorObj (linearDual R U) V k r (k + r) rfl).hom (f ⊗ₜ y) ⊗ₜ
                ψ))) =
      (r.negOnePow • linearDualXEquiv V hs ψ y) •
        (HomologicalComplex.ιTensorObj O (linearDual R (U ⊗ linearDual R L)) p m j
          (by omega)).hom (x ⊗ₜ ((linearHomComplexDualDistrib R U (linearDual R L)).f m).hom
            ((HomologicalComplex.ιTensorObj (linearDual R (linearDual R L)) (linearDual R U) l k m
              hm).hom (((positiveBidualIso L n).hom.f l).hom e ⊗ₜ f))) := by
  obtain rfl : s = -r := by omega
  rw [positivePlaneReadout_hom]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [HomologicalComplex.whiskerLeft_f_ιTensorObj_tmul]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  -- Contract `V ⊗ V∨` by the right evaluation, then drop the unit factor.
  rw [HomologicalComplex.associator_hom_f_ιTensorObj_tmul (linearDual R U) V (linearDual R V) k r
      (-r) (k + r) 0 k rfl hs (by omega) (by omega),
    HomologicalComplex.whiskerLeft_f_ιTensorObj_tmul,
    HomologicalComplex.rightUnitor_hom_f_ιTensorObj_tmul,
    singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply, TensorProduct.tmul_smul, map_smul,
    map_smul, HomologicalComplex.associator_hom_f_ιTensorObj_tmul O L (linearDual R U) p l k
      (p + l) m j rfl hm h (by omega),
    map_smul, HomologicalComplex.whiskerLeft_f_ιTensorObj_tmul]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    HomologicalComplex.whiskerRight_f_ιTensorObj_tmul]
  -- The two sides differ only in writing the dual complex `linearDual` as `linearHomComplex`.
  rfl

variable [∀ p, Module.IsReflexive R ((U ⊗ linearDual R L).X p)]

/-- The **operator `o ⟶ m` of a count functional** `G` on the positive-plane kernel `E_G`: the
functional transported to `o ⊗ m∨` along the positive-plane readout, read as an operator by
`TauCeti.linearHomComplexTensorDualHomEquiv`. -/
noncomputable def positivePlaneOperator
    (G : (O ⊗ L) ⊗ ((linearDual R U ⊗ V) ⊗ linearDual R V) ⟶ 𝟙_ _) : O ⟶ U ⊗ linearDual R L :=
  linearHomComplexTensorDualHomEquiv R O (U ⊗ linearDual R L)
    ((positivePlaneReadout U O n).inv ≫ G)

/-- **The coefficient of the positive-plane operator.** For `x`, `e` and `f` of degrees `p`,
`l` and `k` in `o`, `λ` and `U∨`, with `l + k = -p`, and `y` of even degree in `V` with `ψ(y) = 1`,
the operator `T` of `G` satisfies `φ(T x) = (-1)^p G((x ⊗ e) ⊗ (f ⊗ y) ⊗ ψ)` for the form `φ`
given by `b e ⊗ f` on `U ⊗ λ∨`. On a positive basis, with `e` in degree `-n` and `f = u_q*` for
`u_q` of homological degree `ind(q)`, the output `u_q ⊗ e*` of `m` has homological degree
`ind(q) - n = -p`, and this is the coefficient `(-1)^(ind(q) - n)`. -/
theorem linearDualXEquiv_positivePlaneOperator_f_apply
    (G : (O ⊗ L) ⊗ ((linearDual R U ⊗ V) ⊗ linearDual R V) ⟶ 𝟙_ _) {p l k r s : ℤ}
    (hr : Even r) (hs : r + s = 0) (hk : l + k = -p) (x : O.X p) (e : L.X l)
    (f : (linearDual R U).X k) (y : V.X r) (ψ : (linearDual R V).X s)
    (hψ : linearDualXEquiv V hs ψ y = 1) :
    linearDualXEquiv (U ⊗ linearDual R L) (add_neg_cancel p)
        (((linearHomComplexDualDistrib R U (linearDual R L)).f (-p)).hom
          ((HomologicalComplex.ιTensorObj (linearDual R (linearDual R L)) (linearDual R U) l k (-p)
            hk).hom (((positiveBidualIso L n).hom.f l).hom e ⊗ₜ f)))
        (((positivePlaneOperator n G).f p).hom x) =
      p.negOnePow • (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).hom.hom
        ((G.f 0).hom ((HomologicalComplex.ιTensorObj (O ⊗ L) _ (p + l) k 0 (by omega)).hom
          ((HomologicalComplex.ιTensorObj O L p l (p + l) rfl).hom (x ⊗ₜ e) ⊗ₜ
            (HomologicalComplex.ιTensorObj (linearDual R U ⊗ V) (linearDual R V) (k + r) s k
              (by omega)).hom
              ((HomologicalComplex.ιTensorObj (linearDual R U) V k r (k + r) rfl).hom (f ⊗ₜ y) ⊗ₜ
                ψ)))) := by
  have hz := positivePlaneReadout_hom_f_apply n (j := 0) hs hk (by omega) x e f y ψ
  rw [hψ, Int.negOnePow_even _ hr, one_smul, one_smul] at hz
  rw [positivePlaneOperator, linearDualXEquiv_linearHomComplexTensorDualHomEquiv_f_apply]
  congr 2
  rw [← hz, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  congr 1
  exact Iso.hom_inv_id_apply (HomologicalComplex.Hom.isoApp (positivePlaneReadout U O n) 0) _

end Positive

end TauCeti.Floer
