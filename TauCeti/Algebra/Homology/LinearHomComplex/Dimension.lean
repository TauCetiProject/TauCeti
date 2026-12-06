/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearHomComplex.Sewing

/-!
# The dimension of a complex of modules and lines of even degree

Let `V` be a cochain complex of modules over a commutative ring `R` with a coevaluation
`R[0] ⟶ V ⊗ V∨` (`TauCeti.linearHomComplexCoevaluation`), for instance a finite complex of finitely
generated projective modules, and let `V ⊗ V∨ ⟶ R[0]` be its right evaluation
(`TauCeti.linearHomComplexRightEvaluation`), `a ⊗ φ ↦ (-1)^p φ(a)` for `a` in `Vᵖ`. Their composite
`R[0] ⟶ R[0]` is the **dimension** of `V` in the symmetric monoidal category of complexes, the
closed loop on `V`. This file computes it and records the two identities that make an oriented line
of even degree invertible.

* **The dimension is the Euler characteristic.** If `V` has a finite basis in each degree and only
  finitely many nonzero terms, the dimension is multiplication by `∑ₚ (-1)^p rank Vᵖ`
  (`TauCeti.linearHomComplexCoevaluation_comp_linearHomComplexRightEvaluation`): the coevaluation
  sends `1` to `∑ e ⊗ e*` over a basis, and each term contributes the Koszul sign `(-1)^p`.
* **Lines of even degree.** If `V` is free of rank one in an even degree and zero elsewhere, the
  dimension is one
  (`TauCeti.linearHomComplexCoevaluation_comp_linearHomComplexRightEvaluation_of_even`), and the
  right evaluation followed by the coevaluation is the identity of `V ⊗ V∨`
  (`TauCeti.linearHomComplexRightEvaluation_comp_linearHomComplexCoevaluation_of_even`), so the
  right evaluation is an isomorphism (`TauCeti.isIso_linearHomComplexRightEvaluation_of_even`). A
  line of odd degree has dimension `-1` instead.

The complex orientation line of a tangent space of a symplectic manifold, or of any complex vector
space, is a line of even degree. Its right evaluation is the even evaluation by which a dual factor
`V∨` of an orientation kernel is cancelled against a factor `V`, and its dimension one is what makes
a pairing twisted by `V` untwist into an exact pairing (`TauCeti.TwistedPairing.untwist`).

## Main results

* `TauCeti.exactPairing_coevaluation_comp_braiding_comp_evaluation`: the dimension computed through
  the exact pairing of `V` with `V∨` is the coevaluation followed by the right evaluation.
* `TauCeti.linearHomComplexCoevaluation_comp_linearHomComplexRightEvaluation`: the dimension of a
  finite free complex is its Euler characteristic.
* `TauCeti.linearHomComplexCoevaluation_comp_linearHomComplexRightEvaluation_of_even` and
  `TauCeti.isIso_linearHomComplexRightEvaluation_of_even`: a line of even degree has dimension one,
  and its right evaluation is an isomorphism with inverse the coevaluation;
  `TauCeti.exactPairing_coevaluation_comp_braiding_comp_evaluation_of_even` is its dimension one in
  the form used by `TauCeti.TwistedPairing.untwist`.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 4.7, on dimensions in symmetric categories and the dimension
  of a super vector space.
-/

public section

open CategoryTheory Limits MonoidalCategory BraidedCategory CochainComplex
  CochainComplex.HomComplex
open scoped TensorProduct

namespace TauCeti

universe v

variable {R : Type v} [CommRing R] {V : CochainComplex (ModuleCat.{v} R) ℤ}
  [IsIso (linearHomComplexDualTensor R V V)]

/-- The dimension `𝟙 ⟶ V ⊗ V∨ ⟶ V∨ ⊗ V ⟶ 𝟙` of `V` computed through its exact pairing with the
dual complex, in the form required to untwist a pairing (`TauCeti.TwistedPairing.untwist`), is the
coevaluation followed by the right evaluation. -/
theorem exactPairing_coevaluation_comp_braiding_comp_evaluation :
    @ExactPairing.coevaluation _ _ _ V (linearDual R V) (exactPairingLinearHomComplex V) ≫
        (β_ V (linearDual R V)).hom ≫
          @ExactPairing.evaluation _ _ _ V (linearDual R V) (exactPairingLinearHomComplex V) =
      linearHomComplexCoevaluation R V ≫ linearHomComplexRightEvaluation R V := by
  rw [linearHomComplexRightEvaluation_def,
    ← exactPairing_coevaluation_eq_linearHomComplexCoevaluation,
    ← exactPairing_evaluation_eq_linearHomComplexEvaluation]
  -- The two sides differ only in writing the dual complex `linearDual` as `linearHomComplex`.
  rfl

variable {ι : ℤ → Type*} [∀ p, Fintype (ι p)]

/-- **The dimension of a finite free complex is its Euler characteristic.** Let `V` have a finite
basis `b p` of each term `Vᵖ` and vanish outside the finite set of degrees `S`. Then the
coevaluation `R[0] ⟶ V ⊗ V∨` followed by the right evaluation `V ⊗ V∨ ⟶ R[0]` is multiplication
by `∑ₚ (-1)^p rank Vᵖ`. -/
theorem linearHomComplexCoevaluation_comp_linearHomComplexRightEvaluation
    (b : ∀ p, Module.Basis (ι p) R (V.X p)) (S : Finset ℤ) (hS : ∀ p ∉ S, IsZero (V.X p)) :
    linearHomComplexCoevaluation R V ≫ linearHomComplexRightEvaluation R V =
      (∑ p ∈ S, (p.negOnePow : ℤ) * Fintype.card (ι p)) • 𝟙 _ := by
  apply HomologicalComplex.tensorUnit_hom_ext
  apply (ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).hom).1
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    linearHomComplexCoevaluation_f_zero_apply b S hS]
  rw [HomologicalComplex.zsmul_f_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply,
    HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply, map_zsmul, Iso.inv_hom_id_apply]
  simp only [map_sum]
  refine (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
    singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply V (b p i) _).trans ?_
  simp only [LinearEquiv.apply_symm_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, Units.smul_def, zsmul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Finset.sum_smul]
  push_cast
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

section Line

variable {ι : ℤ → Type*} [∀ p, Fintype (ι p)] (b : ∀ p, Module.Basis (ι p) R (V.X p)) {d : ℤ}
  (hd : Fintype.card (ι d) = 1) (hV : ∀ p ≠ d, IsZero (V.X p))

include b hd hV in
/-- **A line of even degree has dimension one.** If `V` is free of rank one in an even degree `d`
and vanishes in every other degree, the coevaluation `R[0] ⟶ V ⊗ V∨` followed by the right
evaluation `V ⊗ V∨ ⟶ R[0]` is the identity. -/
theorem linearHomComplexCoevaluation_comp_linearHomComplexRightEvaluation_of_even
    (hd' : Even d) :
    linearHomComplexCoevaluation R V ≫ linearHomComplexRightEvaluation R V = 𝟙 _ := by
  rw [linearHomComplexCoevaluation_comp_linearHomComplexRightEvaluation b {d}
    (fun p hp => hV p (Finset.notMem_singleton.mp hp)), Finset.sum_singleton, hd,
    Int.negOnePow_even _ hd']
  simp

include b hd hV in
/-- A line of even degree has dimension one in the form required to untwist a pairing twisted by
it (`TauCeti.TwistedPairing.untwist`). -/
theorem exactPairing_coevaluation_comp_braiding_comp_evaluation_of_even (hd' : Even d) :
    @ExactPairing.coevaluation _ _ _ V (linearDual R V) (exactPairingLinearHomComplex V) ≫
        (β_ V (linearDual R V)).hom ≫
          @ExactPairing.evaluation _ _ _ V (linearDual R V) (exactPairingLinearHomComplex V) =
      𝟙 _ := by
  rw [exactPairing_coevaluation_comp_braiding_comp_evaluation,
    linearHomComplexCoevaluation_comp_linearHomComplexRightEvaluation_of_even b hd hV hd']

include b hd hV in
/-- **The right evaluation of a line of even degree is inverse to its coevaluation.** If `V` is
free of rank one in an even degree `d` and vanishes in every other degree, the right evaluation
`V ⊗ V∨ ⟶ R[0]` followed by the coevaluation `R[0] ⟶ V ⊗ V∨` is the identity: `a ⊗ φ` and
`φ(a) e ⊗ e*` agree for a basis vector `e` of `Vᵈ`. -/
theorem linearHomComplexRightEvaluation_comp_linearHomComplexCoevaluation_of_even
    (hd' : Even d) :
    linearHomComplexRightEvaluation R V ≫ linearHomComplexCoevaluation R V = 𝟙 _ := by
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hd
  ext k : 1
  refine HomologicalComplex.tensorObj_X_hom_ext fun i₁ i₂ hj a φ => ?_
  -- Off the summand `Vᵈ ⊗ (V∨)⁻ᵈ` one of the two factors vanishes.
  by_cases h₁ : i₁ = d
  swap
  · have := ModuleCat.subsingleton_of_isZero (hV i₁ h₁)
    rw [Subsingleton.elim a 0, TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
  subst h₁
  by_cases h₂ : i₂ = -i₁
  swap
  · have := ModuleCat.subsingleton_of_isZero (hV (-i₂) (by omega))
    rw [show φ = 0 from (linearDualXEquiv V (neg_add_cancel i₂)).injective (Subsingleton.elim _ _),
      TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
  subst h₂
  obtain rfl : k = 0 := by omega
  set e := HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))
  set φ' := linearDualXEquiv V (add_neg_cancel i₁) φ
  -- The right evaluation sends `a ⊗ φ` to `φ(a)`, the degree `i₁` being even.
  have hx : ((linearHomComplexRightEvaluation R V).f 0).hom
      ((HomologicalComplex.ιTensorObj V (linearDual R V) i₁ (-i₁) 0 hj).hom (a ⊗ₜ φ)) =
        φ' a • e.inv.hom 1 := by
    have h := singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply V a φ
    rw [Int.negOnePow_even _ hd', one_smul] at h
    rw [← h, ← map_smul, smul_eq_mul, mul_one]
    exact (Iso.hom_inv_id_apply e _).symm
  -- Expand `a` and `φ` in the basis vector `b i₁ i₀` of `Vᵈ` and its dual.
  have ha : a = (b i₁).repr a i₀ • b i₁ i₀ := by
    conv_lhs => rw [← (b i₁).sum_repr a]
    exact Fintype.sum_eq_single i₀ fun i hi => absurd (hi₀ i) hi
  have hφ : φ = φ' (b i₁ i₀) • (linearDualXEquiv V (add_neg_cancel i₁)).symm ((b i₁).coord i₀) := by
    apply (linearDualXEquiv V (add_neg_cancel i₁)).injective
    rw [map_smul, LinearEquiv.apply_symm_apply]
    exact (b i₁).ext fun i => by rw [hi₀ i]; simp [φ']
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, hx, map_smul,
    linearHomComplexCoevaluation_f_zero_apply b {i₁}
      (fun p hp => hV p (Finset.notMem_singleton.mp hp)), Finset.sum_singleton,
    Fintype.sum_eq_single i₀ fun i hi => absurd (hi₀ i) hi, HomologicalComplex.id_f]
  conv_rhs => rw [hφ, ha, TensorProduct.smul_tmul_smul, map_smul]
  congr 1
  conv_lhs => rw [ha]
  rw [map_smul, smul_eq_mul, mul_comm]

include b hd hV in
/-- **The right evaluation of a line of even degree is an isomorphism**, with inverse the
coevaluation, when `V` is free of rank one in an even degree `d` and vanishes in every other
degree. -/
theorem isIso_linearHomComplexRightEvaluation_of_even (hd' : Even d) :
    IsIso (linearHomComplexRightEvaluation R V) :=
  ⟨linearHomComplexCoevaluation R V,
    linearHomComplexRightEvaluation_comp_linearHomComplexCoevaluation_of_even b hd hV hd',
    linearHomComplexCoevaluation_comp_linearHomComplexRightEvaluation_of_even b hd hV hd'⟩

end Line

end TauCeti
