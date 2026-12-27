/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Dimension
public import TauCeti.CategoryTheory.Monoidal.Pivotal.SplitSimpleFamily
import TauCeti.CategoryTheory.Monoidal.Rigid.SplitSimpleFamily

/-!
# Spherical structures in terms of F-symbols

Let `C` be a rigid monoidal `R`-linear category with a split simple family `S` and a fusion basis,
and let `a ↦ ā` be an involution of the labels that gives duals
(`TauCeti.FSymbols.IsDuality`), with zigzag scalars `s_a`. A pivotal structure on `C` with scalars
`t_a` is spherical if and only if `t_a² = s_a / s_ā` for every label `a`.

## Main results

* `TauCeti.FSymbols.IsDuality.sphericalCategory_iff`: the criterion for a category with a fusion
  basis.
* `TauCeti.FSymbols.IsDuality.sphericalCategory_model_iff`: the criterion for the model of
  F-symbols.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Definition 4.7.14,
  p. 75, for spherical structures.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe w v u u'

namespace TauCeti.FSymbols.IsDuality

variable {R : Type w} {ι : Type u'} [Fintype ι] [DecidableEq ι] {N : FusionRules ι} {bar : ι → ι}

/-- **Spherical structures in terms of F-symbols.** The pivotal structure with scalars `t` is
spherical if and only if `t_a² = s_a / s_ā` for every label `a`. -/
theorem sphericalCategory_iff [CommSemiring R] {P : FSymbols R N} (h : P.IsDuality bar)
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [MonoidalCategory C] {S : ι → C}
    (φ : FusionBasis R S N) [HasFiniteBiproducts C] (hS : IsSplitSimpleFamily R S)
    [MonoidalPreadditive C] [MonoidalLinear R C] (hP : φ.fSymbols hS = P) [RigidCategory C]
    [Q : PivotalCategory C] :
    SphericalCategory C ↔
      ∀ a, (h.pivotalEquiv φ hS hP Q).val a ^ 2 = h.scalar a / h.scalar (bar a) := by
  rw [hS.sphericalCategory_iff_leftDim_eq_rightDim]
  refine forall_congr' fun a ↦ ?_
  have hsmul (r s : Rˣ) : (r : R) • 𝟙 (𝟙_ C) = (s : R) • 𝟙 (𝟙_ C) ↔ r = s := by
    refine ⟨fun hrs ↦ Units.ext (hS.injective_algebraMap_end_tensorUnit a (End.ext ?_)),
      fun hrs ↦ by rw [hrs]⟩
    rwa [End.algebraMap_asHom, End.algebraMap_asHom]
  rw [h.leftDim_eq_smul φ hS hP, h.rightDim_eq_smul φ hS hP, hsmul, inv_eq_iff_mul_eq_one,
    eq_div_iff_mul_eq', mul_mul_mul_comm, ← sq, ← div_eq_mul_inv, mul_div_assoc', div_eq_one,
    mul_comm]

/-- **Spherical structures on the model of F-symbols.** The pivotal structure with scalars `t` is
spherical if and only if `t_a² = s_a / s_ā` for every label `a`. -/
theorem sphericalCategory_model_iff [CommRing R] {P : FSymbols R N} (h : P.IsDuality bar) :
    letI := h.rigidCategory
    ∀ Q : PivotalCategory (Model P.toPreFSymbols), SphericalCategory (Model P.toPreFSymbols) ↔
      ∀ a, (h.modelPivotalEquiv Q).val a ^ 2 = h.scalar a / h.scalar (bar a) := by
  let := h.rigidCategory
  intro Q
  rw [h.modelPivotalEquiv_eq]
  exact h.sphericalCategory_iff P.standardFusionBasis Model.isSplitSimpleFamily_simple
    P.standardFusionBasis_fSymbols

end TauCeti.FSymbols.IsDuality
