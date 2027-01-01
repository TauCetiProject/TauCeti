/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.MeromorphicForm
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YMu.Basic
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order

/-!
# Rational functions on the multiplicatively marked modular curve

For `N ≥ 4` and a fine moduli scheme of pairs `(E, α : μ_N ↪ E[N])` over `ℂ`, evaluation of the
marking at `ζ = exp(2πi/N)` identifies the scheme with `Y₁(N)_ℂ`. This comparison keeps
the elliptic curve and its invariant differential. In particular the Tate normal form
trivialisation of the differential line transports along it.

* `TauCeti.yMuFunctionFieldEquiv` identifies the function field with the meromorphic
  functions on `X₁(N)`. On every open set the identification is evaluation along the
  multiplicatively marked uniformisation.
* `TauCeti.order_yMuFunctionFieldEquiv` compares orders at interior points.
* `TauCeti.order_yMuMeromorphicFormsEquiv` gives the same equality for rational sections
  of every integral weight. As in `TauCeti.complexYOneMeromorphicFormsEquiv`, a section is
  represented by its rational coefficient in the Tate normal form frame.

The comparison uses `TauCeti.complexYOneFunctionFieldEquiv` and the Tate normal form
description of the point marking (Katz and Mazur, *Arithmetic Moduli of Elliptic Curves*,
§2.2.3).
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry CongruenceSubgroup UpperHalfPlane IsLocalRing
open Subgroup.CompactifiedQuotient
open TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction
open scoped MatrixGroups

namespace TauCeti

open AlgebraicGeometry AlgebraicGeometry.ModuliProblem

variable {N : ℕ} [NeZero N] (hN : 4 ≤ N) {Y : EllObj (Spec (.of ℂ))}
  (h : (multiplicativeLevel (Spec (.of ℂ)) N).RepresentableBy Y)

/-- The same-curve comparison over `ℂ`, sending `(E, α)` to `(E, α(exp(2πi/N)))`. -/
def yMuIsoComplexYOne : Y.base ≅ complexYOne N :=
  (isPullback_multiplicativeLevelToYOne
    (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection hN h
    terminalIsTerminal (terminal.from _) (terminal.from _)).flip.isoIsPullback _ _
      (IsPullback.of_hasBinaryProduct' _ _)

/-- The comparison respects the structure maps to `Spec ℂ`. -/
@[reassoc (attr := simp)]
theorem yMuIsoComplexYOne_hom_fst :
    (yMuIsoComplexYOne hN h).hom ≫ prod.fst = Y.structureMap := by
  simp [yMuIsoComplexYOne]

/-- Forgetting the base change recovers the comparison with the integral model. -/
@[reassoc (attr := simp)]
theorem yMuIsoComplexYOne_hom_snd :
    (yMuIsoComplexYOne hN h).hom ≫ prod.snd =
      multiplicativeLevelToYOne (Complex.isPrimitiveRoot_exp N
        (NeZero.ne N)).isPrimitiveSection hN h := by
  simp [yMuIsoComplexYOne]

instance : (yMuIsoComplexYOne hN h).hom.IsOver (Spec (.of ℂ)) where
  comp_over := yMuIsoComplexYOne_hom_fst hN h

include hN h in
/-- The complex scheme representing the multiplicative level problem is integral. -/
theorem isIntegral_yMu : IsIntegral Y.base := by
  have := isIntegral_complexYOne hN
  exact IsIntegral.of_isIso (yMuIsoComplexYOne hN h).inv

/-- The uniformisation `u_μ` is the pullback of `u₁` along the same-curve comparison. -/
@[reassoc (attr := simp)]
theorem complexYOnePoint_yMuIsoComplexYOne_inv (z : ℍ) :
    complexYOnePoint hN z ≫ (yMuIsoComplexYOne hN h).inv =
      (gamma1QuotientHomeomorphYMuPoints hN h ⟦z⟧).val := by
  rw [Iso.comp_inv_eq]
  ext1
  · simp only [complexYOnePoint_fst, Category.assoc, yMuIsoComplexYOne_hom_fst]
    simpa [Spec.algebraMap] using
      (gamma1QuotientHomeomorphYMuPoints hN h ⟦z⟧).property.symm
  · simp [gamma1QuotientHomeomorphYMuPoints_val_comp_multiplicativeLevelToYOne]

/-- Rational functions on `Y_μ(N)` as meromorphic functions on the compact surface `X₁(N)`. -/
def yMuFunctionFieldEquiv :
    haveI := isIntegral_yMu hN h
    Y.base.functionField ≃ₐ[ℂ]
      MeromorphicFunction ((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient :=
  haveI := isIntegral_yMu hN h
  haveI := isIntegral_complexYOne hN
  ((yMuIsoComplexYOne hN h).inv.functionFieldAlgEquiv ℂ).trans (complexYOneFunctionFieldEquiv hN)

/-- Pullback to the point-marked curve computes the function-field comparison. -/
theorem yMuFunctionFieldEquiv_apply :
    haveI := isIntegral_yMu hN h
    haveI := isIntegral_complexYOne hN
    ∀ f : Y.base.functionField, yMuFunctionFieldEquiv hN h f =
      complexYOneFunctionFieldEquiv hN ((yMuIsoComplexYOne hN h).inv.functionFieldMap f) := by
  have := isIntegral_yMu hN h
  have := isIntegral_complexYOne hN
  intro f
  rw [yMuFunctionFieldEquiv, AlgEquiv.trans_apply, Scheme.Hom.functionFieldAlgEquiv_apply]

/-- At any point of its domain a regular function evaluates at the pair classified by `u_μ`. -/
theorem yMuFunctionFieldEquiv_germToFunctionField_apply {U : Y.base.Opens}
    (t : Γ(Y.base, U)) {z : ℍ}
    (hz : (gamma1QuotientHomeomorphYMuPoints hN h ⟦z⟧).val (closedPoint ℂ) ∈ U) :
    haveI := isIntegral_yMu hN h
    haveI : Nonempty U := ⟨⟨_, hz⟩⟩
    yMuFunctionFieldEquiv hN h (Y.base.germToFunctionField U t)
        (ofQuotient (Quotient.mk _ z)) =
      ((gamma1QuotientHomeomorphYMuPoints hN h ⟦z⟧).val.sectionValue t : ℂ) := by
  have := isIntegral_yMu hN h
  have := isIntegral_complexYOne hN
  have : Nonempty U := ⟨⟨_, hz⟩⟩
  conv_rhs => rw [← complexYOnePoint_yMuIsoComplexYOne_inv]
  rw [← complexYOnePoint_yMuIsoComplexYOne_inv] at hz
  rw [yMuFunctionFieldEquiv_apply, ← CommRingCat.comp_apply,
    Scheme.Hom.germToFunctionField_functionFieldMap, CommRingCat.comp_apply,
    Scheme.Hom.sectionValue_comp]
  exact complexYOneFunctionFieldEquiv_germToFunctionField_apply hN _ hz

/-- The order on the compact surface equals the algebraic order at the marked pair. -/
theorem order_yMuFunctionFieldEquiv (z : ℍ) :
    haveI := isIntegral_yMu hN h
    haveI := isLocallyNoetherian_of_isOpenImmersion (yMuIsoComplexYOne hN h).hom
    ∀ {f : Y.base.functionField}, f ≠ 0 →
      order (ofQuotient (Quotient.mk _ z)) (yMuFunctionFieldEquiv hN h f) =
        (Y.base.ord f ((gamma1QuotientHomeomorphYMuPoints hN h ⟦z⟧).val (closedPoint ℂ)) :
          WithTop ℤ) := by
  have := isIntegral_yMu hN h
  have := isIntegral_complexYOne hN
  have := isLocallyNoetherian_of_isOpenImmersion (yMuIsoComplexYOne hN h).hom
  intro f hf
  rw [yMuFunctionFieldEquiv_apply, order_complexYOneFunctionFieldEquiv hN z
    ((map_ne_zero (yMuIsoComplexYOne hN h).inv.functionFieldMap.hom).2 hf),
    Scheme.Hom.ord_functionFieldMap_of_isIso_stalkMap, ← complexYOnePoint_yMuIsoComplexYOne_inv]
  exact congrArg (fun x ↦ (Y.base.ord f x : WithTop ℤ))
    (Scheme.Hom.comp_apply (complexYOnePoint hN z) (yMuIsoComplexYOne hN h).inv
      (closedPoint ℂ)).symm

/-- In the frame given by the Tate normal form differential, rational sections of weight
`k` on `Y_μ(N)` correspond to meromorphic modular forms of weight `k` on `Γ₁(N)`. -/
def yMuMeromorphicFormsEquiv (k : ℤ) :
    haveI := isIntegral_yMu hN h
    Y.base.functionField ≃ₗ[ℂ] meromorphicForms (Gamma1 N) k :=
  haveI := isIntegral_yMu hN h
  haveI := isIntegral_complexYOne hN
  ((yMuIsoComplexYOne hN h).inv.functionFieldAlgEquiv ℂ).toLinearEquiv.trans
    (complexYOneMeromorphicFormsEquiv hN k)

/-- Transport of a rational section to the point-marked curve leaves its weight unchanged. -/
theorem yMuMeromorphicFormsEquiv_apply (k : ℤ) :
    haveI := isIntegral_yMu hN h
    haveI := isIntegral_complexYOne hN
    ∀ f : Y.base.functionField, yMuMeromorphicFormsEquiv hN h k f =
      complexYOneMeromorphicFormsEquiv hN k ((yMuIsoComplexYOne hN h).inv.functionFieldMap f) := by
  have := isIntegral_yMu hN h
  have := isIntegral_complexYOne hN
  intro f
  rw [yMuMeromorphicFormsEquiv, LinearEquiv.trans_apply, AlgEquiv.toLinearEquiv_apply,
    Scheme.Hom.functionFieldAlgEquiv_apply]

/-- The analytic representative is the coefficient function times the `k`-th power of
the scale of the Tate normal form. -/
@[simp]
theorem finitePart_yMuMeromorphicFormsEquiv (k : ℤ) (z : ℍ) :
    haveI := isIntegral_yMu hN h
    ∀ f : Y.base.functionField,
      (yMuMeromorphicFormsEquiv hN h k f : MeromorphicFunction ℍ).finitePart z =
        (yMuFunctionFieldEquiv hN h f).finitePart (ofQuotient (Quotient.mk _ z)) *
          (z.pointedWeierstrassCurve N).tateNormalFormScale ^ k := by
  have := isIntegral_yMu hN h
  have := isIntegral_complexYOne hN
  intro f
  rw [yMuMeromorphicFormsEquiv_apply, finitePart_complexYOneMeromorphicFormsEquiv,
    yMuFunctionFieldEquiv_apply]

/-- The order of a nonzero rational section at the multiplicatively marked pair equals
the order of its meromorphic modular form at `z`, including negative orders at poles. -/
theorem order_yMuMeromorphicFormsEquiv (k : ℤ) (z : ℍ) :
    haveI := isIntegral_yMu hN h
    haveI := isLocallyNoetherian_of_isOpenImmersion (yMuIsoComplexYOne hN h).hom
    ∀ {f : Y.base.functionField}, f ≠ 0 →
      order z (yMuMeromorphicFormsEquiv hN h k f : MeromorphicFunction ℍ) =
        (Y.base.ord f ((gamma1QuotientHomeomorphYMuPoints hN h ⟦z⟧).val (closedPoint ℂ)) :
          WithTop ℤ) := by
  have := isIntegral_yMu hN h
  have := isIntegral_complexYOne hN
  have := isLocallyNoetherian_of_isOpenImmersion (yMuIsoComplexYOne hN h).hom
  intro f hf
  have hφ := (map_ne_zero (yMuIsoComplexYOne hN h).inv.functionFieldMap.hom).2 hf
  rw [← order_yMuFunctionFieldEquiv hN h z hf, yMuMeromorphicFormsEquiv_apply,
    order_complexYOneMeromorphicFormsEquiv hN k z hφ, yMuFunctionFieldEquiv_apply,
    order_complexYOneFunctionFieldEquiv hN z hφ]

end TauCeti
