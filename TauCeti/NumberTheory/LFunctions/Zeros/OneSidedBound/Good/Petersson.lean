/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Good.Forms
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Petersson
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar.Product
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.OrbitCutoff
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVolume
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar.Unimodular

/-!
# The Petersson inner product on good forms

For admissible data `D`, a framed hermitian space `V` over the host field
`E = P.hostField (22 * D.e)` with Haar measure `μ` on the archimedean unitary group, a function `e`,
and auxiliary characters `T_char`, the Petersson pairing over `Γ_V \ G(V)` restricts to a positive
definite sesquilinear form on the subspace of good forms `D.goodForms V μ e T_char`
(`goodFormsPeterssonForm`, `isPosDef_goodFormsPeterssonForm`). This equips the good forms on `V`
with a complex inner product space structure via `LinearMap.PairingSpace`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.goodFormsPeterssonForm`: the Petersson sesquilinear form
  on the good forms `D.goodForms V μ e T_char` of any framed hermitian space `V` and Haar measure
  `μ`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.goodFormsPeterssonForm_apply`: evaluation of
  `goodFormsPeterssonForm` as the Petersson integral over `Γ_V \ G(V)`.
* `TauCeti.OneSidedBound.AdmissibleData.isPosDef_goodFormsPeterssonForm`: the Petersson form on
  the good forms `D.goodForms V μ e T_char` is positive definite.
-/

public section

noncomputable section

open IsDedekindDomain IsLocalRing LinearMap MeasureTheory NumberField
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

variable [IsCMField (P.hostField (22 * D.e))]

/-- Short-circuit for instance search over the host field. -/
private local instance instOpensMeasurableSpaceInfiniteAdelicUnitaryGroupHost {ι : Type*}
    [Fintype ι] [DecidableEq ι] (s : ι → ℤˣ) :
    OpensMeasurableSpace (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s) :=
  inferInstance

/-- Short-circuit for instance search over the host field. -/
private local instance instBorelSpaceInfiniteAdelicUnitaryGroupHost {ι : Type*} [Fintype ι]
    [DecidableEq ι] (s : ι → ℤˣ) :
    BorelSpace (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s) :=
  inferInstance

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}
  (V : FramedHermitianSpace (P.hostField (22 * D.e)) s)
  (μ : Measure (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s))
  (e : infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s → ℂ)
  (T_char : ∀ w : D.auxiliaryPrimePlaces,
    MulChar (AlgebraicClosure (ResidueField
      (w.val.adicCompletionIntegers (P.hostField (22 * D.e))))) ℂ)

/-- The canonical inclusion of good forms on `V` into the forms of type `(μ, e)` on `V`. -/
private def goodFormsToFormsOfType :
    D.goodForms V μ e T_char →ₗ[ℂ] (V.formsOfType μ e).toSubmodule :=
  (V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)).subtype ∘ₗ
    (D.goodForms V μ e T_char).subtype

private theorem goodFormsToFormsOfType_injective :
    Function.Injective (D.goodFormsToFormsOfType V μ e T_char) :=
  Subtype.val_injective.comp Subtype.val_injective

variable [μ.IsHaarMeasure]

/-- The Petersson sesquilinear form over `Γ_V \ G(V)` restricted to the good forms
`D.goodForms V μ e T_char` on a framed hermitian space `V` with Haar measure `μ`. -/
def goodFormsPeterssonForm :
    D.goodForms V μ e T_char →ₗ⋆[ℂ] D.goodForms V μ e T_char →ₗ[ℂ] ℂ :=
  (((V.peterssonForm (V.rationalPoints.cutoffMeasure
      (adelicUnitaryGroup.prodHaar E s μ))).domRestrict₁₂
        (V.formsOfType μ e).toSubmodule (V.formsOfType μ e).toSubmodule).comp
    (D.goodFormsToFormsOfType V μ e T_char)).compl₂ (D.goodFormsToFormsOfType V μ e T_char)

/-- Evaluation of `goodFormsPeterssonForm` as the Petersson integral over `Γ_V \ G(V)`. -/
@[simp]
theorem goodFormsPeterssonForm_apply (x y : D.goodForms V μ e T_char) :
    D.goodFormsPeterssonForm V μ e T_char x y =
      adelicUnitaryGroup.petersson
        (V.rationalPoints.cutoffMeasure (adelicUnitaryGroup.prodHaar E s μ))
        x.val.val.val y.val.val.val :=
  V.peterssonForm_apply _ _

/-- The Petersson form on the good forms `D.goodForms V μ e T_char` is positive definite, making
`LinearMap.PairingSpace (D.goodFormsPeterssonForm V μ e T_char)` a complex inner product space. -/
instance isPosDef_goodFormsPeterssonForm :
    (D.goodFormsPeterssonForm V μ e T_char).IsPosDef := by
  have := V.isPosDef_domRestrict_peterssonForm (adelicUnitaryGroup.prodHaar E s μ)
    (V.formsOfType μ e).toSubmodule
  exact LinearMap.IsPosDef.comp_compl₂ _ (D.goodFormsToFormsOfType_injective V μ e T_char)

end TauCeti.OneSidedBound.AdmissibleData
