/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.DifferentialForm.Zero
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Distribution.TestFunction.Postcomp
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry

/-!
# Sobolev forms in degree zero

At the start of the de Rham complex, `W1p.equivWpForm` identifies a scalar Sobolev function
with a Sobolev zero-form. Its exterior derivative is the metric dual of its weak gradient.
The identification is isometric for the full graph norm, since the fibre isometry on the
value-gradient pair acts inside the `Lᵖ` norm. It carries test functions onto test zero-forms,
so it also identifies the two spaces defined by closure (`W1p0.equivWpForm0`).

The degree-zero construction uses `hasWeakExtDerivOn_zero_iff` on representatives and
`LinearIsometryEquiv.compLpₗᵢ` on the ambient jets.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace TestFunction
open scoped Distributions

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure] {Ω : Opens V}
  {p : ENNReal} [Fact (1 ≤ p)]

namespace W1p

variable (V) in
/-- Change the two coordinates of an ambient scalar jet into covectors of degrees zero and one. -/
private def jetEquiv : Sobolev1Jet V ≃ₗᵢ[ℝ] FormJet V 0 :=
  LinearIsometryEquiv.withLpProdCongr 2 (Covector.ofReal V) (Covector.ofVector V)

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
private theorem jetEquiv_apply_ae (J : Sobolev1JetLp μ Ω p) :
    (jetEquiv V).compLpₗᵢ p (μ.restrict Ω) J =ᵐ[μ.restrict Ω] fun x ↦ WithLp.toLp 2
      (Covector.ofReal V (Sobolev1JetLp.value J x),
        Covector.ofVector V (Sobolev1JetLp.gradient J x)) := by
  refine ((jetEquiv V).coeFn_compLpₗᵢ J).trans ?_
  filter_upwards [Sobolev1JetLp.value_apply_ae J, Sobolev1JetLp.gradient_apply_ae J] with x hv hd
  simp [jetEquiv, hv, hd]

private theorem jetEquiv_mem_iff (J : Sobolev1JetLp μ Ω p) :
    (jetEquiv V).compLpₗᵢ p (μ.restrict Ω) J ∈ wpFormSubmodule μ Ω p 0 ↔
      J ∈ w1pSubmodule μ Ω p := by
  rw [mem_wpFormSubmodule_iff, mem_w1pSubmodule_iff_hasWeakFDerivOn,
    ← hasWeakExtDerivOn_zero_iff]
  have hv := (jetEquiv_apply_ae J).fun_comp WithLp.fst
  have hd := (jetEquiv_apply_ae J).fun_comp WithLp.snd
  simp only [Function.comp_def, WithLp.toLp_fst, WithLp.toLp_snd,
    Covector.ofReal_apply, Covector.ofVector_apply] at hv hd
  simp only [ContinuousAlternatingMap.constOfIsEmptyLIE_apply,
    ContinuousAlternatingMap.ofSubsingletonLIE_apply, Sobolev1JetLp.candidateWeakFDeriv_def]
  exact ⟨fun h ↦ (h.congr_ae hv).congr_ae_deriv hd,
    fun h ↦ (h.congr_ae hv.symm).congr_ae_deriv hd.symm⟩

variable (μ Ω p) in
/-- Scalar Sobolev functions as Sobolev zero-forms, preserving the graph norm. -/
def equivWpForm : W1p μ Ω p ≃ₗᵢ[ℝ] WpForm μ Ω p 0 :=
  let e := (jetEquiv V).compLpₗᵢ p (μ.restrict Ω)
  (e.submoduleMap (w1pSubmodule μ Ω p).toSubmodule).trans
    (LinearIsometryEquiv.ofEq _ (wpFormSubmodule μ Ω p 0).toSubmodule (by
      apply Submodule.ext
      intro K
      obtain ⟨J, rfl⟩ := e.surjective K
      simpa using (jetEquiv_mem_iff J).symm))

private theorem coe_equivWpForm (u : W1p μ Ω p) :
    (equivWpForm μ Ω p u).val = (jetEquiv V).compLpₗᵢ p (μ.restrict Ω) u.val := by
  simp [equivWpForm]

/-- The value of the zero-form is the scalar value read as a degree-zero covector. -/
@[simp]
theorem value_equivWpForm (u : W1p μ Ω p) :
    WpForm.value (equivWpForm μ Ω p u) =
      (Covector.ofReal V).compLpₗᵢ p (μ.restrict Ω) (value u) := by
  apply Lp.ext
  refine (WpForm.coeFn_value _).trans (Filter.EventuallyEq.trans ?_
    ((Covector.ofReal V).coeFn_compLpₗᵢ (value u)).symm)
  filter_upwards [jetEquiv_apply_ae u.val] with x hx
  simp [coe_equivWpForm, hx, value_coe]

/-- The weak exterior derivative of a zero-form is the metric dual of the weak gradient. -/
@[simp]
theorem extDeriv_equivWpForm (u : W1p μ Ω p) :
    WpForm.extDeriv (equivWpForm μ Ω p u) =
      (Covector.ofVector V).compLpₗᵢ p (μ.restrict Ω) (gradient u) := by
  apply Lp.ext
  refine (WpForm.coeFn_extDeriv _).trans (Filter.EventuallyEq.trans ?_
    ((Covector.ofVector V).coeFn_compLpₗᵢ (gradient u)).symm)
  filter_upwards [jetEquiv_apply_ae u.val] with x hx
  simp [coe_equivWpForm, hx, gradient_coe]

/-- Recover the scalar value from a zero-form. -/
@[simp]
theorem value_equivWpForm_symm (u : WpForm μ Ω p 0) :
    value ((equivWpForm μ Ω p).symm u) =
      (Covector.ofReal V).symm.compLpₗᵢ p (μ.restrict Ω) (WpForm.value u) := by
  rw [← LinearIsometryEquiv.compLpₗᵢ_symm, LinearIsometryEquiv.eq_symm_apply,
    ← value_equivWpForm, LinearIsometryEquiv.apply_symm_apply]

/-- Recover the weak gradient from the exterior derivative of a zero-form. -/
@[simp]
theorem gradient_equivWpForm_symm (u : WpForm μ Ω p 0) :
    gradient ((equivWpForm μ Ω p).symm u) =
      (Covector.ofVector V).symm.compLpₗᵢ p (μ.restrict Ω) (WpForm.extDeriv u) := by
  rw [← LinearIsometryEquiv.compLpₗᵢ_symm, LinearIsometryEquiv.eq_symm_apply,
    ← extDeriv_equivWpForm, LinearIsometryEquiv.apply_symm_apply]

/-- The degree-zero identification sends scalar test functions to the same test zero-forms. -/
@[simp]
theorem equivWpForm_ofTestFunctionₗ (φ : 𝓓(Ω, ℝ)) :
    equivWpForm μ Ω p (ofTestFunctionₗ μ Ω p φ) =
      WpForm.ofTestFunctionL (postcompCLE (Covector.ofReal V).toContinuousLinearEquiv φ) := by
  apply WpForm.ext
  rw [value_equivWpForm, WpForm.value_ofTestFunctionL]
  apply Lp.ext
  refine ((Covector.ofReal V).coeFn_compLpₗᵢ _).trans
    (Filter.EventuallyEq.trans ?_ (coeFn_ambientToLp _).symm)
  filter_upwards [value_ofTestFunctionₗ_ae (mu := μ) (p := p) φ] with x hx
  rw [hx]
  simp

/-- The inverse identification reads test zero-forms as scalar test functions. -/
@[simp]
theorem equivWpForm_symm_ofTestFunctionL (φ : 𝓓(Ω, Covector V 0)) :
    (equivWpForm μ Ω p).symm (WpForm.ofTestFunctionL φ) =
      ofTestFunctionₗ μ Ω p (postcompCLE (Covector.ofReal V).toContinuousLinearEquiv.symm φ) := by
  rw [LinearIsometryEquiv.symm_apply_eq, equivWpForm_ofTestFunctionₗ,
    ← postcompCLE_symm, ContinuousLinearEquiv.apply_symm_apply]

/-- A scalar Sobolev function has zero boundary values exactly when its zero-form does. -/
@[simp]
theorem equivWpForm_mem_wpForm0Submodule_iff (u : W1p μ Ω p) :
    equivWpForm μ Ω p u ∈ wpForm0Submodule μ Ω p 0 ↔ u ∈ w1p0Submodule μ Ω p := by
  let e := equivWpForm μ Ω p
  let t : 𝓓(Ω, ℝ) ≃L[ℝ] 𝓓(Ω, Covector V 0) :=
    postcompCLE (Covector.ofReal V).toContinuousLinearEquiv
  have hr : e '' Set.range (ofTestFunctionₗ μ Ω p) = Set.range WpForm.ofTestFunctionL := by
    rw [← Set.range_comp, ← t.surjective.range_comp WpForm.ofTestFunctionL]
    exact congrArg Set.range (funext fun φ ↦ equivWpForm_ofTestFunctionₗ φ)
  have hc := e.isometry.isEmbedding.closure_eq_preimage_closure_image
    (Set.range (ofTestFunctionₗ μ Ω p))
  rw [hr, ← coe_w1p0Submodule] at hc
  rw [mem_wpForm0Submodule_iff]
  simpa only [Set.mem_preimage, SetLike.mem_coe] using (Set.ext_iff.mp hc u).symm

@[simp]
theorem equivWpForm_symm_mem_w1p0Submodule_iff (u : WpForm μ Ω p 0) :
    (equivWpForm μ Ω p).symm u ∈ w1p0Submodule μ Ω p ↔ u ∈ wpForm0Submodule μ Ω p 0 := by
  rw [← equivWpForm_mem_wpForm0Submodule_iff, LinearIsometryEquiv.apply_symm_apply]

end W1p

namespace W1p0

variable (μ Ω p) in
/-- The degree-zero isometry restricted to the closures of test functions and test forms. -/
def equivWpForm0 : W1p0 μ Ω p ≃ₗᵢ[ℝ] WpForm0 μ Ω p 0 :=
  let e := W1p.equivWpForm μ Ω p
  (e.submoduleMap (w1p0Submodule μ Ω p).toSubmodule).trans
    (LinearIsometryEquiv.ofEq _ (wpForm0Submodule μ Ω p 0).toSubmodule (by
      apply Submodule.ext
      intro v
      obtain ⟨u, rfl⟩ := e.surjective v
      simp [e]))

@[simp]
theorem coe_equivWpForm0 (u : W1p0 μ Ω p) :
    (equivWpForm0 μ Ω p u : WpForm μ Ω p 0) = W1p.equivWpForm μ Ω p u.val := by
  simp [equivWpForm0]

@[simp]
theorem coe_equivWpForm0_symm (u : WpForm0 μ Ω p 0) :
    ((equivWpForm0 μ Ω p).symm u : W1p μ Ω p) = (W1p.equivWpForm μ Ω p).symm u.val := by
  rw [LinearIsometryEquiv.eq_symm_apply, ← coe_equivWpForm0,
    LinearIsometryEquiv.apply_symm_apply]

end W1p0

end TauCeti
