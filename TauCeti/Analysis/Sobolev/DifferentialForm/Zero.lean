/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Covector
public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.Analysis.Sobolev.DifferentialForm.Wp
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Normed.Operator.LinearIsometry
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Sobolev differential forms with zero boundary values

`TauCeti.WpForm0 μ Ω p k` is the closure of test forms in the graph norm of the exterior
derivative. At `p = 2` this gives the domain `TauCeti.HForm0` of the minimal exterior derivative
in the relative de Rham complex. No regularity of the boundary is needed.

The exterior derivative preserves the boundary condition (`TauCeti.WpForm0.extDerivForm`).
Extension by zero to any larger open set is a linear isometry commuting with this differential
(`TauCeti.WpForm0.extendByZeroₗᵢ`). In particular, extending to the whole space introduces no
extra distributional derivative on the boundary. Both statements apply also at `p = ∞` when
the boundary condition is defined by the same closure.

For finite exponents the values of zero-boundary forms are dense in `Lᵖ`. In top degree
the value map is an isometric equivalence (`TauCeti.WpForm0.valueEquivOfFinrankLE`).

The construction follows the test-function closure and isometric extension of `TauCeti.Wkp0`,
using the single jet `(φ, dφ)` and the density of test forms in the closure.

## References

* D. N. Arnold, R. S. Falk, R. Winther, *Finite element exterior calculus, homological techniques,
  and applications*, Acta Numerica 15 (2006), §2.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace TestFunction
open scoped Distributions ENNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section

variable {Ω : Opens V} {k : ℕ}

namespace WpForm

/-- The pair of a test form and its derivative as a single compactly supported test field. -/
private def testJet : 𝓓(Ω, Covector V k) →L[ℝ] 𝓓(Ω, FormJet V k) :=
  postcompCLM (WithLp.inlL2 ℝ _ _) +
    postcompCLM (WithLp.inrL2 ℝ _ _) ∘L covectorExtDerivCLM

private theorem testJet_apply (φ : 𝓓(Ω, Covector V k)) (x : V) :
    testJet φ x = WithLp.toLp 2 (φ x, covectorExtDerivCLM φ x) := by
  simp [testJet, postcompCLM_apply, ← WithLp.toLp_add]

end WpForm

end

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {Ω Ω' Ω'' : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

namespace WpForm

/-- Embed test forms in the graph space by pairing each form with its classical exterior
derivative. -/
def ofTestFunctionL : 𝓓(Ω, Covector V k) →L[ℝ] WpForm μ Ω p k :=
  (ambientToLp ℝ p (μ.restrict Ω) ∘L testJet).codRestrict (wpFormSubmodule μ Ω p k).toSubmodule
    fun φ ↦ by
      apply (mem_wpFormSubmodule_iff _).2
      have h : ContDiffOn ℝ 1 (φ : V → Covector V k) Ω :=
        (φ.contDiff.of_le (by simp)).contDiffOn
      have he := coeFn_ambientToLp (𝕜 := ℝ) (p := p) (ν := μ.restrict Ω) (testJet φ)
      refine (h.hasWeakExtDerivOn_extDeriv.congr_ae ?_).congr_ae_deriv ?_ <;>
        filter_upwards [he] with x hx <;> simp [hx, testJet_apply]

private theorem coe_ofTestFunctionL (φ : 𝓓(Ω, Covector V k)) :
    (ofTestFunctionL (μ := μ) (p := p) φ : Lp (FormJet V k) p (μ.restrict Ω)) =
      ambientToLp ℝ p (μ.restrict Ω) (testJet φ) := (rfl)

/-- The jet of an embedded test form is represented by the pair of the form and its
classical exterior derivative. -/
theorem coeFn_ofTestFunctionL (φ : 𝓓(Ω, Covector V k)) :
    (ofTestFunctionL (μ := μ) (p := p) φ : Lp (FormJet V k) p (μ.restrict Ω)) =ᵐ[μ.restrict Ω]
      fun x ↦ WithLp.toLp 2 (φ x, covectorExtDerivCLM φ x) := by
  rw [coe_ofTestFunctionL]
  exact (coeFn_ambientToLp _).trans (.of_eq (funext (testJet_apply φ)))

/-- The value of an embedded test form is its own `Lᵖ` class. -/
@[simp]
theorem value_ofTestFunctionL (φ : 𝓓(Ω, Covector V k)) :
    value (ofTestFunctionL φ) = ambientToLp ℝ p (μ.restrict Ω) φ := by
  apply Lp.ext
  refine (coeFn_value _).trans (Filter.EventuallyEq.trans ?_ (coeFn_ambientToLp φ).symm)
  filter_upwards [coeFn_ofTestFunctionL (μ := μ) (p := p) φ] with x hx
  rw [hx, WithLp.toLp_fst]

/-- The weak derivative of an embedded test form is the class of its test-form derivative. -/
@[simp]
theorem extDeriv_ofTestFunctionL (φ : 𝓓(Ω, Covector V k)) :
    extDeriv (ofTestFunctionL φ) = ambientToLp ℝ p (μ.restrict Ω) (covectorExtDerivCLM φ) := by
  apply Lp.ext
  refine (coeFn_extDeriv _).trans (Filter.EventuallyEq.trans ?_ (coeFn_ambientToLp _).symm)
  filter_upwards [coeFn_ofTestFunctionL (μ := μ) (p := p) φ] with x hx
  rw [hx, WithLp.toLp_snd]

/-- Exterior differentiation commutes with embedding a test form in the graph space. -/
@[simp]
theorem extDerivForm_ofTestFunctionL (φ : 𝓓(Ω, Covector V k)) :
    extDerivForm (ofTestFunctionL φ) =
      ofTestFunctionL (μ := μ) (p := p) (covectorExtDerivCLM φ) :=
  ext (by simp)

/-- The embedding of test forms in the graph space is injective. -/
theorem ofTestFunctionL_injective :
    Function.Injective (ofTestFunctionL (μ := μ) (Ω := Ω) (p := p) (k := k)) := by
  intro φ ψ h
  apply ambientToLp_restrict_injective (𝕜 := ℝ) (μ := μ) (p := p)
  simpa only [value_ofTestFunctionL] using congrArg value h

end WpForm

variable (μ Ω p k) in
/-- The closed subspace of `WᵖΛᵏ(Ω)` generated by test forms. -/
def wpForm0Submodule : ClosedSubmodule ℝ (WpForm μ Ω p k) :=
  (LinearMap.range WpForm.ofTestFunctionL.toLinearMap).closure

/-- Zero boundary values mean approximability by test forms in the graph norm. -/
theorem mem_wpForm0Submodule_iff (u : WpForm μ Ω p k) :
    u ∈ wpForm0Submodule μ Ω p k ↔ u ∈ closure (Set.range WpForm.ofTestFunctionL) := by
  rw [wpForm0Submodule, SetLike.mem_coe.symm, Submodule.coe_closure, LinearMap.coe_range]
  rfl

/-- Every test form has zero boundary values. -/
@[simp]
theorem WpForm.ofTestFunctionL_mem_wpForm0Submodule (φ : 𝓓(Ω, Covector V k)) :
    ofTestFunctionL φ ∈ wpForm0Submodule μ Ω p k :=
  (mem_wpForm0Submodule_iff _).2 (subset_closure ⟨φ, rfl⟩)

variable (μ Ω p k) in
/-- The graph-norm closure `WᵖΛᵏ₀(Ω)` of smooth compactly supported forms on `Ω`. -/
abbrev WpForm0 := (wpForm0Submodule μ Ω p k).toSubmodule

/-- The graph space with zero boundary values is complete. -/
instance : CompleteSpace (WpForm0 μ Ω p k) :=
  (wpForm0Submodule μ Ω p k).isClosed.completeSpace_coe

variable (μ Ω k) in
/-- The Hilbert space `HΛᵏ₀(Ω)` of square-integrable forms with square-integrable weak exterior
derivative and zero boundary values. -/
abbrev HForm0 := WpForm0 μ Ω 2 k

namespace WpForm0

/-- The inclusion of test forms into the zero-boundary graph space. -/
def ofTestFunctionL : 𝓓(Ω, Covector V k) →L[ℝ] WpForm0 μ Ω p k :=
  WpForm.ofTestFunctionL.codRestrict (wpForm0Submodule μ Ω p k).toSubmodule
    WpForm.ofTestFunctionL_mem_wpForm0Submodule

/-- Forgetting the boundary condition gives the usual test-form embedding. -/
@[simp]
theorem coe_ofTestFunctionL (φ : 𝓓(Ω, Covector V k)) :
    (ofTestFunctionL (μ := μ) (p := p) φ : WpForm μ Ω p k) = WpForm.ofTestFunctionL φ := (rfl)

/-- Test forms are dense in the zero-boundary graph space. -/
theorem denseRange_ofTestFunctionL :
    DenseRange (ofTestFunctionL (μ := μ) (Ω := Ω) (p := p) (k := k)) := by
  unfold ofTestFunctionL WpForm0 wpForm0Submodule
  exact ContinuousLinearMap.denseRange_codRestrict_topologicalClosure WpForm.ofTestFunctionL

/-- The exterior derivative of a form with zero boundary values has zero boundary values. -/
theorem extDerivForm_mem (u : WpForm0 μ Ω p k) :
    WpForm.extDerivForm u ∈ wpForm0Submodule μ Ω p (k + 1) := by
  refine denseRange_ofTestFunctionL.induction_on u
    ((wpForm0Submodule μ Ω p (k + 1)).isClosed.preimage
      (WpForm.extDerivForm.continuous.comp continuous_subtypeVal)) ?_
  intro φ
  simp

/-- The bounded differential on the zero-boundary graph spaces. -/
def extDerivForm : WpForm0 μ Ω p k →L[ℝ] WpForm0 μ Ω p (k + 1) :=
  (WpForm.extDerivForm ∘L (wpForm0Submodule μ Ω p k).toSubmodule.subtypeL).codRestrict
    (wpForm0Submodule μ Ω p (k + 1)).toSubmodule extDerivForm_mem

/-- Forgetting the boundary condition commutes with the differential. -/
@[simp]
theorem coe_extDerivForm (u : WpForm0 μ Ω p k) :
    (extDerivForm u : WpForm μ Ω p (k + 1)) = WpForm.extDerivForm u := (rfl)

/-- The differential on zero-boundary spaces acts classically on embedded test forms. -/
@[simp]
theorem extDerivForm_ofTestFunctionL (φ : 𝓓(Ω, Covector V k)) :
    extDerivForm (ofTestFunctionL φ) =
      ofTestFunctionL (μ := μ) (p := p) (covectorExtDerivCLM φ) :=
  Subtype.ext (by simp)

/-- The zero-boundary exterior derivative squares to zero. -/
@[simp]
theorem extDerivForm_extDerivForm (u : WpForm0 μ Ω p k) :
    extDerivForm (extDerivForm u) = 0 :=
  Subtype.ext (WpForm.ext (by simp))

/-! ### Extension by zero -/

/-- The jet of an extended test form is the extension of the original jet. -/
private theorem extend_testJet {ν : Measure V} [IsFiniteMeasureOnCompacts ν]
    (h : Ω ≤ Ω') (φ : 𝓓(Ω, Covector V k)) :
    extendByZeroLpₗᵢ ℝ ν Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr h)
        (ambientToLp ℝ p (ν.restrict Ω) (WpForm.testJet φ)) =
      ambientToLp ℝ p (ν.restrict Ω') (WpForm.testJet (monoCLM ℝ φ : 𝓓(Ω', Covector V k))) := by
  refine extendByZeroLpₗᵢ_eq_of_ae_eq ℝ Ω.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr h)
    ((subset_tsupport _).trans (WpForm.testJet φ).tsupport_subset) (coeFn_ambientToLp _) ?_
  refine (coeFn_ambientToLp _).trans (.of_eq ?_)
  funext x
  simp [WpForm.testJet_apply, covectorExtDerivCLM_monoCLM, monoCLM_apply, h]

private theorem norm_ofTestFunctionL_monoCLM (h : Ω ≤ Ω') (φ : 𝓓(Ω, Covector V k)) :
    ‖ofTestFunctionL (μ := μ) (Ω := Ω') (p := p) (monoCLM ℝ φ)‖ =
      ‖ofTestFunctionL (μ := μ) (p := p) φ‖ := by
  simp only [← Submodule.norm_coe, coe_ofTestFunctionL, WpForm.coe_ofTestFunctionL]
  rw [← extend_testJet h, LinearIsometry.norm_map]

-- Give the extension lemmas the bounded scalar action directly, as instance search
-- through both layers of submodules fails to find it.
local instance : IsBoundedSMul ℝ (WpForm0 μ Ω p k) :=
  NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := WpForm0 μ Ω p k)

/-- Extension by zero to a larger open set is a linear isometry of zero-boundary graph
spaces. Taking `Ω' = ⊤` gives the extension to the whole space. -/
def extendByZeroₗᵢ (h : Ω ≤ Ω') : WpForm0 μ Ω p k →ₗᵢ[ℝ] WpForm0 μ Ω' p k := by
  refine LinearMap.extendOfIsometry (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := 𝓓(Ω, Covector V k)) (Eₗ := WpForm0 μ Ω p k) (F := WpForm0 μ Ω' p k)
    (ofTestFunctionL.toLinearMap.comp (monoCLM ℝ).toLinearMap)
    (e := ofTestFunctionL.toLinearMap) ?_ ?_
  · exact denseRange_ofTestFunctionL (μ := μ) (Ω := Ω) (p := p) (k := k)
  · exact norm_ofTestFunctionL_monoCLM (μ := μ) (p := p) (k := k) h

/-- A test form extends to the same test form on the larger open set. -/
@[simp]
theorem extendByZeroₗᵢ_ofTestFunctionL (h : Ω ≤ Ω') (φ : 𝓓(Ω, Covector V k)) :
    extendByZeroₗᵢ h (ofTestFunctionL (μ := μ) (p := p) φ) =
      ofTestFunctionL (monoCLM ℝ φ) := by
  rw [extendByZeroₗᵢ]
  rw [← ContinuousLinearMap.coe_coe (ofTestFunctionL (μ := μ) (Ω := Ω) (p := p) (k := k))]
  rw [LinearMap.extendOfIsometry_eq]
  rfl

/-- Extension acts by zero extension on the entire jet in `Lᵖ`. -/
@[simp]
theorem coe_extendByZeroₗᵢ (h : Ω ≤ Ω') (u : WpForm0 μ Ω p k) :
    ((extendByZeroₗᵢ h u : WpForm μ Ω' p k) : Lp (FormJet V k) p (μ.restrict Ω')) =
      extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr h)
        (u : WpForm μ Ω p k) := by
  refine denseRange_ofTestFunctionL.induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro φ
  simp only [extendByZeroₗᵢ_ofTestFunctionL, coe_ofTestFunctionL, WpForm.coe_ofTestFunctionL]
  exact (extend_testJet h φ).symm

/-- The value of an extended form is its value extended by zero. -/
@[simp]
theorem value_extendByZeroₗᵢ (h : Ω ≤ Ω') (u : WpForm0 μ Ω p k) :
    WpForm.value (extendByZeroₗᵢ h u : WpForm μ Ω' p k) =
      extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr h)
        (WpForm.value (u : WpForm μ Ω p k)) := by
  apply Lp.ext
  refine (WpForm.coeFn_value _).trans ?_
  rw [coe_extendByZeroₗᵢ]
  exact (coeFn_extendByZeroLpₗᵢ_comp ℝ _ _ WithLp.fst (by simp)
    (WpForm.coeFn_value (u : WpForm μ Ω p k))).symm

/-- Extension by zero commutes with the differential of the zero-boundary complex. -/
@[simp]
theorem extDerivForm_extendByZeroₗᵢ (h : Ω ≤ Ω') (u : WpForm0 μ Ω p k) :
    extDerivForm (extendByZeroₗᵢ h u) = extendByZeroₗᵢ h (extDerivForm u) := by
  refine denseRange_ofTestFunctionL.induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro φ
  simp

/-- The weak exterior derivative of the extension is exactly the zero extension of the
weak exterior derivative, even across the boundary of the original domain. -/
@[simp]
theorem extDeriv_extendByZeroₗᵢ (h : Ω ≤ Ω') (u : WpForm0 μ Ω p k) :
    WpForm.extDeriv (extendByZeroₗᵢ h u : WpForm μ Ω' p k) =
      extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr h)
        (WpForm.extDeriv (u : WpForm μ Ω p k)) := by
  simpa only [coe_extDerivForm, WpForm.value_extDerivForm, value_extendByZeroₗᵢ] using
    congrArg (fun v : WpForm0 μ Ω' p (k + 1) ↦ WpForm.value (v : WpForm μ Ω' p (k + 1)))
      (extDerivForm_extendByZeroₗᵢ h u)

/-- Extending to the same domain does nothing. -/
@[simp]
theorem extendByZeroₗᵢ_self (u : WpForm0 μ Ω p k) : extendByZeroₗᵢ le_rfl u = u := by
  apply Subtype.ext
  apply WpForm.ext
  simp [extendByZeroLpₗᵢ_self]

/-- Zero extensions compose along inclusions. -/
@[simp]
theorem extendByZeroₗᵢ_extendByZeroₗᵢ (h : Ω ≤ Ω') (h' : Ω' ≤ Ω'') (u : WpForm0 μ Ω p k) :
    extendByZeroₗᵢ h' (extendByZeroₗᵢ h u) = extendByZeroₗᵢ (h.trans h') u := by
  apply Subtype.ext
  apply WpForm.ext
  simp [extendByZeroLpₗᵢ_extendByZeroLpₗᵢ]

/-! ### Values in Lᵖ -/

/-- For finite exponents, even forms with zero boundary values are dense in `Lᵖ`. -/
theorem denseRange_value (hp : p ≠ ∞) :
    DenseRange (fun u : WpForm0 μ Ω p k ↦ WpForm.value (u : WpForm μ Ω p k)) := by
  refine (denseRange_ambientToLp_restrict (Ω := Ω) (μ := μ) (F := Covector V k)
    (n := ⊤) hp).mono ?_
  rintro _ ⟨φ, rfl⟩
  exact ⟨ofTestFunctionL φ, by simp⟩

/-- In top degree (and above), every `Lᵖ` form for finite `p` has zero boundary values.
The graph norm reduces to the `Lᵖ` norm because the next degree vanishes. -/
def valueEquivOfFinrankLE (hk : Module.finrank ℝ V ≤ k) (hp : p ≠ ∞) :
    WpForm0 μ Ω p k ≃ₗᵢ[ℝ] Lp (Covector V k) p (μ.restrict Ω) :=
  let i : WpForm0 μ Ω p k →ₗᵢ[ℝ] Lp (Covector V k) p (μ.restrict Ω) :=
    { toLinearMap := WpForm.value.toLinearMap.comp (wpForm0Submodule μ Ω p k).toSubmodule.subtype
      norm_map' := fun u ↦ by
        have hd : WpForm.extDeriv (u : WpForm μ Ω p k) = 0 := by
          apply Lp.ext
          filter_upwards [Lp.coeFn_zero (Covector V (k + 1)) p (μ.restrict Ω)] with x hx
          rw [hx, Pi.zero_apply]
          apply Covector.ext
          rw [Covector.ofCovector_zero]
          exact ContinuousAlternatingMap.eq_zero_of_finrank_lt _
            (by simpa using Nat.lt_succ_of_le hk)
        refine le_antisymm (WpForm.norm_value_le _) ?_
        simpa only [hd, norm_zero, add_zero, LinearMap.comp_apply,
          Submodule.subtype_apply, ContinuousLinearMap.coe_coe, Submodule.norm_coe] using
          WpForm.norm_le_norm_value_add_norm_extDeriv (u : WpForm μ Ω p k) }
  LinearIsometry.equivOfDenseRange (E := WpForm0 μ Ω p k)
    (F := Lp (Covector V k) p (μ.restrict Ω)) (σ₁₂ := RingHom.id ℝ) i
    (denseRange_value (μ := μ) (Ω := Ω) (k := k) hp)

/-- The top-degree identification takes a zero-boundary form to its underlying value. -/
@[simp]
theorem valueEquivOfFinrankLE_apply (hk : Module.finrank ℝ V ≤ k) (hp : p ≠ ∞)
    (u : WpForm0 μ Ω p k) :
    valueEquivOfFinrankLE hk hp u = WpForm.value (u : WpForm μ Ω p k) := by
  unfold valueEquivOfFinrankLE
  exact congrFun (LinearIsometry.coe_equivOfDenseRange (E := WpForm0 μ Ω p k)
    (F := Lp (Covector V k) p (μ.restrict Ω)) (σ₁₂ := RingHom.id ℝ) _ _) u

/-- The inverse top-degree identification realizes the prescribed `Lᵖ` form. -/
@[simp]
theorem value_symm_valueEquivOfFinrankLE (hk : Module.finrank ℝ V ≤ k) (hp : p ≠ ∞)
    (u : Lp (Covector V k) p (μ.restrict Ω)) :
    WpForm.value ((valueEquivOfFinrankLE hk hp).symm u : WpForm μ Ω p k) = u := by
  rw [← valueEquivOfFinrankLE_apply hk hp, LinearIsometryEquiv.apply_symm_apply]

end WpForm0

end TauCeti
