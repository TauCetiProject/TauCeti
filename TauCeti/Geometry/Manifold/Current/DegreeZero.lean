/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.Dirac
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# Test zero-forms are compactly supported smooth functions

A zero-form on a manifold `M` is the same as a function: an alternating map on the empty tuple of
tangent vectors is determined by its single value. This file makes the identification explicit for
test forms. The **function of a test zero-form** `s`
(`TauCeti.TestForm.toFunction s : C^∞⟮I, M; ℝ⟯`) is its zero-form evaluated on the empty tuple; it
is smooth with compact support (`TauCeti.TestForm.hasCompactSupport_toFunction`). It inverts the
test zero-form `TauCeti.TestForm.ofFunction χ` of a compactly supported smooth function `χ`:

* `TauCeti.TestForm.toFunction_ofFunction`: `toFunction (ofFunction χ) = χ`;
* `TauCeti.TestForm.ofFunction_toFunction`: `ofFunction (toFunction s) = s`;

so every test zero-form is the test form of a unique compactly supported smooth function
(`TauCeti.TestForm.exists_eq_ofFunction`, `TauCeti.TestForm.ofFunction_inj`). The assignment is
linear (`TauCeti.TestForm.toFunctionₗ`, `TauCeti.TestForm.ofFunction_add`,
`TauCeti.TestForm.ofFunction_smul`) and injective, with range the compactly supported smooth
functions (`TauCeti.TestForm.mem_range_toFunctionₗ_iff`).

For zero-currents this gives their explicit evaluation: a zero-current is determined by its values
`T (ofFunction χ)` on compactly supported smooth functions (`TauCeti.Current.ext_ofFunction`), and
the Dirac current at `x` evaluates a test zero-form at `x`,
`dirac x s = toFunction s x` (`TauCeti.Current.dirac_apply_eq_toFunction`), so
`dirac x (ofFunction χ) = χ x` (`TauCeti.Current.dirac_ofFunction`).

## References

* G. de Rham, *Variétés différentiables*, Hermann, 1955, Chapter III (currents on manifolds as
  continuous linear functionals on compactly supported smooth forms).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- An alternating map on the empty tuple vanishes exactly when its value vanishes. -/
private theorem alternatingMap_fin_zero_apply_eq_zero_iff {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] (α : V [⋀^Fin 0]→L[ℝ] ℝ) : α 0 = 0 ↔ α = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; rfl⟩
  ext v
  rw [Subsingleton.elim v 0, h]
  rfl

namespace TestForm

/-- The **function of a test zero-form** `s`: the value of its zero-form
`TauCeti.TestForm.formEquiv s` on the empty tuple of tangent vectors. It is a smooth function with
compact support (`TauCeti.TestForm.hasCompactSupport_toFunction`). -/
def toFunction (s : TestForm I M 0) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ formEquiv s x 0, by
    have h : IsSmoothForm I ∞ (⇑(formEquiv s) : RoughForm I M ℝ 0) :=
      (isSmoothForm_def ∞ _).2 (formEquiv s).contMDiff
    rw [RoughForm.eq_ofFunction (⇑(formEquiv s) : RoughForm I M ℝ 0)] at h
    exact isSmoothForm_ofFunction_iff.1 h⟩

@[simp]
theorem toFunction_apply (s : TestForm I M 0) (x : M) : toFunction s x = formEquiv s x 0 :=
  (rfl)

/-- The zero-form of a test zero-form is the zero-form of its function. -/
theorem formEquiv_apply_apply_eq_toFunction (s : TestForm I M 0) (x : M)
    (v : Fin 0 → TangentSpace I x) : formEquiv s x v = toFunction s x := by
  rw [toFunction_apply, Subsingleton.elim v 0]

/-- The function of a test zero-form vanishes exactly where the test form does. -/
theorem toFunction_apply_eq_zero_iff {s : TestForm I M 0} {x : M} :
    toFunction s x = 0 ↔ s x = 0 := by
  rw [toFunction_apply, alternatingMap_fin_zero_apply_eq_zero_iff, formEquiv_apply_eq_zero_iff]

/-- The function of a test zero-form has compact support. -/
theorem hasCompactSupport_toFunction (s : TestForm I M 0) : HasCompactSupport (toFunction s) := by
  have h : Function.support (toFunction s) = {x | formEquiv s x ≠ 0} := by
    ext x
    simp only [Function.mem_support, mem_ofPred_eq, toFunction_apply, ne_eq,
      alternatingMap_fin_zero_apply_eq_zero_iff]
  rw [HasCompactSupport, tsupport, h]
  exact (formEquiv s).isCompact_tsupport

/-- The function of the test zero-form of a compactly supported smooth function `χ` is `χ`. -/
@[simp]
theorem toFunction_ofFunction (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ) :
    toFunction (ofFunction χ hχ) = χ := by
  ext x
  rw [toFunction_apply, formEquiv_ofFunction_apply]

/-- A test zero-form is the test form of its function. -/
@[simp]
theorem ofFunction_toFunction (s : TestForm I M 0) :
    ofFunction (toFunction s) (hasCompactSupport_toFunction s) = s := by
  apply formEquiv.injective
  ext x v
  rw [formEquiv_ofFunction_apply, formEquiv_apply_apply_eq_toFunction]

/-- A test zero-form is determined by its function. -/
theorem toFunction_injective : Function.Injective (toFunction (I := I) (M := M)) := fun s t h ↦ by
  rw [← ofFunction_toFunction s, ← ofFunction_toFunction t]
  simp_rw [h]

/-- Test zero-forms with the same function are equal. -/
theorem ext_toFunction {s t : TestForm I M 0} (h : ∀ x, toFunction s x = toFunction t x) :
    s = t :=
  toFunction_injective (ContMDiffMap.ext h)

/-- **Every test zero-form is the test form of a compactly supported smooth function.** -/
theorem exists_eq_ofFunction (s : TestForm I M 0) :
    ∃ (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ), s = ofFunction χ hχ :=
  ⟨toFunction s, hasCompactSupport_toFunction s, (ofFunction_toFunction s).symm⟩

/-- The test zero-forms of two compactly supported smooth functions agree exactly when the
functions do. -/
theorem ofFunction_inj {χ ψ : C^∞⟮I, M; ℝ⟯} (hχ : HasCompactSupport χ)
    (hψ : HasCompactSupport ψ) : ofFunction χ hχ = ofFunction ψ hψ ↔ χ = ψ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  rw [← toFunction_ofFunction χ hχ, h, toFunction_ofFunction]

@[simp]
theorem toFunction_add (s t : TestForm I M 0) :
    toFunction (s + t) = toFunction s + toFunction t := by
  ext x
  change formEquiv (s + t) x 0 = formEquiv s x 0 + formEquiv t x 0
  rw [formEquiv.map_add, BundleTest.add_apply]
  rfl

@[simp]
theorem toFunction_smul (c : ℝ) (s : TestForm I M 0) : toFunction (c • s) = c • toFunction s := by
  ext x
  change formEquiv (c • s) x 0 = c • formEquiv s x 0
  rw [formEquiv.map_smul, BundleTest.smul_apply]
  rfl

@[simp]
theorem toFunction_zero : toFunction (0 : TestForm I M 0) = 0 := by
  simpa using toFunction_smul (0 : ℝ) (0 : TestForm I M 0)

/-- The function of a test zero-form, as a linear map. It is injective
(`TauCeti.TestForm.toFunction_injective`) with range the compactly supported smooth functions
(`TauCeti.TestForm.mem_range_toFunctionₗ_iff`). -/
def toFunctionₗ : TestForm I M 0 →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun := toFunction
  map_add' := toFunction_add
  map_smul' := toFunction_smul

@[simp]
theorem toFunctionₗ_apply (s : TestForm I M 0) : toFunctionₗ s = toFunction s :=
  (rfl)

/-- The functions of test zero-forms are exactly the compactly supported smooth functions. -/
theorem mem_range_toFunctionₗ_iff {χ : C^∞⟮I, M; ℝ⟯} :
    χ ∈ LinearMap.range (toFunctionₗ (I := I) (M := M)) ↔ HasCompactSupport χ := by
  refine ⟨?_, fun hχ ↦ ⟨ofFunction χ hχ, toFunction_ofFunction χ hχ⟩⟩
  rintro ⟨s, rfl⟩
  exact hasCompactSupport_toFunction s

/-- The test zero-form of a sum is the sum of the test zero-forms. -/
theorem ofFunction_add {χ ψ : C^∞⟮I, M; ℝ⟯} (hχ : HasCompactSupport χ)
    (hψ : HasCompactSupport ψ) :
    ofFunction (χ + ψ) (hχ.add hψ) = ofFunction χ hχ + ofFunction ψ hψ :=
  toFunction_injective (by simp)

/-- The test zero-form of a scalar multiple is the scalar multiple of the test zero-form. -/
theorem ofFunction_smul (c : ℝ) {χ : C^∞⟮I, M; ℝ⟯} (hχ : HasCompactSupport χ) :
    ofFunction (c • χ) (hχ.smul_left (f := fun _ ↦ c)) = c • ofFunction χ hχ :=
  toFunction_injective (by simp)

end TestForm

namespace Current

open TestForm

/-- A zero-current evaluates a test zero-form through its function. -/
theorem apply_eq_apply_ofFunction (T : Current I M 0) (s : TestForm I M 0) :
    T s = T (ofFunction (toFunction s) (hasCompactSupport_toFunction s)) := by
  rw [ofFunction_toFunction]

/-- **Zero-currents are determined by their values on compactly supported smooth functions.** -/
theorem ext_ofFunction {T S : Current I M 0}
    (h : ∀ (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ),
      T (ofFunction χ hχ) = S (ofFunction χ hχ)) : T = S := by
  ext s
  rw [apply_eq_apply_ofFunction T, apply_eq_apply_ofFunction S, h]

/-- The Dirac current at `x` evaluates the function of a test zero-form at `x`. -/
theorem dirac_apply_eq_toFunction (x : M) (s : TestForm I M 0) :
    dirac x s = toFunction s x := by
  rw [dirac_apply, formEquiv_apply_apply_eq_toFunction]

/-- The Dirac current at `x` evaluates a compactly supported smooth function at `x`. -/
theorem dirac_ofFunction (x : M) (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ) :
    dirac x (ofFunction χ hχ) = χ x := by
  rw [dirac_apply_eq_toFunction, toFunction_ofFunction]

end Current

end TauCeti
