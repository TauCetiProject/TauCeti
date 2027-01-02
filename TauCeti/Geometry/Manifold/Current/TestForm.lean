/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.TestDual
public import TauCeti.Geometry.Manifold.VectorBundle.Section.DualDensityTest
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SmulLeft
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Test forms and currents on a manifold

Let `M` be a smooth manifold modelled on a finite-dimensional real space `E`, let
`Aₖ = Λᵏ T*M` be its bundle of alternating `k`-forms and `D = |Λ|` its density line. A
`k`-current is a distributional section of `Vₖ = Hom(Aₖ, D)`, the bundle of `D`-valued
`k`-vectors, so it acts on the compactly supported smooth sections of `Vₖ* ⊗ D = Hom(Vₖ, D)`.
These are the **test `k`-forms** `TauCeti.TestForm I M k`, with the test topology of bundle tests,
and the **`k`-currents** `TauCeti.Current I M k` are the continuous linear functionals on them,
`TauCeti.BundleDistribution I M` for the bundle `Vₖ`. The density factor is what lets a smooth
`D`-valued `k`-vector field act on a test form without a choice of measure, orientation or metric.

Fibrewise evaluation `Aₖ ≅ Hom(Hom(Aₖ, D), D)` (`ModelWithCorners.formDensityDoubleDualEquiv`)
identifies test forms with the compactly supported smooth `k`-forms: `TauCeti.TestForm.formEquiv`
is the case `V = Aₖ` of `TauCeti.DualDensityTest.doubleDualEquiv`, and it sends a test form `s` to
the form `α` with `φ (α x) = s x φ` for every `φ : Aₖ x → D x`. The identification is an
isomorphism of topological vector spaces for the test topologies on both sides, and it preserves
the exact support. It involves no orientation, metric or choice of frame.

Since an alternating `k`-form on `E` vanishes when `k` exceeds the dimension of `E`, every test
`k`-form and every `k`-current is then zero (`TauCeti.TestForm.eq_zero_of_finrank_lt`,
`TauCeti.Current.eq_zero_of_finrank_lt`). This is the manifold counterpart of the Euclidean
`TestFunction.eq_zero_of_finrank_lt` (`TauCeti/Analysis/Distribution/TestFunction/TopDegree.lean`).

## Main definitions

* `TauCeti.TestForm I M k`: the test `k`-forms, the bundle tests of `Hom(Hom(Λᵏ T*M, |Λ|), |Λ|)`.
* `TauCeti.Current I M k`: the `k`-currents, the distributional sections of `Hom(Λᵏ T*M, |Λ|)`.
* `TauCeti.TestForm.formEquiv`: the identification of test forms with compactly supported smooth
  `k`-forms, as topological vector spaces. It commutes with multiplication by smooth functions
  (`TauCeti.TestForm.formEquiv_smulLeftCLM`).
* `TauCeti.TestForm.ofFunction`: the test zero-form of a compactly supported smooth function.
* `TauCeti.TestForm.ofSmoothForm`: the test form of a compactly supported smooth form.

## References

* G. de Rham, *Variétés différentiables*, Hermann, 1955, Chapter III (currents on manifolds as
  continuous linear functionals on compactly supported smooth forms).
* H. Federer, *Geometric Measure Theory*, §4.1.7 (currents in Euclidean open sets).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (k : ℕ)

/-- The **test `k`-forms** on `M`: the compactly supported smooth sections of
`Hom(Hom(Λᵏ T*M, |Λ|), |Λ|)`, the dual densities of the bundle of density-valued `k`-vectors, with
the test topology of bundle tests. They are identified with compactly supported smooth `k`-forms by
`TauCeti.TestForm.formEquiv`. -/
abbrev TestForm :=
  DualDensityTest I M ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] DensityBundle I M x)

/-- The real **`k`-currents** on `M`: the continuous linear functionals on test `k`-forms, that is
the distributional sections of the bundle `Hom(Λᵏ T*M, |Λ|)` of density-valued `k`-vectors. -/
abbrev Current :=
  BundleDistribution I M ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] DensityBundle I M x)

namespace TestForm

variable {I M k}

/-- Test `k`-forms are the compactly supported smooth `k`-forms, as topological vector spaces. A
test form `s` corresponds to the form `α` with `φ (α x) = s x φ` for every density-valued
`k`-vector `φ` at `x` (`TauCeti.TestForm.apply_formEquiv_apply`): the inverse of fibrewise
evaluation `ModelWithCorners.formDensityDoubleDualEquiv` is applied pointwise. -/
def formEquiv : TestForm I M k ≃L[ℝ]
    BundleTest I (E [⋀^Fin k]→L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :=
  DualDensityTest.doubleDualEquiv (F := E [⋀^Fin k]→L[ℝ] ℝ)
    (V := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)

/-- The `k`-form of a test form `s` is characterized by its pairings: a density-valued `k`-vector
`φ` at `x` takes on it the value `s x φ`. -/
@[simp]
theorem apply_formEquiv_apply (s : TestForm I M k) (x : M)
    (φ : (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] DensityBundle I M x) :
    φ (formEquiv s x) = s x φ :=
  DualDensityTest.apply_doubleDualEquiv_apply (F := E [⋀^Fin k]→L[ℝ] ℝ)
    (V := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) s x φ

/-- Fibrewise evaluation of the `k`-form of a test form recovers the test form. -/
@[simp]
theorem formDensityDoubleDualEquiv_formEquiv_apply (s : TestForm I M k) (x : M) :
    I.formDensityDoubleDualEquiv k x (formEquiv s x) = s x := by
  ext φ
  rw [ModelWithCorners.formDensityDoubleDualEquiv_apply, apply_formEquiv_apply]

/-- The test form of a compactly supported smooth `k`-form `α` pairs a density-valued `k`-vector
`φ` at `x` with `α x`. -/
@[simp]
theorem formEquiv_symm_apply_apply
    (α : BundleTest I (E [⋀^Fin k]→L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))
    (x : M) (φ : (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] DensityBundle I M x) :
    formEquiv.symm α x φ = φ (α x) :=
  DualDensityTest.doubleDualEquiv_symm_apply_apply (F := E [⋀^Fin k]→L[ℝ] ℝ)
    (V := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) α x φ

/-- The test form of a compactly supported smooth `k`-form is computed pointwise by fibrewise
evaluation. -/
theorem formEquiv_symm_apply
    (α : BundleTest I (E [⋀^Fin k]→L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))
    (x : M) :
    formEquiv.symm α x = I.formDensityDoubleDualEquiv k x (α x) := by
  ext φ
  rw [formEquiv_symm_apply_apply, ModelWithCorners.formDensityDoubleDualEquiv_apply]

/-- A test form and its `k`-form vanish at the same points, so they have the same support. -/
@[simp]
theorem formEquiv_apply_eq_zero_iff {s : TestForm I M k} {x : M} :
    formEquiv s x = 0 ↔ s x = 0 :=
  DualDensityTest.doubleDualEquiv_apply_eq_zero_iff (F := E [⋀^Fin k]→L[ℝ] ℝ)
    (V := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)

/-- The form of a test form vanishes off the support of the test. -/
theorem formEquiv_eq_zero_of_notMem_tsupport {s : TestForm I M k} {x : M}
    (hx : x ∉ closure {x | s x ≠ 0}) : formEquiv s x = 0 :=
  formEquiv_apply_eq_zero_iff.2 (Bundle.apply_eq_zero_of_notMem_closure hx)

/-- A test form and its `k`-form have the same closed support. -/
theorem closure_support_formEquiv (s : TestForm I M k) :
    closure {x | formEquiv s x ≠ 0} = closure {x | s x ≠ 0} :=
  congrArg closure (Set.ext fun _ ↦ not_congr formEquiv_apply_eq_zero_iff)

/-- The `k`-form of a test form is smooth. -/
theorem isSmoothForm_formEquiv (s : TestForm I M k) : IsSmoothForm I ∞ ⇑(formEquiv s) :=
  (isSmoothForm_def ∞ _).2 (formEquiv s).contMDiff

/-- A test `k`-form is zero when `k` exceeds the dimension. -/
theorem eq_zero_of_finrank_lt (h : Module.finrank ℝ E < k) (s : TestForm I M k) : s = 0 := by
  apply formEquiv.injective
  rw [formEquiv.map_zero]
  refine BundleTest.ext fun x ↦ ?_
  rw [BundleTest.zero_apply]
  -- `TangentSpace I x` is the model space `E` by definition.
  have hx : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  exact (formEquiv s x).eq_zero_of_finrank_lt (by simpa [hx] using h)

/-- The test `k`-forms form a subsingleton when `k` exceeds the dimension. -/
theorem subsingleton_of_finrank_lt (h : Module.finrank ℝ E < k) :
    Subsingleton (TestForm I M k) :=
  ⟨fun s t ↦ (eq_zero_of_finrank_lt h s).trans (eq_zero_of_finrank_lt h t).symm⟩

/-- The identification of test forms with compactly supported smooth forms commutes with
multiplication by smooth functions. -/
@[simp]
theorem formEquiv_smulLeftCLM (ρ : C^∞⟮I, M; ℝ⟯) (s : TestForm I M k) :
    formEquiv (BundleTest.smulLeftCLM ρ s) = BundleTest.smulLeftCLM ρ (formEquiv s) := by
  apply formEquiv.symm.injective
  ext x : 1
  rw [ContinuousLinearEquiv.symm_apply_apply, BundleTest.smulLeftCLM_apply, formEquiv_symm_apply,
    BundleTest.smulLeftCLM_apply, map_smul, formDensityDoubleDualEquiv_formEquiv_apply]

/-- A functional on the forms at `x` takes on `ρ s` the value `ρ x` times its value on `s`. -/
theorem apply_formEquiv_smulLeftCLM (ρ : C^∞⟮I, M; ℝ⟯) (s : TestForm I M k) {x : M}
    (τ : StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) :
    τ (formEquiv (BundleTest.smulLeftCLM ρ s) x) = ρ x * τ (formEquiv s x) := by
  rw [formEquiv_smulLeftCLM, BundleTest.smulLeftCLM_apply, map_smul, smul_eq_mul]

/-- The form of a sum of two test forms, at a point. -/
theorem formEquiv_add_apply (s t : TestForm I M k) (x : M) :
    formEquiv (s + t) x = formEquiv s x + formEquiv t x := by
  rw [formEquiv.map_add, BundleTest.add_apply]

/-- The form of a difference of test forms, at a point. -/
theorem formEquiv_sub_apply (s t : TestForm I M k) (x : M) :
    formEquiv (s - t) x = formEquiv s x - formEquiv t x := by
  rw [formEquiv.map_sub, BundleTest.sub_apply]

/-- The form of a finite sum of test forms, at a point. -/
theorem formEquiv_sum_apply {κ : Type*} (t : Finset κ) (s : κ → TestForm I M k) (x : M) :
    formEquiv (∑ i ∈ t, s i) x = ∑ i ∈ t, formEquiv (s i) x := by
  rw [map_sum, BundleTest.sum_apply]

/-- The form of a finite sum of products of test forms with smooth functions, at a point. -/
theorem formEquiv_sum_smulLeftCLM_apply {κ : Type*} (t : Finset κ) (f : κ → C^∞⟮I, M; ℝ⟯)
    (s : κ → TestForm I M k) (x : M) :
    formEquiv (∑ i ∈ t, BundleTest.smulLeftCLM (f i) (s i)) x =
      ∑ i ∈ t, f i x • formEquiv (s i) x := by
  rw [formEquiv_sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [formEquiv_smulLeftCLM, BundleTest.smulLeftCLM_apply]

/-- The test zero-form of a compactly supported smooth function `χ`: its zero-form at `x` is the
constant `χ x`. -/
def ofFunction (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ) : TestForm I M 0 :=
  formEquiv.symm <| BundleTest.ofCompactlySupported I _ _
    ⟨χ • (SmoothForm.ofFunction (I := I) (1 : C^∞⟮I, M; ℝ⟯)).toContMDiffSection,
      ContMDiffSection.smul_function_mem_compactlySupported_of_hasCompactSupport χ hχ _⟩

/-- The zero-form of `TauCeti.TestForm.ofFunction χ` at `x` is the constant `χ x`. -/
theorem formEquiv_ofFunction (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ) (x : M) :
    formEquiv (ofFunction χ hχ) x =
      χ x • ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (1 : ℝ) := by
  simp only [ofFunction, ContinuousLinearEquiv.apply_symm_apply,
    BundleTest.coe_ofCompactlySupported, ContMDiffSection.smul_apply,
    SmoothForm.toContMDiffSection_apply, SmoothForm.coe_ofFunction,
    RoughForm.ofFunction_apply_eq_constOfIsEmpty]
  simp only [ContMDiffMap.coe_one, Pi.one_apply]

/-- The zero-form of `TauCeti.TestForm.ofFunction χ` evaluates to `χ`. -/
@[simp]
theorem formEquiv_ofFunction_apply (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ) (x : M)
    (v : Fin 0 → TangentSpace I x) : formEquiv (ofFunction χ hχ) x v = χ x := by
  simp [formEquiv_ofFunction]

/-- The zero-form of `TauCeti.TestForm.ofFunction χ` is the zero-form of the function `χ`. -/
theorem coe_formEquiv_ofFunction (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ) :
    ⇑(formEquiv (ofFunction χ hχ)) = RoughForm.ofFunction I χ := by
  funext x
  ext v
  rw [formEquiv_ofFunction_apply, RoughForm.ofFunction_apply]

/-- Two test zero-forms of functions agree at a point where the functions agree. -/
theorem ofFunction_apply_eq {χ ψ : C^∞⟮I, M; ℝ⟯} (hχ : HasCompactSupport χ)
    (hψ : HasCompactSupport ψ) {x : M} (h : χ x = ψ x) :
    ofFunction χ hχ x = ofFunction ψ hψ x := by
  rw [← formDensityDoubleDualEquiv_formEquiv_apply, formEquiv_ofFunction, h,
    ← formEquiv_ofFunction ψ hψ, formDensityDoubleDualEquiv_formEquiv_apply]

/-- A compactly supported smooth `k`-form as a test form. -/
def ofSmoothForm (ζ : SmoothForm I M ℝ k)
    (hζ : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) ζ.val)) : TestForm I M k :=
  formEquiv.symm <| BundleTest.ofCompactlySupported I _ _ ⟨ζ.toContMDiffSection, by
    rw [ContMDiffSection.mem_compactlySupported, ContMDiffSection.tsupport_def]
    simp only [SmoothForm.toContMDiffSection_apply]
    exact hζ⟩

/-- The form of the test form of a compactly supported smooth form `ζ` is `ζ`. -/
@[simp]
theorem coe_formEquiv_ofSmoothForm (ζ : SmoothForm I M ℝ k)
    (hζ : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) ζ.val)) :
    ⇑(formEquiv (ofSmoothForm ζ hζ)) = ζ.val := by
  funext x
  simp only [ofSmoothForm, ContinuousLinearEquiv.apply_symm_apply,
    BundleTest.coe_ofCompactlySupported, SmoothForm.toContMDiffSection_apply]

end TestForm

namespace Current

variable {I M k}

/-- A `k`-current is zero when `k` exceeds the dimension. -/
theorem eq_zero_of_finrank_lt (h : Module.finrank ℝ E < k) (T : Current I M k) : T = 0 := by
  ext s
  rw [TestForm.eq_zero_of_finrank_lt h s, map_zero, _root_.zero_apply]

/-- The `k`-currents form a subsingleton when `k` exceeds the dimension. -/
theorem subsingleton_of_finrank_lt (h : Module.finrank ℝ E < k) :
    Subsingleton (Current I M k) :=
  ⟨fun T S ↦ (eq_zero_of_finrank_lt h T).trans (eq_zero_of_finrank_lt h S).symm⟩

end Current

end TauCeti
