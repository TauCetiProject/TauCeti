/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction

/-!
# Changing the coefficient space of test functions

A continuous linear equivalence of coefficient spaces induces a continuous linear equivalence
of native test-function spaces. Postcomposition with a continuous linear map can only shrink the
support (`TestFunction.tsupport_postcompCLM_subset`), and postcomposition with an injective one, in
particular with an equivalence, preserves it exactly
(`TestFunction.tsupport_postcompCLM_of_injective`). Postcomposition with any continuous linear map
commutes with extension to a larger open domain (`TestFunction.postcompCLM_monoCLM`) and with
reading a function supported in a compact set as a test function
(`TestFunction.postcompCLM_ofSupportedIn`). Continuity uses Mathlib's `TestFunction.postcompCLM`,
hence the native locally convex inductive-limit topology.

`TestFunction.exists_mul_eq_smul` lifts a real test function to a real normed algebra so that
multiplication by the lifted test realizes the original scalar action.

For complex test functions, postcomposition with the real and imaginary parts `Complex.reCLM` and
`Complex.imCLM` gives real test functions. This file records how these parts transform under
complex scalars, that they recover a real test function viewed as a complex one through
`Complex.ofRealCLM`, whose values are computed by `TestFunction.postcompCLM_ofRealCLM_apply`,
and that a complex test function is `Re φ + i Im φ`.
-/

public section

namespace TestFunction

open scoped Distributions

/-- A real test function can act by multiplication on scalar-valued integrands.
The new test is the postcomposition of the real one by `r ↦ r • 1`. -/
theorem exists_mul_eq_smul {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing R] [NormedAlgebra ℝ R] {Ω : TopologicalSpace.Opens E} {n : ℕ∞} (g : 𝓓^{n}(Ω, ℝ)) :
    ∃ f : 𝓓^{n}(Ω, R), ∀ (x : E) (a : R), f x * a = g x • a := by
  refine ⟨postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (1 : R)) g, fun x a ↦ ?_⟩
  rw [postcompCLM_apply, Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_mul_assoc, one_mul]

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [Algebra ℝ 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] [IsScalarTower ℝ 𝕜 F] [IsScalarTower ℝ 𝕜 G]
  {Ω Ω' : TopologicalSpace.Opens E} {n : ℕ∞}

/-- A change of coefficient space acts on test functions by pointwise postcomposition. -/
noncomputable def postcompCLE (e : F ≃L[𝕜] G) :
    𝓓^{n}(Ω, F) ≃L[𝕜] 𝓓^{n}(Ω, G) where
  toLinearEquiv :=
    { toFun := TestFunction.postcompCLM e.toContinuousLinearMap
      invFun := TestFunction.postcompCLM e.symm.toContinuousLinearMap
      left_inv := by intro φ; ext x; simp
      right_inv := by intro φ; ext x; simp
      map_add' := map_add _
      map_smul' := map_smul _ }
  continuous_toFun := (TestFunction.postcompCLM e.toContinuousLinearMap).continuous
  continuous_invFun := (TestFunction.postcompCLM e.symm.toContinuousLinearMap).continuous

@[simp]
theorem postcompCLE_apply (e : F ≃L[𝕜] G) (φ : 𝓓^{n}(Ω, F)) (x : E) :
    TestFunction.postcompCLE e φ x = e (φ x) := by rfl

@[simp]
theorem postcompCLE_symm (e : F ≃L[𝕜] G) :
    (TestFunction.postcompCLE (Ω := Ω) (n := n) e).symm = TestFunction.postcompCLE e.symm := by rfl

/-- The underlying continuous linear map is Mathlib's coefficient postcomposition map. -/
@[simp]
theorem coe_postcompCLE (e : F ≃L[𝕜] G) :
    (TestFunction.postcompCLE (Ω := Ω) (n := n) e :
      𝓓^{n}(Ω, F) →L[𝕜] 𝓓^{n}(Ω, G)) = TestFunction.postcompCLM e.toContinuousLinearMap := by
  rfl

/-- The identity coefficient change acts as the identity on test functions. -/
@[simp]
theorem postcompCLE_refl :
    TestFunction.postcompCLE (Ω := Ω) (n := n) (ContinuousLinearEquiv.refl 𝕜 F) =
      ContinuousLinearEquiv.refl 𝕜 𝓓^{n}(Ω, F) := by
  ext φ x
  simp

/-- Successive coefficient changes compose as continuous linear equivalences. -/
theorem postcompCLE_trans {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedSpace 𝕜 H] [IsScalarTower ℝ 𝕜 H]
    (e : F ≃L[𝕜] G) (e' : G ≃L[𝕜] H) :
    TestFunction.postcompCLE (Ω := Ω) (n := n) (e.trans e') =
      (TestFunction.postcompCLE e).trans (TestFunction.postcompCLE e') := by
  ext φ x
  simp

/-- Postcomposition with a continuous linear map can only shrink the topological support. -/
theorem tsupport_postcompCLM_subset (T : F →L[𝕜] G) (φ : 𝓓^{n}(Ω, F)) :
    tsupport (postcompCLM T φ) ⊆ tsupport φ := by
  rw [postcompCLM_apply]
  exact tsupport_comp_subset (map_zero T) φ

/-- Postcomposition with an injective continuous linear map preserves the topological support
exactly. -/
theorem tsupport_postcompCLM_of_injective {T : F →L[𝕜] G} (hT : Function.Injective T)
    (φ : 𝓓^{n}(Ω, F)) : tsupport (postcompCLM T φ) = tsupport φ := by
  rw [postcompCLM_apply, tsupport_comp_eq (fun {_} ↦ map_eq_zero_iff T hT)]

/-- An invertible coefficient change preserves the topological support exactly. -/
@[simp]
theorem tsupport_postcompCLE (e : F ≃L[𝕜] G) (φ : 𝓓^{n}(Ω, F)) :
    tsupport (TestFunction.postcompCLE e φ) = tsupport φ := by
  rw [← ContinuousLinearEquiv.coe_coe, coe_postcompCLE]
  exact tsupport_postcompCLM_of_injective e.injective φ

/-- Postcomposition with a continuous linear map commutes with extension and lowering
regularity, including the zero-map case of `monoCLM` when the domains or orders are
incompatible. -/
theorem postcompCLM_monoCLM (T : F →L[𝕜] G) {m : ℕ∞} (φ : 𝓓^{n}(Ω, F)) :
    postcompCLM T (monoCLM 𝕜 (Ω₂ := Ω') (n₂ := m) φ) =
      monoCLM 𝕜 (Ω₂ := Ω') (n₂ := m) (postcompCLM T φ) := by
  ext x
  by_cases h : m ≤ n ∧ Ω ≤ Ω' <;> simp [h]

/-- Postcomposition commutes with reading a function supported in a compact set as a test
function. -/
theorem postcompCLM_ofSupportedIn (T : F →L[𝕜] G) {K : TopologicalSpace.Compacts E}
    (hK : (K : Set E) ⊆ Ω) (f : 𝓓^{n}_{K}(E, F)) :
    postcompCLM T (ofSupportedIn hK f) =
      ofSupportedIn hK (ContDiffMapSupportedIn.postcompCLM T f) := by
  ext x
  simp

section Complex

open Complex

theorem postcompCLM_reCLM_smul (c : ℂ) (φ : 𝓓^{n}(Ω, ℂ)) :
    postcompCLM (𝕜 := ℝ) reCLM (c • φ) =
      c.re • postcompCLM (𝕜 := ℝ) reCLM φ - c.im • postcompCLM (𝕜 := ℝ) imCLM φ := by
  ext x
  simp

theorem postcompCLM_imCLM_smul (c : ℂ) (φ : 𝓓^{n}(Ω, ℂ)) :
    postcompCLM (𝕜 := ℝ) imCLM (c • φ) =
      c.re • postcompCLM (𝕜 := ℝ) imCLM φ + c.im • postcompCLM (𝕜 := ℝ) reCLM φ := by
  ext x
  simp

/-- The value of a real test function viewed as a complex one. This is not a simp lemma, since
`simp` already evaluates the left-hand side through `TestFunction.postcompCLM_apply`. -/
theorem postcompCLM_ofRealCLM_apply (φ : 𝓓^{n}(Ω, ℝ)) (x : E) :
    postcompCLM (𝕜 := ℝ) ofRealCLM φ x = (φ x : ℂ) :=
  rfl

@[simp]
theorem postcompCLM_reCLM_ofRealCLM (φ : 𝓓^{n}(Ω, ℝ)) :
    postcompCLM (𝕜 := ℝ) reCLM (postcompCLM (𝕜 := ℝ) ofRealCLM φ) = φ := by
  ext x
  simp

@[simp]
theorem postcompCLM_imCLM_ofRealCLM (φ : 𝓓^{n}(Ω, ℝ)) :
    postcompCLM (𝕜 := ℝ) imCLM (postcompCLM (𝕜 := ℝ) ofRealCLM φ) = 0 := by
  ext x
  simp

/-- A complex test function is the sum `Re φ + i Im φ` of its real and imaginary parts. -/
theorem postcompCLM_re_add_I_smul_im (φ : 𝓓^{n}(Ω, ℂ)) :
    postcompCLM (𝕜 := ℝ) ofRealCLM (postcompCLM (𝕜 := ℝ) reCLM φ) +
      I • postcompCLM (𝕜 := ℝ) ofRealCLM (postcompCLM (𝕜 := ℝ) imCLM φ) = φ := by
  ext x
  simp [mul_comm I]

end Complex

end TestFunction
