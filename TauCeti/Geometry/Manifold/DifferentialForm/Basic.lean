/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Rough differential forms

A rough bundle-valued differential form assigns a continuous alternating map to each
tangent fiber, with values in an arbitrary family of real modules equipped with arbitrary
topologies. No regularity in the base point, global trivialization, connection, or fiber norm
is required.
Fixed-coefficient forms are the specialization to the trivial value bundle, and a function
`f : M → F` is the fixed-coefficient `0`-form `RoughForm.ofFunction I f`. A one-form `α` with
coefficients in `F` has at each point `x` the continuous linear map `RoughForm.evalL α x` from the
tangent space to `F`, and a real one-form has the kernel distribution `RoughForm.ker α`,
`x ↦ ker α_x`.

This is the unbundled section description of differential forms from Lee,
*Introduction to Smooth Manifolds*, second edition, Chapter 14, using Mathlib's
`ContinuousAlternatingMap` carrier.
-/

public section

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- A rough degree-`k` form with values in the family `V` of real modules equipped with arbitrary
topologies. -/
abbrev RoughBundleForm (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (V : M → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] (k : ℕ) : Type _ :=
  (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V x

/-- A rough form with fixed coefficients, the trivial-value-bundle specialization. -/
abbrev RoughForm (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (k : ℕ) : Type _ :=
  RoughBundleForm I M (Bundle.Trivial M F) k

/-- The `0`-form of a function: at each point, the alternating map of degree zero with value
`f x`. -/
noncomputable def RoughForm.ofFunction (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (f : M → F) : RoughForm I M F 0 :=
  fun x ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x)

/-- Evaluation of the `0`-form of a function on the empty tuple of tangent vectors. -/
@[simp]
theorem RoughForm.ofFunction_apply {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (f : M → F) (x : M) (v : Fin 0 → TangentSpace I x) :
    RoughForm.ofFunction I f x v = f x := (rfl)

/-- The `0`-form of a function at a point is the constant alternating map of degree zero with
value `f x`. -/
theorem RoughForm.ofFunction_apply_eq_constOfIsEmpty {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] (f : M → F) (x : M) :
    RoughForm.ofFunction I f x =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x) :=
  (rfl)

/-- The `0`-form of a scalar multiple of a function is the scalar multiple of its `0`-form. -/
@[simp]
theorem RoughForm.ofFunction_smul {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {S : Type*} [Monoid S] [DistribMulAction S F] [ContinuousConstSMul S F]
    [SMulCommClass ℝ S F] (c : S) (f : M → F) :
    RoughForm.ofFunction I (c • f) = c • RoughForm.ofFunction I f :=
  (rfl)

/-- The `0`-form of a sum of functions is the sum of their `0`-forms. This is not a `simp` lemma:
the exterior derivative of a sum of forms only splits for differentiable forms, so under `mextDeriv`
the `0`-form of the sum is the better normal form. -/
theorem RoughForm.ofFunction_add {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [ContinuousAdd F] (f g : M → F) :
    RoughForm.ofFunction I (f + g) = RoughForm.ofFunction I f + RoughForm.ofFunction I g :=
  (rfl)

/-- The zero function gives the zero `0`-form. -/
@[simp]
theorem RoughForm.ofFunction_zero {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] :
    RoughForm.ofFunction I (0 : M → F) = 0 := (rfl)

/-- The `0`-form of the negation of a function is the negation of its `0`-form. -/
@[simp]
theorem RoughForm.ofFunction_neg {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] (f : M → F) :
    RoughForm.ofFunction I (-f) = -RoughForm.ofFunction I f :=
  (rfl)

/-- Every `0`-form is the `0`-form of its values on the empty tuple of tangent vectors. -/
theorem RoughForm.eq_ofFunction {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (φ : RoughForm I M F 0) : φ = RoughForm.ofFunction I fun x ↦ φ x 0 := by
  funext x
  ext v
  rw [RoughForm.ofFunction_apply, Subsingleton.elim v 0]

/-- A rough form takes the same value at equal points on tuples of tangent vectors with equal
coordinates in the model vector space. -/
theorem RoughForm.apply_congr {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {k : ℕ}
    (φ : RoughForm I M F k) {x y : M} (h : x = y) {v : Fin k → TangentSpace I x}
    {w : Fin k → TangentSpace I y} (hvw : ∀ i, (v i : E) = w i) : φ x v = φ y w := by
  subst h
  exact congrArg (φ x) (funext hvw)

/-- Evaluating a rough form after transporting its degree across an equality. -/
theorem RoughForm.cast_apply {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousConstSMul ℝ F] {n m : ℕ} (h : n = m)
    (φ : RoughForm I M F n) (x : M) (v : Fin m → TangentSpace I x) :
    (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ RoughForm I M F q) h φ) x v =
      φ x (v ∘ Fin.cast h) := by
  cases h
  rfl

section Kernel

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace RoughForm

section EvalL

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- The value `v ↦ α_x (v)` of a one-form `α` at a point `x`, as a continuous linear map from the
tangent space to the coefficients. For real coefficients this is a covector. -/
noncomputable def evalL (α : RoughForm I M F 1) (x : M) : TangentSpace I x →L[ℝ] F :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) F (0 : Fin 1)).symm (α x)

@[simp]
theorem evalL_apply (α : RoughForm I M F 1) (x : M) (v : TangentSpace I x) :
    α.evalL x v = α x ![v] := by
  rw [evalL, ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply, Matrix.vec_single_eq_const]

/-- The one-form `α` at `x` is recovered from its linear map `RoughForm.evalL α x`. -/
@[simp]
theorem ofSubsingleton_evalL (α : RoughForm I M F 1) (x : M) :
    ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) F (0 : Fin 1) (α.evalL x) =
      α x :=
  Equiv.apply_symm_apply _ _

end EvalL

/-- The linear functional `v ↦ α_x (v)` of a one-form `α` at a point `x`. -/
noncomputable def eval (α : RoughForm I M ℝ 1) (x : M) : TangentSpace I x →ₗ[ℝ] ℝ :=
  α.evalL x

/-- The linear functional of a one-form at `x` is its covector at `x`, read as a linear map. -/
theorem coe_evalL (α : RoughForm I M ℝ 1) (x : M) :
    (α.evalL x : TangentSpace I x →ₗ[ℝ] ℝ) = α.eval x :=
  (rfl)

@[simp]
theorem eval_apply (α : RoughForm I M ℝ 1) (x : M) (v : TangentSpace I x) :
    α.eval x v = α x ![v] := by
  rw [← coe_evalL, ContinuousLinearMap.coe_coe, evalL_apply]

/-- The kernel distribution of a one-form `α`: at each point `x`, the subspace of tangent vectors
`v` with `α_x (v) = 0`. -/
noncomputable def ker (α : RoughForm I M ℝ 1) (x : M) : Submodule ℝ (TangentSpace I x) :=
  LinearMap.ker (α.eval x)

/-- The kernel of a one-form at `x` is the kernel of its linear functional at `x`. -/
theorem ker_eq_ker_eval (α : RoughForm I M ℝ 1) (x : M) : α.ker x = LinearMap.ker (α.eval x) :=
  (rfl)

/-- The kernel of the covector of a one-form at `x` is the kernel of the form at `x`. -/
theorem ker_evalL (α : RoughForm I M ℝ 1) (x : M) :
    LinearMap.ker (α.evalL x).toLinearMap = α.ker x :=
  (rfl)

@[simp]
theorem mem_ker {α : RoughForm I M ℝ 1} {x : M} {v : TangentSpace I x} :
    v ∈ α.ker x ↔ α x ![v] = 0 := by
  rw [ker, LinearMap.mem_ker, eval_apply]

/-- The kernel of a one-form at `x` is the whole tangent space exactly when the form vanishes
at `x`. -/
@[simp]
theorem ker_eq_top_iff {α : RoughForm I M ℝ 1} {x : M} : α.ker x = ⊤ ↔ α x = 0 := by
  refine ⟨fun h ↦ ContinuousAlternatingMap.ext fun v ↦ ?_, fun h ↦ eq_top_iff.2 fun v _ ↦ ?_⟩
  · have hv : ![v 0] = v := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
    simpa [hv] using mem_ker.1 (h ▸ Submodule.mem_top : v 0 ∈ α.ker x)
  · simp [h]

/-- A one-form which does not vanish at `x` takes a nonzero value on some tangent vector at `x`. -/
theorem exists_apply_ne_zero {α : RoughForm I M ℝ 1} {x : M} (hα : α x ≠ 0) :
    ∃ v : TangentSpace I x, α x ![v] ≠ 0 := by
  by_contra! h
  exact hα (ker_eq_top_iff.1 (eq_top_iff.2 fun v _ ↦ mem_ker.2 (h v)))

/-- Rescaling a one-form by a function that does not vanish at `x` does not change its kernel
at `x`. -/
theorem ker_fun_smul {α : RoughForm I M ℝ 1} {f : M → ℝ} {x : M} (hfx : f x ≠ 0) :
    ker (fun y ↦ f y • α y) x = α.ker x := by
  ext v
  simp [hfx]

@[simp]
theorem ker_neg (α : RoughForm I M ℝ 1) (x : M) : (-α).ker x = α.ker x := by
  ext v
  simp

end RoughForm

end Kernel

end TauCeti
