/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Const
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Newton iteration

The Newton map `TauCeti.newtonMap` uses `fderiv` and `ContinuousLinearMap.inverse`
to correct a point. It fixes zeros of the function and points with noninvertible derivative.
The sequence `TauCeti.newtonSeq` iterates this map from a specified starting point. If it starts
at a zero, it stays there (`TauCeti.newtonSeq_eq_self_of_eq_zero`).
`TauCeti.newtonDir` is the correction itself, the Newton direction, along which damped Newton
methods take shortened steps. On a Banach space the Newton direction is continuous wherever the
derivative is continuous and invertible (`TauCeti.continuousAt_newtonDir`). For a real function
of a real variable the Newton map is `x - f x / deriv f x` (`TauCeti.newtonMap_eq_sub_div_deriv`),
including where the derivative vanishes or does not exist, since both sides are then `x`.

Where `f` has derivative `f'` at `x`, the Newton step is `x - f'⁻¹ (f x)`
(`HasFDerivAt.newtonMap_eq`). For a continuous affine map `f`, such as `x ↦ M x + c`, whose
linear part is invertible, the Newton map is the constant `-M⁻¹ (f 0)`, the unique zero of `f`
(`ContinuousAffineMap.newtonMap_eq_of_isInvertible`), so the Newton sequence reaches it in one
step; when the linear part is not invertible, the Newton map is the identity. The same holds
for `x ↦ M x + c` written as a function (`TauCeti.newtonMap_apply_add_const`).
-/

public section

open Function

namespace TauCeti

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- The Newton map subtracts the correction obtained by applying the inverse of `fderiv ℝ f x`
to `f x`. The correction is zero when the derivative is not invertible. -/
noncomputable def newtonMap (f : E → F) (x : E) : E :=
  x - (fderiv ℝ f x).inverse (f x)

/-- The formula for one Newton step at `x` in terms of the inverse derivative. -/
theorem newtonMap_def (f : E → F) (x : E) : newtonMap f x = x - (fderiv ℝ f x).inverse (f x) :=
  newtonMap.eq_def f x

/-- The Newton direction `Df(x)⁻¹ f(x)`. It is `0` where `Df(x)` is not invertible. -/
noncomputable def newtonDir (f : E → F) (x : E) : E :=
  (fderiv ℝ f x).inverse (f x)

theorem newtonDir_def (f : E → F) (x : E) : newtonDir f x = (fderiv ℝ f x).inverse (f x) :=
  newtonDir.eq_def f x

/-- A full step along the Newton direction is a Newton step. -/
@[simp] theorem sub_newtonDir (f : E → F) (x : E) : x - newtonDir f x = newtonMap f x :=
  (newtonMap_def f x).symm

/-- The Newton direction solves the Newton equation `Df(x) d = f(x)`. -/
theorem fderiv_apply_newtonDir {f : E → F} {x : E} (hinv : (fderiv ℝ f x).IsInvertible) :
    fderiv ℝ f x (newtonDir f x) = f x := by
  rw [newtonDir_def, hinv.self_apply_inverse]

/-- The Newton direction is `0` where the derivative is not invertible. -/
theorem newtonDir_eq_zero_of_not_isInvertible {f : E → F} {x : E}
    (hinv : ¬ (fderiv ℝ f x).IsInvertible) : newtonDir f x = 0 := by
  simp [newtonDir_def, hinv]

/-- Where the derivative is invertible, the Newton direction vanishes exactly at zeros of `f`. -/
theorem newtonDir_eq_zero_iff {f : E → F} {x : E} (hinv : (fderiv ℝ f x).IsInvertible) :
    newtonDir f x = 0 ↔ f x = 0 := by
  rw [newtonDir_def, hinv.inverse_apply_eq, map_zero, eq_comm]

/-- The Newton sequence from `x₀` evaluates the `n`-th iterate of `newtonMap f` at `x₀`. -/
noncomputable def newtonSeq (f : E → F) (x₀ : E) (n : ℕ) : E :=
  (newtonMap f)^[n] x₀

/-- The term of index `n` in the Newton sequence is the corresponding function iterate. -/
theorem newtonSeq_def (f : E → F) (x₀ : E) (n : ℕ) : newtonSeq f x₀ n = (newtonMap f)^[n] x₀ :=
  newtonSeq.eq_def f x₀ n

/-- The Newton map fixes `x` exactly when the Newton direction is zero. -/
@[simp] theorem newtonMap_eq_self_iff {f : E → F} {x : E} :
    newtonMap f x = x ↔ newtonDir f x = 0 := by
  rw [← sub_newtonDir, sub_eq_self]

/-- At a point with invertible derivative, the Newton map fixes `x` exactly when `f x = 0`. -/
theorem newtonMap_eq_self_iff_of_isInvertible {f : E → F} {x : E}
    (h : (fderiv ℝ f x).IsInvertible) : newtonMap f x = x ↔ f x = 0 := by
  rw [newtonMap_eq_self_iff, newtonDir_eq_zero_iff h]

/-- The Newton map fixes `x` when `fderiv ℝ f x` is not invertible. -/
theorem newtonMap_eq_self_of_not_isInvertible {f : E → F} {x : E}
    (h : ¬ (fderiv ℝ f x).IsInvertible) : newtonMap f x = x :=
  newtonMap_eq_self_iff.2 (newtonDir_eq_zero_of_not_isInvertible h)

/-- The Newton map fixes any zero `x` of `f`, whether or not its derivative is invertible. -/
theorem newtonMap_eq_self_of_eq_zero {f : E → F} {x : E} (h : f x = 0) : newtonMap f x = x := by
  simp only [newtonMap_eq_self_iff, newtonDir_def, h, map_zero]

/-- The Newton sequence starts at `x₀`. -/
@[simp] theorem newtonSeq_zero (f : E → F) (x₀ : E) : newtonSeq f x₀ 0 = x₀ := by
  simp only [newtonSeq_def, Function.iterate_zero_apply]

/-- The next term of `newtonSeq` is obtained by applying `newtonMap` to the current term. -/
@[simp] theorem newtonSeq_succ (f : E → F) (x₀ : E) (n : ℕ) :
    newtonSeq f x₀ (n + 1) = newtonMap f (newtonSeq f x₀ n) := by
  simp only [newtonSeq_def, Function.iterate_succ_apply']

/-- A Newton sequence starting at a zero is constant, even if the derivative is singular. -/
@[simp↓] theorem newtonSeq_eq_self_of_eq_zero {f : E → F} {x : E} (h : f x = 0) (n : ℕ) :
    newtonSeq f x n = x := by
  rw [newtonSeq_def, Function.iterate_fixed (newtonMap_eq_self_of_eq_zero h)]

/-- Where `f` has derivative `f'` at `x`, the Newton step at `x` is `x - f'⁻¹ (f x)`, with the
convention that the correction vanishes when `f'` is not invertible. -/
theorem _root_.HasFDerivAt.newtonMap_eq [ContinuousAdd E] [ContinuousSMul ℝ E] [ContinuousAdd F]
    [ContinuousSMul ℝ F] [T2Space F] {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f f' x) : newtonMap f x = x - f'.inverse (f x) := by
  rw [newtonMap_def, h.fderiv]

section Affine

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [T2Space F]

/-- The Newton map of a continuous affine map with invertible linear part `M` is the constant
`-M⁻¹ (f 0)`: from every point, one Newton step reaches the zero of `f`. -/
theorem _root_.ContinuousAffineMap.newtonMap_eq_of_isInvertible (f : E →ᴬ[ℝ] F)
    (hf : f.contLinear.IsInvertible) (x : E) : newtonMap f x = -f.contLinear.inverse (f 0) := by
  have hx : f x = f.contLinear x + f 0 := congrFun f.decomp x
  rw [f.hasFDerivAt.newtonMap_eq, hx, map_add, hf.inverse_apply_self]
  abel

/-- One Newton step for a continuous affine map with invertible linear part lands on a zero. -/
@[simp] theorem _root_.ContinuousAffineMap.apply_newtonMap_of_isInvertible (f : E →ᴬ[ℝ] F)
    (hf : f.contLinear.IsInvertible) (x : E) : f (newtonMap f x) = 0 := by
  have hz (z : E) : f z = f.contLinear z + f 0 := congrFun f.decomp z
  rw [f.newtonMap_eq_of_isInvertible hf, hz, map_neg, hf.self_apply_inverse, neg_add_cancel]

/-- The Newton map of a continuous affine map whose linear part is not invertible is the
identity. -/
@[simp] theorem _root_.ContinuousAffineMap.newtonMap_eq_self_of_not_isInvertible (f : E →ᴬ[ℝ] F)
    (hf : ¬ f.contLinear.IsInvertible) (x : E) : newtonMap f x = x :=
  TauCeti.newtonMap_eq_self_of_not_isInvertible (by rwa [f.fderiv])

/-- For a continuous affine map with invertible linear part `M`, every Newton iterate after the
first is the zero `-M⁻¹ (f 0)` of `f`. -/
theorem _root_.ContinuousAffineMap.newtonSeq_succ_of_isInvertible (f : E →ᴬ[ℝ] F)
    (hf : f.contLinear.IsInvertible) (x₀ : E) (n : ℕ) :
    newtonSeq f x₀ (n + 1) = -f.contLinear.inverse (f 0) := by
  rw [newtonSeq_succ, f.newtonMap_eq_of_isInvertible hf]

/-- For a continuous affine map whose linear part is not invertible, the Newton sequence is
constant. -/
@[simp↓] theorem _root_.ContinuousAffineMap.newtonSeq_of_not_isInvertible (f : E →ᴬ[ℝ] F)
    (hf : ¬ f.contLinear.IsInvertible) (x₀ : E) (n : ℕ) : newtonSeq f x₀ n = x₀ := by
  rw [newtonSeq_def, Function.iterate_fixed (f.newtonMap_eq_self_of_not_isInvertible hf x₀)]

/-- For `f x = M x + c` with `M` invertible, the Newton map is the constant `-M⁻¹ c`. -/
theorem newtonMap_apply_add_const {M : E →L[ℝ] F} (hM : M.IsInvertible) (c : F) (x : E) :
    newtonMap (fun y ↦ M y + c) x = -M.inverse c := by
  have hf : ⇑((ContinuousAffineMap.decompEquiv ℝ E F).symm (c, M)) = fun y ↦ M y + c :=
    funext fun y ↦ by simp
  rw [← hf, ContinuousAffineMap.newtonMap_eq_of_isInvertible _ (by simpa using hM)]
  simp

/-- For `f x = M x + c` with `M` not invertible, the Newton map is the identity. -/
theorem newtonMap_apply_add_const_of_not_isInvertible {M : E →L[ℝ] F} (hM : ¬ M.IsInvertible)
    (c : F) (x : E) : newtonMap (fun y ↦ M y + c) x = x := by
  have hf : ⇑((ContinuousAffineMap.decompEquiv ℝ E F).symm (c, M)) = fun y ↦ M y + c :=
    funext fun y ↦ by simp
  rw [← hf, ContinuousAffineMap.newtonMap_eq_self_of_not_isInvertible _ (by simpa using hM)]

end Affine

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The Newton direction is continuous at a point where the derivative is continuous and
invertible. -/
theorem continuousAt_newtonDir [CompleteSpace E] {f : E → F} {z : E}
    (hc : ContinuousAt (fderiv ℝ f) z) (hinv : (fderiv ℝ f z).IsInvertible) :
    ContinuousAt (newtonDir f) z := by
  rw [funext (newtonDir_def f)]
  exact ((hinv.contDiffAt_map_inverse (n := 0)).continuousAt.comp hc).clm_apply
    (differentiableAt_of_isInvertible_fderiv hinv).continuousAt

end Normed

/-- **The Newton map of a real function of a real variable** is `x - f x / f'(x)`. Where
`deriv f x = 0`, in particular where `f` is not differentiable, both sides are `x`. -/
theorem newtonMap_eq_sub_div_deriv (f : ℝ → ℝ) (x : ℝ) : newtonMap f x = x - f x / deriv f x := by
  -- The derivative is `deriv f x • id`, whose inverse is `(deriv f x)⁻¹ • id` (`0` if `f' x = 0`).
  have h : fderiv ℝ f x = deriv f x • ContinuousLinearMap.id ℝ ℝ := by
    rw [← toSpanSingleton_deriv]
    exact ContinuousLinearMap.ext_ring (by simp)
  rw [newtonMap_def, h, ContinuousLinearMap.inverse_smul, ContinuousLinearMap.inverse_id]
  simp [div_eq_inv_mul]

end TauCeti
