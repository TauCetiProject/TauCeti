/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Lorentzian metrics

`LorentzianMetric` specializes `ContMDiffNondegenerateMetric` to negative inertia index one
using the signature API. The theorem `ContMDiffNondegenerateMetric.isLorentzian_iff`
identifies this condition with
`LinearMap.BilinForm.IsLorentzian` on every tangent fibre. The theorem
`LorentzianMetric.signature_val` computes the signature of a Lorentzian metric from the dimension
of the model space.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}

namespace ContMDiffNondegenerateMetric

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)

/-- A nondegenerate metric is Lorentzian if its negative inertia index is one at every point. -/
def IsLorentzian : Prop :=
  ∀ x, (g.signature x).2 = 1

/-- A metric is Lorentzian exactly when its negative inertia index is one everywhere. -/
@[simp] theorem isLorentzian_iff_signature : g.IsLorentzian ↔ ∀ x, (g.signature x).2 = 1 :=
  Iff.rfl

/-- A nondegenerate metric is Lorentzian exactly when each tangent bilinear form is Lorentzian.
This is not a simp rule: simplification uses the signature characterization instead. -/
theorem isLorentzian_iff : g.IsLorentzian ↔ ∀ x, (g x).toBilinForm.IsLorentzian := by
  rw [g.isLorentzian_iff_signature]
  constructor
  · intro h x
    exact ⟨g.symm x, g.nondegenerate x, (g.signature_snd x).symm.trans (h x)⟩
  · intro h x
    exact (g.signature_snd x).trans (h x).sigNeg_eq_one

end ContMDiffNondegenerateMetric

/-- A `C^k` Lorentzian metric is a nondegenerate metric of negative index one.
Omitting `k` gives a smooth Lorentzian metric. -/
abbrev LorentzianMetric (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (k : ℕ∞ω := ∞) :=
  {g : ContMDiffNondegenerateMetric (I := I) (M := M) k // g.IsLorentzian}

namespace LorentzianMetric

/-- The bilinear form of a Lorentzian metric at a point. -/
@[coe]
def toFun (g : LorentzianMetric I M k) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  g.val x

instance : CoeFun (LorentzianMetric I M k) fun _ ↦
    (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ where
  coe := toFun

/-- Applying the underlying nondegenerate metric agrees with applying the Lorentzian metric. -/
@[simp] theorem val_apply (g : LorentzianMetric I M k) (x : M) : g.val x = g x :=
  (rfl)

/-- The tangent bilinear form of a Lorentzian metric is Lorentzian at every point. -/
theorem isLorentzian (g : LorentzianMetric I M k) (x : M) : (g x).toBilinForm.IsLorentzian := by
  simpa only [val_apply] using g.val.isLorentzian_iff.mp g.property x

/-- A Lorentzian metric on a manifold of dimension `n` has signature `(n - 1, 1)`. -/
theorem signature_val (g : LorentzianMetric I M k) (x : M) :
    g.val.signature x = (Module.finrank ℝ E - 1, 1) := by
  have h := (g.isLorentzian x).sigPos_add_one
  rw [finrank_tangentSpace, ← val_apply] at h
  exact Prod.ext ((g.val.signature_fst x).trans (Nat.eq_sub_of_add_eq h)) (g.property x)

/-- Evaluation of a Lorentzian metric is symmetric in its tangent arguments. -/
theorem apply_comm (g : LorentzianMetric I M k) (x : M) (v w : TangentSpace I x) :
    g x v w = g x w v := by
  simpa only [val_apply] using g.val.apply_comm x v w

/-- The tangent bilinear form of a Lorentzian metric, evaluated with its arguments swapped. -/
theorem toBilinForm_apply_comm (g : LorentzianMetric I M k) (x : M) (v w : TangentSpace I x) :
    (g x).toBilinForm v w = g x w v := by
  rw [ContinuousLinearMap.toBilinForm_apply, g.apply_comm]

end LorentzianMetric

end TauCeti.Manifold
