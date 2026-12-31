/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Archimedean
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Embedding
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion.Smooth

/-!
# Regular functions at an infinite place

Let a family of local points have a differentiable matrix of coordinates
in a closed immersion into a general linear group. Every regular function
then has the same differentiability in each embedding inducing the place.
Inversion is smooth on the open set of units of the matrix algebra.
In particular the parameter space of the family need not be a group.
-/

public section

noncomputable section

open NumberField NumberField.InfinitePlace.Completion
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.Operator

namespace TauCeti.GeneralLinear.ClosedImmersion

attribute [local instance] Matrix.linftyOpTopologicalSpace

variable {K H : Type*} [Field K] [Semiring H] [Bialgebra K H]
  (e : ClosedImmersion K H) {w : InfinitePlace K} (σ : w.EmbeddingAt)
  {E B M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace B]
  {I : ModelWithCorners ℝ E B} [TopologicalSpace M] [ChartedSpace B M] {n : ℕ∞ω}
  (p : M → WithConv (H →ₐ[K] w.Completion))
  (hp : ContMDiff I 𝓘(ℝ, Matrix (Fin e.dim) (Fin e.dim) ℂ) n fun x ↦
    (e.complexMatrix w (p x)).val)

include hp in
/-- Regular functions on a family of local points have the differentiability of
the complex matrix of that family, in either embedding inducing the place. -/
theorem contMDiff_eval_of_complexMatrix (a : H) :
    ContMDiff I 𝓘(ℝ, ℂ) n fun x ↦ extensionEmbeddingOf w σ.val ((p x).ofConv a) := by
  refine (e.contMDiff_eval_iff (extensionEmbeddingOf w σ.val) p).mpr ?_ a
  intro i j
  let base := Matrix.GeneralLinearGroup.map (n := Fin e.dim) (extensionEmbedding w)
  have hb : ContMDiff I 𝓘(ℝ, Matrix (Fin e.dim) (Fin e.dim) ℂ) n
      (fun x ↦ (base (e.onPoints w.Completion (p x))).val) := by
    refine hp.congr fun x ↦ ?_
    ext i j
    simp [base, complexMatrix_apply]
  have entry (q : M → GL (Fin e.dim) w.Completion)
      (hq : ContMDiff I 𝓘(ℝ, Matrix (Fin e.dim) (Fin e.dim) ℂ) n fun x ↦
        (base (q x)).val) :
      ContMDiff I 𝓘(ℝ, ℂ) n fun x ↦
        extensionEmbeddingOf w σ.val ((q x).val i j) := by
    simp_rw [σ.extensionEmbeddingOf_apply, ← Matrix.GeneralLinearGroup.map_apply]
    exact (σ.continuousAlgEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap).contDiff.contMDiff.comp hq
  refine ⟨entry (fun x ↦ e.onPoints w.Completion (p x)) hb,
    entry (fun x ↦ (e.onPoints w.Completion (p x))⁻¹) ?_⟩
  have hu : ContMDiff I 𝓘(ℝ, Matrix (Fin e.dim) (Fin e.dim) ℂ) n
      (fun x ↦ base (e.onPoints w.Completion (p x))) :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val hb
  simp_rw [map_inv]
  exact Units.contMDiff_val.comp hu.inv

/-- Pull regular functions back to the parameter space in the chosen embedding. -/
def smoothEval : H →+* C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun a := ⟨fun x ↦ extensionEmbeddingOf w σ.val ((p x).ofConv a),
    e.contMDiff_eval_of_complexMatrix σ p hp a⟩
  map_one' := ContMDiffMap.ext fun x ↦ by simp
  map_zero' := ContMDiffMap.ext fun x ↦ by simp
  -- Unfold ContMDiffMap to match the subtype constructors in the pointwise operations.
  map_add' a b := ContMDiffMap.ext fun x ↦ by
    erw [ContMDiffMap.coe_add, Pi.add_apply]
    exact map_add ((extensionEmbeddingOf w σ.val).comp (p x).ofConv.toRingHom) a b
  map_mul' a b := ContMDiffMap.ext fun x ↦ by
    erw [ContMDiffMap.coe_mul, Pi.mul_apply]
    exact map_mul ((extensionEmbeddingOf w σ.val).comp (p x).ofConv.toRingHom) a b

@[simp]
theorem smoothEval_apply (a : H) (x : M) :
    e.smoothEval σ p hp a x = extensionEmbeddingOf w σ.val ((p x).ofConv a) :=
  (rfl)

@[simp↓]
theorem smoothEval_algebraMap (a : K) (x : M) :
    e.smoothEval σ p hp (algebraMap K H a) x = σ.val a := by
  rw [smoothEval_apply, AlgHom.commutes, extensionEmbeddingOf_algebraMap σ.property]

end TauCeti.GeneralLinear.ClosedImmersion
