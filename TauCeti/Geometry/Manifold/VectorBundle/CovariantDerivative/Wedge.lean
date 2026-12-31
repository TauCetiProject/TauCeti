/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ParallelAt
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Covariant derivative of the wedge of two forms

The induced connection on real forms satisfies the product rule for the wedge.
Evaluate on sections parallel at the point and differentiate the signed product sum.
-/

public noncomputable section

open TauCeti Bundle FiberBundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace CovariantDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private theorem mvfderiv_signed_sum_mul {ι : Type*} [Fintype ι] (c : ℝ) (s : ι → ℤˣ)
    {x : M} (u : TangentSpace I x) (f g : ι → M → ℝ)
    (hf : ∀ i, MDifferentiableAt I 𝓘(ℝ) (f i) x)
    (hg : ∀ i, MDifferentiableAt I 𝓘(ℝ) (g i) x) :
    mvfderiv I (fun y ↦ c • ∑ i, s i • (f i y * g i y)) x u =
      c • ∑ i, s i • (mvfderiv I (f i) x u * g i x) +
        c • ∑ i, s i • (f i x * mvfderiv I (g i) x u) := by
  have sign (a : ℤˣ) (z : ℝ) : a • z = ((a.val : ℤ) : ℝ) • z := by
    simp [Units.smul_def, zsmul_eq_mul]
  simp only [sign]
  rw [mvfderiv_fun_const_smul, smul_apply,
    TauCeti.mvfderiv_fun_sum (f := fun i y ↦ ((s i).val : ℝ) • (f i y * g i y))
      (fun i _ ↦ ((hf i).mul (hg i)).const_smul _), sum_apply]
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mvfderiv_fun_const_smul, smul_apply, mvfderiv_fun_mul (hf i) (hg i),
    add_apply, smul_apply, smul_apply,
    ← smul_add, smul_eq_mul (f i x), smul_eq_mul (g i x), mul_comm (g i x),
    add_comm (f i x * _)]

section

variable [IsManifold I 1 M]

variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

variable [FiniteDimensional ℝ E] {k l : ℕ}

/-- Covariant differentiation acts as a derivation on the wedge of real forms. -/
theorem continuousAlternatingMap_wedge
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (a : SmoothForm I M ℝ k) (b : SmoothForm I M ℝ l)
    (x : M) (u : TangentSpace I x) :
    cov.continuousAlternatingMap (Fin (k + l)) (trivial ℝ) (SmoothForm.wedge a b).val x u =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (cov.continuousAlternatingMap (Fin k) (trivial ℝ) a.val x u) (b.val x) +
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (a.val x)
        (cov.continuousAlternatingMap (Fin l) (trivial ℝ) b.val x u) := by
  ext v
  choose S hs hx hz using fun i ↦ exists_section_covariantDerivative_eq_zero cov x u (v i)
  have he : v = fun i ↦ S i x := funext fun i ↦ (hx i).symm
  rw [he, cov.continuousAlternatingMap_apply_of_parallel (trivial ℝ)
    ((SmoothForm.wedge a b).mdifferentiableAt x) hs hz, trivial_apply]
  let A (p : Equiv.Perm (Fin (k + l))) (i : Fin k) := S (p (Fin.castAdd l i))
  let B (p : Equiv.Perm (Fin (k + l))) (i : Fin l) := S (p (Fin.natAdd k i))
  let f (p : Equiv.Perm (Fin (k + l))) (y : M) := a.val y (fun i ↦ A p i y)
  let g (p : Equiv.Perm (Fin (k + l))) (y : M) := b.val y (fun i ↦ B p i y)
  have hf (p) : MDifferentiableAt I 𝓘(ℝ) (f p) x :=
    a.mdifferentiableAt_apply_vectorField (V := A p) fun i ↦ hs _
  have hg (p) : MDifferentiableAt I 𝓘(ℝ) (g p) x :=
    b.mdifferentiableAt_apply_vectorField (V := B p) fun i ↦ hs _
  have hprod := mvfderiv_signed_sum_mul (((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹)
    (fun p ↦ Equiv.Perm.sign p) u f g hf hg
  have ha (p) : mvfderiv I (f p) x u =
      cov.continuousAlternatingMap (Fin k) (trivial ℝ) a.val x u (fun i ↦ A p i x) := by
    rw [cov.continuousAlternatingMap_apply_of_parallel (trivial ℝ)
      (a.mdifferentiableAt x) (s := A p) (fun _ ↦ hs _) (fun _ ↦ hz _), trivial_apply]
  have hb (p) : mvfderiv I (g p) x u =
      cov.continuousAlternatingMap (Fin l) (trivial ℝ) b.val x u (fun i ↦ B p i x) := by
    rw [cov.continuousAlternatingMap_apply_of_parallel (trivial ℝ)
      (b.mdifferentiableAt x) (s := B p) (fun _ ↦ hs _) (fun _ ↦ hz _), trivial_apply]
  simp only [ha, hb] at hprod
  simp only [SmoothForm.wedge_apply, add_apply,
    ContinuousAlternatingMap.pairedWedge_apply]
  simpa only [ContinuousLinearMap.mul_apply', A, B, f, g] using hprod

end

end CovariantDerivative
