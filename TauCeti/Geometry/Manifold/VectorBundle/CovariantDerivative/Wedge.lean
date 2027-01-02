/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ParallelAt
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Covariant derivative of the wedge of two forms

For a fixed continuous bilinear pairing of real normed spaces, the induced connections
on forms satisfy the product rule for the paired wedge. Only differentiability at the
point is needed. The ordinary real wedge is the case of scalar multiplication.
-/

public noncomputable section

open TauCeti Bundle FiberBundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace CovariantDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

variable {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]

private theorem mvfderiv_signed_sum_pairing {ι : Type*} [Fintype ι] (c : ℝ) (s : ι → ℤˣ)
    (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {x : M} (u : TangentSpace I x) (f : ι → M → F₁)
    (g : ι → M → F₂) (hf : ∀ i, MDifferentiableAt I 𝓘(ℝ, F₁) (f i) x)
    (hg : ∀ i, MDifferentiableAt I 𝓘(ℝ, F₂) (g i) x) :
    mvfderiv I (fun y ↦ c • ∑ i, s i • μ (f i y) (g i y)) x u =
      c • ∑ i, s i • μ (mvfderiv I (f i) x u) (g i x) +
        c • ∑ i, s i • μ (f i x) (mvfderiv I (g i) x u) := by
  have sign (a : ℤˣ) (z : F₃) : a • z = ((a.val : ℤ) : ℝ) • z := by
    rw [Units.smul_def, Int.cast_smul_eq_zsmul]
  have hμ (i) : MDifferentiableAt I 𝓘(ℝ, F₂ →L[ℝ] F₃) (μ ∘ f i) x :=
    μ.mdifferentiableAt.comp x (hf i)
  simp only [sign]
  rw [mvfderiv_fun_const_smul, smul_apply,
    TauCeti.mvfderiv_fun_sum (f := fun i y ↦ ((s i).val : ℝ) • μ (f i y) (g i y))
      (fun i _ ↦ ((hμ i).clm_apply (hg i)).const_smul _), sum_apply]
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mvfderiv_fun_const_smul, smul_apply, ← smul_add]
  simpa only [Function.comp_apply, μ.mvfderiv_comp_apply (hf i) u] using
    congrArg (((s i).val : ℝ) • ·) (mvfderiv_clm_apply (hμ i) (hg i) u)

section

variable [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [FiniteDimensional ℝ E] {k l : ℕ}

/-- The induced connection differentiates the wedge with a fixed continuous bilinear pairing
by differentiating each factor in turn. -/
theorem continuousAlternatingMap_wedgeWith
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {a : RoughForm I M F₁ k} {b : RoughForm I M F₂ l}
    {x : M} (ha : a.IsMDifferentiableAt x) (hb : b.IsMDifferentiableAt x)
    (u : TangentSpace I x) :
    cov.continuousAlternatingMap (Fin (k + l)) (trivial F₃) (a.wedgeWith μ b) x u =
      ContinuousAlternatingMap.pairedWedge μ μ.continuous₂
        (cov.continuousAlternatingMap (Fin k) (trivial F₁) a x u) (b x) +
      ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ (a x)
        (cov.continuousAlternatingMap (Fin l) (trivial F₂) b x u) := by
  ext v
  choose S hs hx hz using fun i ↦ exists_section_covariantDerivative_eq_zero cov x u (v i)
  have he : v = fun i ↦ S i x := funext fun i ↦ (hx i).symm
  rw [he, cov.continuousAlternatingMap_apply_of_parallel (trivial F₃)
    (ha.wedgeWith μ hb) hs hz, trivial_apply]
  let A (p : Equiv.Perm (Fin (k + l))) (i : Fin k) := S (p (Fin.castAdd l i))
  let B (p : Equiv.Perm (Fin (k + l))) (i : Fin l) := S (p (Fin.natAdd k i))
  let f (p : Equiv.Perm (Fin (k + l))) (y : M) := a y (fun i ↦ A p i y)
  let g (p : Equiv.Perm (Fin (k + l))) (y : M) := b y (fun i ↦ B p i y)
  have hf (p) : MDifferentiableAt I 𝓘(ℝ, F₁) (f p) x :=
    ha.apply_vectorField (V := A p) fun i ↦ hs _
  have hg (p) : MDifferentiableAt I 𝓘(ℝ, F₂) (g p) x :=
    hb.apply_vectorField (V := B p) fun i ↦ hs _
  have hprod := mvfderiv_signed_sum_pairing (((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹)
    (fun p ↦ Equiv.Perm.sign p) μ u f g hf hg
  have hA (p) : mvfderiv I (f p) x u =
      cov.continuousAlternatingMap (Fin k) (trivial F₁) a x u (fun i ↦ A p i x) := by
    rw [cov.continuousAlternatingMap_apply_of_parallel (trivial F₁)
      ha (s := A p) (fun _ ↦ hs _) (fun _ ↦ hz _), trivial_apply]
  have hB (p) : mvfderiv I (g p) x u =
      cov.continuousAlternatingMap (Fin l) (trivial F₂) b x u (fun i ↦ B p i x) := by
    rw [cov.continuousAlternatingMap_apply_of_parallel (trivial F₂)
      hb (s := B p) (fun _ ↦ hs _) (fun _ ↦ hz _), trivial_apply]
  simp only [hA, hB] at hprod
  simp only [RoughForm.wedgeWith_apply, add_apply,
    ContinuousAlternatingMap.pairedWedge_apply]
  simpa only [A, B, f, g] using hprod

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
  rw [SmoothForm.wedge_def, SmoothForm.coe_wedgeWith]
  exact cov.continuousAlternatingMap_wedgeWith (ContinuousLinearMap.mul ℝ ℝ)
    (a.mdifferentiableAt x) (b.mdifferentiableAt x) u

end

end CovariantDerivative
