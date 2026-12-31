/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ParallelAt
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial

/-!
# Covariant derivatives of forms under local Riemannian isometries

The induced Levi-Civita connection on forms with values in a fixed normed space is natural
under local Riemannian isometries. In particular it commutes with restriction to open sets.
-/

public noncomputable section

open Bundle FiberBundle CovariantDerivative
open scoped Manifold ContDiff

namespace TauCeti.IsLocalRiemannianIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

variable [IsManifold I 2 M] [IsManifold J 2 N]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ} {f : M → N}

/-- The induced Levi-Civita derivative of a pulled-back form is the pullback of its
covariant derivative, with the differentiating direction also transported by `df`. -/
theorem leviCivitaConnection_mpullback_form_apply (hf : IsLocalRiemannianIsometry I J f)
    (a : SmoothForm J N G k) (x : M) (v : TangentSpace I x) (w : Fin k → TangentSpace I x) :
    (leviCivitaConnection I M).continuousAlternatingMap (Fin k) (trivial G)
      (SmoothForm.mpullback f hf.contMDiff a).val x v w =
    (leviCivitaConnection J N).continuousAlternatingMap (Fin k) (trivial G) a.val (f x)
      (mfderiv I J f x v) (fun i ↦ mfderiv I J f x (w i)) := by
  -- Pull back the test fields. Their covariant derivatives still vanish at the chosen point.
  choose S hs hx hz using fun i ↦
    (leviCivitaConnection J N).exists_section_covariantDerivative_eq_zero
      (f x) (mfderiv I J f x v) (mfderiv I J f x (w i))
  let T i := VectorField.mpullback I J f (S i)
  have ht (i) : MDiffAt (T% (T i)) x := hf.mdifferentiableAt_mpullback (hs i)
  have htz (i) : leviCivitaConnection I M (T i) x v = 0 := by
    apply hf.mfderiv_injective x
    rw [map_zero]
    exact (hf.mfderiv_leviCivitaConnection_mpullback (hs i) v).trans (hz i)
  have hw (i) : T i x = w i := (hf.mpullback_apply_eq_iff (S i) _).mpr (hx i)
  have ha := (leviCivitaConnection I M).continuousAlternatingMap_apply_of_parallel
    (trivial G) ((SmoothForm.mpullback f hf.contMDiff a).mdifferentiableAt x) ht htz
  have hb := (leviCivitaConnection J N).continuousAlternatingMap_apply_of_parallel
    (trivial G) (a.mdifferentiableAt (f x)) hs hz
  simp only [hw, trivial_apply] at ha
  simp only [SmoothForm.mpullback_apply, T, hf.mfderiv_apply_mpullback] at ha
  simp only [hx, trivial_apply] at hb
  exact ha.trans ((mvfderiv_comp_apply x (a.mdifferentiableAt_apply_vectorField hs)
    (hf.contMDiff.mdifferentiableAt (by simp)) v).trans hb.symm)

end TauCeti.IsLocalRiemannianIsometry
