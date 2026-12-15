/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Constancy
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Weingarten
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Totally geodesic hypersurfaces in Euclidean space

A global unit normal to an immersed hypersurface of a finite-dimensional real inner product space
with vanishing second fundamental form has zero differential. On a preconnected hypersurface this
makes the normal constant and the image lies in an affine hyperplane.
More generally, a differentiable map with a normal field of zero differential lies in a translate
of the orthogonal complement of that normal.

Adapted from Riccardo Brasca's flat-leaf argument in
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory/tree/ee03acc80c133c04557e005c9b7eaf11997056e5),
using Tau Ceti's native second fundamental form.

## References

* O. Chodosh, *Introduction to Minimal Surfaces*, §32.
-/

public section

open Bundle CovariantDerivative Function Manifold Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

open TauCeti.Manifold

section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ F H} [IsManifold I 1 M] {f ν : M → E}

local notation "J" => 𝓘(ℝ, E)

/-- A differentiable map from a preconnected manifold with a normal field of zero differential
lies in the translate through `f p` of `(ℝ ∙ ν p)ᗮ`. -/
theorem sub_mem_orthogonal_of_mfderiv_normal_eq_zero [PreconnectedSpace M]
    (hf : MDifferentiable I J f) (hν : MDifferentiable I J ν)
    (hn : ∀ x, (ν x : TangentSpace J (f x)) ∈ orthogonalNormalSpace I J f x)
    (hflat : ∀ x, mfderiv I J ν x = 0) (p x : M) : f x - f p ∈ (ℝ ∙ ν p)ᗮ := by
  let L : E →L[ℝ] ℝ := innerSL ℝ (ν p)
  have hg : MDifferentiable I 𝓘(ℝ) (L ∘ f) :=
    ((L.contMDiff (n := 2)).mdifferentiable (by norm_num)).comp hf
  have hzero (y : M) : mfderiv I 𝓘(ℝ) (L ∘ f) y = 0 := by
    apply mvfderiv_eq_zero_iff.mp
    ext1 v
    rw [L.mvfderiv_comp_apply (hf y), zero_apply]
    -- Evaluate the inner-product functional L on the vector-space reading of the derivative.
    change ⟪ν p, mvfderiv I f y v⟫_ℝ = 0
    rw [hν.apply_eq_of_mfderiv_eq_zero hflat p y, real_inner_comm]
    exact mem_orthogonalNormalSpace_iff.mp (hn y) v
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, sub_eq_zero]
  exact hg.apply_eq_of_mfderiv_eq_zero hzero x p

end

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ F H} [IsManifold I 2 M] {f ν : M → E}

local notation "J" => 𝓘(ℝ, E)
local notation "∇₀" => leviCivitaConnection J E

/-- A unit normal to a hypersurface with vanishing second fundamental form has zero
differential. -/
theorem mfderiv_unitNormal_eq_zero_of_secondFundamentalFormAt_eq_zero
    (hdim : finrank ℝ E = finrank ℝ F + 1) (hf : ContMDiff I J 2 f)
    (hinj : ∀ x, Injective (mfderiv I J f x))
    (hν : MDifferentiable I J ν) (hu : ∀ x, ‖ν x‖ = 1)
    (hn : ∀ x, (ν x : TangentSpace J (f x)) ∈ orthogonalNormalSpace I J f x)
    (hflat : ∀ x (v w : TangentSpace I x),
      immersionSecondFundamentalFormAt (I := I) ∇₀ f x v w = 0) (x : M) :
    mfderiv I J ν x = 0 := by
  -- The along-map API requires a field in the tangent bundle, even over Euclidean space.
  let N (y : M) : TangentSpace J (f y) := ν y
  have hN : MDifferentiableAt I J (sectionCoord ℝ (F := E) f N (f x)) x := by
    rw [sectionCoord_model_space]
    exact hν x
  have hfd := hf.mdifferentiable (by norm_num) x
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := J) (M := E)
  ext1 v
  rw [zero_apply]
  let D : TangentSpace J (f x) := ∇₀.alongMap I f N x v
  have hD : D = mfderiv I J ν x v :=
    alongMap_leviCivitaConnection_model_space hfd (hν x) v
  have hDnormal : D ∈ orthogonalNormalSpace I J f x :=
    mem_orthogonalNormalSpace_iff.2 fun w ↦ by
      have hw := inner_alongMap_mfderiv_of_eventually_mem hcov (hf x) hN
        (Filter.Eventually.of_forall hn) v w
      rw [hflat, inner_zero_left, neg_zero] at hw
      simpa only [real_inner_comm, D] using hw
  have hnormals : orthogonalNormalSpace I J f x = ℝ ∙ N x :=
    eq_span_singleton_of_mem_of_finrank_eq_one
      (finrank_orthogonalNormalSpace_eq_one (hinj x) hdim) (hn x)
      (by
        -- N is a tangent field; express nonvanishing in the ambient vector space.
        change ν x ≠ 0
        exact norm_ne_zero_iff.mp (by simp [hu]))
  have hlen : (fun y ↦ ⟪N y, N y⟫_ℝ) = fun _ ↦ 1 := by
    funext y
    rw [inner_tangentSpace_vectorSpace]
    rw [real_inner_self_eq_norm_sq]
    -- The norm uses fromTangentSpace, which is the identity on the ambient vector space.
    change ‖ν y‖ ^ 2 = 1
    rw [hu, one_pow]
  have horth := hcov.mvfderiv_inner_alongMap hfd hN hN v
  rw [hlen, mvfderiv_const, zero_apply] at horth
  -- The metric product rule is stated for tangent vectors; here the ambient space is E.
  change 0 = ⟪D, N x⟫_ℝ + ⟪N x, D⟫_ℝ at horth
  rw [real_inner_comm D (N x)] at horth
  have hDorth : ⟪D, N x⟫_ℝ = 0 := by linarith
  rw [hnormals] at hDnormal
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hDnormal
  rw [← hc, real_inner_smul_left, congrFun hlen x, mul_one] at hDorth
  rw [← hD, ← hc, hDorth]
  exact zero_smul ℝ (N x)

/-- A preconnected hypersurface with vanishing second fundamental form and a global unit normal
lies in the affine hyperplane orthogonal to that normal at any base point. -/
theorem sub_mem_orthogonal_of_secondFundamentalFormAt_eq_zero [PreconnectedSpace M]
    (hdim : finrank ℝ E = finrank ℝ F + 1) (hf : ContMDiff I J 2 f)
    (hinj : ∀ x, Injective (mfderiv I J f x))
    (hν : MDifferentiable I J ν) (hu : ∀ x, ‖ν x‖ = 1)
    (hn : ∀ x, (ν x : TangentSpace J (f x)) ∈ orthogonalNormalSpace I J f x)
    (hflat : ∀ x (v w : TangentSpace I x),
      immersionSecondFundamentalFormAt (I := I) ∇₀ f x v w = 0) (p x : M) :
    f x - f p ∈ (ℝ ∙ ν p)ᗮ :=
  sub_mem_orthogonal_of_mfderiv_normal_eq_zero (hf.mdifferentiable (by norm_num)) hν hn
    (mfderiv_unitNormal_eq_zero_of_secondFundamentalFormAt_eq_zero hdim hf hinj hν hu hn hflat)
    p x

end TauCeti
