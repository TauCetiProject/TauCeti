/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Derivative
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Traces of the covariant derivative of the curvature

Let `∇` be a smooth connection on the tangent bundle of a manifold `M`. This file contracts the
covariant derivative of its curvature, the tensor `CovariantDerivative.derivCurvatureTensor`, whose
value on vector fields is

`(∇_v R)(Y, Z) σ = ∇_v (R(Y, Z) σ) - R(∇_v Y, Z) σ - R(Y, ∇_v Z) σ - R(Y, Z) (∇_v σ)`

(`CovariantDerivative.derivCurvatureTensor_apply`). It shows that the trace defining the Ricci
tensor commutes with covariant differentiation.

The trace is taken in a local frame at the point: the frame of a trivialization, cut off by a
bump function to globally smooth vector fields. Differentiating the frame coefficients by the
local frame formula `TauCeti.Manifold.covariantDerivative_eq_frameCovariantDerivative_add_sum`
shows that the trace commutes with covariant differentiation. The cyclic form is the second
Bianchi identity `CovariantDerivative.derivCurvatureTensor_cyclic_eq_zero`.

On tangent vectors, `derivRicciTensor_eq_trace` identifies `∇Ric` with the trace of `∇R`.
Contracting the second Bianchi identity gives

`tr (z ↦ (∇_z R)(u, v) w) = (∇_u Ric)(v, w) - (∇_v Ric)(u, w)`.

This identity requires only a torsion-free affine connection. An orthonormal basis computes
its trace when a metric is present. The second contraction, which needs a connection compatible
with a metric, is in `Curvature/ContractedBianchi.lean` for Riemannian metrics and in
`LeviCivita/Nondegenerate/Curvature/ContractedBianchi.lean` for nondegenerate metrics.

## Main results

* `CovariantDerivative.exists_frame_sum_derivCurvatureTensor`: contracting `(∇_v R)(·, B) C`
  against the output gives `(∇_v Ric)(B, C)`.
* `CovariantDerivative.derivRicciTensor_eq_trace`: covariant differentiation commutes with
  the Ricci trace, without a metric assumption.
* `CovariantDerivative.trace_derivCurvatureTensor_eq_sub`: the metric-free first contracted
  second Bianchi identity.
* `CovariantDerivative.sum_inner_derivCurvatureTensor_eq_sub`: its orthonormal-basis form.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 7 (the contracted Bianchi identity).
-/

public section

open Bundle
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace CovariantDerivative

section VectorFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

local notation "curvature" => cov.curvatureTensor (I := I) (M := M) (F := E)
  (V := TangentSpace I)

/-- Near `x`, the Ricci tensor `Ric(B, C)` is the trace `∑ₖ cₖ(R(Fₖ, B) C)` in a frame `F` of
globally smooth fields agreeing with the local frame of `e`, so its derivative at `x` is the
sum of the derivatives of the coefficient functions. -/
private theorem mvfderiv_ricciTensor_eq_sum_localFrameCoeff
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) {x : M} (hx : x ∈ e.baseSet)
    {F : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y}
    (hF : ∀ k, CMDiff ∞ (T% (F k))) (hFeq : ∀ᶠ y in 𝓝 x, ∀ k, F k y = e.localFrame b k y)
    {B C : Π y : M, TangentSpace I y} (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C))
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ cov.ricciTensor y (B y) (C y)) x v =
      ∑ k, mvfderiv I (fun y ↦ e.localFrameCoeff I b k y
        (curvatureOperator cov (F k) B C y)) x v := by
  have hs (k : Fin (Module.finrank ℝ E)) :
      CMDiff ∞ (T% (curvatureOperator cov (F k) B C)) :=
    cov.contMDiff_curvatureOperator (hF k) hB hC
  -- Near `x`, the Ricci tensor is the trace in the frame.
  have hRic : (fun y ↦ cov.ricciTensor y (B y) (C y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ k, e.localFrameCoeff I b k y (curvatureOperator cov (F k) B C y) := by
    filter_upwards [e.open_baseSet.mem_nhds hx, hFeq] with y hy hFy
    rw [cov.ricciTensor_eq_sum y (e.basisAt b hy)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [e.localFrameCoeff_apply_of_mem_baseSet b hy (curvatureOperator cov (F k) B C) k,
      ← e.localFrame_apply_of_mem_baseSet b hy, ← hFy k]
    exact congrArg (fun w ↦ (e.basisAt b hy).repr w k) (curvatureTensor_apply cov y (hF k) hB hC)
  have hcoeff (k : Fin (Module.finrank ℝ E)) :
      MDiffAt (fun y ↦ e.localFrameCoeff I b k y (curvatureOperator cov (F k) B C y)) x :=
    mdifferentiableAt_localFrameCoeff b hx ((hs k).mdifferentiableAt (by simp)) k
  rw [hRic.mvfderiv_eq, TauCeti.mvfderiv_fun_sum fun k _ ↦ hcoeff k,
    _root_.sum_apply]

/-- The local frame formula for `∇_v (R(Fₖ, B) C)`, read in the `k`-th coordinate of a frame `F`
of globally smooth fields agreeing with the local frame of `e` near `x`. -/
private theorem localFrameCoeff_cov_curvatureOperator
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) {x : M} (hx : x ∈ e.baseSet)
    {F : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y}
    (hF : ∀ k, CMDiff ∞ (T% (F k))) (hFeq : ∀ᶠ y in 𝓝 x, ∀ k, F k y = e.localFrame b k y)
    {B C : Π y : M, TangentSpace I y} (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C))
    (v : TangentSpace I x) (k : Fin (Module.finrank ℝ E)) :
    e.localFrameCoeff I b k x (cov (curvatureOperator cov (F k) B C) x v) =
      mvfderiv I (fun y ↦ e.localFrameCoeff I b k y
          (curvatureOperator cov (F k) B C y)) x v +
        ∑ j, e.localFrameCoeff I b j x (curvature x (F k x) (B x) (C x)) *
          e.localFrameCoeff I b k x (cov (F j) x v) := by
  have hs : CMDiff ∞ (T% (curvatureOperator cov (F k) B C)) :=
    cov.contMDiff_curvatureOperator (hF k) hB hC
  have hsx : curvatureOperator cov (F k) B C x = curvature x (F k x) (B x) (C x) :=
    (curvatureTensor_apply cov x (hF k) hB hC).symm
  have hcov' := cov.isCovariantDerivativeOnUniv.mono (Set.subset_univ e.baseSet)
  have h := congrArg (fun L ↦ e.localFrameCoeff I b k x (L v))
    (TauCeti.Manifold.covariantDerivative_eq_frameCovariantDerivative_add_sum b hcov' hx
      (hs.mdifferentiableAt (by simp)))
  have hloc (j : Fin (Module.finrank ℝ E)) : cov (e.localFrame b j) x = cov (F j) x :=
    hcov'.congr_of_eventuallyEq
      ((contMDiffAt_localFrame_of_mem (n := ∞) e b j hx).mdifferentiableAt (by simp))
      ((hF j).mdifferentiableAt (by simp)) (e.open_baseSet.mem_nhds hx)
      (hFeq.mono fun y hy ↦ (hy j).symm)
  simp only [TauCeti.Manifold.frameCovariantDerivative_apply, add_apply,
    _root_.sum_apply, _root_.smul_apply, map_add, map_sum,
    map_smul, smul_eq_mul, hloc] at h
  have hlf (j : Fin (Module.finrank ℝ E)) : e.localFrame b j x = F j x :=
    (hFeq.self_of_nhds j).symm
  have hdual (i j : Fin (Module.finrank ℝ E)) :
      e.localFrameCoeff I b i x (F j x) = if i = j then 1 else 0 := by
    rw [← hlf, TauCeti.Manifold.localFrameCoeff_localFrame b hx]
  have hpi : LinearMap.piApply (e.localFrameCoeff I b k) (curvatureOperator cov (F k) B C) =
      fun y ↦ e.localFrameCoeff I b k y (curvatureOperator cov (F k) B C y) := by
    ext y
    simp
  simp only [hlf, hdual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, hpi, hsx] at h
  exact h

/-- Contracting `(∇_v R)(·, B) C` against the output, in a local frame at `x`, gives the
covariant derivative `(∇_v Ric)(B, C) = v (Ric(B, C)) - Ric(∇_v B, C) - Ric(B, ∇_v C)` of the
Ricci tensor. The frame is a family of global smooth vector fields `F` forming a basis at `x`,
with dual coordinate functionals `c` at `x`. -/
theorem exists_frame_sum_derivCurvatureTensor (x : M) :
    ∃ (F : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y)
      (c : Fin (Module.finrank ℝ E) → TangentSpace I x →ₗ[ℝ] ℝ),
      (∀ i, CMDiff ∞ (T% (F i))) ∧ (∀ i j, c i (F j x) = if i = j then 1 else 0) ∧
      (∀ w, ∑ i, c i w • F i x = w) ∧
      ∀ (v : TangentSpace I x) {B C : Π y : M, TangentSpace I y}, CMDiff ∞ (T% B) →
        CMDiff ∞ (T% C) →
        ∑ i, c i (cov.derivCurvatureTensor cov x v (F i x) (B x) (C x)) =
          mvfderiv I (fun y ↦ cov.ricciTensor y (B y) (C y)) x v -
            cov.ricciTensor x (cov B x v) (C x) - cov.ricciTensor x (B x) (cov C x v) := by
  -- Write `Ric(B, C) = ∑ₖ cₖ(R(Fₖ, B) C)` near `x` and differentiate each coefficient by the local
  -- frame formula. The terms coming from `∇_v Fₖ` cancel against those of `(∇_v R)(Fₖ, B) C`,
  -- which is the statement that the trace commutes with covariant differentiation.
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  obtain ⟨F, hF, hFeq⟩ :=
    e.exists_contMDiff_eventuallyEq_localFrame (I := I) (n := ∞) b le_rfl hx
  have hFx (k : Fin (Module.finrank ℝ E)) : F k x = e.basisAt b hx k := by
    rw [hFeq.self_of_nhds k, e.localFrame_apply_of_mem_baseSet b hx]
  let c (k : Fin (Module.finrank ℝ E)) : TangentSpace I x →ₗ[ℝ] ℝ := e.localFrameCoeff I b k x
  have hc (k : Fin (Module.finrank ℝ E)) (w : TangentSpace I x) :
      c k w = (e.basisAt b hx).repr w k := by
    obtain ⟨s, -, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
    exact e.localFrameCoeff_apply_of_mem_baseSet b hx s k
  have hdual (i j : Fin (Module.finrank ℝ E)) : c i (F j x) = if i = j then 1 else 0 := by
    rw [hFx]
    exact TauCeti.Manifold.localFrameCoeff_basisAt b hx i j
  have hsum (w : TangentSpace I x) : ∑ i, c i w • F i x = w := by
    simp only [hc, hFx]
    exact (e.basisAt b hx).sum_repr w
  have hRicx (u w : TangentSpace I x) :
      cov.ricciTensor x u w = ∑ k, c k (curvature x (F k x) u w) := by
    rw [cov.ricciTensor_eq_sum x (e.basisAt b hx)]
    simp only [hc, hFx]
  refine ⟨F, c, hF, hdual, hsum, fun v {B C} hB hC ↦ ?_⟩
  -- Expand `∇_v Fₖ` in the frame.
  have hexp (k : Fin (Module.finrank ℝ E)) :
      c k (curvature x (cov (F k) x v) (B x) (C x)) =
        ∑ j, c j (cov (F k) x v) * c k (curvature x (F j x) (B x) (C x)) := by
    conv_lhs => rw [← hsum (cov (F k) x v)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hframe (k : Fin (Module.finrank ℝ E)) :
      c k (cov (curvatureOperator cov (F k) B C) x v) =
        mvfderiv I (fun y ↦ e.localFrameCoeff I b k y (curvatureOperator cov (F k) B C y)) x v +
          ∑ j, c j (curvature x (F k x) (B x) (C x)) * c k (cov (F j) x v) :=
    localFrameCoeff_cov_curvatureOperator (cov := cov) e b hx hF hFeq hB hC v k
  have hT (k : Fin (Module.finrank ℝ E)) :
      cov.derivCurvatureTensor cov x v (F k x) (B x) (C x) =
        cov (curvatureOperator cov (F k) B C) x v - curvature x (cov (F k) x v) (B x) (C x) -
          curvature x (F k x) (cov B x v) (C x) - curvature x (F k x) (B x) (cov C x v) :=
    derivCurvatureTensor_apply cov cov x v (hF k) hB hC
  simp only [hT, map_sub, Finset.sum_sub_distrib, hframe, hexp, ← hRicx,
    mvfderiv_ricciTensor_eq_sum_localFrameCoeff (cov := cov) e b hx hF hFeq hB hC v,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k j ↦ c j (cov (F k) x v) * c k (curvature x (F j x) (B x) (C x)))]
  simp only [mul_comm]
  ring

end VectorFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Covariant differentiation commutes with the trace defining Ricci curvature:
`(∇_v Ric)(u, w) = tr (z ↦ (∇_v R)(z, u) w)`. No metric is needed. -/
theorem derivRicciTensor_eq_trace (x : M) (u w v : TangentSpace I x) :
    cov.derivRicciTensor x u w v =
      LinearMap.trace ℝ (TangentSpace I x)
        (((cov.derivCurvatureTensor cov x v).flip u).flip w) := by
  obtain ⟨F, c, -, -, hsum, htr⟩ := exists_frame_sum_derivCurvatureTensor (cov := cov) x
  obtain ⟨B, hB, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨C, hC, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  let D := ((cov.derivCurvatureTensor cov x v).flip (B x)).flip (C x)
  -- The local frame resolves the identity; apply `D` to this resolution and take its trace.
  have hD : D = ∑ i, (c i).smulRight (D (F i x)) := by
    ext z
    conv_lhs => rw [← hsum z]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smulRight_apply]
  have hDi (i) : D (F i x) = cov.derivCurvatureTensor cov x v (F i x) (B x) (C x) := by
    rw [LinearMap.flip_apply, LinearMap.flip_apply]
  have ht := htr v hB hC
  rw [derivRicciTensor_apply cov (hB.mdifferentiableAt (by simp))
    (hC.mdifferentiableAt (by simp))]
  calc
    _ = ∑ i, c i (D (F i x)) := by simpa only [hDi] using ht.symm
    _ = LinearMap.trace ℝ (TangentSpace I x) D := by
      conv_rhs => rw [hD]
      simp only [map_sum, LinearMap.trace_smulRight]

/-- The metric-free first contracted second Bianchi identity:
`tr (z ↦ (∇_z R)(u, v) w) = (∇_u Ric)(v, w) - (∇_v Ric)(u, w)`. -/
theorem trace_derivCurvatureTensor_eq_sub (ht : cov.torsion = 0) (x : M)
    (u v w : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x)
      ((((cov.derivCurvatureTensor cov x).flip u).flip v).flip w) =
      cov.derivRicciTensor x v w u - cov.derivRicciTensor x u w v := by
  have h : (((cov.derivCurvatureTensor cov x).flip u).flip v).flip w =
      ((cov.derivCurvatureTensor cov x u).flip v).flip w -
        ((cov.derivCurvatureTensor cov x v).flip u).flip w := by
    ext z
    simp only [LinearMap.flip_apply, LinearMap.sub_apply]
    have hcyc := congrArg (fun L ↦ L w)
      (cov.derivCurvatureTensor_cyclic_eq_zero cov ht x z u v)
    rw [cov.derivCurvatureTensor_antisymm cov x u v z] at hcyc
    simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.zero_apply] at hcyc
    rw [← sub_eq_add_neg, sub_add_eq_add_sub, sub_eq_zero] at hcyc
    exact eq_sub_of_add_eq hcyc
  rw [h, map_sub, ← derivRicciTensor_eq_trace, ← derivRicciTensor_eq_trace]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- In any orthonormal basis, contracting the first curvature argument of `∇R` against the
output gives `∇Ric`. The connection need not preserve the metric. -/
theorem sum_inner_derivCurvatureTensor_eq_derivRicciTensor {ι : Type*} [Fintype ι]
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u w v : TangentSpace I x) :
    ∑ i, inner ℝ (b i) (cov.derivCurvatureTensor cov x v (b i) u w) =
      cov.derivRicciTensor x u w v := by
  rw [derivRicciTensor_eq_trace, LinearMap.trace_eq_sum_inner _ b]
  simp only [LinearMap.flip_apply]

/-- The first contracted second Bianchi identity in an arbitrary orthonormal basis. The
connection is torsion-free, but metric compatibility is not required. -/
theorem sum_inner_derivCurvatureTensor_eq_sub {ι : Type*} [Fintype ι]
    (ht : cov.torsion = 0) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v w : TangentSpace I x) :
    ∑ i, inner ℝ (b i) (cov.derivCurvatureTensor cov x (b i) u v w) =
      cov.derivRicciTensor x v w u - cov.derivRicciTensor x u w v := by
  simpa only [LinearMap.trace_eq_sum_inner _ b, LinearMap.flip_apply] using
    cov.trace_derivCurvatureTensor_eq_sub ht x u v w

end CovariantDerivative
