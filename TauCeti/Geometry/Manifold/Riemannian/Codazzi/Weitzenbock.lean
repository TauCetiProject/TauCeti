/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Otis Chodosh, Giada Franz, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hom
public import
  TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism.Hessian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism.SelfAdjoint
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The curvature identity for Codazzi endomorphisms

A smooth symmetric Codazzi endomorphism has a traced second covariant derivative
given by the Hessian of its trace and the curvature commutator. For a trace-free endomorphism
only the curvature commutator remains. All contractions use the native Levi-Civita connection.
For a Codazzi endomorphism, the second covariant derivative is symmetric in its last two
tensor inputs; its two derivative slots are commuted only through the Ricci identity.

## References

* The Codazzi commutator follows Otis Chodosh's Simons formalization in
  [ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/201b2155b739a56d9f8efce158d032a2ceeddde6).
* The evaluated second-derivative formula used here follows Giada Franz's formula in
  [ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/2452523ae50749471b5ca4c5b102e9bb66f26298).
* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapters 4 and 7.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {A : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y} {x : M}

local notation "∇" => leviCivitaConnection I M
local notation "D" => CovariantDerivative.hom (leviCivitaConnection I M)
  (leviCivitaConnection I M)

/-- Differentiating the Codazzi identity interchanges the last two inputs of the second
covariant derivative, without interchanging its two derivative slots. -/
theorem secondCovariantDerivative_apply_comm_of_codazzi
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (A y)))
    (hc : ∀ y u v, D A y u v = D A y v u)
    (u v w : TangentSpace I x) :
    ((D).secondCovariantDerivative ∇ A x u v) w =
      ((D).secondCovariantDerivative ∇ A x u w) v := by
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have heq : (fun y ↦ D A y (V y) (W y)) =
      fun y ↦ D A y (W y) (V y) := funext fun y ↦ hc y _ _
  rw [secondCovariantDerivative_endomorphism_apply ∇ ∇ hA hV hW x,
    secondCovariantDerivative_endomorphism_apply ∇ ∇ hA hW hV x, heq,
    hc x (V x) (∇ W x u), hc x (∇ V x u) (W x)]
  abel

/-- The contraction of the second covariant derivative of a symmetric Codazzi endomorphism
pairs with a vector as the Hessian of its trace. -/
theorem inner_sum_secondCovariantDerivative_apply_self_eq_hessian_trace_of_codazzi
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (A y)))
    (hs : ∀ y, (A y).toLinearMap.IsSymmetric)
    (hc : ∀ y u v, D A y u v = D A y v u)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u w : TangentSpace I x) :
    ⟪∑ i, ((D).secondCovariantDerivative ∇ A x u (b i)) (b i), w⟫_ℝ =
      hessian I (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (A y).toLinearMap) x u w := by
  rw [sum_inner]
  have hterm (i : ι) :
      ⟪((D).secondCovariantDerivative ∇ A x u (b i)) (b i), w⟫_ℝ =
        ⟪b i, ((D).secondCovariantDerivative ∇ A x u w) (b i)⟫_ℝ := by
    rw [((∇).isSymmetric_secondCovariantDerivative_of_isSymmetric
        (isMetricCompatible_leviCivitaConnection I) ∇ hA hs x u (b i)).apply_clm,
      secondCovariantDerivative_apply_comm_of_codazzi hA hc u (b i) w]
  simp_rw [hterm]
  rw [(∇).hessian_trace_endomorphism hA x u w, LinearMap.trace_eq_sum_inner _ b]
  simp only [ContinuousLinearMap.coe_coe]

/-- The traced second covariant derivative of a symmetric Codazzi endomorphism pairs as
its trace Hessian plus the curvature commutator. -/
theorem inner_sum_secondCovariantDerivative_eq_hessian_trace_add_sum_curvatureTensor_of_codazzi
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (A y)))
    (hs : ∀ y, (A y).toLinearMap.IsSymmetric)
    (hc : ∀ y u v, D A y u v = D A y v u)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (v w : TangentSpace I x) :
    ⟪∑ i, ((D).secondCovariantDerivative ∇ A x (b i) (b i)) v, w⟫_ℝ =
      hessian I (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (A y).toLinearMap) x v w +
        ⟪∑ i, ((∇).curvatureTensor x (b i) v (A x (b i)) -
          A x ((∇).curvatureTensor x (b i) v (b i))), w⟫_ℝ := by
  have hterm (i : ι) :
      ((D).secondCovariantDerivative ∇ A x (b i) (b i)) v =
        ((D).secondCovariantDerivative ∇ A x v (b i)) (b i) +
          ((∇).curvatureTensor x (b i) v (A x (b i)) -
            A x ((∇).curvatureTensor x (b i) v (b i))) := by
    rw [secondCovariantDerivative_apply_comm_of_codazzi hA hc (b i) (b i) v]
    have hcomm := congrArg (fun B : TangentSpace I x →L[ℝ] TangentSpace I x ↦ B (b i))
      (secondCovariantDerivative_sub_swap_of_isTorsionFree D ∇
        ((isTorsionFree_iff_torsion_eq_zero ∇).2
          (torsion_leviCivitaConnection_eq_zero I)) hA x (b i) v)
    rw [_root_.sub_apply, curvatureTensor_hom_apply] at hcomm
    simpa only [add_comm] using sub_eq_iff_eq_add.mp hcomm
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, inner_add_left,
    inner_sum_secondCovariantDerivative_apply_self_eq_hessian_trace_of_codazzi hA hs hc]

/-- A symmetric trace-free Codazzi endomorphism satisfies the curvature commutator identity
for its traced second covariant derivative. -/
theorem sum_secondCovariantDerivative_eq_sum_curvatureTensor_of_codazzi
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (A y)))
    (hs : ∀ y, (A y).toLinearMap.IsSymmetric)
    (htr : ∀ y, LinearMap.trace ℝ (TangentSpace I y) (A y).toLinearMap = 0)
    (hc : ∀ y u v, D A y u v = D A y v u)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (v : TangentSpace I x) :
    ∑ i, ((D).secondCovariantDerivative ∇ A x (b i) (b i)) v =
      ∑ i, ((∇).curvatureTensor x (b i) v (A x (b i)) -
        A x ((∇).curvatureTensor x (b i) v (b i))) := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_sum_secondCovariantDerivative_eq_hessian_trace_add_sum_curvatureTensor_of_codazzi
    hA hs hc b v w]
  have heq : (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (A y).toLinearMap) =
      fun _ ↦ (0 : ℝ) := funext htr
  rw [heq]
  simp

end TauCeti.Manifold
