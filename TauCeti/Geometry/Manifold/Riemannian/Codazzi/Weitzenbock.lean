/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Otis Chodosh, Giada Franz, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hom
public import
  TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism.Hessian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Tactic.Linarith

/-!
# The curvature identity for trace-free Codazzi endomorphisms

A smooth symmetric trace-free Codazzi endomorphism has a traced second covariant derivative
given by the curvature commutator. All contractions use the native Levi-Civita connection.
The second covariant derivative is symmetric in its last two tensor inputs; its two
derivative slots are commuted only through the Ricci identity.

## References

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

/-- The covariant derivative of a symmetric endomorphism remains symmetric in its
endomorphism input and output. -/
theorem inner_hom_apply_comm_of_symmetric
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (A y)))
    (hs : ∀ y u v, ⟪A y u, v⟫_ℝ = ⟪u, A y v⟫_ℝ)
    (w u v : TangentSpace I x) :
    ⟪D A x w u, v⟫_ℝ = ⟪u, D A x w v⟫_ℝ := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hAU := (hA.clm_bundle_apply hU).mdifferentiable (by simp) x
  have hAV := (hA.clm_bundle_apply hV).mdifferentiable (by simp) x
  have heq : (fun y ↦ ⟪A y (U y), V y⟫_ℝ) =
      fun y ↦ ⟪U y, A y (V y)⟫_ℝ := funext fun y ↦ hs y _ _
  have hd := congrArg (fun g : M → ℝ ↦ mvfderiv I g x w) heq
  have hd₁ := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    (extend E w) hAU (hV.mdifferentiable (by simp) x)
  have hd₂ := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    (extend E w) (hU.mdifferentiable (by simp) x) hAV
  simp only [extend_apply_self] at hd₁ hd₂
  rw [hd₁, hd₂] at hd
  rw [hom_apply _ _ (hA.mdifferentiable (by simp) x)
      (hU.mdifferentiable (by simp) x),
    hom_apply _ _ (hA.mdifferentiable (by simp) x)
      (hV.mdifferentiable (by simp) x), inner_sub_left, inner_sub_right]
  have h₁ := hs x (∇ U x w) (V x)
  have h₂ := hs x (U x) (∇ V x w)
  linarith

/-- The second covariant derivative of an endomorphism field, evaluated on smooth vector fields:
`∇²_{u, V} A W = ∇_u ((∇_V A) W) - (∇_V A)(∇_u W) - (∇_{∇_u V} A) W`. -/
theorem secondCovariantDerivative_endomorphism_apply
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (A y)))
    {V W : Π y : M, TangentSpace I y}
    (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W))
    (u : TangentSpace I x) :
    ((D).secondCovariantDerivative ∇ A x u (V x)) (W x) =
      ∇ (fun y ↦ D A y (V y) (W y)) x u -
        D A x (V x) (∇ W x u) - D A x (∇ V x u) (W x) := by
  have hB := ((D).contMDiff_apply hV hA).mdifferentiable (by simp) x
  rw [secondCovariantDerivative_apply D ∇ hA x hV, _root_.sub_apply,
    hom_apply ∇ ∇ hB (hW.mdifferentiable (by simp) x)]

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
  rw [secondCovariantDerivative_endomorphism_apply hA hV hW,
    secondCovariantDerivative_endomorphism_apply hA hW hV, heq,
    hc x (V x) (∇ W x u), hc x (∇ V x u) (W x)]
  abel

/-- Each endomorphism obtained by twice covariantly differentiating a symmetric endomorphism
is symmetric in its input and output. -/
theorem inner_secondCovariantDerivative_apply_comm_of_symmetric
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (A y)))
    (hs : ∀ y u v, ⟪A y u, v⟫_ℝ = ⟪u, A y v⟫_ℝ)
    (u v w z : TangentSpace I x) :
    ⟪((D).secondCovariantDerivative ∇ A x u v) w, z⟫_ℝ =
      ⟪w, ((D).secondCovariantDerivative ∇ A x u v) z⟫_ℝ := by
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hB := (D).contMDiff_apply hV hA
  have hsB : ∀ y w z, ⟪D A y (V y) w, z⟫_ℝ =
      ⟪w, D A y (V y) z⟫_ℝ :=
    fun y w z ↦ inner_hom_apply_comm_of_symmetric hA hs (V y) w z
  rw [secondCovariantDerivative_apply D ∇ hA x hV, _root_.sub_apply,
    _root_.sub_apply, inner_sub_left, inner_sub_right,
    inner_hom_apply_comm_of_symmetric hB hsB u w z,
    inner_hom_apply_comm_of_symmetric hA hs (∇ V x u) w z]

/-- Twice covariantly differentiating a trace-free endomorphism preserves its trace. -/
theorem trace_secondCovariantDerivative_eq_zero_of_trace_eq_zero
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (A y)))
    (htr : ∀ y, LinearMap.trace ℝ (TangentSpace I y) (A y).toLinearMap = 0)
    (u v : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x)
      ((D).secondCovariantDerivative ∇ A x u v).toLinearMap = 0 := by
  rw [← (leviCivitaConnection I M).hessian_trace_endomorphism hA x u v]
  have heq : (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (A y).toLinearMap) =
      fun _ ↦ (0 : ℝ) := funext htr
  rw [heq]
  simp

/-- The divergence of the covariant derivative of a symmetric trace-free Codazzi
endomorphism vanishes when its first derivative slot is fixed. -/
theorem sum_secondCovariantDerivative_codazzi_eq_zero
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (A y)))
    (hs : ∀ y u v, ⟪A y u, v⟫_ℝ = ⟪u, A y v⟫_ℝ)
    (htr : ∀ y, LinearMap.trace ℝ (TangentSpace I y) (A y).toLinearMap = 0)
    (hc : ∀ y u v, D A y u v = D A y v u)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u : TangentSpace I x) :
    ∑ i, ((D).secondCovariantDerivative ∇ A x u (b i)) (b i) = 0 := by
  apply ext_inner_right ℝ
  intro w
  simp only [sum_inner, inner_zero_left]
  have hterm (i : ι) :
      ⟪((D).secondCovariantDerivative ∇ A x u (b i)) (b i), w⟫_ℝ =
        ⟪b i, ((D).secondCovariantDerivative ∇ A x u w) (b i)⟫_ℝ := by
    rw [inner_secondCovariantDerivative_apply_comm_of_symmetric hA hs,
      secondCovariantDerivative_apply_comm_of_codazzi hA hc u (b i) w]
  simp_rw [hterm]
  have ht := trace_secondCovariantDerivative_eq_zero_of_trace_eq_zero hA htr u w
  rw [LinearMap.trace_eq_sum_inner _ b] at ht
  exact ht

/-- A symmetric trace-free Codazzi endomorphism satisfies the curvature commutator identity
for its traced second covariant derivative. -/
theorem sum_secondCovariantDerivative_codazzi
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (A y)))
    (hs : ∀ y u v, ⟪A y u, v⟫_ℝ = ⟪u, A y v⟫_ℝ)
    (htr : ∀ y, LinearMap.trace ℝ (TangentSpace I y) (A y).toLinearMap = 0)
    (hc : ∀ y u v, D A y u v = D A y v u)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (v : TangentSpace I x) :
    ∑ i, ((D).secondCovariantDerivative ∇ A x (b i) (b i)) v =
      ∑ i, ((∇).curvatureTensor x (b i) v (A x (b i)) -
        A x ((∇).curvatureTensor x (b i) v (b i))) := by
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
  rw [Finset.sum_add_distrib, sum_secondCovariantDerivative_codazzi_eq_zero hA hs htr hc,
    zero_add]

end TauCeti.Manifold
