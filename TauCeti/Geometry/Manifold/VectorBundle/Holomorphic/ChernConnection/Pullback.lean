/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.ChernConnection.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Complexification
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.Pullback

/-!
# The Chern connection of a holomorphic pullback

Let `V` be a holomorphic vector bundle with a Hermitian metric over a complex manifold `M`, and let
`f : N → M` be a holomorphic map of complex manifolds. The pullback bundle `f *ᵖ V` is a holomorphic
vector bundle over `N` with the pulled back metric. Since `∂bar` commutes with pulling back
(`TauCeti.dbarSection_comp`), the Chern connection of `f *ᵖ V` is the pullback of the Chern
connection of `V` (`TauCeti.isChernConnection_pullback_chernConnection`,
`TauCeti.chernConnection_pullback_apply`). On a pulled back section it is `∇ (s ∘ f) = (∇ s) ∘ df`
(`TauCeti.chernConnection_pullback_comp`), and its curvature is `R(df u, df v)`
(`TauCeti.curvatureTensor_chernConnection_pullback`).

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter V, (12.1)–(12.4).
-/

public section

open Bundle FiberBundle Filter Set
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

/-- Every vector of `f *ᵖ V` at `x` is the value of a pulled back section `s ∘ f`, with `s`
differentiable at `f x`. -/
private theorem exists_mdifferentiableAt_comp_eq {E M E' N F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace N] [ChartedSpace E' N] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [FiberBundle F V] {f : C(N, M)} {x : N}
    (hf : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E) f x) (w : V (f x)) : ∃ s : Π y : M, V y,
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) (f x) ∧
      MDifferentiableAt 𝓘(ℝ, E') (𝓘(ℝ, E').prod 𝓘(ℝ, F))
        (fun y ↦ TotalSpace.mk' F (E := (f : N → M) *ᵖ V) y (s (f y))) x ∧ s (f x) = w := by
  have hs := mdifferentiableAt_extend 𝓘(ℝ, E) F w
  refine ⟨_, hs, ?_, extend_apply_self ..⟩
  simpa only [sectionPullback_apply] using Manifold.mdifferentiableAt_sectionPullback f hf hs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  (hV : ∀ x (v w : V x), inner ℝ (Complex.I • v) (Complex.I • w) = inner ℝ v w)

section Connection

variable [ContMDiffVectorBundle 1 F V 𝓘(ℂ, E)] [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 F V]
  {f : C(N, M)} [ContMDiffVectorBundle 1 F ((f : N → M) *ᵖ V) 𝓘(ℂ, E')]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E') 1 F ((f : N → M) *ᵖ V)]

/-- **The pullback of the Chern connection is the Chern connection of the pullback.** Along a
holomorphic map `f`, the pullback of the Chern connection of a Hermitian holomorphic vector bundle
`V` is complex linear, preserves the pulled back metric and has `(0,1)`-part the operator `∂bar` of
`f *ᵖ V`. -/
theorem isChernConnection_pullback_chernConnection (hf : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) f) :
    IsChernConnection (ofComplexManifold E' N) (dbarSection E' F (V := (f : N → M) *ᵖ V))
      ((chernConnection E F V hV).pullback (J := 𝓘(ℝ, E')) f) := by
  have hfℝ (x) := (hf x).restrictScalars_modelWithCornersSelf ℝ
  set cov := chernConnection E F V hV
  have hc : IsChernConnection (ofComplexManifold E M) (dbarSection E F) cov :=
    isChernConnection_chernConnection hV
  set covf := cov.pullback (J := 𝓘(ℝ, E')) f
  -- The two linear conditions are tensorial and hold for the pulled back sections `s ∘ f`, which
  -- take all values, so they hold for all sections.
  refine ⟨fun σ x hσ ↦ ?_, hc.isMetricCompatible.pullback hfℝ, fun σ x hσ ↦ ?_⟩
  · -- The failure to commute with `i` is the derivative of the endomorphism `i` of `f *ᵖ V`.
    let A (y : N) := (Complex.smulIEquiv (((f : N → M) *ᵖ V) y)).toContinuousLinearMap
    have hA : MDifferentiableAt 𝓘(ℝ, E') (𝓘(ℝ, E').prod 𝓘(ℝ, F →L[ℝ] F))
        (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
          (E := fun z ↦ ((f : N → M) *ᵖ V) z →L[ℝ] ((f : N → M) *ᵖ V) z) y (A y)) x :=
      (contMDiff_smulIEquiv_bundle (n := 1)).mdifferentiableAt one_ne_zero
    obtain ⟨s, hs, hsf, hsx⟩ := exists_mdifferentiableAt_comp_eq (F := F) (hfℝ x) (σ x)
    ext v
    have h := covf.hom_apply covf hA hσ v
    have hs' := covf.hom_apply covf hA hsf v
    have hAσ : (fun y ↦ A y (σ y)) = Complex.I • σ :=
      funext fun y ↦ Complex.smulIEquiv_apply (σ y)
    have hAsf : (fun y ↦ A y (s (f y))) = fun y ↦ (Complex.I • s (f y) : V (f y)) :=
      funext fun y ↦ Complex.smulIEquiv_apply (s (f y))
    rw [hAσ] at h
    rw [hAsf] at hs'
    -- `∇ (i (s ∘ f)) = i ∇ (s ∘ f)`. The fibre of `f *ᵖ V` at `y` is `V (f y)` by definition, with
    -- the same multiplication by `i`, so `i (s ∘ f)` is `(i s) ∘ f`.
    have hI := cov.pullback_apply_comp f (hfℝ x) (hs.const_smul_section Complex.I)
    rw [hc.apply_I_smul hs] at hI
    have hIsf : covf (fun y ↦ (Complex.I • s (f y) : V (f y))) x v =
        Complex.I • covf (fun y ↦ s (f y)) x v :=
      (DFunLike.congr_fun hI v).trans (congrArg (Complex.I • ·)
        (DFunLike.congr_fun (cov.pullback_apply_comp f (hfℝ x) hs) v)).symm
    exact (sub_eq_zero.1 (h.symm.trans ((congrArg (covf.hom covf A x v) hsx.symm).trans
      (hs'.trans (sub_eq_zero.2 (hIsf.trans (Complex.smulIEquiv_apply _).symm)))))).trans
        (Complex.smulIEquiv_apply _)
  · obtain ⟨s, hs, hsf, hsx⟩ := exists_mdifferentiableAt_comp_eq (F := F) (hfℝ x) (σ x)
    have hT := (isRealCauchyRiemannOperator_dbarSection (E := E') (F := F)
      (V := (f : N → M) *ᵖ V)).tensorialAt_sub_zeroOnePart covf.isCovariantDerivativeOnUniv
        (mem_univ x)
    rw [eq_comm, ← sub_eq_zero, hT.pointwise hσ hsf hsx.symm, sub_eq_zero]
    ext v
    rw [dbarSection_comp (hf x) hs, ← hc.zeroOnePart_apply hs,
      cov.pullback_apply_comp f (hfℝ x) hs, zeroOnePart_comp_mfderiv_apply_of_isPseudoholomorphicAt
        (isPseudoholomorphicAt_ofComplexManifold_iff.2 (hf x))]

/-- **The Chern connection of a holomorphic pullback** is the pullback of the Chern connection, on
the sections real differentiable at the point. -/
theorem chernConnection_pullback_apply (hf : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) f)
    {σ : Π x : N, ((f : N → M) *ᵖ V) x} {x : N}
    (hσ : MDifferentiableAt 𝓘(ℝ, E') (𝓘(ℝ, E').prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (f : N → M) *ᵖ V) y (σ y)) x) :
    chernConnection E' F ((f : N → M) *ᵖ V) (fun x ↦ hV (f x)) σ x =
      (chernConnection E F V hV).pullback (J := 𝓘(ℝ, E')) f σ x :=
  ((isChernConnection_pullback_chernConnection hV hf).apply_eq_chernConnection
    (V := (f : N → M) *ᵖ V) (fun x ↦ hV (f x)) hσ).symm

/-- The Chern connection of a holomorphic pullback on a pulled back section:
`∇ (s ∘ f) = (∇ s) ∘ df`. -/
theorem chernConnection_pullback_comp (hf : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) f)
    {s : Π x : M, V x} {x : N}
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) (f x)) :
    chernConnection E' F ((f : N → M) *ᵖ V) (fun x ↦ hV (f x)) (fun y ↦ s (f y)) x =
      (chernConnection E F V hV s (f x)).comp (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) f x) := by
  have hfℝ := (hf x).restrictScalars_modelWithCornersSelf ℝ
  have hsf := Manifold.mdifferentiableAt_sectionPullback f hfℝ hs
  simp only [sectionPullback_apply] at hsf
  rw [chernConnection_pullback_apply hV hf hsf]
  exact CovariantDerivative.pullback_apply_comp _ f hfℝ hs

end Connection

section Curvature

variable [FiniteDimensional ℂ E'] [T2Space N] {f : C(N, M)}
  [ContMDiffVectorBundle ∞ F ((f : N → M) *ᵖ V) 𝓘(ℂ, E')]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E') ∞ F ((f : N → M) *ᵖ V)]

/-- The Chern connection of a holomorphic pullback of a bundle with a smooth metric is smooth. This
is `TauCeti.contMDiffCovariantDerivative_chernConnection` for the bundle `f *ᵖ V`, which instance
search does not apply to it. -/
instance contMDiffCovariantDerivative_chernConnection_pullback :
    (chernConnection E' F ((f : N → M) *ᵖ V)
      (fun x ↦ hV (f x))).ContMDiffCovariantDerivative ∞ :=
  contMDiffCovariantDerivative_chernConnection (V := (f : N → M) *ᵖ V) _

/-- **The curvature of a holomorphic pullback.** For a smooth Hermitian metric on `V` and a
holomorphic map `f`, the curvature of the Chern connection of `f *ᵖ V` at `x` on `u` and `v` is the
curvature of the Chern connection of `V` at `f x` on `df u` and `df v`. -/
theorem curvatureTensor_chernConnection_pullback [FiniteDimensional ℂ E] [T2Space M]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F V]
    (hf : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) f) (x : N) (u v : TangentSpace 𝓘(ℝ, E') x)
    (w : V (f x)) :
    (chernConnection E' F ((f : N → M) *ᵖ V) (fun x ↦ hV (f x))).curvatureTensor x u v w =
      (chernConnection E F V hV).curvatureTensor (f x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) f x u)
        (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) f x v) w := by
  have hfℝ : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ f := hf.contMDiff_real
  have := CovariantDerivative.contMDiffCovariantDerivative_pullback (chernConnection E F V hV) hfℝ
  rw [CovariantDerivative.curvatureTensor_congr _ (fun σ hσ y ↦
    chernConnection_pullback_apply hV hf (hσ.mdifferentiable (by simp) y)) x]
  exact CovariantDerivative.curvatureTensor_pullback (chernConnection E F V hV) ⟨f, hfℝ⟩ x u v w

end Curvature

end TauCeti
