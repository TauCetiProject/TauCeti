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
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback.Curvature

/-!
# The Chern connection of a holomorphic pullback

Let `V` be a holomorphic vector bundle with a Hermitian metric over a complex manifold `M`, and let
`f : N → M` be a holomorphic map of complex manifolds. The pullback bundle `f *ᵖ V` is a holomorphic
vector bundle over `N` with the pulled back metric. The operator `∂bar` commutes with pulling back,
`∂bar (s ∘ f) = (∂bar s) ∘ df` (`TauCeti.dbarSection_comp`), and the Chern connection of `f *ᵖ V` is
the pullback of the Chern connection of `V` (`TauCeti.isChernConnection_pullback_chernConnection`,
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

/-- A complex differentiable map between complex manifolds is real differentiable. -/
private theorem mdifferentiableAt_real {E M E' N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace N] [ChartedSpace E' N] {f : N → M} {x : N}
    (hf : MDifferentiableAt 𝓘(ℂ, E') 𝓘(ℂ, E) f x) : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E) f x := by
  simpa only [modelWithCornersSelf_restrictScalars] using hf.restrictScalars ℝ

/-- The failure of a connection on a complex bundle to commute with `i` is tensorial. -/
private theorem tensorialAt_apply_I_smul_sub {E M F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, Module ℂ (V x)]
    [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V]
    [VectorBundle ℂ F V] (cov : CovariantDerivative 𝓘(ℝ, E) F V) (x : M) :
    TensorialAt 𝓘(ℝ, E) F (fun σ ↦ cov (Complex.I • σ) x - Complex.I • cov σ x) x where
  smul {g τ} hg hτ := by
    have h := cov.isCovariantDerivativeOnUniv.leibniz (hτ.const_smul_section Complex.I) hg
    have h' := cov.isCovariantDerivativeOnUniv.leibniz hτ hg
    rw [smul_comm Complex.I g τ, h, h']
    ext v
    simp [smul_sub, smul_comm Complex.I]
  add {τ τ'} hτ hτ' := by
    rw [smul_add, cov.isCovariantDerivativeOnUniv.add (hτ.const_smul_section Complex.I)
      (hτ'.const_smul_section Complex.I), cov.isCovariantDerivativeOnUniv.add hτ hτ']
    ext v
    simp only [add_apply, sub_apply, smul_apply, smul_add]
    abel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]

/-- **`∂bar` commutes with holomorphic pullback.** For a map `f` complex differentiable at `x` and a
section `s` real differentiable at `f x`, `∂bar (s ∘ f) = (∂bar s) ∘ df` at `x`. -/
theorem dbarSection_comp [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
    [∀ x, IsScalarTower ℝ ℂ (V x)] [ContMDiffVectorBundle 1 F V 𝓘(ℂ, E)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
    {f : C(N, M)} [ContMDiffVectorBundle 1 F ((f : N → M) *ᵖ V) 𝓘(ℂ, E')] {s : Π x : M, V x} {x : N}
    (hf : MDifferentiableAt 𝓘(ℂ, E') 𝓘(ℂ, E) f x)
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) (f x))
    (v : TangentSpace 𝓘(ℝ, E') x) :
    dbarSection E' F (V := (f : N → M) *ᵖ V) (fun y ↦ s (f y)) x v =
      dbarSection E F s (f x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) f x v) := by
  let e := trivializationAt F V (f x)
  have hx : f x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f x)
  have hsf : MDifferentiableAt 𝓘(ℝ, E') (𝓘(ℝ, E').prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (f : N → M) *ᵖ V) y (s (f y))) x := by
    simpa only [sectionPullback_apply] using
      Manifold.mdifferentiableAt_sectionPullback f (mdifferentiableAt_real hf) hs
  -- The coordinates of `s ∘ f` are those of `s`, composed with `f`.
  have hcoord : (fun y ↦ (e.pullback f ⟨y, s (f y)⟩).2) = (fun y ↦ (e ⟨y, s y⟩).2) ∘ f :=
    funext fun y ↦ by rw [Trivialization.pullback_apply]; rfl
  rw [dbarSection_eq_symmL_comp_dbarFunction e hx hs,
    dbarSection_eq_symmL_comp_dbarFunction (e.pullback f) hx hsf, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Trivialization.symmL_apply _ hx,
    Trivialization.symmL_apply (e.pullback f) hx, hcoord, Trivialization.symm_pullback e f hx]
  have h := dbarFunction_comp_of_isPseudoholomorphicAt
    (isPseudoholomorphicAt_ofComplexManifold_iff.2 hf)
    ((e.mdifferentiableAt_section_iff _ s hx).1 hs)
  exact congrArg (e.symm (f x)) (DFunLike.congr_fun h v)

variable [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [∀ x, Module ℂ (V x)]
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
  have hfℝ (x) := mdifferentiableAt_real (hf x)
  set cov := chernConnection E F V hV
  have hc : IsChernConnection (ofComplexManifold E M) (dbarSection E F) cov :=
    isChernConnection_chernConnection hV
  set covf := cov.pullback (J := 𝓘(ℝ, E')) f
  have hext (x : N) (w : V (f x)) : ∃ s : Π y : M, V y,
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) (f x) ∧ s (f x) = w :=
    ⟨_, mdifferentiableAt_extend 𝓘(ℝ, E) F w, extend_apply_self ..⟩
  have hcomp {x : N} {s : Π y : M, V y}
      (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) (f x)) :
      MDifferentiableAt 𝓘(ℝ, E') (𝓘(ℝ, E').prod 𝓘(ℝ, F))
        (fun y ↦ TotalSpace.mk' F (E := (f : N → M) *ᵖ V) y (s (f y))) x := by
    simpa only [sectionPullback_apply] using
      Manifold.mdifferentiableAt_sectionPullback f (hfℝ x) hs
  -- The two linear conditions are tensorial and hold for the pulled back sections `s ∘ f`, which
  -- take all values, so they hold for all sections.
  refine ⟨fun σ x hσ ↦ ?_, (CovariantDerivative.isMetricCompatible_iff _).2 ?_, fun σ x hσ ↦ ?_⟩
  · obtain ⟨s, hs, hsx⟩ := hext x (σ x)
    rw [← sub_eq_zero, (tensorialAt_apply_I_smul_sub covf x).pointwise hσ
      (hcomp hs) hsx.symm]
    have hI := cov.pullback_apply_comp f (hfℝ x) (hs.const_smul_section Complex.I)
    rw [hc.apply_I_smul hs] at hI
    exact sub_eq_zero.2 (hI.trans
      (congrArg (Complex.I • ·) (cov.pullback_apply_comp f (hfℝ x) hs)).symm)
  · intro x X σ τ _ hσ hτ
    simp only [covf, CovariantDerivative.pullback_apply]
    exact hc.isMetricCompatible.mvfderiv_inner_alongMap (f := f) (hfℝ x)
      (Manifold.mdifferentiableAt_sectionCoord_of_mdifferentiableAt_pullback _ hσ)
      (Manifold.mdifferentiableAt_sectionCoord_of_mdifferentiableAt_pullback _ hτ) (X x)
  · obtain ⟨s, hs, hsx⟩ := hext x (σ x)
    have hT := (isRealCauchyRiemannOperator_dbarSection (E := E') (F := F)
      (V := (f : N → M) *ᵖ V)).tensorialAt_sub_zeroOnePart covf.isCovariantDerivativeOnUniv
        (mem_univ x)
    rw [eq_comm, ← sub_eq_zero, hT.pointwise hσ (hcomp hs) hsx.symm,
      sub_eq_zero]
    ext v
    have h (w) := DFunLike.congr_fun (cov.pullback_apply_comp f (hfℝ x) hs) w
    rw [dbarSection_comp (hf x) hs, ← hc.zeroOnePart_apply hs]
    refine (zeroOnePart_apply _ _).trans ?_
    rw [zeroOnePart_apply, ← (hf x).mfderiv_ofComplexManifold_apply]
    exact congrArg₂ (fun a b ↦ (2⁻¹ : ℝ) • (a + Complex.I • b)) (h v).symm (h _).symm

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
  have hfℝ := mdifferentiableAt_real (hf x)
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
