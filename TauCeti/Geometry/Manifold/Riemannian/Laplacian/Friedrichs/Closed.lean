/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Friedrichs.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Laplacian
public import TauCeti.LinearAlgebra.LinearPMap.Conj
public import TauCeti.MeasureTheory.Function.Lp.Complexification
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Friedrichs.Transport
import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The Friedrichs Laplacian of a closed manifold

Let `M` be a closed Riemannian manifold. It carries the self-adjoint Laplacian `Δ⁺` on the real
space `L²(M; ℝ)` (`TauCeti.Manifold.SobolevH1.negLaplacian`), the operator of the Dirichlet form on
the Sobolev space `H¹(M)`, and the Friedrichs Laplacian `Δ_F` on the complex space `L²(M; ℂ)`
(`TauCeti.Manifold.friedrichsNegLaplacian`). This file shows that `Δ_F` is the complexification of
`Δ⁺`: a complex function `f` lies in the domain of `Δ_F` exactly when `Re f` and `Im f` lie in that
of `Δ⁺`, and then `Δ_F f = Δ⁺ (Re f) + i Δ⁺ (Im f)`. As an identity of operators
(`TauCeti.Manifold.friedrichsNegLaplacian_eq_complexifyL2_conj`), `Δ_F` is the complexification
`LinearPMap.complexifyL2` of `Δ⁺`, transported from the complexification of `L²(M; ℝ)` to
`L²(M; ℂ)` by the isometric equivalence `x + i y ↦ x + i y`
(`MeasureTheory.Lp.complexificationEquiv`).

The complexification of `Δ⁺` is self-adjoint and agrees with `Δ` on smooth functions, so by the
uniqueness of the Friedrichs extension it is enough that its domain lies in the form domain of the
initial Laplacian. The domain of `Δ⁺` consists of values of elements of `H¹(M)`, and on smooth real
functions the form norm of the initial Laplacian is the norm of `H¹(M)`, where they are dense.

## Main results

* `TauCeti.Manifold.friedrichsNegLaplacian_eq_complexifyL2_conj`: `Δ_F` is the complexification
  of `Δ⁺`.
* `TauCeti.Manifold.mem_graph_friedrichsNegLaplacian_iff_re_im`,
  `TauCeti.Manifold.mem_domain_friedrichsNegLaplacian_iff_re_im`: its graph and its domain, in
  terms of real and imaginary parts.

## References

* A. Grigor'yan, *Heat Kernel and Analysis on Manifolds*, AMS/IP Studies in Advanced
  Mathematics 47 (2009), Chapter 4.
* G. Teschl, *Mathematical Methods in Quantum Mechanics*, AMS (2009), §2.3,
  Theorems 2.12 and 2.13.
-/

public section

noncomputable section

open Bundle MeasureTheory WithLp
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.Manifold

section OfReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]

/-- A smooth real function on a closed manifold, as a complex test function. -/
private def ofRealTestFunction : C^∞⟮I, M; ℝ⟯ →+ LieTestFunction I M where
  toFun u := LieTestFunction.ofContMDiffMap (ContMDiffMap.ofReal u)
    (HasCompactSupport.of_compactSpace _)
  map_zero' := LieTestFunction.ext fun x ↦ by simp
  map_add' u v := LieTestFunction.ext fun x ↦ by simp

private theorem ofRealTestFunction_apply (u : C^∞⟮I, M; ℝ⟯) (x : M) :
    ofRealTestFunction u x = (u x : ℂ) := by
  simp [ofRealTestFunction]

end OfReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

omit [I.Boundaryless] [T2Space M] in
/-- The class of a smooth real function in `L²(M; ℂ)` is the complexification of its value in
`L²(M; ℝ)`. -/
private theorem toL2_ofRealTestFunction (u : C^∞⟮I, M; ℝ⟯) :
    LieTestFunction.toL2 (riemannianVolume I M) (ofRealTestFunction u) =
      (RCLike.ofRealCLM (K := ℂ)).compLp (SobolevH1.toLp (SobolevH1.ofSmooth u)) := by
  refine Lp.ext ?_
  filter_upwards [LieTestFunction.coeFn_toL2 (riemannianVolume I M) (ofRealTestFunction u),
    (RCLike.ofRealCLM (K := ℂ)).coeFn_compLp (SobolevH1.toLp (SobolevH1.ofSmooth u)),
    SobolevH1.toLp_ofSmooth_ae_eq u] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, ofRealTestFunction_apply]
  simp

/-- On smooth real functions, the form norm of the initial Laplacian is the norm of `H¹(M)`. -/
private theorem norm_toFriedrichsSpace_ofRealTestFunction (u : C^∞⟮I, M; ℝ⟯)
    (hu : LieTestFunction.toL2 (riemannianVolume I M) (ofRealTestFunction u) ∈
      (initialNegLaplacian I M).domain) :
    ‖LinearPMap.toFriedrichsSpace isSymmetricBoundedBelow_initialNegLaplacian
      (⟨_, hu⟩ : (initialNegLaplacian I M).domain)‖ = ‖SobolevH1.ofSmooth u‖ := by
  have hL2 : ‖LieTestFunction.toL2 (riemannianVolume I M) (ofRealTestFunction u)‖ ^ 2 =
      ∫ x, u x ^ 2 ∂riemannianVolume I M := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [LieTestFunction.coeFn_toL2 (riemannianVolume I M) (ofRealTestFunction u)]
      with x hx
    simp [hx, ofRealTestFunction_apply]
  have hgrad : RCLike.re ⟪LieTestFunction.toL2 (riemannianVolume I M) (ofRealTestFunction u),
      initialNegLaplacian I M ⟨_, hu⟩⟫_ℂ =
        ∫ x, ‖mgradient I (u : M → ℝ) x‖ ^ 2 ∂riemannianVolume I M := by
    rw [inner_initialNegLaplacian_self]
    simp [gradientPairing_self, ofRealTestFunction_apply, mgradient_const, -Complex.ofReal_pow,
      integral_complex_ofReal]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [LinearPMap.norm_toFriedrichsSpace_sq, inner_re_symm, hgrad, hL2, SobolevH1.norm_ofSmooth_sq]
  ring

/-- The value of an element of `H¹(M)`, read as a complex function, lies in the form domain of the
initial Laplacian. -/
private theorem ofRealCLM_compLp_toLp_mem_range_friedrichsInclusion (w : SobolevH1 I M) :
    (RCLike.ofRealCLM (K := ℂ)).compLp (SobolevH1.toLp w) ∈
      Set.range (LinearPMap.friedrichsInclusion
        (isSymmetricBoundedBelow_initialNegLaplacian (I := I) (M := M))) := by
  let g : C^∞⟮I, M; ℝ⟯ →+ (initialNegLaplacian I M).domain :=
    { toFun u := ⟨LieTestFunction.toL2 (riemannianVolume I M) (ofRealTestFunction u),
        mem_domain_initialNegLaplacian_iff.2 ⟨_, rfl⟩⟩
      map_zero' := Subtype.ext (by simp only [map_zero, ZeroMemClass.coe_zero])
      map_add' u v := Subtype.ext (by simp only [map_add, Submodule.coe_add]) }
  exact LinearPMap.apply_mem_range_friedrichsInclusion isSymmetricBoundedBelow_initialNegLaplacian
    (i := (SobolevH1.ofSmooth (I := I) (M := M)).toAddMonoidHom) SobolevH1.denseRange_ofSmooth
    (g := g) (C := 1)
    (fun u ↦ by
      rw [one_mul]
      exact (norm_toFriedrichsSpace_ofRealTestFunction u _).le)
    (G := fun w ↦ (RCLike.ofRealCLM (K := ℂ)).compLpL 2 (riemannianVolume I M) (SobolevH1.toLp w))
    (by fun_prop) (fun u ↦ (toL2_ofRealTestFunction u).symm) w

/-- If `v` is a real-linear part `L ∘ u` of a test function `u`, such as `Re u` or `Im u`, and
`L ∘ Δu = −Δ_g (L ∘ u)`, then `L` maps the classes of `u` and `Δu` to a pair on the graph of
`Δ⁺`. -/
private theorem compLp_toL2_mem_graph_negLaplacian (L : ℂ →L[ℝ] ℝ) {u : LieTestFunction I M}
    {v : C^∞⟮I, M; ℝ⟯} (hv : ∀ x, v x = L (u x))
    (hΔ : ∀ x, L (complexNegLaplacian I u x) = -laplaceBeltrami I (fun y ↦ L (u y)) x) :
    (L.compLp (LieTestFunction.toL2 (riemannianVolume I M) u),
        L.compLp (LieTestFunction.toL2 (riemannianVolume I M) (testNegLaplacian I M u))) ∈
      (SobolevH1.negLaplacian I M).graph := by
  convert SobolevH1.mem_graph_negLaplacian_toLp_ofSmooth v using 2
  · refine Lp.ext ?_
    filter_upwards [L.coeFn_compLp (LieTestFunction.toL2 (riemannianVolume I M) u),
      LieTestFunction.coeFn_toL2 (riemannianVolume I M) u, SobolevH1.toLp_ofSmooth_ae_eq v]
      with x h₁ h₂ h₃
    rw [h₁, h₂, h₃, hv]
  · refine Lp.ext ?_
    filter_upwards [L.coeFn_compLp
        (LieTestFunction.toL2 (riemannianVolume I M) (testNegLaplacian I M u)),
      LieTestFunction.coeFn_toL2 (riemannianVolume I M) (testNegLaplacian I M u),
      Lp.coeFn_neg (SobolevH1.toLp (SobolevH1.ofSmooth (smoothLaplaceBeltrami I M v))),
      SobolevH1.toLp_ofSmooth_ae_eq (smoothLaplaceBeltrami I M v)] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, Pi.neg_apply, h₄, coe_testNegLaplacian, smoothLaplaceBeltrami_apply, hΔ,
      ← funext hv]

/-- The initial Laplacian acts on real and imaginary parts by `Δ⁺`. -/
private theorem mem_graph_negLaplacian_of_mem_graph_initialNegLaplacian
    {f g : Lp ℂ 2 (riemannianVolume I M)} (h : (f, g) ∈ (initialNegLaplacian I M).graph) :
    ((RCLike.reCLM (K := ℂ)).compLp f, (RCLike.reCLM (K := ℂ)).compLp g) ∈
        (SobolevH1.negLaplacian I M).graph ∧
      ((RCLike.imCLM (K := ℂ)).compLp f, (RCLike.imCLM (K := ℂ)).compLp g) ∈
        (SobolevH1.negLaplacian I M).graph := by
  obtain ⟨⟨f, hf⟩, rfl, rfl⟩ := (initialNegLaplacian I M).mem_graph_iff.1 h
  obtain ⟨u, rfl⟩ := mem_domain_initialNegLaplacian_iff.1 hf
  rw [initialNegLaplacian_toL2]
  exact ⟨compLp_toL2_mem_graph_negLaplacian _ (v := ContMDiffMap.re u.toContMDiffMap)
      (fun x ↦ by simp) (re_complexNegLaplacian I u),
    compLp_toL2_mem_graph_negLaplacian _ (v := ContMDiffMap.im u.toContMDiffMap)
      (fun x ↦ by simp) (im_complexNegLaplacian I u)⟩

omit [I.Boundaryless] [T2Space M] in
/-- Membership in the graph of the complexification of `Δ⁺`, read on `L²(M; ℂ)`. -/
private theorem mem_graph_complexifyL2_negLaplacian_conj_iff
    {f g : Lp ℂ 2 (riemannianVolume I M)} :
    (f, g) ∈ ((SobolevH1.negLaplacian I M).complexifyL2.conj
        (Lp.complexificationEquiv 2 (riemannianVolume I M)).toLinearEquiv).graph ↔
      ((RCLike.reCLM (K := ℂ)).compLp f, (RCLike.reCLM (K := ℂ)).compLp g) ∈
          (SobolevH1.negLaplacian I M).graph ∧
        ((RCLike.imCLM (K := ℂ)).compLp f, (RCLike.imCLM (K := ℂ)).compLp g) ∈
          (SobolevH1.negLaplacian I M).graph := by
  rw [LinearPMap.mem_graph_conj_iff]
  simp only [ContinuousLinearEquiv.coe_symm_toLinearEquiv, Lp.complexificationEquiv_symm_apply,
    LinearPMap.mem_graph_complexifyL2_iff]

/-- **On a closed manifold, the Friedrichs Laplacian is the complexification of `Δ⁺`**, the
self-adjoint Laplacian `TauCeti.Manifold.SobolevH1.negLaplacian` on `L²(M; ℝ)`. The two act on the
same space after `L²(M; ℂ)` is identified with the complexification of `L²(M; ℝ)` through real and
imaginary parts, by `MeasureTheory.Lp.complexificationEquiv`. -/
theorem friedrichsNegLaplacian_eq_complexifyL2_conj :
    friedrichsNegLaplacian I M = (SobolevH1.negLaplacian I M).complexifyL2.conj
      (Lp.complexificationEquiv 2 (riemannianVolume I M)).toLinearEquiv := by
  let U : WithLp 2 (Complexification (Lp ℝ 2 (riemannianVolume I M))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (riemannianVolume I M) :=
    ⟨(Lp.complexificationEquiv 2 (riemannianVolume I M)).toLinearEquiv,
      Lp.norm_complexificationEquiv_two⟩
  -- `U` was built from this linear equivalence, so its coercion unfolds to it.
  have hU : U.toContinuousLinearEquiv.toLinearEquiv =
      (Lp.complexificationEquiv 2 (riemannianVolume I M)).toLinearEquiv := rfl
  have hself : IsSelfAdjoint ((SobolevH1.negLaplacian I M).complexifyL2.conj
      (Lp.complexificationEquiv 2 (riemannianVolume I M)).toLinearEquiv) :=
    hU ▸ ((LinearPMap.isSelfAdjoint_complexifyL2_iff _).2
      SobolevH1.isSelfAdjoint_negLaplacian).conj U
  rw [friedrichsNegLaplacian_eq_friedrichsExtension]
  refine (LinearPMap.eq_friedrichsExtension_of_isSelfAdjoint
    isSymmetricBoundedBelow_initialNegLaplacian dense_domain_initialNegLaplacian hself
    (LinearPMap.le_of_le_graph fun p hp ↦ mem_graph_complexifyL2_negLaplacian_conj_iff.2
      (mem_graph_negLaplacian_of_mem_graph_initialNegLaplacian hp)) fun f ↦ ?_).symm
  -- The real and imaginary parts of `f` are values of elements of `H¹(M)`.
  obtain ⟨hre, him⟩ := mem_graph_complexifyL2_negLaplacian_conj_iff.1 (LinearPMap.mem_graph _ f)
  obtain ⟨v, hv, -⟩ := SobolevH1.mem_graph_negLaplacian_iff.1 hre
  obtain ⟨w, hw, -⟩ := SobolevH1.mem_graph_negLaplacian_iff.1 him
  obtain ⟨a, ha⟩ := ofRealCLM_compLp_toLp_mem_range_friedrichsInclusion v
  obtain ⟨b, hb⟩ := ofRealCLM_compLp_toLp_mem_range_friedrichsInclusion w
  refine ⟨a + Complex.I • b, ?_⟩
  rw [map_add, map_smul, ha, hb, hv, hw]
  exact Lp.ofRealCLM_compLp_reCLM_add_I_smul_ofRealCLM_compLp_imCLM _

/-- **The graph of the Friedrichs Laplacian of a closed manifold.** `Δ_F f = g` exactly when
`Δ⁺ (Re f) = Re g` and `Δ⁺ (Im f) = Im g`. -/
theorem mem_graph_friedrichsNegLaplacian_iff_re_im {f g : Lp ℂ 2 (riemannianVolume I M)} :
    (f, g) ∈ (friedrichsNegLaplacian I M).graph ↔
      ((RCLike.reCLM (K := ℂ)).compLp f, (RCLike.reCLM (K := ℂ)).compLp g) ∈
          (SobolevH1.negLaplacian I M).graph ∧
        ((RCLike.imCLM (K := ℂ)).compLp f, (RCLike.imCLM (K := ℂ)).compLp g) ∈
          (SobolevH1.negLaplacian I M).graph := by
  rw [friedrichsNegLaplacian_eq_complexifyL2_conj, mem_graph_complexifyL2_negLaplacian_conj_iff]

/-- On a closed manifold, `f ∈ L²(M; ℂ)` lies in the domain of the Friedrichs Laplacian exactly
when its real and imaginary parts lie in the domain of `Δ⁺`. -/
theorem mem_domain_friedrichsNegLaplacian_iff_re_im {f : Lp ℂ 2 (riemannianVolume I M)} :
    f ∈ (friedrichsNegLaplacian I M).domain ↔
      (RCLike.reCLM (K := ℂ)).compLp f ∈ (SobolevH1.negLaplacian I M).domain ∧
        (RCLike.imCLM (K := ℂ)).compLp f ∈ (SobolevH1.negLaplacian I M).domain := by
  rw [friedrichsNegLaplacian_eq_complexifyL2_conj, LinearPMap.mem_conj_domain_iff,
    ContinuousLinearEquiv.coe_symm_toLinearEquiv, Lp.complexificationEquiv_symm_apply,
    LinearPMap.mem_complexifyL2_domain]

/-- On a closed manifold, the real part of `Δ_F f` is `Δ⁺ (Re f)`. -/
theorem reCLM_compLp_friedrichsNegLaplacian (f : (friedrichsNegLaplacian I M).domain) :
    (RCLike.reCLM (K := ℂ)).compLp (friedrichsNegLaplacian I M f) =
      SobolevH1.negLaplacian I M ⟨(RCLike.reCLM (K := ℂ)).compLp f,
        (mem_domain_friedrichsNegLaplacian_iff_re_im.1 f.property).1⟩ :=
  (SobolevH1.negLaplacian I M).mem_graph_snd_inj
    (mem_graph_friedrichsNegLaplacian_iff_re_im.1 (LinearPMap.mem_graph _ f)).1
    (LinearPMap.mem_graph _ _) rfl

/-- On a closed manifold, the imaginary part of `Δ_F f` is `Δ⁺ (Im f)`. -/
theorem imCLM_compLp_friedrichsNegLaplacian (f : (friedrichsNegLaplacian I M).domain) :
    (RCLike.imCLM (K := ℂ)).compLp (friedrichsNegLaplacian I M f) =
      SobolevH1.negLaplacian I M ⟨(RCLike.imCLM (K := ℂ)).compLp f,
        (mem_domain_friedrichsNegLaplacian_iff_re_im.1 f.property).2⟩ :=
  (SobolevH1.negLaplacian I M).mem_graph_snd_inj
    (mem_graph_friedrichsNegLaplacian_iff_re_im.1 (LinearPMap.mem_graph _ f)).2
    (LinearPMap.mem_graph _ _) rfl

end TauCeti.Manifold
