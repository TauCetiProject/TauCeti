/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ChernConnection.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Complexification
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexLinear

/-!
# Pullbacks of Chern connections along pseudoholomorphic maps

Let `V` be a Hermitian complex vector bundle over a manifold `M` with an almost complex structure,
with a Chern connection `∇` of an operator `D` (`TauCeti.IsChernConnection`), and let `f : N → M` be
a pseudoholomorphic map from another such manifold. If `D'` is a real Cauchy–Riemann operator on
`f *ᵖ V` which satisfies `D' (s ∘ f) = (D s) ∘ df` on pulled back sections, then the pullback of `∇`
is a Chern connection of `D'` for the pulled back metric (`TauCeti.IsChernConnection.pullback`).

The model is a holomorphic map of complex manifolds, with `D` and `D'` the operators `∂bar` of a
holomorphic vector bundle and of its pullback; see
`TauCeti.isChernConnection_pullback_chernConnection`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter V, (12.1)–(12.4).
-/

public section

open Bundle Set
open scoped ContDiff Manifold Topology

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {j : SmoothAlmostComplexStructure J N} {j' : SmoothAlmostComplexStructure I M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle 1 F V I] [IsContMDiffRiemannianBundle I 1 F V]
  {f : C(N, M)} [ContMDiffVectorBundle 1 F ((f : N → M) *ᵖ V) J]
  [IsContMDiffRiemannianBundle J 1 F ((f : N → M) *ᵖ V)]
  {cov : CovariantDerivative I F V}
  {D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}
  {D' : (Π x : N, ((f : N → M) *ᵖ V) x) →
    Π x : N, TangentSpace J x →L[ℝ] ((f : N → M) *ᵖ V) x}

/-- **The pullback of a Chern connection along a pseudoholomorphic map is a Chern connection** of
every real Cauchy–Riemann operator `D'` on the pullback bundle with `D' (s ∘ f) = (D s) ∘ df` for
the sections `s` of `V`. -/
theorem IsChernConnection.pullback (hc : IsChernConnection j' D cov)
    (hf : IsPseudoholomorphic j j' f)
    (hD' : IsRealCauchyRiemannOperator F j D')
    (hD : ∀ ⦃s : Π x : M, V x⦄ ⦃x : N⦄, MDiffAt (T% s) (f x) → ∀ v : TangentSpace J x,
      D' (fun y ↦ s (f y)) x v = D s (f x) (mfderiv J I f x v)) :
    IsChernConnection j D' (cov.pullback (J := J) f) := by
  have hfd (x) := (hf.isPseudoholomorphicAt x).mdifferentiableAt
  set covf := cov.pullback (J := J) f
  refine ⟨fun σ x hσ ↦ ?_, hc.isMetricCompatible.pullback hfd, fun σ x hσ ↦ ?_⟩
  · -- The endomorphism `i` of `V` is parallel, so its pullback, the endomorphism `i` of `f *ᵖ V`,
    -- is parallel. The fibre of `f *ᵖ V` at `y` is `V (f y)` by definition, with the same complex
    -- structure, so `A y` below is definitionally `Complex.smulIEquiv (V (f y))`, the field which
    -- `hom_pullback_eq_zero` shows to be parallel.
    let A (y : N) := (Complex.smulIEquiv (((f : N → M) *ᵖ V) y)).toContinuousLinearMap
    have hA : MDifferentiableAt J (J.prod 𝓘(ℝ, F →L[ℝ] F))
        (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
          (E := fun z ↦ ((f : N → M) *ᵖ V) z →L[ℝ] ((f : N → M) *ᵖ V) z) y (A y)) x :=
      (contMDiff_smulIEquiv_bundle (n := 1)).mdifferentiableAt one_ne_zero
    have hpar : covf.hom covf A x = 0 := cov.hom_pullback_eq_zero cov f (hfd x)
      ((contMDiff_smulIEquiv_bundle (n := 1)).mdifferentiableAt one_ne_zero)
      (cov.hom_smulIEquiv_eq_zero fun _ hs ↦ hc.apply_I_smul hs)
    have hAσ : (fun y ↦ A y (σ y)) = Complex.I • σ :=
      funext fun y ↦ Complex.smulIEquiv_apply (σ y)
    ext v
    rw [← hAσ, covf.covariantDerivative_clm_apply_of_hom_eq_zero covf hA hσ hpar v]
    exact Complex.smulIEquiv_apply _
  · -- The condition is tensorial and holds for the pulled back sections `s ∘ f`, which take all
    -- values, so it holds for all sections.
    obtain ⟨s, hs, hsf, hsx⟩ :=
      Manifold.exists_mdifferentiableAt_sectionPullback_eq (F₀ := F) f (hfd x) (σ x)
    simp only [sectionPullback_apply] at hsf
    have hT := hD'.tensorialAt_sub_zeroOnePart covf.isCovariantDerivativeOnUniv (mem_univ x)
    rw [eq_comm, ← sub_eq_zero, hT.pointwise hσ hsf hsx.symm, sub_eq_zero]
    ext v
    rw [hD hs, ← hc.zeroOnePart_apply hs, cov.pullback_apply_comp f (hfd x) hs,
      zeroOnePart_comp_mfderiv_apply_of_isPseudoholomorphicAt (hf.isPseudoholomorphicAt x)]

end TauCeti
