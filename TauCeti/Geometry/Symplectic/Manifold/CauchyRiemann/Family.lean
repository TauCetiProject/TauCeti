/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.FiniteCWType
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family.Total
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Constant
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Fibration
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.Evaluation

/-!
# Regular curves of genus zero persist in families of almost complex structures

Let `J_τ` be a smooth family of almost complex structures on `M`, parametrized by `τ` in a
finite-dimensional complex vector space `W`, and let `v : S → M` be a `J_{τ₀}`-holomorphic
curve from a closed connected Riemann surface of genus zero. If `v` is regular, that is if its
linearized Cauchy–Riemann operator is onto, then for every `τ` near `τ₀` there is a
`J_τ`-holomorphic curve `V τ : S → M`, and `V τ` converges to `v` in `C¹` as `τ → τ₀`
(`TauCeti.exists_tendsto_isPseudoholomorphic_freezeSmooth`).

The family is one almost complex structure on `W × M`, namely `i` on `W` and `J_τ` on the fibre over
`τ` (`TauCeti.ContMDiffAlmostComplexStructureFamily.totalStructure`), and its closed connected
curves are the pairs of a parameter `τ` and a `J_τ`-holomorphic curve. The curve `x ↦ (τ₀, v x)`
projects to a constant curve in `W`. Constant curves of genus zero are regular, and the constants
are in the kernel of their linearized operator. Since `v` is regular in the fibre, it follows that
`x ↦ (τ₀, v x)` is regular in `W × M` and that the solutions of its linearized equation take every
value in the direction of `W`. So there are curves near it over every parameter near `τ₀`.

The genus enters only through the regularity of the constant curve: for a surface of positive genus
the Cauchy–Riemann operator on functions is not onto.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52 (2012), Section 3.1 (moduli spaces for a path of almost complex
  structures).
-/

public section

noncomputable section

open Bundle Filter Function Module Set
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S]
  [CompactSpace S] [ConnectedSpace S]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℝ W]
  (J : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, W) W ⊤) {τ₀ : W}
  {v : C^∞⟮𝓘(ℝ, ℂ), S; I, M⟯}

local instance instFiniteDimensionalComplexFamily {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [FiniteDimensional ℝ W] : FiniteDimensional ℂ W := .right ℝ ℂ W

local instance instFactFinrankComplexFamily {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] :
    Fact (finrank ℝ W = 2 * finrank ℂ W) := ⟨finrank_real_of_complex W⟩

local instance instFactFinrankProdFamily :
    Fact (finrank ℝ (W × E) = 2 * finrank ℂ (W × G)) := ⟨by
  rw [finrank_prod, finrank_prod, finrank_real_of_complex W,
    (Fact.out : finrank ℝ E = 2 * finrank ℂ G), mul_add]⟩

local instance instVectorBundleRealFamily {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ E = 2 * finrank ℂ G)] (J : SmoothAlmostComplexStructure I M)
    (f : C^∞⟮𝓘(ℝ, ℂ), S; I, M⟯) :
    VectorBundle ℝ G (J.pullbackComplexStructure f).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G _

/-- The inclusion of the fibre over `τ`. -/
private def fiberInclusion (τ : W) : C^∞⟮I, M; 𝓘(ℝ, W).prod I, W × M⟯ :=
  ⟨Prod.mk τ, contMDiff_const.prodMk contMDiff_id⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S]
  [CompactSpace S] [ConnectedSpace S] [FiniteDimensional ℝ W] in
/-- The derivatives along a curve of the inclusion of a fibre and of the projection to the parameter
form a short exact sequence. -/
private theorem injective_exact_surjective_mfderiv (τ : W) (v : C^∞⟮𝓘(ℝ, ℂ), S; I, M⟯) :
    (∀ x, Injective (mfderiv I (𝓘(ℝ, W).prod I) (fiberInclusion (I := I) (M := M) τ) (v x))) ∧
    (∀ x, Exact (mfderiv I (𝓘(ℝ, W).prod I) (fiberInclusion (I := I) (M := M) τ) (v x))
      (mfderiv (𝓘(ℝ, W).prod I) 𝓘(ℝ, W)
        (ContMDiffMap.fst : C^∞⟮𝓘(ℝ, W).prod I, W × M; 𝓘(ℝ, W), W⟯)
        (fiberInclusion (I := I) τ (v x)))) ∧
    ∀ x, Surjective (mfderiv (𝓘(ℝ, W).prod I) 𝓘(ℝ, W)
      (ContMDiffMap.fst : C^∞⟮𝓘(ℝ, W).prod I, W × M; 𝓘(ℝ, W), W⟯)
      (fiberInclusion (I := I) τ (v x))) := by
  have hdι (x : M) : mfderiv I (𝓘(ℝ, W).prod I) (fiberInclusion (I := I) (M := M) τ) x =
      ContinuousLinearMap.inr ℝ W E := mfderiv_prod_right
  have hdg (q : W × M) : mfderiv (𝓘(ℝ, W).prod I) 𝓘(ℝ, W)
      (ContMDiffMap.fst : C^∞⟮𝓘(ℝ, W).prod I, W × M; 𝓘(ℝ, W), W⟯) q =
        ContinuousLinearMap.fst ℝ W E := mfderiv_fst
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hdι]
    exact LinearMap.inr_injective
  · rw [hdι, hdg]
    -- The tangent spaces are not syntactically `W`, `E` and `W × E`, so the spaces are named.
    exact Function.Exact.inr_fst (R := ℝ) (M := W) (N := E)
  · rw [hdg]
    exact Prod.fst_surjective

/-- A curve in the fibre over `τ₀` which is regular in the fibre and has genus zero is regular in
the total space, and the solutions of its linearized equation take every value in the direction of
the parameter. -/
private theorem surjective_and_forall_exists_mem_ker (hχ : 0 < eulerChar S)
    (hv : IsPseudoholomorphic (ofComplexManifold ℂ S) (J.freezeSmooth τ₀) v)
    (hsurj : Surjective (linearizedCauchyRiemannSmoothL G hv)) (y₀ : S) :
    ∃ hu : IsPseudoholomorphic (ofComplexManifold ℂ S) (J.totalStructure (ofComplexManifold W W))
        ((fiberInclusion (I := I) τ₀).comp v),
      Surjective (linearizedCauchyRiemannSmoothL (W × G) hu) ∧
      ∀ c : W, ∃ ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL (W × G) hu),
        mvfderiv (𝓘(ℝ, W).prod I) (Prod.fst : W × M → W) (τ₀, v y₀)
          (((J.totalStructure (ofComplexManifold W W)).pullbackComplexStructure
            ((fiberInclusion (I := I) τ₀).comp v)).fiberEquiv y₀ (ξ y₀)) = c := by
  have hι : IsPseudoholomorphic (J.freezeSmooth τ₀) (J.totalStructure (ofComplexManifold W W))
      (fiberInclusion (I := I) (M := M) τ₀) :=
    J.isPseudoholomorphic_prodMk_totalStructure (ofComplexManifold W W) τ₀
  have hg : IsPseudoholomorphic (J.totalStructure (ofComplexManifold W W)) (ofComplexManifold W W)
      (ContMDiffMap.fst : C^∞⟮𝓘(ℝ, W).prod I, W × M; 𝓘(ℝ, W), W⟯) :=
    J.isPseudoholomorphic_fst_totalStructure (ofComplexManifold W W)
  obtain ⟨hinj, hex, hsu⟩ := injective_exact_surjective_mfderiv (I := I) τ₀ v
  have hbase := hg.contMDiffMap_comp (hι.contMDiffMap_comp hv)
  have hconst (x : S) : ((ContMDiffMap.fst : C^∞⟮𝓘(ℝ, W).prod I, W × M; 𝓘(ℝ, W), W⟯).comp
      ((fiberInclusion (I := I) τ₀).comp v)) x = τ₀ := rfl
  refine ⟨hι.contMDiffMap_comp hv, linearizedCauchyRiemannSmoothL_surjective_of_exact (W × G) W G
    hv hι hg hinj hex hsu hsurj (linearizedCauchyRiemannSmoothL_surjective_of_forall_eq W hχ hbase
      hconst), fun c ↦ ?_⟩
  obtain ⟨ν, hν, hνc⟩ := exists_mem_ker_linearizedCauchyRiemannSmoothL_apply_eq_of_forall_eq W
    hbase hconst y₀ ((((ofComplexManifold W W).pullbackComplexStructure _).fiberEquiv y₀).symm c)
  obtain ⟨ξ, hξ, hξν⟩ := exists_mem_ker_linearizedCauchyRiemannSmoothL_clmApplyLinearMap_eq
    (W × G) W G hv hι hg hinj hex hsu hsurj hν
  refine ⟨ξ, hξ, ?_⟩
  have h1 := (DFunLike.congr_fun hξν y₀).trans hνc
  rw [ContMDiffSection.clmApplyLinearMap_apply, ContMDiffSection.clmApply_apply] at h1
  -- `mvfderiv` is `mfderiv` with values read in `W`, by definition, so the equations are composed
  -- as terms.
  exact (fiberEquiv_targetDifferentialSection_apply (W × G) W ContMDiffMap.fst
    ((fiberInclusion (I := I) τ₀).comp v) (fun _ ↦ hg.isPseudoholomorphicAt _) y₀ (ξ y₀)).symm.trans
      ((ContinuousLinearEquiv.eq_symm_apply _).1 h1)

variable [T2Space M] [SigmaCompactSpace M]

/-- **Regular curves of genus zero persist.** Let `J_τ` be a smooth family of almost complex
structures on `M` parametrized by `τ` in a finite-dimensional complex vector space `W`, let `S` be a
closed connected Riemann surface of genus zero, stated as `0 < χ(S)`, and let `v : S → M` be a
`J_{τ₀}`-holomorphic curve with linearized operator onto. Then there are maps `V τ : S → M`, which
are `J_τ`-holomorphic for `τ` near `τ₀`, and which converge to `v` in `C¹` as `τ → τ₀`: the values
converge locally uniformly, and around every point `x`, in a chart of `S` at some point `c` and the
chart of `M` at `v x`, so do the derivatives. -/
theorem exists_tendsto_isPseudoholomorphic_freezeSmooth (hχ : 0 < eulerChar S)
    (hv : IsPseudoholomorphic (ofComplexManifold ℂ S) (J.freezeSmooth τ₀) v)
    (hsurj : Surjective (linearizedCauchyRiemannSmoothL G hv)) :
    ∃ V : W → C^∞⟮𝓘(ℝ, ℂ), S; I, M⟯,
      (∀ᶠ τ in 𝓝 τ₀, IsPseudoholomorphic (ofComplexManifold ℂ S) (J.freezeSmooth τ) (V τ)) ∧
      (∀ x, Tendsto (fun q : W × S ↦ V q.1 q.2) (𝓝 τ₀ ×ˢ 𝓝 x) (𝓝 (v x))) ∧
      ∀ x, ∃ c, x ∈ (chartAt ℂ c).source ∧ Tendsto (fun q : W × ℂ ↦
          fderiv ℝ (extChartAt I (v x) ∘ V q.1 ∘ (extChartAt 𝓘(ℝ, ℂ) c).symm) q.2)
        (𝓝 τ₀ ×ˢ 𝓝 (extChartAt 𝓘(ℝ, ℂ) c x))
        (𝓝 (fderiv ℝ (extChartAt I (v x) ∘ v ∘ (extChartAt 𝓘(ℝ, ℂ) c).symm)
          (extChartAt 𝓘(ℝ, ℂ) c x))) := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨hu, hs, hev⟩ := surjective_and_forall_exists_mem_ker G J hχ hv hsurj y₀
  obtain ⟨U, hU, hUt, hUd⟩ := exists_tendsto_isPseudoholomorphic_apply_eq (W × G) hu hs
    (h := (Prod.fst : W × M → W)) (y₀ := y₀) contMDiffAt_fst hev
  -- The curves in the total space lie in the fibres over the prescribed parameters.
  have hfib : ∀ᶠ τ in 𝓝 τ₀, (∀ x, (U τ x).1 = τ) ∧
      IsPseudoholomorphic (ofComplexManifold ℂ S) (J.freezeSmooth τ) fun x ↦ (U τ x).2 := by
    refine hU.mono fun τ hτ ↦ ?_
    obtain ⟨τ', h1, h2⟩ := J.exists_forall_fst_eq_of_isPseudoholomorphic hτ.1
    obtain rfl : τ' = τ := (h1 y₀).symm.trans hτ.2
    exact ⟨h1, h2⟩
  refine ⟨fun τ ↦ ContMDiffMap.snd.comp (U τ), hfib.mono fun τ hτ ↦ hτ.2,
    fun x ↦ (continuous_snd.tendsto _).comp (hUt x), fun x ↦ ?_⟩
  obtain ⟨c, hc, hd⟩ := hUd x
  refine ⟨c, hc, ?_⟩
  have hread (f : S → W × M) {τ : W} (hf : ∀ x, (f x).1 = τ) (z : ℂ) :
      fderiv ℝ (extChartAt I (v x) ∘ (fun x ↦ (f x).2) ∘ (extChartAt 𝓘(ℝ, ℂ) c).symm) z =
        (ContinuousLinearMap.snd ℝ W E).comp (fderiv ℝ (extChartAt (𝓘(ℝ, W).prod I) (τ₀, v x) ∘ f ∘
          (extChartAt 𝓘(ℝ, ℂ) c).symm) z) := by
    -- In the product chart the first coordinate of the reading of `f` is constant.
    have hf' : extChartAt (𝓘(ℝ, W).prod I) (τ₀, v x) ∘ f ∘ (extChartAt 𝓘(ℝ, ℂ) c).symm =
        fun z ↦ (extChartAt 𝓘(ℝ, W) τ₀ τ,
          (extChartAt I (v x) ∘ (fun x ↦ (f x).2) ∘ (extChartAt 𝓘(ℝ, ℂ) c).symm) z) :=
      funext fun z ↦ by
        rw [comp_apply, comp_apply, extChartAt_prod]
        exact congrArg (fun a ↦ (extChartAt 𝓘(ℝ, W) τ₀ a, extChartAt I (v x) (f _).2)) (hf _)
    rw [hf', TauCeti.fderiv_const_prodMk, ← ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.snd_comp_inr, ContinuousLinearMap.id_comp]
  have hlim := ((ContinuousLinearMap.compL ℝ ℂ (W × E) E
    (ContinuousLinearMap.snd ℝ W E)).continuous.tendsto _).comp hd
  have h0 := hread (fun x ↦ (τ₀, v x)) (fun _ ↦ rfl) (extChartAt 𝓘(ℝ, ℂ) c x)
  refine (hlim.congr' ?_).trans_eq (congrArg 𝓝 h0.symm)
  filter_upwards [tendsto_fst.eventually hfib] with q hq
  exact (hread (U q.1) hq.1 q.2).symm

end TauCeti
