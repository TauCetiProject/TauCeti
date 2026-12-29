/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.FiniteCWType
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family.Total
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Constant
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Fibration
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.Evaluation

/-!
# Regular curves of genus zero persist in families of almost complex structures

Let `J_τ` be a smooth family of almost complex structures on `M`, parametrized by `τ` in `ℂ`, and
let `v : S → M` be a `J_{τ₀}`-holomorphic curve from a closed connected Riemann surface of genus
zero. If `v` is regular, that is if its linearized Cauchy–Riemann operator is onto, then for every
`τ` near `τ₀` there is a `J_τ`-holomorphic curve `V τ : S → M`, and `V τ` converges to `v` in `C¹`
as `τ → τ₀` (`TauCeti.exists_tendsto_isPseudoholomorphic_freezeSmooth`).

The family is one almost complex structure on `ℂ × M`, namely `i` on `ℂ` and `J_τ` on the fibre over
`τ` (`TauCeti.ContMDiffAlmostComplexStructureFamily.totalStructure`), and its closed connected
curves are the pairs of a parameter `τ` and a `J_τ`-holomorphic curve. The curve `x ↦ (τ₀, v x)`
projects to a constant curve in `ℂ`. Constant curves of genus zero are regular, and the constants
are in the kernel of their linearized operator. Since `v` is regular in the fibre, it follows that
`x ↦ (τ₀, v x)` is regular in `ℂ × M` and that the solutions of its linearized equation take every
value in the direction of `ℂ`. So there are curves near it over every parameter near `τ₀`.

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
  (J : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, ℂ) ℂ ⊤) {τ₀ : ℂ}
  {v : C^∞⟮𝓘(ℝ, ℂ), S; I, M⟯}

local instance instFactFinrankComplexFamily : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩

local instance instFactFinrankProdFamily :
    Fact (finrank ℝ (ℂ × E) = 2 * finrank ℂ (ℂ × G)) := ⟨by
  have := FiniteDimensional.complexToReal G
  rw [finrank_prod, finrank_prod, Complex.finrank_real_complex,
    (Fact.out : finrank ℝ E = 2 * finrank ℂ G), finrank_self]
  ring⟩

local instance instVectorBundleRealFamily {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ E = 2 * finrank ℂ G)] (J : SmoothAlmostComplexStructure I M)
    (f : C^∞⟮𝓘(ℝ, ℂ), S; I, M⟯) :
    VectorBundle ℝ G (J.pullbackComplexStructure f).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G _

/-- The inclusion of the fibre over `τ`. -/
private def fiberInclusion (τ : ℂ) : C^∞⟮I, M; 𝓘(ℝ, ℂ).prod I, ℂ × M⟯ :=
  ⟨Prod.mk τ, contMDiff_const.prodMk contMDiff_id⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S]
  [CompactSpace S] [ConnectedSpace S] in
/-- The derivatives along a curve of the inclusion of a fibre and of the projection to the parameter
form a short exact sequence. -/
private theorem injective_exact_surjective_mfderiv (τ : ℂ) (v : C^∞⟮𝓘(ℝ, ℂ), S; I, M⟯) :
    (∀ x, Injective (mfderiv I (𝓘(ℝ, ℂ).prod I) (fiberInclusion (I := I) (M := M) τ) (v x))) ∧
    (∀ x, Exact (mfderiv I (𝓘(ℝ, ℂ).prod I) (fiberInclusion (I := I) (M := M) τ) (v x))
      (mfderiv (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ)
        (ContMDiffMap.fst : C^∞⟮𝓘(ℝ, ℂ).prod I, ℂ × M; 𝓘(ℝ, ℂ), ℂ⟯)
        (fiberInclusion (I := I) τ (v x)))) ∧
    ∀ x, Surjective (mfderiv (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ)
      (ContMDiffMap.fst : C^∞⟮𝓘(ℝ, ℂ).prod I, ℂ × M; 𝓘(ℝ, ℂ), ℂ⟯)
      (fiberInclusion (I := I) τ (v x))) := by
  have hdι (x : M) : mfderiv I (𝓘(ℝ, ℂ).prod I) (fiberInclusion (I := I) (M := M) τ) x =
      ContinuousLinearMap.inr ℝ ℂ E := mfderiv_prod_right
  have hdg (q : ℂ × M) : mfderiv (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ)
      (ContMDiffMap.fst : C^∞⟮𝓘(ℝ, ℂ).prod I, ℂ × M; 𝓘(ℝ, ℂ), ℂ⟯) q =
        ContinuousLinearMap.fst ℝ ℂ E := mfderiv_fst
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hdι]
    exact fun a b hab ↦ congrArg Prod.snd hab
  · rw [hdι, hdg]
    exact fun a ↦ ⟨fun ha ↦ ⟨a.2, Prod.ext (Eq.symm ha) rfl⟩, by rintro ⟨b, rfl⟩; rfl⟩
  · rw [hdg]
    exact Prod.fst_surjective

/-- A curve in the fibre over `τ₀` which is regular in the fibre and has genus zero is regular in
the total space, and the solutions of its linearized equation take every value in the direction of
the parameter. -/
private theorem surjective_and_forall_exists_mem_ker (hχ : 0 < eulerChar S)
    (hv : IsPseudoholomorphic (ofComplexManifold ℂ S) (J.freezeSmooth τ₀) v)
    (hsurj : Surjective (linearizedCauchyRiemannSmoothL G hv)) (y₀ : S) :
    ∃ hu : IsPseudoholomorphic (ofComplexManifold ℂ S) (J.totalStructure (ofComplexManifold ℂ ℂ))
        ((fiberInclusion (I := I) τ₀).comp v),
      Surjective (linearizedCauchyRiemannSmoothL (ℂ × G) hu) ∧
      ∀ c : ℂ, ∃ ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL (ℂ × G) hu),
        mvfderiv (𝓘(ℝ, ℂ).prod I) (Prod.fst : ℂ × M → ℂ) (τ₀, v y₀)
          (((J.totalStructure (ofComplexManifold ℂ ℂ)).pullbackComplexStructure
            ((fiberInclusion (I := I) τ₀).comp v)).fiberEquiv y₀ (ξ y₀)) = c := by
  have hι : IsPseudoholomorphic (J.freezeSmooth τ₀) (J.totalStructure (ofComplexManifold ℂ ℂ))
      (fiberInclusion (I := I) (M := M) τ₀) :=
    J.isPseudoholomorphic_prodMk_totalStructure (ofComplexManifold ℂ ℂ) τ₀
  have hg : IsPseudoholomorphic (J.totalStructure (ofComplexManifold ℂ ℂ)) (ofComplexManifold ℂ ℂ)
      (ContMDiffMap.fst : C^∞⟮𝓘(ℝ, ℂ).prod I, ℂ × M; 𝓘(ℝ, ℂ), ℂ⟯) :=
    J.isPseudoholomorphic_fst_totalStructure (ofComplexManifold ℂ ℂ)
  obtain ⟨hinj, hex, hsu⟩ := injective_exact_surjective_mfderiv (I := I) τ₀ v
  have hbase := hg.contMDiffMap_comp (hι.contMDiffMap_comp hv)
  have hconst (x : S) : ((ContMDiffMap.fst : C^∞⟮𝓘(ℝ, ℂ).prod I, ℂ × M; 𝓘(ℝ, ℂ), ℂ⟯).comp
      ((fiberInclusion (I := I) τ₀).comp v)) x = τ₀ := rfl
  refine ⟨hι.contMDiffMap_comp hv, linearizedCauchyRiemannSmoothL_surjective_of_exact (ℂ × G) ℂ G
    hv hι hg hinj hex hsu hsurj (linearizedCauchyRiemannSmoothL_surjective_of_forall_eq ℂ hχ hbase
      hconst), fun c ↦ ?_⟩
  obtain ⟨ν, hν, hνc⟩ := exists_mem_ker_linearizedCauchyRiemannSmoothL_apply_eq_of_forall_eq ℂ
    hbase hconst y₀ ((((ofComplexManifold ℂ ℂ).pullbackComplexStructure _).fiberEquiv y₀).symm c)
  obtain ⟨ξ, hξ, hξν⟩ := exists_mem_ker_linearizedCauchyRiemannSmoothL_clmApplyLinearMap_eq
    (ℂ × G) ℂ G hv hι hg hinj hex hsu hsurj hν
  refine ⟨ξ, hξ, ?_⟩
  have h1 := (DFunLike.congr_fun hξν y₀).trans hνc
  rw [ContMDiffSection.clmApplyLinearMap_apply, ContMDiffSection.clmApply_apply] at h1
  -- `mvfderiv` is `mfderiv` with values read in `ℂ`, by definition, so the equations are composed
  -- as terms.
  exact (fiberEquiv_targetDifferentialSection_apply (ℂ × G) ℂ ContMDiffMap.fst
    ((fiberInclusion (I := I) τ₀).comp v) (fun _ ↦ hg.isPseudoholomorphicAt _) y₀ (ξ y₀)).symm.trans
      ((ContinuousLinearEquiv.eq_symm_apply _).1 h1)

/-- A map into a product with constant first component has the derivative of its second
component. -/
private theorem fderiv_eq_snd_comp_fderiv {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Y × Z} {g : X → Z} {c : Y} (hf : f = fun x ↦ (c, g x)) (x : X) :
    fderiv ℝ g x = (ContinuousLinearMap.snd ℝ Y Z).comp (fderiv ℝ f x) := by
  subst hf
  by_cases h : DifferentiableAt ℝ g x
  · rw [(hasFDerivAt_const c x).prodMk h.hasFDerivAt |>.fderiv]
    ext v
    rfl
  · have h' : ¬ DifferentiableAt ℝ (fun x ↦ (c, g x)) x := fun h' ↦ h h'.snd
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt h',
      ContinuousLinearMap.comp_zero]

variable [T2Space M] [SigmaCompactSpace M]

/-- **Regular curves of genus zero persist.** Let `J_τ` be a smooth family of almost complex
structures on `M` parametrized by `τ` in `ℂ`, let `S` be a closed connected Riemann surface of
genus zero, stated as `0 < χ(S)`, and let `v : S → M` be a `J_{τ₀}`-holomorphic curve with
linearized operator onto. Then there are maps `V τ : S → M`, which are `J_τ`-holomorphic for `τ`
near `τ₀`, and which converge to `v` in `C¹` as `τ → τ₀`: the values converge locally uniformly, and
around every point `x`, in a chart of `S` at some point `c` and the chart of `M` at `v x`, so do the
derivatives. -/
theorem exists_tendsto_isPseudoholomorphic_freezeSmooth (hχ : 0 < eulerChar S)
    (hv : IsPseudoholomorphic (ofComplexManifold ℂ S) (J.freezeSmooth τ₀) v)
    (hsurj : Surjective (linearizedCauchyRiemannSmoothL G hv)) :
    ∃ V : ℂ → C^∞⟮𝓘(ℝ, ℂ), S; I, M⟯,
      (∀ᶠ τ in 𝓝 τ₀, IsPseudoholomorphic (ofComplexManifold ℂ S) (J.freezeSmooth τ) (V τ)) ∧
      (∀ x, Tendsto (fun q : ℂ × S ↦ V q.1 q.2) (𝓝 τ₀ ×ˢ 𝓝 x) (𝓝 (v x))) ∧
      ∀ x, ∃ c, x ∈ (chartAt ℂ c).source ∧ Tendsto (fun q : ℂ × ℂ ↦
          fderiv ℝ (extChartAt I (v x) ∘ V q.1 ∘ (extChartAt 𝓘(ℝ, ℂ) c).symm) q.2)
        (𝓝 τ₀ ×ˢ 𝓝 (extChartAt 𝓘(ℝ, ℂ) c x))
        (𝓝 (fderiv ℝ (extChartAt I (v x) ∘ v ∘ (extChartAt 𝓘(ℝ, ℂ) c).symm)
          (extChartAt 𝓘(ℝ, ℂ) c x))) := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨hu, hs, hev⟩ := surjective_and_forall_exists_mem_ker G J hχ hv hsurj y₀
  obtain ⟨W, hW, hWt, hWd⟩ := exists_tendsto_isPseudoholomorphic_apply_eq (ℂ × G) hu hs
    (h := (Prod.fst : ℂ × M → ℂ)) (y₀ := y₀) contMDiffAt_fst hev
  -- The curves in the total space lie in the fibres over the prescribed parameters.
  have hfib : ∀ᶠ τ in 𝓝 τ₀, (∀ x, (W τ x).1 = τ) ∧
      IsPseudoholomorphic (ofComplexManifold ℂ S) (J.freezeSmooth τ) fun x ↦ (W τ x).2 := by
    refine hW.mono fun τ hτ ↦ ?_
    obtain ⟨τ', h1, h2⟩ := J.exists_forall_fst_eq_of_isPseudoholomorphic hτ.1
    obtain rfl : τ' = τ := (h1 y₀).symm.trans hτ.2
    exact ⟨h1, h2⟩
  refine ⟨fun τ ↦ ContMDiffMap.snd.comp (W τ), hfib.mono fun τ hτ ↦ hτ.2,
    fun x ↦ (continuous_snd.tendsto _).comp (hWt x), fun x ↦ ?_⟩
  obtain ⟨c, hc, hd⟩ := hWd x
  refine ⟨c, hc, ?_⟩
  have hread (f : S → ℂ × M) {τ : ℂ} (hf : ∀ x, (f x).1 = τ) (z : ℂ) :
      fderiv ℝ (extChartAt I (v x) ∘ (fun x ↦ (f x).2) ∘ (extChartAt 𝓘(ℝ, ℂ) c).symm) z =
        (ContinuousLinearMap.snd ℝ ℂ E).comp (fderiv ℝ (extChartAt (𝓘(ℝ, ℂ).prod I) (τ₀, v x) ∘ f ∘
          (extChartAt 𝓘(ℝ, ℂ) c).symm) z) :=
    fderiv_eq_snd_comp_fderiv (c := extChartAt 𝓘(ℝ, ℂ) τ₀ τ) (funext fun z ↦ by
      rw [comp_apply, comp_apply, extChartAt_prod]
      exact congrArg (fun a ↦ (extChartAt 𝓘(ℝ, ℂ) τ₀ a, extChartAt I (v x) (f _).2)) (hf _)) z
  have hlim := ((ContinuousLinearMap.compL ℝ ℂ (ℂ × E) E
    (ContinuousLinearMap.snd ℝ ℂ E)).continuous.tendsto _).comp hd
  have h0 := hread (fun x ↦ (τ₀, v x)) (fun _ ↦ rfl) (extChartAt 𝓘(ℝ, ℂ) c x)
  refine (hlim.congr' ?_).trans_eq (congrArg 𝓝 h0.symm)
  filter_upwards [tendsto_fst.eventually hfib] with q hq
  exact (hread (W q.1) hq.1 q.2).symm

end TauCeti
