/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Nondegenerate
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Topology
public import TauCeti.Geometry.Symplectic.Manifold.Flat
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Generic
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Realization

/-!
# Compatible almost complex structures for which a torus is nondegenerate on all finite covers

Let `f : ℂ ⧸ Λ → X` be a pseudoholomorphic embedding of a complex torus, for an almost complex
structure `J` compatible with a two-form `σ`, whose complex normal line has a smooth nowhere
vanishing section. Taubes's count of square-zero tori with their multiple covers needs the normal
operator of `f` to be nondegenerate on every finite unbranched cover of the torus
(`TauCeti.IsNondegenerateOnFiniteCovers`). This file shows that `J` is a limit, in the
`C^∞` topology, of compatible structures with this property, which agree with `J` on the torus and
outside a given neighbourhood of it and for which `f` is still pseudoholomorphic
(`TauCeti.SmoothEmbedding.mem_closure_setOf_compatible_isNondegenerateOnFiniteCovers`).

**Proof.** In a normal frame the normal operator is `∂bar + ν + μ conj`. By
`TauCeti.SmoothEmbedding.exists_path_compatible_torusCoeff_eq_add` there is a smooth path `J' t` of
compatible structures, starting at `J`, whose normal operators are `∂bar + ν + (μ + θ) conj` with
the constant `θ = smoothTransition t`. All but countably many constants give an operator that is
nondegenerate on all finite covers
(`ContMDiff.countable_exists_signTwisted_inf_contDiffCauchyRiemannKernel_add_ne_bot`), so there are
such `t > 0` arbitrarily close to `0`, and `J' t` tends to `J` as `t` tends to `0`.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893 (the nondegeneracy conditions on the tori of square zero).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.2 (transversality by variation of the almost complex structure).
-/

public section

noncomputable section

open Bundle Set Module Complex Real Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

open SmoothAlmostComplexStructure

namespace SmoothEmbedding

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]
  {W P H' X : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'} [I'.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X] [T2Space X] [SigmaCompactSpace X]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]
  [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)]
  {σ : SmoothTwoForm I' X}
  (f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ (ℂ ⧸ Λ) X) (J : SmoothAlmostComplexStructure I' X)
  (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ W - finrank ℝ ℂ)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))

/-- The standard complex structure of the torus. -/
local notation "jΛ" => (ofComplexManifold ℂ (ℂ ⧸ Λ))

/-- **Compatible structures nondegenerate on all finite covers of a torus accumulate at `J`.** Let
`f` be a pseudoholomorphic embedding of the torus `ℂ ⧸ Λ` for a structure `J` compatible with `σ`,
whose complex normal line bundle has a smooth nowhere vanishing section, and let `U` be an open set
containing its image. In every `C^∞` neighbourhood of `J` there is a structure `J'` compatible with
`σ`, equal to `J` on the torus and outside `U`, for which `f` is pseudoholomorphic, the normal line
bundle still has such a section, and the normal operator of `f` is nondegenerate on all finite
covers of the torus. The `C^∞` topology `TauCeti.SmoothAlmostComplexStructure.frameTopology` is
formed with any family of trivializations `F i` over open sets `O i`. -/
theorem mem_closure_setOf_compatible_isNondegenerateOnFiniteCovers {ι : Type*}
    (F : ι → Trivialization (W →L[ℝ] W)
      (π (W →L[ℝ] W) (fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y)))
    [∀ i, MemTrivializationAtlas (F i)] (O : ι → Opens X) (hO : ∀ i, (O i : Set X) ⊆ (F i).baseSet)
    (h₀ : σ.Compatible J) (hf : IsPseudoholomorphic jΛ J f)
    {U : Set X} (hU : IsOpen U) (hfU : range f ⊆ U)
    (hframe : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ∃ e : Π x, (f.normalComplexStructure hn J hdim hJ).Fiber x, (∀ x, e x ≠ 0) ∧
        ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (e y))) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := frameTopology F O hO
    J ∈ closure {J' : SmoothAlmostComplexStructure I' X | σ.Compatible J' ∧
      (∀ y ∉ U, J'.toEndomorphism y = J.toEndomorphism y) ∧
      (∀ x, J'.toEndomorphism (f x) = J.toEndomorphism (f x)) ∧ IsPseudoholomorphic jΛ J' f ∧
      ∃ hJ' : ∀ x, MapsTo (J' (f x)) (f.isImmersion.tangentRange x hn)
          (f.isImmersion.tangentRange x hn),
        (∃ e' : Π x, (f.normalComplexStructure hn J' hdim hJ').Fiber x, (∀ x, e' x ≠ 0) ∧
          ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (e' y))) ∧
        letI := VectorBundle.restrictScalars ℝ ℂ ℂ (f.normalComplexStructure hn J' hdim hJ').Fiber
        haveI := f.contMDiffVectorBundle_normalComplexStructure hn J' ℂ (m := ∞) (by simp) hdim hJ'
        IsNondegenerateOnFiniteCovers (f.normalCauchyRiemannOperator P hn jΛ J' hdim hJ')} := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := frameTopology F O hO
  obtain ⟨e, he, hes⟩ := hframe
  have hD := f.contMDiffCovariantDerivativeOn_lineFrameOperator_normalCauchyRiemannOperator J hn
    hdim hJ hf he hes
  -- Shift the antilinear coefficient along the path by the constants `θ = smoothTransition t`.
  obtain ⟨J', hJ's, hJ'0, hJ'⟩ := f.exists_path_compatible_torusCoeff_eq_add J hn hdim hJ h₀ hf hU
    hfU (contMDiff_const (c := (0 : ℂ))) (contMDiff_const (c := (1 : ℂ))) he hes
  have hlim : Tendsto J' (𝓝[>] 0) (𝓝 J) := by
    have h := (continuous_frameTopology_of_contMDiff F O hO hJ's).tendsto 0
    rw [hJ'0 0 le_rfl] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_frequently_of_tendsto ?_ hlim
  -- Only countably many constants are degenerate, so some small `t > 0` has a good `θ`.
  refine (nhdsGT_basis (0 : ℝ)).frequently_iff.2 fun ε hε ↦ ?_
  obtain ⟨r, hr, h0r, hrε⟩ :=
    (Set.Countable.dense_compl ℝ (hD.contMDiff_torusLinearCoeff
      |>.countable_exists_signTwisted_inf_contDiffCauchyRiemannKernel_add_ne_bot
        hD.contMDiff_torusConjCoeff)).exists_between (smoothTransition.pos_of_pos hε)
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Ioo hε.le smoothTransition.continuous.continuousOn
    ⟨by rwa [smoothTransition.zero], hrε⟩
  obtain ⟨hJt, e', he', hσ, hft, hUt, hval, hes', -, hν, hμ⟩ := hJ' t
  refine ⟨t, ht, hσ, hUt, hval, hft, hJt, ⟨e', he', hes'⟩, ?_⟩
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (f.normalComplexStructure hn (J' t) hdim hJt).Fiber
  have := f.contMDiffVectorBundle_normalComplexStructure hn (J' t) ℂ (m := ∞) (by simp) hdim hJt
  refine ((isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ
    (by simp) hdim hft).isNondegenerateOnFiniteCovers_iff he' hes').2 fun Λ' hΛ' h0 χ ↦ ?_
  by_contra h
  refine hr ⟨Λ', hΛ', h0, χ, ?_⟩
  simpa [hν, hμ] using h

end SmoothEmbedding

end TauCeti
