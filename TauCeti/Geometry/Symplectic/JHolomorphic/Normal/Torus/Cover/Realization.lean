/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Nondegenerate
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Realization
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Topology
public import TauCeti.Geometry.Symplectic.Manifold.Flat
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Generic

/-!
# Compatible structures whose tori are nondegenerate on all finite covers

Let `(X, σ)` be a symplectic four-manifold with a compatible almost complex structure `J`, and let
`C₁, …, Cₙ` be disjoint embedded `J`-holomorphic tori whose complex normal lines are trivial. This
file perturbs `J` so that all the `Cᵢ` become nondegenerate on all finite covers
(`TauCeti.NormallyFramedTorus.IsNondegenerateOnCovers`), which Taubes's count of pseudoholomorphic
curves requires of the square-zero tori it counts. The new structure `J'` is compatible with `σ`, as
close to `J` in the `C^∞` topology as desired, and equal to `J` on the tori and outside a given
neighbourhood of them, so the `Cᵢ` stay pseudoholomorphic.

For a single pseudoholomorphic embedding `f : ℂ ⧸ Λ → X` whose complex normal line has a smooth
nowhere vanishing section, the result is also shown with the condition stated without a frame
(`TauCeti.IsNondegenerateOnFiniteCovers`): `J` is a limit, in the `C^∞` topology, of such compatible
structures
(`TauCeti.SmoothEmbedding.mem_closure_setOf_compatible_isNondegenerateOnFiniteCovers`).

## Proof

* **One torus.** There is a `C^∞`-continuous family `J' t` of compatible structures with `J' 0 = J`
  for which the normal operator `∂bar + ν + μ conj` of the torus becomes `∂bar + ν + (μ + t) conj`
  (`TauCeti.NormallyFramedTorus.exists_continuousOn_compatible_torusConjCoeff_eq_add`). For all real
  `t` outside a countable set this operator is nondegenerate on all finite covers, with all twists
  (`ContMDiff.countable_exists_signTwisted_inf_contDiffCauchyRiemannKernel_add_ne_bot`), and such
  `t` are dense.
* **Several tori.** The structure is changed near one torus at a time, away from the others. Their
  normal operators do not change, since these depend only on the structure near the torus
  (`TauCeti.NormallyFramedTorus.exists_torusCoeff_eq_of_eventuallyEq`).
* **An embedding.** The argument is that for one torus, along the smooth path of compatible
  structures `J' t`, starting at `J`, whose normal operators are `∂bar + ν + (μ + θ) conj` with the
  constant `θ = smoothTransition t`
  (`TauCeti.SmoothEmbedding.exists_path_compatible_torusCoeff_eq_add`). There are `t > 0`
  arbitrarily close to `0` with nondegenerate operator, and `J' t` tends to `J` as `t` tends to `0`.

## Main results

* `TauCeti.SmoothEmbedding.mem_closure_setOf_compatible_isNondegenerateOnFiniteCovers`: the
  perturbation for one embedded torus, as a density statement.
* `TauCeti.NormallyFramedTorus.exists_compatible_mem_nhds_forall_isNondegenerateOnCovers`: the
  perturbation for finitely many disjoint tori.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893 (the nondegeneracy conditions on the tori of square zero).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.2 (transversality by variation of the almost complex structure).
-/

public section

noncomputable section

open Bundle Set Module Complex ComplexConjugate TopologicalSpace
open scoped Manifold ContDiff Topology

namespace TauCeti

open SmoothAlmostComplexStructure

namespace SmoothEmbedding

open Real Filter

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

namespace NormallyFramedTorus

variable {W H' X : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'} [I'.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]
  {J : SmoothAlmostComplexStructure I' X} {hW : finrank ℝ W = 4}

variable [T2Space X] [SigmaCompactSpace X] {σ : SmoothTwoForm I' X} {ι : Type*}
  (E : ι → Trivialization (W →L[ℝ] W)
    (π (W →L[ℝ] W) (fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y)))
  [∀ i, MemTrivializationAtlas (E i)]
  (U : ι → Opens X) (hU : ∀ i, (U i : Set X) ⊆ (E i).baseSet) (hcover : ∀ y, ∃ i, y ∈ U i)

include hcover

/-- **One torus can be made nondegenerate on all finite covers.** Let `J` be compatible with `σ` and
let `T` be a framed `J`-holomorphic torus with image `C`. In every `C^∞` neighbourhood `𝒰` of `J`
there is a structure `J'` compatible with `σ`, equal to `J` on `C` and outside a given neighbourhood
`V` of `C`, for which `C` is the image of a framed torus that is nondegenerate on all finite
covers. -/
theorem exists_compatible_mem_nhds_isNondegenerateOnCovers (T : NormallyFramedTorus J hW)
    (h₀ : σ.Compatible J) {V : Set X} (hV : IsOpen V) (hTV : range T.toSmoothEmbedding ⊆ V) :
    letI := frameTopology E U hU
    ∀ 𝒰 ∈ 𝓝 J, ∃ J' ∈ 𝒰, σ.Compatible J' ∧
      (∀ y ∉ V, J'.toEndomorphism y = J.toEndomorphism y) ∧
      (∀ y ∈ range T.toSmoothEmbedding, J'.toEndomorphism y = J.toEndomorphism y) ∧
      ∃ T' : NormallyFramedTorus J' hW, range T'.toSmoothEmbedding = range T.toSmoothEmbedding ∧
        T'.IsNondegenerateOnCovers := by
  intro 𝒰 h𝒰
  let := frameTopology E U hU
  obtain ⟨J', hJ'c, hJ'0, hJ'⟩ :=
    T.exists_continuousOn_compatible_torusConjCoeff_eq_add E U hU hcover h₀ hV hTV
  have hI : Icc (-1 : ℝ) 1 ∈ 𝓝 0 := Icc_mem_nhds (by simp) (by simp)
  -- The parameters `t` with `J' t` degenerate are countable, so a small one is not among them.
  have hS := T.contMDiffCovariantDerivativeOn_normalOperator.contMDiff_torusLinearCoeff
    |>.countable_exists_signTwisted_inf_contDiffCauchyRiemannKernel_add_ne_bot
      T.contMDiffCovariantDerivativeOn_normalOperator.contMDiff_torusConjCoeff
  obtain ⟨t, htS, ht𝒰, ht⟩ := (Set.Countable.dense_compl ℝ hS).inter_nhds_nonempty
    (Filter.inter_mem ((hJ'c.continuousAt hI).preimage_mem_nhds (by rwa [hJ'0])) hI)
  obtain ⟨hσ, hJV, hval, T', hΛ, hr, hν, hμ⟩ := hJ' t ht
  refine ⟨J' t, ht𝒰, hσ, hJV, hval, T', hr, ?_⟩
  rw [isNondegenerateOnCovers_iff, funext hν, funext hμ, hΛ]
  intro Λ' hΛ' h' χ
  by_contra hne
  exact htS ⟨Λ', hΛ', h', χ, hne⟩

/-- The perturbation of finitely many disjoint tori, for the tori indexed by a finite set `s`. The
other tori stay pseudoholomorphic. -/
private theorem exists_compatible_mem_nhds_forall_mem_isNondegenerateOnCovers {κ : Type*} [Finite κ]
    (T : κ → NormallyFramedTorus J hW)
    (hT : Pairwise fun i j ↦ Disjoint (range (T i).toSmoothEmbedding)
      (range (T j).toSmoothEmbedding))
    (h₀ : σ.Compatible J) {V : Set X} (hV : IsOpen V)
    (hTV : ∀ i, range (T i).toSmoothEmbedding ⊆ V) (s : Finset κ) :
    letI := frameTopology E U hU
    ∀ 𝒰 ∈ 𝓝 J, ∃ J' ∈ 𝒰, σ.Compatible J' ∧
      (∀ y ∉ V, J'.toEndomorphism y = J.toEndomorphism y) ∧
      ∀ i, (∀ y ∈ range (T i).toSmoothEmbedding, J'.toEndomorphism y = J.toEndomorphism y) ∧
        ∃ T' : NormallyFramedTorus J' hW,
          range T'.toSmoothEmbedding = range (T i).toSmoothEmbedding ∧
          (i ∈ s → T'.IsNondegenerateOnCovers) := by
  classical
  intro 𝒰 h𝒰
  let := frameTopology E U hU
  obtain ⟨𝒰', h𝒰', ho, hJ𝒰'⟩ := mem_nhds_iff.1 h𝒰
  suffices ∃ J' ∈ 𝒰', σ.Compatible J' ∧ (∀ y ∉ V, J'.toEndomorphism y = J.toEndomorphism y) ∧
      ∀ i, (∀ y ∈ range (T i).toSmoothEmbedding, J'.toEndomorphism y = J.toEndomorphism y) ∧
        ∃ T' : NormallyFramedTorus J' hW,
          range T'.toSmoothEmbedding = range (T i).toSmoothEmbedding ∧
          (i ∈ s → T'.IsNondegenerateOnCovers) from
    let ⟨J', hJ', h⟩ := this; ⟨J', h𝒰' hJ', h⟩
  have hc (i : κ) : IsCompact (range (T i).toSmoothEmbedding) :=
    isCompact_range (T i).toSmoothEmbedding.contMDiff.continuous
  induction s using Finset.induction_on with
  | empty => exact ⟨J, hJ𝒰', h₀, by simp, fun i ↦ ⟨by simp, T i, rfl, by simp⟩⟩
  | insert i s his ih =>
    obtain ⟨J₁, hJ₁𝒰, hσ₁, hV₁, hT₁⟩ := ih
    obtain ⟨hJi, Ti, hri, -⟩ := hT₁ i
    -- Separate the `i`-th torus from the others, and change `J₁` only near the `i`-th torus.
    obtain ⟨Vi, V', hVi, hV', hTVi, hTV', hd⟩ := SeparatedNhds.of_isCompact_isCompact (hc i)
      ((toFinite {j | j ≠ i}).isCompact_biUnion fun j _ ↦ hc j)
      (disjoint_iUnion₂_right.2 fun j hj ↦ hT (Ne.symm hj))
    obtain ⟨J₂, hJ₂𝒰, hσ₂, hV₂, hJ₂i, Ti', hri', hTi'⟩ :=
      Ti.exists_compatible_mem_nhds_isNondegenerateOnCovers E U hU hcover hσ₁ (hV.inter hVi)
        (hri ▸ subset_inter (hTV i) hTVi) 𝒰' (ho.mem_nhds hJ₁𝒰)
    refine ⟨J₂, hJ₂𝒰, hσ₂, fun y hy ↦ (hV₂ y fun h ↦ hy h.1).trans (hV₁ y hy), fun j ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · exact ⟨fun y hy ↦ (hJ₂i y (hri ▸ hy)).trans (hJi y hy), Ti', hri'.trans hri, fun _ ↦ hTi'⟩
    · -- Near the `j`-th torus `J₂` is `J₁`, so its normal operator is unchanged.
      have hJV' (y : X) (hy : y ∈ V') : J₂.toEndomorphism y = J₁.toEndomorphism y :=
        hV₂ y fun h ↦ hd.le_bot ⟨h.2, hy⟩
      have hjV' : range (T j).toSmoothEmbedding ⊆ V' := fun y hy ↦ hTV' (mem_biUnion hj hy)
      obtain ⟨hJj, Tj, hrj, hTj⟩ := hT₁ j
      obtain ⟨T', hΛ, hr, hν, hμ⟩ := Tj.exists_torusCoeff_eq_of_eventuallyEq (J' := J₂)
        (hrj ▸ Filter.mem_of_superset (hV'.mem_nhdsSet.2 hjV') hJV')
      exact ⟨fun y hy ↦ (hJV' y (hjV' hy)).trans (hJj y hy), T', hr.trans hrj, fun hjs ↦
        (isNondegenerateOnCovers_iff_of_torusCoeff_eq hΛ hν hμ).2
          (hTj ((Finset.mem_insert.1 hjs).resolve_left hj))⟩

/-- **Finitely many disjoint tori can be made nondegenerate on all finite covers.** Let `J` be
compatible with `σ` and let `Cᵢ` be the images of finitely many framed `J`-holomorphic tori, which
are pairwise disjoint. In every `C^∞` neighbourhood `𝒰` of `J` there is a structure `J'` compatible
with `σ`, equal to `J` on the `Cᵢ` and outside a given neighbourhood `V` of them, such that every
`Cᵢ` is the image of a framed `J'`-holomorphic torus, and every such framed torus is nondegenerate
on all finite covers. -/
theorem exists_compatible_mem_nhds_forall_isNondegenerateOnCovers {κ : Type*} [Finite κ]
    (T : κ → NormallyFramedTorus J hW)
    (hT : Pairwise fun i j ↦ Disjoint (range (T i).toSmoothEmbedding)
      (range (T j).toSmoothEmbedding))
    (h₀ : σ.Compatible J) {V : Set X} (hV : IsOpen V)
    (hTV : ∀ i, range (T i).toSmoothEmbedding ⊆ V) :
    letI := frameTopology E U hU
    ∀ 𝒰 ∈ 𝓝 J, ∃ J' ∈ 𝒰, σ.Compatible J' ∧
      (∀ y ∉ V, J'.toEndomorphism y = J.toEndomorphism y) ∧
      ∀ i, (∀ y ∈ range (T i).toSmoothEmbedding, J'.toEndomorphism y = J.toEndomorphism y) ∧
        (∃ T' : NormallyFramedTorus J' hW,
          range T'.toSmoothEmbedding = range (T i).toSmoothEmbedding) ∧
        ∀ T' : NormallyFramedTorus J' hW,
          range T'.toSmoothEmbedding = range (T i).toSmoothEmbedding →
            T'.IsNondegenerateOnCovers := by
  intro 𝒰 h𝒰
  have := Fintype.ofFinite κ
  obtain ⟨J', hJ', hσ, hJV, h⟩ := exists_compatible_mem_nhds_forall_mem_isNondegenerateOnCovers
    E U hU hcover T hT h₀ hV hTV Finset.univ 𝒰 h𝒰
  refine ⟨J', hJ', hσ, hJV, fun i ↦ ?_⟩
  obtain ⟨hJi, T', hr, hT'⟩ := h i
  exact ⟨hJi, ⟨T', hr⟩, fun T'' hr' ↦
    (isNondegenerateOnCovers_iff_of_range_eq (hr'.trans hr.symm)).2 (hT' (Finset.mem_univ i))⟩

end NormallyFramedTorus

end TauCeti
