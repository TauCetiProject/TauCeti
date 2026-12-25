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
# Compatible structures whose tori are nondegenerate on all finite covers

Let `(X, σ)` be a symplectic four-manifold with a compatible almost complex structure `J`, and let
`C₁, …, Cₙ` be disjoint embedded `J`-holomorphic tori whose complex normal lines are trivial. This
file perturbs `J` so that all the `Cᵢ` become nondegenerate on all finite covers
(`TauCeti.NormallyFramedTorus.IsNondegenerateOnCovers`), which Taubes's count of pseudoholomorphic
curves requires of the square-zero tori it counts. The new structure `J'` is compatible with `σ`, as
close to `J` in the `C^∞` topology as desired, and equal to `J` on the tori and outside a given
neighbourhood of them, so the `Cᵢ` stay pseudoholomorphic.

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

## Main results

* `TauCeti.NormallyFramedTorus.exists_compatible_mem_nhds_forall_isNondegenerateOnCovers`: the
  perturbation for finitely many disjoint tori.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Bundle Set Module Complex ComplexConjugate TopologicalSpace
open scoped Manifold ContDiff Topology

namespace TauCeti

open SmoothAlmostComplexStructure

namespace NormallyFramedTorus

variable {W H' X : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'} [I'.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]
  {J : SmoothAlmostComplexStructure I' X} {hW : finrank ℝ W = 4}

/-- The complex line `ℂ` is the model fibre of the normal line of a curve. -/
local instance : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩

omit [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)] in
/-- **The normal operator of a torus depends only on the almost complex structure near it.** If `J'`
agrees with `J` near the image of a framed `J`-holomorphic torus `T`, then `T` is the image of a
framed `J'`-holomorphic torus with the same lattice and the same coefficients of the normal
operator. -/
theorem exists_torusCoeff_eq_of_eventuallyEq (T : NormallyFramedTorus J hW)
    {J' : SmoothAlmostComplexStructure I' X}
    (h : ∀ᶠ y in 𝓝ˢ (range T.toSmoothEmbedding), J'.toEndomorphism y = J.toEndomorphism y) :
    ∃ T' : NormallyFramedTorus J' hW, T'.lattice = T.lattice ∧
      range T'.toSmoothEmbedding = range T.toSmoothEmbedding ∧
      (∀ z : ℂ, torusLinearCoeff T'.normalOperator z = torusLinearCoeff T.normalOperator z) ∧
      ∀ z : ℂ, torusConjCoeff T'.normalOperator z = torusConjCoeff T.normalOperator z := by
  obtain ⟨hJ', e', he', hf', hes', -, hν, hμ⟩ :=
    T.toSmoothEmbedding.exists_torusCoeff_eq_add_of_one_add_mul_eq (P := ℂ) J (by simp)
      (by simp [hW]) _ T.isPseudoholomorphic
      (fun x ↦ h.self_of_nhdsSet _ (mem_range_self x)) (η := 0) (a := 0) (b := 0) (by simp)
      (by simp) (h.mono fun y hy ↦ by simp [hy]) T.frame_ne_zero T.contMDiff_frame
      (fun x c ↦ by
        have h0 : sectionLinearization (F := W →L[ℝ] W)
            (E := fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) I' _root_.id 0
            (T.toSmoothEmbedding x) = 0 := sectionLinearization_zero continuousAt_id
        rw [ContMDiffSection.coe_zero, h0]
        exact (map_zero _).trans (by simp))
  refine ⟨⟨T.lattice, T.toSmoothEmbedding, hf', e', he', hes'⟩, rfl, rfl, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [normalOperator_def, normalOperator_def]
    exact (congrFun hν z).trans (add_zero _)
  · rw [normalOperator_def, normalOperator_def]
    exact (congrFun hμ z).trans (add_zero _)

variable [T2Space X] [SigmaCompactSpace X] {σ : SmoothTwoForm I' X} {ι : Type*}
  (E : ι → Trivialization (W →L[ℝ] W)
    (π (W →L[ℝ] W) (fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y)))
  [∀ i, MemTrivializationAtlas (E i)]
  (U : ι → Opens X) (hU : ∀ i, (U i : Set X) ⊆ (E i).baseSet) (hcover : ∀ y, ∃ i, y ∈ U i)

include hcover

/-- **Shifting the antilinear coefficient by a constant.** Let `J` be compatible with `σ` and let
`T` be a framed `J`-holomorphic torus, whose normal operator is `∂bar + ν + μ conj`. For every
neighbourhood `V` of its image there is a `C^∞`-continuous family `J' t`, for `-1 ≤ t ≤ 1`, of
structures compatible with `σ`, starting at `J' 0 = J` and equal to `J` on the torus and outside
`V`, for which the torus is pseudoholomorphic with normal operator `∂bar + ν + (μ + t) conj`. -/
theorem exists_continuousOn_compatible_torusConjCoeff_eq_add (T : NormallyFramedTorus J hW)
    (h₀ : σ.Compatible J) {V : Set X} (hV : IsOpen V) (hTV : range T.toSmoothEmbedding ⊆ V) :
    letI := frameTopology E U hU
    ∃ J' : ℝ → SmoothAlmostComplexStructure I' X, ContinuousOn J' (Icc (-1) 1) ∧ J' 0 = J ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, σ.Compatible (J' t) ∧
        (∀ y ∉ V, (J' t).toEndomorphism y = J.toEndomorphism y) ∧
        (∀ y ∈ range T.toSmoothEmbedding, (J' t).toEndomorphism y = J.toEndomorphism y) ∧
        ∃ T' : NormallyFramedTorus (J' t) hW, T'.lattice = T.lattice ∧
          range T'.toSmoothEmbedding = range T.toSmoothEmbedding ∧
          (∀ z : ℂ, torusLinearCoeff T'.normalOperator z = torusLinearCoeff T.normalOperator z) ∧
          ∀ z : ℂ, torusConjCoeff T'.normalOperator z = torusConjCoeff T.normalOperator z + t := by
  obtain ⟨J', hJ'c, hJ'0, hJ'⟩ :=
    T.toSmoothEmbedding.exists_continuousOn_compatible_torusCoeff_eq_add (P := ℂ) J (by simp)
      (by simp [hW]) _ E U hU hcover h₀ T.isPseudoholomorphic hV hTV
      (contMDiff_const (c := (0 : ℂ))) (contMDiff_const (c := (1 : ℂ))) T.frame_ne_zero
      T.contMDiff_frame
  refine ⟨J', hJ'c, hJ'0, fun t ht ↦ ?_⟩
  obtain ⟨hσ, hJV, hval, hJt, e', he', hf', hes', -, hν, hμ⟩ := hJ' t ht
  refine ⟨hσ, hJV, forall_mem_range.2 hval, ⟨T.lattice, T.toSmoothEmbedding, hf', e', he', hes'⟩,
    rfl, rfl, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [normalOperator_def, normalOperator_def]
    exact (congrFun hν z).trans ((congrArg (_ + ·) (smul_zero t)).trans (add_zero _))
  · rw [normalOperator_def, normalOperator_def]
    exact (congrFun hμ z).trans (congrArg (_ + ·) (Complex.real_smul.trans (mul_one _)))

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
