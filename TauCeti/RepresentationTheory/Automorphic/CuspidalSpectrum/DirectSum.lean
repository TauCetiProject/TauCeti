/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.CuspForm
public import TauCeti.RepresentationTheory.Automorphic.CuspidalSpectrum.Discrete
public import TauCeti.RepresentationTheory.Automorphic.SquareIntegrable.AutomorphicLp
import TauCeti.Analysis.InnerProductSpace.HilbertSum
import TauCeti.Analysis.InnerProductSpace.Projection.FiniteComponents
import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
import TauCeti.RepresentationTheory.Continuous.InvariantComplement

/-!
# The space of cusp forms as an algebraic direct sum

Let `G` be the archimedean group and `D` the group of finite adelic points, `Γ` a closed subgroup of
`G × D`, and `ν` a nonzero finite right invariant measure on `Γ \ (G × D)`. Suppose that the
cuspidal subspace of `L²(Γ \ (G × D), ν)` has convolution bounds, in the sense of
`Subgroup.HasConvolutionBounds`; this is so if `Γ \ (G × D)` is compact. By the theorem of Gelfand
and Piatetski-Shapiro the cuspidal subspace is then a *Hilbert* direct sum of closed irreducible
subrepresentations. This file treats the vectors of that space that come from functions finite under
the maximal compact subgroup `K` and the centre of the enveloping algebra, which make up the
subspace `automorphicLp I Γ 2 ν K`. Those in the cuspidal subspace are the classes of the
square-integrable functions satisfying all conditions on a cusp form except the growth condition.
Under the same hypothesis their space is the *algebraic* direct sum of its intersections with the
irreducible subrepresentations.

Two facts are behind this. The orthogonal projection to a closed invariant subspace commutes with
right translation, so it preserves the space of classes. And each class `u` in that space satisfies
`R(φ) u = u` for some continuous function `φ` of compact support, by Harish-Chandra's theorem. The
operator `R(φ)` is compact on the cuspidal subspace by the convolution bounds, so its eigenspace for
the eigenvalue `1` is finite dimensional. The components of `u` are pairwise orthogonal vectors of
this eigenspace, hence almost all of them vanish.

If `Γ \ (G × D)` is compact, the classes concerned are precisely those of the cusp forms. The direct
sum decomposition is proved for every closed invariant subspace `W` of `L²` with convolution bounds.

## Main results

* `TauCeti.adelicSmoothFunctions.starProjection_mem_automorphicLp`: orthogonal projections to closed
  invariant subspaces of `L²(Γ \ (G × D))` preserve `automorphicLp`.
* `Subgroup.HasConvolutionBounds.isInternal_submoduleOf_automorphicLp`: for a decomposition of `W`
  as a Hilbert sum of invariant subspaces `V i`, the space `W ∩ automorphicLp` is the algebraic
  direct sum of the spaces `V i ∩ automorphicLp`.
* `Subgroup.HasConvolutionBounds.exists_isHilbertSum_isInternal_cuspidalLp`: if the cuspidal
  subspace has convolution bounds, it is the Hilbert sum of a set of irreducible subrepresentations,
  and the space of the classes in `automorphicLp` that it contains is the algebraic direct sum of
  its intersections with them.
* `Subgroup.exists_isHilbertSum_isInternal_cuspidalLp`: this is so if `Γ \ (G × D)` is compact.
* `TauCeti.adelicSmoothFunctions.mem_cuspidalLp_and_mem_automorphicLp_iff`: the vectors of the
  cuspidal subspace that belong to `automorphicLp`, in terms of functions, and
  `TauCeti.adelicSmoothFunctions.mem_cuspidalLp_and_mem_automorphicLp_iff_of_compactSpace`: for a
  compact quotient they are the classes of the cusp forms.

## References

* Harish-Chandra, *Automorphic forms on semisimple Lie groups*, Lecture Notes in Mathematics 62,
  Springer (1968), Chapter I.
* R. Godement, *The spectral decomposition of cusp-forms*, Proc. Sympos. Pure Math. 9 (1966),
  225–234.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*, Proc. Sympos. Pure
  Math. 33, Part 1 (1979), 189–202, §4.6.
-/

public section

open MeasureTheory Measure MulAction TauCeti TauCeti.adelicSmoothFunctions
open TauCeti.UniversalEnvelopingAlgebra
open scoped ContRepresentation ContDiff ENNReal Manifold TensorProduct

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {D : Type*} [Group D] [TopologicalSpace D] [SecondCountableTopology D] [LocallyCompactSpace D]
  [T2Space D] [MeasurableSpace D] [BorelSpace D]
  {Γ : Subgroup (G × D)} [IsClosed (Γ : Set (G × D))]
  {ν : Measure (orbitRel.Quotient Γ (G × D))}

/-! ### Cuspidal classes -/

namespace TauCeti.adelicSmoothFunctions

variable [LocallyCompactSpace G] [T2Space G] [IsTopologicalGroup D] [NeZero ν]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ι : Type*} {N : ι → Subgroup (G × D)} [∀ i, LocallyCompactSpace (N i)]
  [∀ i, DiscreteTopology (Γ.subgroupOf (N i))] [∀ i, CompactSpace (N i ⧸ Γ.subgroupOf (N i))]

/-- The class of a left `Γ`-invariant smooth function is cuspidal exactly when the constant terms of
the function vanish. -/
theorem mem_cuspidalLp_iff_of_ae_eq_out [IsFiniteMeasureOnCompacts ν]
    [SMulInvariantMeasure (G × D)ᵐᵒᵖ (orbitRel.Quotient Γ (G × D)) ν]
    {f : adelicSmoothFunctions I G D} (hf : f ∈ leftInvariant I Γ) {u : Lp ℂ p ν}
    (hu : u =ᵐ[ν] fun q ↦ f.val q.out) :
    u ∈ Γ.cuspidalLp ℂ p ν N ℂ ↔ ∀ i, Γ.constantTerm (N i) f.val = 0 :=
  Γ.mem_cuspidalLp_iff_of_continuous haar (adelicSmoothFunctions.continuous f)
    (((Γ.quasiMeasurePreserving_quotient_mk_of_isHaarMeasure haar ν).ae_eq_comp hu).trans
      (.of_forall (apply_out_mk hf)))

variable [LieGroup I ∞ G] [CompleteSpace E] {K : Subgroup G}

/-- The cuspidal classes in `automorphicLp` are those of the left `Γ`-invariant smooth functions of
finite level that are finite under `K` and the centre of the enveloping algebra and have vanishing
constant terms. -/
theorem mem_cuspidalLp_and_mem_automorphicLp_iff [IsFiniteMeasureOnCompacts ν]
    [SMulInvariantMeasure (G × D)ᵐᵒᵖ (orbitRel.Quotient Γ (G × D)) ν] {u : Lp ℂ p ν} :
    u ∈ Γ.cuspidalLp ℂ p ν N ℂ ∧ u ∈ automorphicLp I Γ p ν K ↔ ∃ f ∈ leftInvariant I Γ,
      Representation.IsGFinite ((rightTranslate I G D).comp
        ((MonoidHom.inl G D).comp K.subtype)) f ∧
      IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f ∧
      (∀ i, Γ.constantTerm (N i) f.val = 0) ∧ u =ᵐ[ν] fun q ↦ f.val q.out := by
  rw [mem_automorphicLp_iff]
  constructor
  · rintro ⟨hcusp, f, hf, hK, hZ, hu⟩
    exact ⟨f, hf, hK, hZ, (mem_cuspidalLp_iff_of_ae_eq_out hf hu).1 hcusp, hu⟩
  · rintro ⟨f, hf, hK, hZ, hcusp, hu⟩
    exact ⟨(mem_cuspidalLp_iff_of_ae_eq_out hf hu).2 hcusp, f, hf, hK, hZ, hu⟩

/-- If `Γ \ (G × D)` is compact, then the cuspidal classes in `automorphicLp` are the classes of the
cusp forms. -/
theorem mem_cuspidalLp_and_mem_automorphicLp_iff_of_compactSpace
    [CompactSpace (orbitRel.Quotient Γ (G × D))] [IsFiniteMeasure ν]
    [SMulInvariantMeasure (G × D)ᵐᵒᵖ (orbitRel.Quotient Γ (G × D)) ν]
    {height : G × D → ℝ} (h : ∀ x, 1 ≤ height x) {u : Lp ℂ p ν} :
    u ∈ Γ.cuspidalLp ℂ p ν N ℂ ∧ u ∈ automorphicLp I Γ p ν K ↔
      ∃ f ∈ cuspForms I Γ K N h, u =ᵐ[ν] fun q ↦ f.val q.out := by
  rw [mem_automorphicLp_iff_of_compactSpace height]
  constructor
  · rintro ⟨hcusp, f, hf, hu⟩
    exact ⟨f, mem_cuspForms.2 ⟨hf, (mem_cuspidalLp_iff_of_ae_eq_out hf.left hu).1 hcusp⟩, hu⟩
  · rintro ⟨f, hf, hu⟩
    obtain ⟨hf, hcusp⟩ := mem_cuspForms.1 hf
    exact ⟨(mem_cuspidalLp_iff_of_ae_eq_out hf.left hu).2 hcusp, f, hf, hu⟩

end TauCeti.adelicSmoothFunctions

variable [LieGroup I ∞ G] [FiniteDimensional ℝ E] [NonarchimedeanGroup D]
  [SMulInvariantMeasure (G × D)ᵐᵒᵖ (orbitRel.Quotient Γ (G × D)) ν]
  (C : Lie.ReductiveCartanDatum I G)

/-! ### Orthogonal projections -/

namespace TauCeti.adelicSmoothFunctions

variable [IsFiniteMeasureOnCompacts ν]

/-- The orthogonal projection to a closed invariant subspace of `L²(Γ \ (G × D))` preserves the
classes of the smooth functions finite under `K` and the centre of the enveloping algebra. -/
theorem starProjection_mem_automorphicLp {V : Submodule ℂ (Lp ℂ 2 ν)} [V.HasOrthogonalProjection]
    (hV : ∀ g, ∀ v ∈ V, lpRightTranslation (G × D) ℂ ℂ 2 ν g v ∈ V) {u : Lp ℂ 2 ν}
    (hu : u ∈ automorphicLp I Γ 2 ν C.fixedSubgroup) :
    V.starProjection u ∈ automorphicLp I Γ 2 ν C.fixedSubgroup :=
  apply_mem_automorphicLp C ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top
    ⟨V.starProjection, fun g ↦ ContinuousLinearMap.ext
      (isUnitary_lpRightTranslation.starProjection_apply_comm hV g)⟩ hu

/-- The orthogonal projection inside a closed invariant subspace `W` of `L²(Γ \ (G × D))` to a
closed invariant subspace of `W` preserves the classes in `automorphicLp`. -/
theorem coe_starProjection_mem_automorphicLp {W : Submodule ℂ (Lp ℂ 2 ν)}
    (hinv : ∀ g, ∀ u ∈ W, lpRightTranslation (G × D) ℂ ℂ 2 ν g u ∈ W) {V : Submodule ℂ W}
    [CompleteSpace V]
    (hV : ∀ g, ∀ v ∈ V, (lpRightTranslation (G × D) ℂ ℂ 2 ν).subrepresentation W hinv g v ∈ V)
    {u : W} (hu : (u : Lp ℂ 2 ν) ∈ automorphicLp I Γ 2 ν C.fixedSubgroup) :
    (V.starProjection u : Lp ℂ 2 ν) ∈ automorphicLp I Γ 2 ν C.fixedSubgroup := by
  have : CompleteSpace (V.map W.subtypeₗᵢ.toLinearMap) := W.subtypeₗᵢ.completeSpace_map V
  have h := W.subtypeₗᵢ.map_starProjection V u
  rw [Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply, Submodule.subtype_apply] at h
  rw [h]
  refine starProjection_mem_automorphicLp C ?_ hu
  rintro g _ ⟨v, hv, rfl⟩
  exact ⟨_, hV g v hv, by simp⟩

end TauCeti.adelicSmoothFunctions

/-! ### The algebraic direct sum -/

namespace Subgroup

variable [IsFiniteMeasure ν]

section Criterion

variable {μ : Measure (G × D)} [μ.IsHaarMeasure]

/-- **The algebraic direct sum decomposition.** Let the closed invariant subspace `W` of
`L²(Γ \ (G × D))` have convolution bounds, and let it be the Hilbert sum of invariant subspaces
`V i`. Then the space of vectors of `W` in `automorphicLp` is the algebraic direct sum of its
intersections with the `V i`. -/
theorem HasConvolutionBounds.isInternal_submoduleOf_automorphicLp {W : Submodule ℂ (Lp ℂ 2 ν)}
    [CompleteSpace W] (h : Γ.HasConvolutionBounds μ W)
    (hinv : ∀ g, ∀ u ∈ W, lpRightTranslation (G × D) ℂ ℂ 2 ν g u ∈ W)
    {ι : Type*} [DecidableEq ι] {V : ι → Submodule ℂ W}
    (hV : ∀ i g, ∀ v ∈ V i,
      (lpRightTranslation (G × D) ℂ ℂ 2 ν).subrepresentation W hinv g v ∈ V i)
    (hsum : IsHilbertSum ℂ (fun i ↦ V i) fun i ↦ (V i).subtypeₗᵢ) :
    DirectSum.IsInternal fun i ↦
      (V i).submoduleOf ((automorphicLp I Γ 2 ν C.fixedSubgroup).comap W.subtype) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := G) I
  have := I.t1Space G
  have := hsum.completeSpace
  refine hsum.OrthogonalFamily.isInternal_submoduleOf (hsum.topologicalClosure_iSup_eq_top ▸ le_top)
    (fun i u hu ↦ coe_starProjection_mem_automorphicLp C hinv (hV i) hu) fun u hu ↦ ?_
  obtain ⟨φ, hφ⟩ := exists_integral_smul_lpRightTranslation_eq C ENNReal.ofNat_ne_top
    (Submodule.mem_comap.1 hu)
  obtain ⟨T, hT, hTc, hTu⟩ := h.exists_isCompactOperator_coe_apply_eq hinv
    ((haar : Measure G).prod haar) φ
  exact ⟨T, hTc, fun i ↦ (isUnitary_lpRightTranslation.subrepresentation
    hinv).commute_starProjection_of_mem_adjoin_range hT (hV i), Subtype.ext ((hTu u).trans hφ)⟩

open scoped Classical in
/-- **The cuspidal spectrum and cusp forms, given convolution bounds.** Let the cuspidal subspace of
`L²(Γ \ (G × D))` have convolution bounds. Then it is the Hilbert sum of a set of closed irreducible
subrepresentations, and the space of its vectors that belong to `automorphicLp` is the algebraic
direct sum of the intersections with these subrepresentations. -/
theorem HasConvolutionBounds.exists_isHilbertSum_isInternal_cuspidalLp
    [LocallyCompactSpace G] [T2Space G] [NeZero ν]
    {ι : Type*} {N : ι → Subgroup (G × D)} [∀ i, LocallyCompactSpace (N i)]
    [∀ i, DiscreteTopology (Γ.subgroupOf (N i))] [∀ i, CompactSpace (N i ⧸ Γ.subgroupOf (N i))]
    (h : Γ.HasConvolutionBounds μ (Γ.cuspidalLp ℂ 2 ν N ℂ)) :
    ∃ s : Set (Subrepresentation (Γ.cuspidalLpRightTranslation ℂ 2 ν N ℂ).toRepresentation),
      (∀ V ∈ s, IsClosed (V : Set (Γ.cuspidalLp ℂ 2 ν N ℂ)) ∧
        ((Γ.cuspidalLpRightTranslation ℂ 2 ν N ℂ).subrepresentation V.toSubmodule
          V.contRepresentation_apply_mem_toSubmodule).IsTopologicallyIrreducible) ∧
      IsHilbertSum ℂ (fun V : s ↦ V.val.toSubmodule) (fun V ↦ V.val.toSubmodule.subtypeₗᵢ) ∧
      DirectSum.IsInternal fun V : s ↦ V.val.toSubmodule.submoduleOf
        ((automorphicLp I Γ 2 ν C.fixedSubgroup).comap (Γ.cuspidalLp ℂ 2 ν N ℂ).subtype) := by
  obtain ⟨s, hs, hsum⟩ := ContRepresentation.isDiscretelyDecomposable_iff.1
    h.isDiscretelyDecomposable_cuspidalLpRightTranslation
  refine ⟨s, hs, hsum, ?_⟩
  refine h.isInternal_submoduleOf_automorphicLp C
    (fun g u hu ↦ Γ.lpRightTranslation_mem_cuspidalLp hu g) (fun V g v hv ↦ ?_) hsum
  rw [← cuspidalLpRightTranslation_eq_subrepresentation]
  exact V.val.contRepresentation_apply_mem_toSubmodule g v hv

end Criterion

open scoped Classical in
/-- **The cuspidal spectrum and cusp forms for a compact quotient.** If `Γ \ (G × D)` is compact,
then the cuspidal subspace of `L²(Γ \ (G × D))` is the Hilbert sum of a set of closed irreducible
subrepresentations, and the space of its vectors that belong to `automorphicLp`, which are the
classes of the cusp forms, is the algebraic direct sum of the intersections with these
subrepresentations. -/
theorem exists_isHilbertSum_isInternal_cuspidalLp [CompactSpace (orbitRel.Quotient Γ (G × D))]
    [LocallyCompactSpace G] [T2Space G] [NeZero ν]
    {ι : Type*} {N : ι → Subgroup (G × D)} [∀ i, LocallyCompactSpace (N i)]
    [∀ i, DiscreteTopology (Γ.subgroupOf (N i))] [∀ i, CompactSpace (N i ⧸ Γ.subgroupOf (N i))] :
    ∃ s : Set (Subrepresentation (Γ.cuspidalLpRightTranslation ℂ 2 ν N ℂ).toRepresentation),
      (∀ V ∈ s, IsClosed (V : Set (Γ.cuspidalLp ℂ 2 ν N ℂ)) ∧
        ((Γ.cuspidalLpRightTranslation ℂ 2 ν N ℂ).subrepresentation V.toSubmodule
          V.contRepresentation_apply_mem_toSubmodule).IsTopologicallyIrreducible) ∧
      IsHilbertSum ℂ (fun V : s ↦ V.val.toSubmodule) (fun V ↦ V.val.toSubmodule.subtypeₗᵢ) ∧
      DirectSum.IsInternal fun V : s ↦ V.val.toSubmodule.submoduleOf
        ((automorphicLp I Γ 2 ν C.fixedSubgroup).comap (Γ.cuspidalLp ℂ 2 ν N ℂ).subtype) :=
  (Γ.hasConvolutionBounds_of_compactSpace haar _).exists_isHilbertSum_isInternal_cuspidalLp C

end Subgroup
