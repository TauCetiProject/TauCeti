/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Additivity
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import TauCeti.Topology.ConnectedComponents
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Topology.Separation.Basic

/-!
# Fundamental classes over the connected components

Let `M` be a manifold that is the union of finitely many pairwise disjoint open subsets `s i`, for
instance of its connected components. A fundamental class of each piece, pushed forward along the
inclusion, sums to a fundamental class of `M`
(`TauCeti.isFundamentalClass_sum_singularHomologyFunctor_map_subtypeVal`): at a point of `s i` the
classes of the other pieces vanish, and the class of `s i` is a generator by excision. With
coefficients in a ring `K` whose only unit is `1`, such as `ZMod 2`, the fundamental class of a
compact manifold is unique, so it is this sum, and the image of the fundamental class under a map
`f` is the sum of the images of the fundamental classes of the pieces
(`TauCeti.IsFundamentalClass.singularHomologyFunctor_map_apply_eq_sum`).

The singular homology of `M` is the direct sum of that of the pieces
(`TauCeti.isColimitCofanSingularHomologyOpens`), so a map out of `Hₖ(M)` vanishes when it vanishes
on every piece (`TauCeti.singularHomologyFunctor_map_eq_zero_iff_of_iSup_eq_top`). On a compact
manifold, the top homology of a connected component is spanned by its fundamental class. So `f`
induces the zero map on `Hₙ(M; K)` exactly when it kills the fundamental class of every connected
component (`TauCeti.singularHomologyFunctor_map_eq_zero_iff_forall_connectedComponents`).

Over `ZMod 2` a nonzero top class of a connected manifold is its fundamental class. Hence a map
`f : M → N` from a compact `n`-manifold to a connected one is nonzero on `Hₙ(−; ℤ/2)` exactly
when some connected component of `M` has mod `2` degree one: `f` carries its fundamental class to
that of `N` (`TauCeti.singularHomologyFunctor_map_ne_zero_iff_exists_connectedComponents`). This is
weaker than asking that `f` itself have mod `2` degree one. The fold map `M ⊕ M → M` of a nonempty
compact manifold is nonzero on `Hₙ(−; ℤ/2)`, since the inclusion of either summand is a section,
but it carries the fundamental class of `M ⊕ M` to twice that of `M`, which is zero
(`TauCeti.singularHomologyFunctor_map_sumElim_id_id_ne_zero`,
`TauCeti.IsFundamentalClass.singularHomologyFunctor_map_sumElim_id_id_apply_eq_zero`).

For a possibly disconnected closed manifold `S` mapping to a closed connected `Q`, this reads the
mod `2` degree hypothesis of the criterion of Barraud, Damian, Humilière and Oancea for contractible
closed characteristics in cotangent bundles of non-orientable manifolds (their Theorem 5.15), stated
as the nonvanishing of the induced map on `Hₙ(−; ℤ/2)`: it means that some component of `S` has
mod `2` degree one, and the criterion for connected `S` applies to that component. For
`S = ℝP² ⊔ ℝP²` folding onto `Q = ℝP²` the hypothesis holds, although the total mod `2` degree is
zero.

## Main results

* `TauCeti.isFundamentalClass_sum_singularHomologyFunctor_map_subtypeVal`: the fundamental classes
  of the pieces of a finite disjoint open partition sum to a fundamental class.
* `TauCeti.IsFundamentalClass.map_inl_add_map_inr`: the same for a disjoint union `M ⊕ M'`.
* `TauCeti.IsFundamentalClass.singularHomologyFunctor_map_apply_eq_sum`: with coefficients whose
  only unit is `1`, `f_*[M]` is the sum of the images of the fundamental classes of the pieces.
* `TauCeti.singularHomologyFunctor_map_eq_zero_iff_forall_connectedComponents`: a map induces zero
  on top homology exactly when it kills the fundamental class of every connected component.
* `TauCeti.singularHomologyFunctor_map_ne_zero_iff_exists_connectedComponents`: over `ZMod 2`, a
  map to a connected manifold is nonzero on top homology exactly when some connected component has
  mod `2` degree one.
* `TauCeti.singularHomologyFunctor_map_sumElim_id_id_ne_zero`,
  `TauCeti.IsFundamentalClass.singularHomologyFunctor_map_sumElim_id_id_apply_eq_zero`: the fold
  map `M ⊕ M → M` is nonzero on `Hₙ(−; ℤ/2)` but has mod `2` degree zero.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Lemma 3.27 and Theorem 3.26.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Theorem 5.15.
-/

public section

noncomputable section

open CategoryTheory Limits Module Set TopologicalSpace Topology AlgebraicTopology Function

universe w u

namespace TauCeti

section Partition

variable {M : Type w} [TopologicalSpace M] {R : Type u} [Ring R] {N : ModuleCat.{w} R} {n : ℕ}

/-- **The image of a fundamental class of an open subset is a generator at its points.** For an
open subset `U` of `M` and a fundamental class `μ` of `U`, the image of `μ` in `Hₙ(M; N)` generates
the local homology `Hₙ(M, M ∖ {x}; N)` at every point `x` whose closure lies in `U`: by excision
this local homology is that of `U` at `x`. -/
theorem IsFundamentalClass.span_singularHomologyToLocalHomology_map_subtypeVal_eq_top_of_closure
    {U : Set M} (hU : IsOpen U)
    {μ : ((TopCat.toSSet.obj (TopCat.of U)).homology N n : ModuleCat.{w} R)}
    (hμ : IsFundamentalClass μ) {x : U} (hx : closure {(x : M)} ⊆ U) :
    Submodule.span R {(singularHomologyToLocalHomology N (x : M) n
      ((((singularHomologyFunctor (ModuleCat.{w} R) n).obj N).map
        (TopCat.ofHom (ContinuousMap.subtypeVal U))).hom μ))} = ⊤ := by
  have hpre : ContinuousMap.subtypeVal U ⁻¹' {(x : M)} = {x} := by
    ext y
    exact Subtype.ext_iff.symm
  have := isIso_localHomologyMap_of_closure_subset N (ContinuousMap.subtypeVal U)
    hU.isOpenEmbedding_subtypeVal hpre (hx.trans_eq Subtype.range_coe.symm) n
  -- The local class of the pushforward is read through the naturality of local homology.
  have h : singularHomologyToLocalHomology N (x : M) n
      ((SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U))) N n).hom
        μ) =
      localHomologyMap N (ContinuousMap.subtypeVal U) hpre.subset n
        (singularHomologyToLocalHomology N x n μ) :=
    singularHomologyToLocalHomology_singularHomologyMap N _ hpre.subset μ
  rw [singularHomologyFunctor_obj_map_hom_apply, h]
  exact (asIso (localHomologyMap N (ContinuousMap.subtypeVal U) hpre.subset n)).toLinearEquiv
    |>.span_singleton_apply_eq_top_iff.2 ((isFundamentalClass_iff μ).1 hμ x)

/-- **The image of a fundamental class of an open subset is a generator at its points.** For an
open subset `U` of a `T₁` space `M` and a fundamental class `μ` of `U`, the image of `μ` in
`Hₙ(M; N)` generates the local homology `Hₙ(M, M ∖ {x}; N)` at every point `x` of `U`: by
excision this local homology is that of `U` at `x`. -/
theorem IsFundamentalClass.span_singularHomologyToLocalHomology_map_subtypeVal_eq_top [T1Space M]
    {U : Set M} (hU : IsOpen U)
    {μ : ((TopCat.toSSet.obj (TopCat.of U)).homology N n : ModuleCat.{w} R)}
    (hμ : IsFundamentalClass μ) (x : U) :
    Submodule.span R {(singularHomologyToLocalHomology N (x : M) n
      ((((singularHomologyFunctor (ModuleCat.{w} R) n).obj N).map
        (TopCat.ofHom (ContinuousMap.subtypeVal U))).hom μ))} = ⊤ :=
  hμ.span_singularHomologyToLocalHomology_map_subtypeVal_eq_top_of_closure hU <| by
    rw [closure_singleton]
    exact singleton_subset_iff.2 x.property

/-- **The fundamental class of a disjoint union of open pieces.** Let `M` be a space covered
by finitely many pairwise disjoint open subsets `s i`. If `μ i` is a fundamental class of `s i` for
every `i`, then the sum of their images in `Hₙ(M; N)` is a fundamental class of `M`. -/
theorem isFundamentalClass_sum_singularHomologyFunctor_map_subtypeVal {ι : Type*} [Fintype ι]
    {s : ι → Set M} (hso : ∀ i, IsOpen (s i)) (hs : Pairwise (Disjoint on s))
    (hM : ⋃ i, s i = univ)
    {μ : ∀ i, ((TopCat.toSSet.obj (TopCat.of (s i))).homology N n : ModuleCat.{w} R)}
    (hμ : ∀ i, IsFundamentalClass (μ i)) :
    IsFundamentalClass (∑ i, ((((singularHomologyFunctor (ModuleCat.{w} R) n).obj N).map
      (TopCat.ofHom (ContinuousMap.subtypeVal (s i)))).hom (μ i) :
        ((TopCat.toSSet.obj (TopCat.of M)).homology N n : ModuleCat.{w} R))) := by
  rw [isFundamentalClass_iff]
  intro x
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hM ▸ mem_univ x)
  -- The summands are typed in `((singularHomologyFunctor _ n).obj N).obj (TopCat.of M)`, which is
  -- `(TopCat.toSSet.obj (TopCat.of M)).homology N n` only after unfolding the functor, so `map_sum`
  -- has to be matched up to that unfolding.
  erw [map_sum]
  rw [Finset.sum_eq_single i]
  · -- The closure of `x` lies in `s i`, since the other pieces are open and do not contain `x`.
    refine (hμ i).span_singularHomologyToLocalHomology_map_subtypeVal_eq_top_of_closure (hso i)
      (x := ⟨x, hi⟩) fun y hy ↦ ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hM ▸ mem_univ y)
    have hxj : x ∈ s j := by simpa using mem_closure_iff.1 hy (s j) (hso j) hj
    obtain rfl : j = i := by_contra fun h ↦ disjoint_left.1 (hs h) hxj hi
    exact hj
  · -- The other pieces miss `x`, so their classes vanish in the local homology at `x`.
    intro j _ hji
    exact singularHomologyToLocalHomology_map_subtypeVal_eq_zero_of_notMem N
      (fun hj ↦ disjoint_left.1 (hs hji) hj hi) (μ j)
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- **The fundamental class of a disjoint union of two spaces.** If `μ` and `ν` are fundamental
classes of `M` and `M'`, then the sum of their images in `Hₙ(M ⊕ M'; N)` is a fundamental class of
`M ⊕ M'`. -/
theorem IsFundamentalClass.map_inl_add_map_inr {M' : Type w} [TopologicalSpace M']
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology N n : ModuleCat.{w} R)}
    (hμ : IsFundamentalClass μ)
    {ν : ((TopCat.toSSet.obj (TopCat.of M')).homology N n : ModuleCat.{w} R)}
    (hν : IsFundamentalClass ν) :
    IsFundamentalClass (((((singularHomologyFunctor (ModuleCat.{w} R) n).obj N).map
        (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(M, M ⊕ M')))).hom μ +
      (((singularHomologyFunctor (ModuleCat.{w} R) n).obj N).map
        (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(M', M ⊕ M')))).hom ν :
          ((TopCat.toSSet.obj (TopCat.of (M ⊕ M'))).homology N n : ModuleCat.{w} R))) := by
  let G := (singularHomologyFunctor (ModuleCat.{w} R) n).obj N
  let s : Bool → Set (M ⊕ M') := fun b ↦ bif b then range Sum.inl else range Sum.inr
  let e : M ≃ₜ s true := IsOpenEmbedding.inl.isEmbedding.toHomeomorph
  let e' : M' ≃ₜ s false := IsOpenEmbedding.inr.isEmbedding.toHomeomorph
  let μs : ∀ b, ((TopCat.toSSet.obj (TopCat.of (s b))).homology N n : ModuleCat.{w} R)
    | true => (G.map (TopCat.ofHom e.toContinuousMap)).hom μ
    | false => (G.map (TopCat.ofHom e'.toContinuousMap)).hom ν
  have h := isFundamentalClass_sum_singularHomologyFunctor_map_subtypeVal (s := s) (μ := μs)
    (by rintro (_ | _); exacts [IsOpenEmbedding.inr.isOpen_range, IsOpenEmbedding.inl.isOpen_range])
    (pairwise_disjoint_on_bool.2 isCompl_range_inl_range_inr.disjoint)
    (by rw [← range_inl_union_range_inr, union_eq_iUnion])
    (by rintro (_ | _); exacts [hν.map_homeomorph e', hμ.map_homeomorph e])
  -- The inclusion of `M` is the identification with its image followed by the inclusion of the
  -- image, and likewise for `M'`.
  have hinl := congrArg (fun φ ↦ φ.hom μ) <| G.map_comp (TopCat.ofHom e.toContinuousMap)
    (TopCat.ofHom (ContinuousMap.subtypeVal (s true)))
  have hinr := congrArg (fun φ ↦ φ.hom ν) <| G.map_comp (TopCat.ofHom e'.toContinuousMap)
    (TopCat.ofHom (ContinuousMap.subtypeVal (s false)))
  have hsum := Fintype.sum_bool fun b ↦
    (G.map (TopCat.ofHom (ContinuousMap.subtypeVal (s b)))).hom (μs b)
  -- The sums are typed in `G.obj (TopCat.of (M ⊕ M'))`, which is the homology of
  -- `TopCat.toSSet.obj (TopCat.of (M ⊕ M'))` by definition of the singular homology functor.
  exact (congrArg IsFundamentalClass ((congrArg₂ (· + ·) hinl hinr).trans hsum.symm)).mpr h

end Partition

section SubsingletonUnits

variable {K : Type w} [Ring K] [IsDedekindFiniteMonoid K] [Subsingleton Kˣ]
  {M E : Type w} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}

/-- **The degree over a disjoint open partition.** Let `M` be a compact `n`-manifold covered by
finitely many pairwise disjoint open subsets `s i`, with coefficients in a ring `K` whose only unit
is `1`, such as `ZMod 2`. The image under a map `f` of the fundamental class of `M` is the sum of
the images under `f` of the fundamental classes of the pieces. -/
theorem IsFundamentalClass.singularHomologyFunctor_map_apply_eq_sum [CompactSpace M]
    (hn : finrank ℝ E = n) {ι : Type*} [Fintype ι] {s : ι → Set M} (hso : ∀ i, IsOpen (s i))
    (hs : Pairwise (Disjoint on s)) (hM : ⋃ i, s i = univ)
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of K K) n : ModuleCat.{w} K)}
    (hμ : IsFundamentalClass μ)
    {μs : ∀ i, ((TopCat.toSSet.obj (TopCat.of (s i))).homology (ModuleCat.of K K) n :
      ModuleCat.{w} K)}
    (hμs : ∀ i, IsFundamentalClass (μs i)) {X : Type w} [TopologicalSpace X] (f : C(M, X)) :
    (((singularHomologyFunctor (ModuleCat.{w} K) n).obj (ModuleCat.of K K)).map
        (TopCat.ofHom f)).hom μ =
      ∑ i, (((singularHomologyFunctor (ModuleCat.{w} K) n).obj (ModuleCat.of K K)).map
        (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (s i))))).hom (μs i) := by
  obtain rfl := hμ.eq_of_subsingleton_units hn
    (isFundamentalClass_sum_singularHomologyFunctor_map_subtypeVal hso hs hM hμs)
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp]
  exact (LinearMap.comp_apply _ _ (μs i)).symm

end SubsingletonUnits

section Components

variable {K : Type w} [Ring K] [IsDedekindFiniteMonoid K]
  {M E : Type w} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}

/-- **A map vanishes on top homology when it kills the fundamental class of every component.** Let
`M` be an `n`-manifold, with coefficients in a ring `K` in which one-sided inverses are inverses,
and `μ C` a fundamental class of each connected component `C` of `M`, as there are when `M` is
compact and `1` is the only unit of `K`. A continuous map
`f` out of `M` induces the zero map on `Hₙ(−; K)` exactly when it sends every `μ C` to zero. -/
theorem singularHomologyFunctor_map_eq_zero_iff_forall_connectedComponents
    [LocallyConnectedSpace M] (hn : finrank ℝ E = n)
    {μ : ∀ C : ConnectedComponents M, ((TopCat.toSSet.obj (TopCat.of C.opens)).homology
      (ModuleCat.of K K) n : ModuleCat.{w} K)}
    (hμ : ∀ C, IsFundamentalClass (μ C)) {X : Type w} [TopologicalSpace X] (f : C(M, X)) :
    ((singularHomologyFunctor (ModuleCat.{w} K) n).obj (ModuleCat.of K K)).map
        (TopCat.ofHom f) = 0 ↔
      ∀ C : ConnectedComponents M,
        (((singularHomologyFunctor (ModuleCat.{w} K) n).obj (ModuleCat.of K K)).map
          (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (C.opens : Set M))))).hom (μ C) = 0 := by
  rw [singularHomologyFunctor_map_eq_zero_iff_of_iSup_eq_top (ModuleCat.of K K)
    ConnectedComponents.pairwise_disjoint_opens ConnectedComponents.iSup_opens]
  refine forall_congr' fun C ↦ ⟨fun h ↦ by rw [h]; exact LinearMap.zero_apply (μ C), fun h ↦ ?_⟩
  -- Every top class of the connected component `C` is a multiple of `μ C`.
  ext γ
  obtain ⟨c, rfl, -⟩ := (hμ C).existsUnique_eq_smul hn γ
  -- `μ C` is typed as a class of the homology object `Hₙ(C; K)` rather than of the functor's object
  -- at `C`, so `rw [map_smul, h]` finds no occurrence; the equations are chained as terms instead.
  exact (map_smul _ c (μ C)).trans ((congrArg (c • ·) h).trans (smul_zero c))

end Components

section ZModTwo

variable {M N E F : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  {n : ℕ}

/-- **Nonzero on top homology mod `2` means some component has mod `2` degree one.** Let `M` be an
`n`-manifold with mod `2` fundamental classes `μ C` of its connected components, as a compact one
has, and `ν` the mod `2` fundamental class of a connected `n`-manifold `N`. A continuous map
`f : M → N` induces a nonzero map `Hₙ(M; ℤ/2) → Hₙ(N; ℤ/2)` exactly when, on some connected
component `C` of `M`, it carries `μ C` to `ν`. -/
theorem singularHomologyFunctor_map_ne_zero_iff_exists_connectedComponents
    [LocallyConnectedSpace M] [ConnectedSpace N] (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)
    {μ : ∀ C : ConnectedComponents M, ((TopCat.toSSet.obj (TopCat.of C.opens)).homology
      (ModuleCat.of (ZMod 2) (ZMod 2)) n : ModuleCat.{0} (ZMod 2))}
    (hμ : ∀ C, IsFundamentalClass (μ C))
    {ν : ((TopCat.toSSet.obj (TopCat.of N)).homology (ModuleCat.of (ZMod 2) (ZMod 2)) n :
      ModuleCat.{0} (ZMod 2))}
    (hν : IsFundamentalClass ν) (f : C(M, N)) :
    ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj (ModuleCat.of (ZMod 2) (ZMod 2))).map
        (TopCat.ofHom f) ≠ 0 ↔
      ∃ C : ConnectedComponents M,
        (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
          (ModuleCat.of (ZMod 2) (ZMod 2))).map
          (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (C.opens : Set M))))).hom (μ C) = ν := by
  have : Nonempty N := ConnectedSpace.toNonempty
  have hν0 : ν ≠ 0 := fun h ↦ not_isFundamentalClass_zero hF (ModuleCat.of (ZMod 2) (ZMod 2))
    (h ▸ hν)
  rw [Ne, singularHomologyFunctor_map_eq_zero_iff_forall_connectedComponents hE hμ, not_forall]
  refine exists_congr fun C ↦ ⟨fun h ↦ ?_, fun h ↦ h ▸ hν0⟩
  -- In `Hₙ(N; ℤ/2) = (ℤ/2) • ν`, the only nonzero class is `ν`.
  obtain ⟨c, hc, -⟩ := hν.existsUnique_eq_smul hF
    ((((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).map
      (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (C.opens : Set M))))).hom (μ C))
  rw [hc] at h ⊢
  fin_cases c
  · exact absurd (zero_smul _ ν) h
  · exact one_smul _ ν

omit [T2Space M] in
/-- The fold map `M ⊕ M → M` undoes every map `g : M → M ⊕ M` that it retracts, such as the
inclusion of either summand, on `Hₙ(−; ℤ/2)`. -/
private theorem singularHomologyFunctor_map_sumElim_id_id_map_hom_apply {g : C(M, M ⊕ M)}
    (hg : ∀ x, Sum.elim id id (g x) = x)
    (ν : (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M))) :
    (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj (ModuleCat.of (ZMod 2) (ZMod 2))).map
        (TopCat.ofHom (⟨Sum.elim id id, continuous_id.sumElim continuous_id⟩ : C(M ⊕ M, M)))).hom
      ((((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).map (TopCat.ofHom g)).hom ν) = ν := by
  let G := (singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj (ModuleCat.of (ZMod 2) (ZMod 2))
  have hid : TopCat.ofHom g ≫
      TopCat.ofHom (⟨Sum.elim id id, continuous_id.sumElim continuous_id⟩ : C(M ⊕ M, M)) =
        𝟙 (TopCat.of M) := by
    ext x
    exact hg x
  rw [← ModuleCat.comp_apply, ← G.map_comp, hid, G.map_id, ModuleCat.id_apply]

/-- **The fold map is nonzero on top homology mod `2`.** For a nonempty compact `n`-manifold `M`,
the fold map `M ⊕ M → M` induces a nonzero map `Hₙ(M ⊕ M; ℤ/2) → Hₙ(M; ℤ/2)`: the inclusion of
either summand is a section of it, and `Hₙ(M; ℤ/2)` is nonzero. -/
theorem singularHomologyFunctor_map_sumElim_id_id_ne_zero [CompactSpace M] [Nonempty M]
    (hE : finrank ℝ E = n) :
    ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj (ModuleCat.of (ZMod 2) (ZMod 2))).map
        (TopCat.ofHom (⟨Sum.elim id id, continuous_id.sumElim continuous_id⟩ : C(M ⊕ M, M))) ≠
      0 := by
  obtain ⟨ν, hν, -⟩ := existsUnique_isFundamentalClass_of_subsingleton_units (M := M) (ZMod 2) hE
  have hν0 : ν ≠ 0 := fun h ↦ not_isFundamentalClass_zero hE (ModuleCat.of (ZMod 2) (ZMod 2))
    (h ▸ hν)
  intro h
  -- The inclusion of the first summand is a section of the fold map.
  have hid := singularHomologyFunctor_map_sumElim_id_id_map_hom_apply
    (g := ⟨Sum.inl, continuous_inl⟩) (fun _ ↦ rfl) ν
  rw [h, ModuleCat.hom_zero, LinearMap.zero_apply] at hid
  exact hν0 hid.symm

/-- **The fold map has mod `2` degree zero.** For a compact `n`-manifold `M`, the fold map
`M ⊕ M → M` carries the mod `2` fundamental class of `M ⊕ M` to zero: it carries the fundamental
class of each summand to that of `M`, and `[M] + [M] = 0` over `ZMod 2`. -/
theorem IsFundamentalClass.singularHomologyFunctor_map_sumElim_id_id_apply_eq_zero
    [CompactSpace M] (hE : finrank ℝ E = n)
    {μ : ((TopCat.toSSet.obj (TopCat.of (M ⊕ M))).homology (ModuleCat.of (ZMod 2) (ZMod 2)) n :
      ModuleCat.{0} (ZMod 2))}
    (hμ : IsFundamentalClass μ) :
    (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).map
        (TopCat.ofHom (⟨Sum.elim id id, continuous_id.sumElim continuous_id⟩ :
          C(M ⊕ M, M)))).hom μ = 0 := by
  obtain ⟨ν, hν, -⟩ := existsUnique_isFundamentalClass_of_subsingleton_units (M := M) (ZMod 2) hE
  obtain rfl := hμ.eq_of_subsingleton_units hE (hν.map_inl_add_map_inr hν)
  -- The fold map undoes each of the two inclusions.
  exact (map_add _ _ _).trans <| (congrArg₂ (· + ·)
    (singularHomologyFunctor_map_sumElim_id_id_map_hom_apply (fun _ ↦ rfl) ν)
    (singularHomologyFunctor_map_sumElim_id_id_map_hom_apply (fun _ ↦ rfl) ν)).trans
      (ZModModule.add_self ν)

end ZModTwo

end TauCeti
