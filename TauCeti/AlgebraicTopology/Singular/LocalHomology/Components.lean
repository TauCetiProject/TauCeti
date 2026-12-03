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

/-!
# Fundamental classes over the connected components

Let `M` be a manifold that is the union of finitely many pairwise disjoint open subsets `s i`, for
instance of its connected components. A fundamental class of each piece, pushed forward along the
inclusion, sums to a fundamental class of `M`
(`TauCeti.IsFundamentalClass.sum_singularHomologyFunctor_map_subtypeVal`): at a point of `s i` the
classes of the other pieces vanish, and the class of `s i` is a generator by excision. With
coefficients in a ring `K` whose only unit is `1`, such as `ZMod 2`, the fundamental class of a
compact manifold is unique, so it is this sum, and the image of the fundamental class under a map
`f` is the sum of the images of the fundamental classes of the pieces
(`TauCeti.IsFundamentalClass.singularHomologyFunctor_map_eq_sum`).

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
`TauCeti.singularHomologyFunctor_map_sumElim_id_id_eq_zero`).

For a possibly disconnected closed manifold `S` mapping to a closed connected `Q`, this reads the
mod `2` degree hypothesis of the criterion of Barraud, Damian, Humilière and Oancea for contractible
closed characteristics in cotangent bundles of non-orientable manifolds (their Theorem 5.15), stated
as the nonvanishing of the induced map on `Hₙ(−; ℤ/2)`: it means that some component of `S` has
mod `2` degree one, and the criterion for connected `S` applies to that component. For
`S = ℝP² ⊔ ℝP²` folding onto `Q = ℝP²` the hypothesis holds, although the total mod `2` degree is
zero.

## Main results

* `TauCeti.IsFundamentalClass.sum_singularHomologyFunctor_map_subtypeVal`: the fundamental classes
  of the pieces of a finite disjoint open partition sum to a fundamental class.
* `TauCeti.IsFundamentalClass.singularHomologyFunctor_map_eq_sum`: with coefficients whose only
  unit is `1`, `f_*[M]` is the sum of the images of the fundamental classes of the pieces.
* `TauCeti.singularHomologyFunctor_map_eq_zero_iff_of_iSup_eq_top`: a map induces zero on
  homology exactly when it does on every piece of a disjoint open partition.
* `TauCeti.singularHomologyFunctor_map_eq_zero_iff_forall_connectedComponents`: a map induces zero
  on top homology exactly when it kills the fundamental class of every connected component.
* `TauCeti.singularHomologyFunctor_map_ne_zero_iff_exists_connectedComponents`: over `ZMod 2`, a
  map to a connected manifold is nonzero on top homology exactly when some connected component has
  mod `2` degree one.
* `TauCeti.singularHomologyFunctor_map_sumElim_id_id_ne_zero`,
  `TauCeti.singularHomologyFunctor_map_sumElim_id_id_eq_zero`: the fold map `M ⊕ M → M` is nonzero
  on `Hₙ(−; ℤ/2)` but has mod `2` degree zero.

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
open subset `U` of a `T₁` space `M` and a fundamental class `μ` of `U`, the image of `μ` in
`Hₙ(M; N)` generates the local homology `Hₙ(M, M ∖ {x}; N)` at every point `x` of `U`: by
excision this local homology is that of `U` at `x`. -/
theorem IsFundamentalClass.span_singularHomologyToLocalHomology_map_subtypeVal [T1Space M]
    {U : Set M} (hU : IsOpen U)
    {μ : ((TopCat.toSSet.obj (TopCat.of U)).homology N n : ModuleCat.{w} R)}
    (hμ : IsFundamentalClass μ) (x : U) :
    Submodule.span R {(singularHomologyToLocalHomology N (x : M) n
      ((((singularHomologyFunctor (ModuleCat.{w} R) n).obj N).map
        (TopCat.ofHom (ContinuousMap.subtypeVal U))).hom μ))} = ⊤ := by
  have hpre : ContinuousMap.subtypeVal U ⁻¹' {(x : M)} = {x} := by
    ext y
    exact Subtype.ext_iff.symm
  have := isIso_localHomologyMap N (ContinuousMap.subtypeVal U) hU.isOpenEmbedding_subtypeVal hpre
    isClosed_singleton (singleton_subset_iff.2 (mem_range_self x)) n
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

/-- **The fundamental class of a disjoint union of open pieces.** Let `M` be a `T₁` space covered
by finitely many pairwise disjoint open subsets `s i`. If `μ i` is a fundamental class of `s i` for
every `i`, then the sum of their images in `Hₙ(M; N)` is a fundamental class of `M`. -/
theorem IsFundamentalClass.sum_singularHomologyFunctor_map_subtypeVal [T1Space M] {ι : Type*}
    [Fintype ι] {s : ι → Set M} (hso : ∀ i, IsOpen (s i)) (hs : Pairwise (Disjoint on s))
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
  · exact (hμ i).span_singularHomologyToLocalHomology_map_subtypeVal (hso i) ⟨x, hi⟩
  · -- The other pieces miss `x`, so their classes vanish in the local homology at `x`.
    intro j _ hji
    exact singularHomologyToLocalHomology_map_subtypeVal_eq_zero_of_notMem N
      (fun hj ↦ disjoint_left.1 (hs hji) hj hi) (μ j)
  · exact fun h ↦ absurd (Finset.mem_univ i) h

end Partition

section SubsingletonUnits

variable {K : Type w} [Ring K] [IsDedekindFiniteMonoid K] [Subsingleton Kˣ]
  {M E : Type w} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}

/-- **The degree over a disjoint open partition.** Let `M` be a compact `n`-manifold covered by
finitely many pairwise disjoint open subsets `s i`, with coefficients in a ring `K` whose only unit
is `1`, such as `ZMod 2`. The image under a map `f` of the fundamental class of `M` is the sum of
the images under `f` of the fundamental classes of the pieces. -/
theorem IsFundamentalClass.singularHomologyFunctor_map_eq_sum [CompactSpace M]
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
    (IsFundamentalClass.sum_singularHomologyFunctor_map_subtypeVal hso hs hM hμs)
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp]
  rfl

end SubsingletonUnits

section Additivity

variable {M : Type w} [TopologicalSpace M] {R : Type u} [Ring R] (N : ModuleCat.{w} R) {n : ℕ}

/-- **A map vanishes on homology when it vanishes on every piece.** Let `M` be the union of
pairwise disjoint open subsets `s i`. A continuous map `f` out of `M` induces the
zero map on `Hₙ(−; N)` exactly when each of its restrictions to the `s i` does. -/
theorem singularHomologyFunctor_map_eq_zero_iff_of_iSup_eq_top {ι : Type w}
    {s : ι → Opens M} (hs : Pairwise (Disjoint on s)) (hM : ⨆ i, s i = ⊤) {X : Type w}
    [TopologicalSpace X] (f : C(M, X)) :
    ((singularHomologyFunctor (ModuleCat.{w} R) n).obj N).map
        (TopCat.ofHom f) = 0 ↔
      ∀ i, ((singularHomologyFunctor (ModuleCat.{w} R) n).obj N).map
        (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (s i : Set M)))) = 0 := by
  let F := (singularHomologyFunctor (ModuleCat.{w} R) n).obj N
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · rw [TopCat.ofHom_comp, F.map_comp, h, comp_zero]
  · -- `M` is the union `⨆ i, s i`, whose homology is the coproduct of the homologies of the `s i`.
    let e : TopCat.of M ≅ TopCat.of ↥(⨆ i, s i) := TopCat.isoOfHomeo
      ((Homeomorph.Set.univ M).symm.trans (Homeomorph.setCongr (by rw [hM, Opens.coe_top])))
    rw [← cancel_epi (F.map e.inv)]
    refine (isColimitCofanSingularHomologyOpens s (ModuleCat.{w} R) N n
      hs).hom_ext fun ⟨i⟩ ↦ ?_
    -- The leg at `i` followed by `e.inv` and `f` is the map induced by the restriction of `f`.
    have hleg : TopCat.ofHom ⟨Opens.inclusion (le_iSup s i), continuous_inclusion _⟩ ≫ e.inv ≫
        TopCat.ofHom f = TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (s i : Set M))) := rfl
    have hF := congrArg F.map hleg
    rw [F.map_comp, F.map_comp, h i] at hF
    exact hF.trans comp_zero.symm

end Additivity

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
  refine forall_congr' fun C ↦ ⟨fun h ↦ by rw [h]; rfl, fun h ↦ ?_⟩
  -- Every top class of the connected component `C` is a multiple of `μ C`.
  ext γ
  obtain ⟨c, rfl, -⟩ := (hμ C).existsUnique_eq_smul hn γ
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

/-- **The fold map is nonzero on top homology mod `2`.** For a nonempty compact `n`-manifold `M`,
the fold map `M ⊕ M → M` induces a nonzero map `Hₙ(M ⊕ M; ℤ/2) → Hₙ(M; ℤ/2)`: the inclusion of
either summand is a section of it, and `Hₙ(M; ℤ/2)` is nonzero. -/
theorem singularHomologyFunctor_map_sumElim_id_id_ne_zero [CompactSpace M] [Nonempty M]
    (hE : finrank ℝ E = n) :
    ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj (ModuleCat.of (ZMod 2) (ZMod 2))).map
        (TopCat.ofHom (⟨Sum.elim id id, continuous_id.sumElim continuous_id⟩ : C(M ⊕ M, M))) ≠
      0 := by
  let G := (singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj (ModuleCat.of (ZMod 2) (ZMod 2))
  obtain ⟨ν, hν, -⟩ := existsUnique_isFundamentalClass_of_subsingleton_units (M := M) (ZMod 2) hE
  have hν0 : ν ≠ 0 := fun h ↦ not_isFundamentalClass_zero hE (ModuleCat.of (ZMod 2) (ZMod 2))
    (h ▸ hν)
  intro h
  -- The inclusion of the first summand is a section of the fold map.
  have hid : G.map (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(M, M ⊕ M))) ≫
      G.map (TopCat.ofHom (⟨Sum.elim id id, continuous_id.sumElim continuous_id⟩ :
        C(M ⊕ M, M))) = 𝟙 _ := by
    rw [← G.map_comp, ← G.map_id]
    rfl
  rw [h, comp_zero] at hid
  exact hν0 (congrArg (fun φ ↦ φ.hom ν) hid.symm)

/-- **The fold map has mod `2` degree zero.** For a compact `n`-manifold `M`, the fold map
`M ⊕ M → M` carries the mod `2` fundamental class of `M ⊕ M` to zero: it carries the fundamental
class of each summand to that of `M`, and `[M] + [M] = 0` over `ZMod 2`. -/
theorem singularHomologyFunctor_map_sumElim_id_id_eq_zero [CompactSpace M] (hE : finrank ℝ E = n)
    {μ : ((TopCat.toSSet.obj (TopCat.of (M ⊕ M))).homology (ModuleCat.of (ZMod 2) (ZMod 2)) n :
      ModuleCat.{0} (ZMod 2))}
    (hμ : IsFundamentalClass μ) :
    (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).map
        (TopCat.ofHom (⟨Sum.elim id id, continuous_id.sumElim continuous_id⟩ :
          C(M ⊕ M, M)))).hom μ = 0 := by
  let G := (singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj (ModuleCat.of (ZMod 2) (ZMod 2))
  obtain ⟨ν, hν, -⟩ := existsUnique_isFundamentalClass_of_subsingleton_units (M := M) (ZMod 2) hE
  -- The two summands, as the images of the two inclusions `g b`, each a copy of `M`.
  let g : Bool → M → M ⊕ M := fun b ↦ bif b then Sum.inl else Sum.inr
  have hg (b : Bool) : IsOpenEmbedding (g b) := by
    cases b
    exacts [IsOpenEmbedding.inr, IsOpenEmbedding.inl]
  let s (b : Bool) : Set (M ⊕ M) := range (g b)
  let e (b : Bool) : M ≃ₜ s b := (hg b).isEmbedding.toHomeomorph
  have hs : Pairwise (Disjoint on s) := by
    rintro (_ | _) (_ | _) h
    exacts [absurd rfl h, isCompl_range_inl_range_inr.disjoint.symm,
      isCompl_range_inl_range_inr.disjoint, absurd rfl h]
  have hU : ⋃ b, s b = univ := by
    rw [← range_inl_union_range_inr, union_eq_iUnion]
    exact iUnion_congr fun b ↦ by cases b <;> rfl
  -- On each summand, the fold map undoes the identification with `M`, so it carries the
  -- fundamental class of the summand to `ν`.
  have hterm (b : Bool) : (G.map (TopCat.ofHom
      ((⟨Sum.elim id id, continuous_id.sumElim continuous_id⟩ : C(M ⊕ M, M)).comp
        (ContinuousMap.subtypeVal (s b))))).hom
      ((G.map (TopCat.ofHom (e b).toContinuousMap)).hom ν) = ν := by
    have hid : TopCat.ofHom (e b).toContinuousMap ≫ TopCat.ofHom
        ((⟨Sum.elim id id, continuous_id.sumElim continuous_id⟩ : C(M ⊕ M, M)).comp
          (ContinuousMap.subtypeVal (s b))) = 𝟙 (TopCat.of M) := by
      ext x
      cases b <;> rfl
    have h := congrArg (fun φ ↦ (G.map φ).hom ν) hid
    rw [G.map_comp, G.map_id] at h
    exact h
  rw [hμ.singularHomologyFunctor_map_eq_sum hE (fun b ↦ (hg b).isOpen_range) hs hU
    (fun b ↦ hν.map_homeomorph (e b)), Fintype.sum_bool, hterm, hterm]
  exact (two_smul (ZMod 2) ν).symm.trans
    ((congrArg (· • ν) (show (2 : ZMod 2) = 0 from rfl)).trans (zero_smul _ ν))

end ZModTwo

end TauCeti
