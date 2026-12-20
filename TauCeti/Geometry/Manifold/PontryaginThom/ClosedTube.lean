/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.StarConvex
public import TauCeti.Geometry.Manifold.PontryaginThom.Basic
import TauCeti.AlgebraicTopology.Cohomology.Excision

/-!
# Classes supported on the core of a framed tube and on a closed tube about it

Let `τ : S × V → Y` be a framed tube around `f : S → Y` (`TauCeti.IsFramedTube`), and let
`K ⊆ V` be a bounded set containing `0` and star-convex about `0`, such as a closed ball about `0`.
The image `N = τ(S × K)` is a closed tube about the core `f(S)`. Restricting relative singular
cohomology from the complement of the core to the complement of the closed tube,

`Hⁿ(Y, Y ∖ f(S)) ⟶ Hⁿ(Y, Y ∖ N)`,

is an isomorphism in every degree, provided the core and the tube are closed
(`TauCeti.IsFramedTube.isIso_singularCohomologyComplRestrict_of_isClosed`), as they are when `S`
and `K` are compact and `Y` is Hausdorff
(`TauCeti.IsFramedTube.isIso_singularCohomologyComplRestrict`). By excision along the open tube
both groups are those of the product `S × V`, where removing `S × K` instead of `S × {0}` does not
change relative cohomology
(`TauCeti.isIso_singularCohomologyMap_preimage_snd_compl_of_starConvex`).

So a class defined only off a neighbourhood of the core, such as the relative Euler class of a
section of a line bundle that vanishes nowhere outside the closed tube, but possibly at points of
the tube off the core, comes from a unique class supported on the core itself. Classes supported
on the core are determined by their charges on normal discs, which is how the Euler class of such
a section is computed from the winding numbers of the section around the core.

The same holds for finitely many framed tubes with pairwise disjoint images
(`TauCeti.isIso_singularCohomologyComplRestrict_iUnion`), since together they form one framed
tube around the disjoint union of their cores (`TauCeti.IsFramedTube.sigma`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (cohomology with supports near a closed subspace) and Section 4.D (Thom classes of
  tubular neighbourhoods).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6, where the line of a limit of solutions is
  compared with the divisor of the limiting curve through sections vanishing near the curve.
-/

public section

noncomputable section

open CategoryTheory Function Limits Set Topology

universe w v u

namespace TauCeti

/-- **Disjoint framed tubes form one framed tube.** Framed tubes `τ i` around `f i` with pairwise
disjoint images give the framed tube `((i, x), v) ↦ τ i (x, v)` around the disjoint union of the
cores. -/
theorem IsFramedTube.sigma {ι Y V : Type*} {S : ι → Type*} [∀ i, TopologicalSpace (S i)]
    [TopologicalSpace Y] [TopologicalSpace V] [Zero V] {f : ∀ i, S i → Y}
    {τ : ∀ i, S i × V → Y} (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise (Disjoint on fun i ↦ range (τ i))) :
    IsFramedTube (fun x : Σ i, S i ↦ f x.1 x.2) fun p : (Σ i, S i) × V ↦ τ p.1.1 (p.1.2, p.2) := by
  -- Points of different tubes are distinct, by disjointness.
  have hinj : Function.Injective fun q : Σ i, S i × V ↦ τ q.1 q.2 := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hab
    obtain rfl : i = j := by
      by_contra hij
      exact (hd hij).ne_of_mem (mem_range_self a) (mem_range_self b) hab
    exact congrArg (Sigma.mk i) ((h i).isOpenEmbedding.injective hab)
  have hσ : IsOpenEmbedding fun q : Σ i, S i × V ↦ τ q.1 q.2 :=
    .of_continuous_injective_isOpenMap
      (continuous_sigma fun i ↦ (h i).isOpenEmbedding.continuous) hinj
      (isOpenMap_sigma.2 fun i ↦ (h i).isOpenEmbedding.isOpenMap)
  exact ⟨hσ.comp (Homeomorph.sigmaProdDistrib).isOpenEmbedding, fun x ↦ (h x.1).apply_zero x.2⟩

/-- The core of a framed tube lies in the image `τ(S × K)` of the tube over any `K ∋ 0`. -/
theorem IsFramedTube.range_subset_image_preimage_snd {S Y V : Type*} [TopologicalSpace S]
    [TopologicalSpace Y] [TopologicalSpace V] [Zero V] {f : S → Y} {τ : S × V → Y} {K : Set V}
    (h : IsFramedTube f τ) (h0 : (0 : V) ∈ K) : range f ⊆ τ '' (Prod.snd ⁻¹' K) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨(x, 0), h0, h.apply_zero x⟩

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  (k : Type*) [Ring k] [Linear k C] (M : C)
  {Y S V : Type w} [TopologicalSpace Y] [TopologicalSpace S] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {f : S → Y} {τ : S × V → Y} {K : Set V}

namespace IsFramedTube

/-- **Classes supported on the core of a framed tube are those supported on a closed tube about
it.** Let `K ∋ 0` be bounded and star-convex about `0`. If the core `f(S)` and the tube
`N = τ(S × K)` are closed, the restriction `Hⁿ(Y, Y ∖ f(S)) ⟶ Hⁿ(Y, Y ∖ N)` is an isomorphism. -/
theorem isIso_singularCohomologyComplRestrict_of_isClosed (h : IsFramedTube f τ)
    (hK : StarConvex ℝ 0 K) (h0 : (0 : V) ∈ K) (hKb : Bornology.IsBounded K)
    (hf : IsClosed (range f)) (hN : IsClosed (τ '' (Prod.snd ⁻¹' K))) (n : ℕ) :
    IsIso (TopCat.singularCohomologyComplRestrict R k M (X := TopCat.of Y)
      (h.range_subset_image_preimage_snd h0) n) := by
  -- Excision along the tube identifies both pairs with pairs in `S × V`, where the comparison is
  -- the fibrewise one; the restriction is then the remaining side of a commutative square of
  -- isomorphisms.
  set g : TopCat.of (S × V) ⟶ TopCat.of Y := TopCat.ofHom ⟨τ, h.isOpenEmbedding.continuous⟩
  have hg (p : S × V) : g p = τ p := rfl
  have hmapsN : MapsTo g (Prod.snd ⁻¹' Kᶜ) (τ '' (Prod.snd ⁻¹' K))ᶜ :=
    fun p hp ⟨q, hq, hqp⟩ ↦ hp (h.isOpenEmbedding.injective (hqp.trans (hg p)) ▸ hq)
  have hmapsZ : MapsTo g (Prod.snd ⁻¹' {0}ᶜ) (range f)ᶜ := fun p hp hpf ↦
    hp (h.apply_mem_range_iff.1 (by rwa [hg] at hpf))
  have ha := TopPair.isIso_singularCohomologyMap_ofSubsetMap_of_isOpenEmbedding (R := R) (k := k)
    (M := M) (f := g) h.isOpenEmbedding hmapsN
    (fun p hp hpK ↦ hp ⟨p, hpK, (hg p).symm⟩) hN.isOpen_compl
    (by rw [compl_compl]; exact image_subset_range _ _) n
  have hb := TopPair.isIso_singularCohomologyMap_ofSubsetMap_of_isOpenEmbedding (R := R) (k := k)
    (M := M) (f := g) h.isOpenEmbedding hmapsZ
    (fun p hp hp0 ↦ hp (by rw [hg]; exact h.apply_mem_range_iff.2 (mem_singleton_iff.1 hp0)))
    hf.isOpen_compl (by rw [compl_compl]; exact h.range_subset_range) n
  have hc := isIso_singularCohomologyMap_preimage_snd_compl_of_starConvex R k M S hK h0 hKb n
  have hKZ : (Prod.snd ⁻¹' Kᶜ : Set (S × V)) ⊆ Prod.snd ⁻¹' ({0} : Set V)ᶜ :=
    preimage_mono (compl_subset_compl.2 (singleton_subset_iff.2 h0))
  -- Both composites of the square are the tube as a map `(S × V, S × (V ∖ K)) ⟶ (Y, Y ∖ f(S))`.
  have hsq := congrArg (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) · n)
    ((TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (g := 𝟙 (TopCat.of (S × V))) hKZ hmapsZ
        (hmapsZ.mono_left hKZ) (Category.id_comp g)).trans
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (g := g) (g' := 𝟙 (TopCat.of Y)) hmapsN
        (TopCat.mapsTo_id_compl (h.range_subset_image_preimage_snd h0)) (hmapsZ.mono_left hKZ)
        (Category.comp_id g)).symm)
  simp only [TopPair.singularCohomologyMap_comp] at hsq
  have : IsIso (TopCat.singularCohomologyComplRestrict R k M (X := TopCat.of Y)
      (h.range_subset_image_preimage_snd h0) n ≫ TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap g hmapsN) n) := by
    rw [TopCat.singularCohomologyComplRestrict, ← hsq]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (TopPair.singularCohomologyMap (TopPair.ofSubsetMap g hmapsN) n)

/-- **Classes supported on the core of a framed tube are those supported on a closed tube about
it**, for a compact core in a Hausdorff space. Let `K ∋ 0` be compact and star-convex about `0`,
such as a closed ball about `0` in a finite-dimensional `V`, and `N = τ(S × K)`. Then the
restriction `Hⁿ(Y, Y ∖ f(S)) ⟶ Hⁿ(Y, Y ∖ N)` is an isomorphism. -/
theorem isIso_singularCohomologyComplRestrict [CompactSpace S] [T2Space Y]
    (h : IsFramedTube f τ) (hK : StarConvex ℝ 0 K) (h0 : (0 : V) ∈ K) (hKc : IsCompact K)
    (n : ℕ) :
    IsIso (TopCat.singularCohomologyComplRestrict R k M (X := TopCat.of Y)
      (h.range_subset_image_preimage_snd h0) n) :=
  h.isIso_singularCohomologyComplRestrict_of_isClosed R k M hK h0 hKc.isBounded h.isClosed_range
    ((univ_prod (t := K) ▸ isCompact_univ.prod hKc).image h.isOpenEmbedding.continuous).isClosed n

end IsFramedTube

/-- **Classes supported on the cores of disjoint framed tubes are those supported on closed tubes
about them.** Let `τ i` be finitely many framed tubes around compact cores `f i (S i)` in a
Hausdorff space, with pairwise disjoint images, and let `K ∋ 0` be compact and star-convex about
`0`. Then the restriction `Hⁿ(Y, Y ∖ ⋃ i, f i (S i)) ⟶ Hⁿ(Y, Y ∖ ⋃ i, τ i (S i × K))` is an
isomorphism. -/
theorem isIso_singularCohomologyComplRestrict_iUnion {ι : Type*} [Finite ι] {S : ι → Type w}
    [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)] [T2Space Y] {f : ∀ i, S i → Y}
    {τ : ∀ i, S i × V → Y} (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise (Disjoint on fun i ↦ range (τ i))) (hK : StarConvex ℝ 0 K) (h0 : (0 : V) ∈ K)
    (hKc : IsCompact K) (n : ℕ) :
    IsIso (TopCat.singularCohomologyComplRestrict R k M (X := TopCat.of Y)
      (iUnion_mono fun i ↦ (h i).range_subset_image_preimage_snd h0) n) := by
  -- Reindexed by `Fin m`, the tubes form one framed tube on a disjoint union of cores lying in the
  -- universe of `Y`; its core and its closed tube are the two unions.
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have hs := (IsFramedTube.sigma (fun i ↦ h (e.symm i))
    (hd.comp_of_injective e.symm.injective)).isIso_singularCohomologyComplRestrict R k M hK h0 hKc n
  have hZ : range (fun x : Σ i, S (e.symm i) ↦ f (e.symm x.1) x.2) = ⋃ i, range (f i) := by
    ext y
    simp only [mem_range, mem_iUnion, Sigma.exists]
    refine ⟨fun ⟨i, x, hx⟩ ↦ ⟨e.symm i, x, hx⟩, fun ⟨i, x, hx⟩ ↦ ?_⟩
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    exact ⟨j, x, hx⟩
  have hN : (fun p : (Σ i, S (e.symm i)) × V ↦ τ (e.symm p.1.1) (p.1.2, p.2)) '' (Prod.snd ⁻¹' K) =
      ⋃ i, τ i '' (Prod.snd ⁻¹' K) := by
    ext y
    simp only [mem_image, mem_preimage, mem_iUnion, Prod.exists, Sigma.exists]
    refine ⟨fun ⟨i, x, v, hv, hy⟩ ↦ ⟨e.symm i, x, v, hv, hy⟩, fun ⟨i, x, v, hv, hy⟩ ↦ ?_⟩
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    exact ⟨j, x, v, hv, hy⟩
  have key {A A' T T' : Set (TopCat.of Y)} (hAT : A ⊆ T) (hAT' : A' ⊆ T') (hA : A = A')
      (hT : T = T') (hi : IsIso (TopCat.singularCohomologyComplRestrict R k M hAT n)) :
      IsIso (TopCat.singularCohomologyComplRestrict R k M hAT' n) := by
    subst hA hT
    exact hi
  exact key _ _ hZ hN hs

end TauCeti
