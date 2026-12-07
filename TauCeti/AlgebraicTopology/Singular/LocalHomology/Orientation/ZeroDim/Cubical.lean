/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.TotallyDisconnected
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.Basic

/-!
# Fundamental chains of signed zero-dimensional orientations

Let `ι : N → X` be an open embedding of a space `N` modelled on a zero-dimensional real normed
space into a compact Hausdorff space `X`, with collared complement, and let `s x = ±1` be a sign
at every point of `N`. The signs orient `N`
(`TauCeti.HomologicalOrientation.ofUnits`), and the orientation has a fundamental class relative
to the complement of `N`, read in normalized cubical homology
(`TauCeti.HomologicalOrientation.cubicalFundamentalClassRel`). When `X` is totally disconnected,
as the finite discrete spaces of rigid Morse trajectories are, a `0`-chain represents this class
exactly when it gives every point `ι x` the coefficient `s x`
(`isCubicalRepresentative_cubicalFundamentalClassRel_ofUnits_iff` in the namespace
`TauCeti.HomologicalOrientation`): the fundamental chain of a signed finite set is the signed sum
of its points.

The proof compares, in the local homology `H₀(X, X ∖ {ι x}; ℤ)`, the class represented by the
chain with the class of the point. Read in singular homology, the first is the local orientation
`s x` times the class of the point, carried from `ULift ℤ` to `ℤ` by the coefficient map, which
carries point classes to point classes
(`TauCeti.localHomologyPointClass_coefficient_naturality`); the second is the class of the point,
since the cubical–singular comparison sends the point cube to the point
(`TauCeti.isCubicalRepresentative_ofCube_point`). Two `0`-chains
representing the same class of `H₀(X, X ∖ {r})` have the same coefficient at `r`
(`TopPair.zeroEquiv_apply_eq_of_isCubicalRepresentative`). Conversely, a `0`-chain with these
coefficients differs from a representative by a chain vanishing on `ι(N)`, which is a chain of the
complement (`TauCeti.NormalizedCubicalChain.mem_supportedIn_zero_iff`).

## Main results

* `isCubicalRepresentative_cubicalFundamentalClassRel_ofUnits_iff`, in the namespace
  `TauCeti.HomologicalOrientation`: a `0`-chain represents the relative fundamental class of the
  orientation given by signs `s` exactly when its coefficient at every `ι x` is `s x`.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Section 5.2.
-/

public section

noncomputable section

open CategoryTheory Limits Module Set Topology

universe w v u

namespace TauCeti

open NormalizedCubicalChain

namespace HomologicalOrientation

variable {X N : Type} {Y : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TotallyDisconnectedSpace X] [TopologicalSpace Y] [TopologicalSpace N] [T2Space N] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  {ι : N → X} {g : Y → X}

omit [TotallyDisconnectedSpace X] in
/-- With coefficients `ℤ`, the image of the relative fundamental class of the orientation of `N` by
the signs `s` in the local homology at `ι w` is `s w` times the class of the point. -/
private theorem localHomologyRestriction_uliftInt_fundamentalClassRel_ofUnits
    (hF : finrank ℝ F = 0) (s : N → ℤˣ) (hι : IsOpenEmbedding ι) (hιg : range ι = (range g)ᶜ)
    (hg : IsCollared g) (w : N) :
    localHomologyRestriction (ModuleCat.of ℤ ℤ) (singleton_subset_iff.2 (mem_range_self w)) 0
        ((TopPair.uliftIntSingularHomologyIso _ 0).hom
          ((ofUnits hF s).fundamentalClassRel hF hι hιg hg)) =
      (s w : ℤ) • localHomologyPointClass (ModuleCat.of ℤ ℤ) {ι w} (ι w : TopCat.of X) 1 := by
  rw [localHomologyRestriction_uliftInt_fundamentalClassRel, coe_ofUnits_apply, map_zsmul,
    TopPair.uliftIntSingularHomologyIso_hom, ← ModuleCat.comp_apply,
    localHomologyPointClass_coefficient_naturality, ModuleCat.comp_apply, map_zsmul,
    uliftIntIso_hom_apply, ← ModuleCat.comp_apply, localHomologyPointClass_map,
    ContinuousMap.coe_mk, ULift.one_down]

/-- A `0`-chain representing the relative fundamental class of the orientation of `N` by the signs
`s` has coefficient `s x` at every point `ι x`: the forward direction of
`isCubicalRepresentative_cubicalFundamentalClassRel_ofUnits_iff`. -/
private theorem zeroEquiv_apply_eq_of_isCubicalRepresentative_cubicalFundamentalClassRel
    (hF : finrank ℝ F = 0) (s : N → ℤˣ) (hι : IsOpenEmbedding ι) (hιg : range ι = (range g)ᶜ)
    (hg : IsCollared g) {a : NormalizedCubicalChain (TopCat.of X) ℤ 0}
    (ha : (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).IsCubicalRepresentative ℤ a
      ((ofUnits hF s).cubicalFundamentalClassRel hF hι hιg hg)) (w : N) :
    zeroEquiv (TopCat.of X) ℤ a (ι w) = s w := by
  have hr : ({ι w} : Set (TopCat.of X)) ⊆ (range ι : Set (TopCat.of X)) :=
    singleton_subset_iff.2 (mem_range_self w)
  let i := TopPair.ofSubsetMap (B := ((range ι)ᶜ : Set (TopCat.of X)))
    (B' := ({ι w}ᶜ : Set (TopCat.of X))) (𝟙 (TopCat.of X)) (compl_subset_compl.2 hr)
  -- The chain `a` represents the image of the fundamental class in the local homology at `ι w`.
  have ha' := ha.map i
  have hid : NormalizedCubicalChain.map ℤ (TopPair.Hom.fst i).hom 0 a = a := by
    rw [show TopPair.Hom.fst i = 𝟙 (TopCat.of X) from TopPair.ofSubsetMap_fst _ _]
    exact LinearMap.congr_fun (NormalizedCubicalChain.map_id ℤ 0) a
  rw [hid] at ha'
  -- The point cube at `ι w` represents the class of the point.
  have hν := isCubicalRepresentative_ofCube_point ℤ {ι w} (ι w)
  -- Read in singular homology, the image of the fundamental class is `s w` times that class.
  have hμs : (TopPair.singularCubicalHomologyIso ℤ _ 0).inv
      (HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap ℤ i) 0
        ((ofUnits hF s).cubicalFundamentalClassRel hF hι hιg hg)) =
      (s w : ℤ) • localHomologyPointClass (ModuleCat.of ℤ ℤ) {ι w} (ι w : TopCat.of X) 1 := by
    rw [← ModuleCat.comp_apply, TopPair.singularCubicalHomologyIso_inv_naturality,
      ModuleCat.comp_apply, singularCubicalHomologyIso_inv_cubicalFundamentalClassRel]
    have h := localHomologyRestriction_uliftInt_fundamentalClassRel_ofUnits hF s hι hιg hg w
    rw [localHomologyRestriction_def] at h
    exact h
  have heq : HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap ℤ i) 0
      ((ofUnits hF s).cubicalFundamentalClassRel hF hι hιg hg) =
      (s w : ℤ) • (TopPair.singularCubicalHomologyIso ℤ _ 0).hom
        (localHomologyPointClass (ModuleCat.of ℤ ℤ) {ι w} (ι w : TopCat.of X) 1) :=
    (ConcreteCategory.bijective_of_isIso (TopPair.singularCubicalHomologyIso ℤ _ 0).inv).1
      (by rw [hμs, map_zsmul, Iso.hom_inv_id_apply])
  have hpt : zeroEquiv (TopCat.of X) ℤ
      ((s w : ℤ) • ofCube (TopCat.of X) ℤ (SingularCube.point (ι w))) (ι w) = s w := by
    simp
  -- Two representatives of the same class have the same coefficient at `ι w`.
  exact (TopPair.zeroEquiv_apply_eq_of_isCubicalRepresentative ha'
    (heq ▸ hν.zsmul (s w : ℤ))).trans hpt

/-- **The fundamental chains of a signed zero-dimensional space.** Let `ι : N → X` be an open
embedding of a space modelled on a zero-dimensional real normed space `F` into a compact Hausdorff
totally disconnected space `X`, whose complement is the image of a collared map `g`, and orient
`N` by signs `s x = ±1`. A `0`-chain of `X` represents the fundamental class of `X` relative to the
complement of `N`, in normalized cubical homology, exactly when its coefficient at every point
`ι x` is `s x`; its coefficients at the points of the complement are arbitrary. -/
theorem isCubicalRepresentative_cubicalFundamentalClassRel_ofUnits_iff
    (hF : finrank ℝ F = 0) (s : N → ℤˣ) (hι : IsOpenEmbedding ι) (hιg : range ι = (range g)ᶜ)
    (hg : IsCollared g) (a : NormalizedCubicalChain (TopCat.of X) ℤ 0) :
    (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).IsCubicalRepresentative ℤ a
        ((ofUnits hF s).cubicalFundamentalClassRel hF hι hιg hg) ↔
      ∀ w, zeroEquiv (TopCat.of X) ℤ a (ι w) = s w := by
  refine ⟨zeroEquiv_apply_eq_of_isCubicalRepresentative_cubicalFundamentalClassRel hF s hι hιg hg,
    fun ha ↦ ?_⟩
  -- The ambient space of the pair is `X` only up to unfolding; read `b` as a chain of `X`.
  obtain ⟨b, hb⟩ : ∃ b : NormalizedCubicalChain (TopCat.of X) ℤ 0, _ :=
    TopPair.exists_isCubicalRepresentative ℤ (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X)))
      ((ofUnits hF s).cubicalFundamentalClassRel hF hι hιg hg)
  refine hb.of_sub_mem_range ?_
  rw [NormalizedCubicalChain.range_map_eq_supportedIn_range ℤ
    (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).isEmbedding_map.isInducing,
    TopPair.range_ofSubset_map]
  -- The chain `a - b` vanishes on `range ι`.
  refine (NormalizedCubicalChain.mem_supportedIn_zero_iff ℤ).2 fun x hx ↦ ?_
  obtain ⟨w, rfl⟩ := not_not.1 hx
  -- The subtraction `a - b` is that of the chains of the pair's ambient space; read it in `X`.
  change zeroEquiv (TopCat.of X) ℤ (a - b) (ι w) = 0
  rw [map_sub, Finsupp.sub_apply, ha w,
    zeroEquiv_apply_eq_of_isCubicalRepresentative_cubicalFundamentalClassRel hF s hι hιg hg hb w,
    sub_self]

end HomologicalOrientation

end TauCeti
