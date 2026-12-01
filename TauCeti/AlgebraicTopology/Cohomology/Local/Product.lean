/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import TauCeti.AlgebraicTopology.Cohomology.Local.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Local.Cross
public import TauCeti.AlgebraicTopology.Cohomology.Local.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Sphere
import TauCeti.Algebra.Module.Equiv.SpanSingleton

/-!
# Local cohomology of a product at a point

Let `V₁` and `V₂` be finite-dimensional real normed spaces of dimensions `p` and `q`, and `K` a
commutative ring. The local cohomology groups `Hᵖ(V₁, V₁ ∖ {0}; K)`, `H^q(V₂, V₂ ∖ {0}; K)` and
`Hᵖ⁺^q(V₁ × V₂, (V₁ × V₂) ∖ {0}; K)` are copies of `K`. This file proves that the product
`pr₁^* g₁ ⌣ pr₂^* g₂` (`TauCeti.complZeroPairCross`) of generators `g₁` and `g₂` is a generator
(`TauCeti.span_complZeroPairCross_eq_top`), for every commutative ring `K`, and the same for
topological vector spaces linearly homeomorphic to `V₁` and `V₂`, such as the fibres of vector
bundles (`TauCeti.span_complZeroPairCross_eq_top_of_continuousLinearEquiv`). On the fibres of a
direct sum of vector bundles this says that the product of two Thom classes is a Thom class
(`TauCeti.IsThomClass.thomPairCup`).

The proof compares relative with absolute classes on compact spaces.

* At points `x₁ ∈ M₁` and `x₂ ∈ M₂` with charts, a class of local cohomology generates exactly
  when its Kronecker pairing with a generator of local homology is a unit
  (`TauCeti.span_singularCohomology_complSingleton_eq_top_iff`). Suppose that some absolute
  classes `μ₁ ∈ Hₚ(M₁; K)` and `μ₂ ∈ H_q(M₂; K)` map to generators of the local homology at `x₁`
  and `x₂`, as fundamental classes of closed manifolds do. The image of the cross product
  `μ₁ × μ₂` in the local homology of `M₁ × M₂` at `(x₁, x₂)` pairs with `pr₁^* a₁ ⌣ pr₂^* a₂` to
  `⟨a₁, μ₁⟩ ⟨a₂, μ₂⟩`
  (`TopCat.singularKronecker_singularRelativeCupPullback_fst_snd_singularHomologyCross`), a unit
  when `a₁` and `a₂` generate. A linear form on a copy of `K` which takes a unit value at a class
  forces that class to generate, so the product generates
  (`TauCeti.span_singularRelativeCupPullback_fst_snd_eq_top`).
* A space `V` of dimension `p ≥ 1` is an open subset of its one-point compactification, the sphere
  `Sᵖ` (`onePointEquivSphereOfFinrankEq`), whose standard generator of `Hₚ(Sᵖ; K)` is a
  fundamental class (`TauCeti.isFundamentalClass_singularHomologyTopCatSphereGenerator`); in
  dimension `0` the space is a point. Local cohomology is unchanged along open embeddings
  (`TauCeti.isIso_singularCohomologyMap_ofSubsetMap_of_isOpenEmbedding`), and the product of the
  open embeddings `V₁ → M₁` and `V₂ → M₂` carries the product of classes on `M₁ × M₂` to the
  product on `V₁ × V₂`.

## Main results

* `TauCeti.span_singularRelativeCupPullback_fst_snd_eq_top`: at points carrying local fundamental
  classes, the product of generators of local cohomology is a generator.
* `TauCeti.span_complZeroPairCross_eq_top`: the product of generators of the local cohomology of
  `V₁` and `V₂` at the origin is a generator.
* `TauCeti.span_complZeroPairCross_eq_top_of_continuousLinearEquiv`: the same for topological
  vector spaces linearly homeomorphic to `V₁` and `V₂`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 and §10, the cross product of fibre generators in the product formula for
  Thom classes.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2 (cross products and the Kronecker pairing) and Section 3.3 (local orientations).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module Set Topology

universe w

namespace TauCeti

variable {K : Type w} [CommRing K]

section Points

variable {M₁ M₂ : Type w} [TopologicalSpace M₁] [T1Space M₁] [TopologicalSpace M₂] [T1Space M₂]
  {E₁ E₂ : Type w} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]

omit [T1Space M₁] [T1Space M₂] in
/-- A point of `M₁ × M₂` other than `(x₁, x₂)` has a first coordinate other than `x₁` or a second
coordinate other than `x₂`. -/
theorem compl_singleton_prod_subset (x₁ : M₁) (x₂ : M₂) :
    ({(x₁, x₂)}ᶜ : Set ↑(TopCat.of M₁ ⊗ TopCat.of M₂)) ⊆
      CartesianMonoidalCategory.fst (TopCat.of M₁) (TopCat.of M₂) ⁻¹' {x₁}ᶜ ∪
        CartesianMonoidalCategory.snd (TopCat.of M₁) (TopCat.of M₂) ⁻¹' {x₂}ᶜ := by
  intro z hz
  by_contra hc
  simp only [mem_union, mem_preimage, mem_compl_singleton_iff, not_or, not_not] at hc
  exact hz (Prod.ext hc.1 hc.2)

/-- **The product of generators of local cohomology at points carrying local fundamental classes
is a generator.** Let `x₁ ∈ M₁` and `x₂ ∈ M₂` be points of `T₁` spaces with charts to real normed
spaces `E₁` and `E₂` of dimensions `p` and `q`, and let `μ₁ ∈ Hₚ(M₁; K)` and `μ₂ ∈ H_q(M₂; K)` map
to generators of the local homology `Hₚ(M₁, M₁ ∖ {x₁}; K)` and `H_q(M₂, M₂ ∖ {x₂}; K)`, as
fundamental classes of closed manifolds do. Then for generators `a₁` of
`Hᵖ(M₁, M₁ ∖ {x₁}; K)` and `a₂` of `H^q(M₂, M₂ ∖ {x₂}; K)`, the relative cup product
`pr₁^* a₁ ⌣ pr₂^* a₂` generates `Hᵖ⁺^q(M₁ × M₂, M₁ × M₂ ∖ {(x₁, x₂)}; K)`. -/
theorem span_singularRelativeCupPullback_fst_snd_eq_top (φ₁ : OpenPartialHomeomorph M₁ E₁)
    (φ₂ : OpenPartialHomeomorph M₂ E₂) {x₁ : M₁} {x₂ : M₂} (hx₁ : x₁ ∈ φ₁.source)
    (hx₂ : x₂ ∈ φ₂.source)
    (μ₁ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) (finrank ℝ E₁)).obj
      (ModuleCat.of K K)).obj (TopCat.of M₁))
    (μ₂ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) (finrank ℝ E₂)).obj
      (ModuleCat.of K K)).obj (TopCat.of M₂))
    (hμ₁ : Submodule.span K {((TopPair.ofSubset ({x₁}ᶜ : Set (TopCat.of M₁))).singularHomologyπ
      (ModuleCat.of K K) (finrank ℝ E₁) μ₁)} = ⊤)
    (hμ₂ : Submodule.span K {((TopPair.ofSubset ({x₂}ᶜ : Set (TopCat.of M₂))).singularHomologyπ
      (ModuleCat.of K K) (finrank ℝ E₂) μ₂)} = ⊤)
    {a₁ : (TopPair.ofSubset ({x₁}ᶜ : Set (TopCat.of M₁))).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) (finrank ℝ E₁)}
    {a₂ : (TopPair.ofSubset ({x₂}ᶜ : Set (TopCat.of M₂))).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) (finrank ℝ E₂)}
    (ha₁ : Submodule.span K {a₁} = ⊤) (ha₂ : Submodule.span K {a₂} = ⊤) :
    Submodule.span K {(TopCat.singularRelativeCupPullback K (λ_ (𝟙_ (ModuleCat.{w} K))).inv
      (λ_ (𝟙_ (ModuleCat.{w} K))).hom (CartesianMonoidalCategory.fst (TopCat.of M₁) (TopCat.of M₂))
      (CartesianMonoidalCategory.snd (TopCat.of M₁) (TopCat.of M₂)) isOpen_compl_singleton
      isOpen_compl_singleton (compl_singleton_prod_subset x₁ x₂) _ _ _ Module.finrank_prod.symm
      a₁ a₂)} = ⊤ := by
  -- Evaluation on the image `w` of `μ₁ × μ₂` in local homology is a linear form, which takes the
  -- value `⟨a₁, μ₁⟩ ⟨a₂, μ₂⟩` on the product, a unit of `K`.
  let P := TopPair.ofSubset ({(x₁, x₂)}ᶜ : Set ↑(TopCat.of M₁ ⊗ TopCat.of M₂))
  let w := P.singularHomologyπ (𝟙_ (ModuleCat.{w} K)) (finrank ℝ (E₁ × E₂))
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) _).map
      (λ_ (𝟙_ (ModuleCat.{w} K))).hom).app _
      (TopCat.singularHomologyCross _ _ (𝟙_ (ModuleCat.{w} K)) (𝟙_ (ModuleCat.{w} K)) _ _ _
        Module.finrank_prod.symm (μ₁ ⊗ₜ μ₂)))
  let ev : P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ (E₁ × E₂)) →ₗ[K]
      K :=
    { toFun := fun c ↦ (P.singularKronecker K (finrank ℝ (E₁ × E₂)) c).hom w
      map_add' := fun c d ↦ by simp
      map_smul' := fun r c ↦ by simp }
  refine LinearMap.span_singleton_eq_top_of_span_singleton_apply_eq_top ev
    (singularCohomologyComplSingletonFinrankEquivSelf (ModuleCat.of K K) (φ₁.prod φ₂)
      (x := (x₁, x₂)) ⟨hx₁, hx₂⟩) (LinearEquiv.refl K K) ?_
  have hev : ev (TopCat.singularRelativeCupPullback K (λ_ (𝟙_ (ModuleCat.{w} K))).inv
      (λ_ (𝟙_ (ModuleCat.{w} K))).hom (CartesianMonoidalCategory.fst (TopCat.of M₁) (TopCat.of M₂))
      (CartesianMonoidalCategory.snd (TopCat.of M₁) (TopCat.of M₂)) isOpen_compl_singleton
      isOpen_compl_singleton (compl_singleton_prod_subset x₁ x₂) _ _ _ Module.finrank_prod.symm
      a₁ a₂) = _ :=
    TopCat.singularKronecker_singularRelativeCupPullback_fst_snd_singularHomologyCross _ _ _ _ _ _
      _ _ μ₁ μ₂
  rw [hev, Ideal.span_singleton_eq_top]
  exact ((span_singularCohomology_complSingleton_eq_top_iff φ₁ hx₁ hμ₁).1 ha₁).mul
    ((span_singularCohomology_complSingleton_eq_top_iff φ₂ hx₂ hμ₂).1 ha₂)

end Points

section VectorSpace

/-- A finite-dimensional real normed space `V` embeds openly into a `T₁` space with a class of
homology in degree `dim V` mapping to a generator of the local homology at the image of `0`: the
space `V` itself, a point, in dimension `0`, and otherwise its one-point compactification, the
sphere of dimension `dim V`, with its fundamental class. -/
private theorem exists_isOpenEmbedding_span_singularHomologyπ_eq_top (V : Type w)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ (M : Type w) (_ : TopologicalSpace M) (_ : T1Space M) (e : C(V, M)), IsOpenEmbedding e ∧
      ∃ μ, Submodule.span K {((TopPair.ofSubset ({e 0}ᶜ : Set (TopCat.of M))).singularHomologyπ
        (ModuleCat.of K K) (finrank ℝ V) μ)} = ⊤ := by
  rcases eq_or_ne (finrank ℝ V) 0 with h | h
  · -- In dimension `0` the map to relative homology is onto in degree `0`.
    refine ⟨V, inferInstance, inferInstance, ContinuousMap.id V, .id, ?_⟩
    obtain ⟨z, hz⟩ := exists_span_singularHomology_complSingleton_eq_top (k := K)
      (OpenPartialHomeomorph.refl V) (mem_univ (0 : V)) rfl
    have : Epi ((TopPair.ofSubset ({(0 : V)}ᶜ : Set (TopCat.of V))).singularHomologyπ
        (ModuleCat.of K K) (finrank ℝ V)) := by
      rw [h]
      infer_instance
    obtain ⟨μ, hμ⟩ := (ModuleCat.epi_iff_surjective _).1 this z
    exact ⟨μ, hμ.symm ▸ hz⟩
  · -- Otherwise `V` is the complement of a point in its one-point compactification, a sphere.
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_one_of_ne_zero h
    let s := onePointEquivSphereOfFinrankEq (V := V) (ι := Fin (d + 1 + 1)) (by simp [hd])
    let e : C(V, TopCat.sphere.{w} (d + 1)) :=
      ⟨Homeomorph.ulift.symm ∘ s ∘ (↑), Homeomorph.ulift.symm.continuous.comp
        (s.continuous.comp OnePoint.continuous_coe)⟩
    refine ⟨TopCat.sphere.{w} (d + 1), inferInstance, inferInstance, e,
      Homeomorph.ulift.symm.isOpenEmbedding.comp
        (s.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe), ?_⟩
    rw [hd]
    refine ⟨singularHomologyTopCatSphereGenerator K d, ?_⟩
    -- The map to local homology is the map to the homology of the pair `(Sᵈ⁺¹, Sᵈ⁺¹ ∖ {e 0})`.
    exact (singularHomologyToLocalHomology_eq_singularHomologyπ (ModuleCat.of K K) (e 0)
      (singularHomologyTopCatSphereGenerator K d)) ▸
        (isFundamentalClass_iff _).1 (isFundamentalClass_singularHomologyTopCatSphereGenerator K d)
          (e 0)

variable {V₁ V₂ : Type w} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]

/-- Pulling back along an open embedding `e : X → Y` into a `T₁` space is a linear isomorphism of
local cohomology `Hⁿ(Y, Y ∖ {e x}; K) ≃ Hⁿ(X, X ∖ {x}; K)`, by excision. -/
private def singularCohomologyLinearEquivOfIsOpenEmbedding {X Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] [T1Space Y] {e : C(X, Y)} (he : IsOpenEmbedding e) (x : X) (n : ℕ) :
    (TopPair.ofSubset ({e x}ᶜ : Set (TopCat.of Y))).singularCohomology (ModuleCat.of K K) K
        (ModuleCat.of K K) n ≃ₗ[K]
      (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of X))).singularCohomology (ModuleCat.of K K) K
        (ModuleCat.of K K) n :=
  have := isIso_singularCohomologyMap_ofSubsetMap_of_isOpenEmbedding (R := ModuleCat.of K K)
    (k := K) (M := ModuleCat.of K K) e he
    (by rw [← image_singleton, he.injective.preimage_image]) isClosed_singleton
    (singleton_subset_iff.2 (mem_range_self x)) n
  (asIso (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
    (TopPair.ofSubsetMap (X := TopCat.of X) (Y := TopCat.of Y) (B := {x}ᶜ) (B' := {e x}ᶜ)
      (TopCat.ofHom e) fun _ hy h ↦ hy (he.injective h)) n)).toLinearEquiv

/-- The linear isomorphism `singularCohomologyLinearEquivOfIsOpenEmbedding` is the pull-back
along `e`. -/
private theorem singularCohomologyLinearEquivOfIsOpenEmbedding_apply {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y] {e : C(X, Y)} (he : IsOpenEmbedding e)
    (x : X) (n : ℕ)
    (c : (TopPair.ofSubset ({e x}ᶜ : Set (TopCat.of Y))).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) n) :
    singularCohomologyLinearEquivOfIsOpenEmbedding he x n c =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (X := TopCat.of X) (Y := TopCat.of Y)
        (B := {x}ᶜ) (B' := {e x}ᶜ) (TopCat.ofHom e) fun _ hy h ↦ hy (he.injective h)) n c :=
  (rfl)

omit [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] in
/-- For injective continuous maps `e₁ : V₁ → M₁` and `e₂ : V₂ → M₂`, the product of the
pull-backs `e₁^* a₁` and `e₂^* a₂` of local cohomology classes at `e₁ 0` and `e₂ 0` is the
pull-back along `e₁ × e₂` of the product of `a₁` and `a₂` at `(e₁ 0, e₂ 0)`. -/
private theorem complZeroPairCross_singularCohomologyMap_ofSubsetMap {M₁ M₂ : Type w}
    [TopologicalSpace M₁] [T1Space M₁] [TopologicalSpace M₂] [T1Space M₂] {e₁ : C(V₁, M₁)}
    {e₂ : C(V₂, M₂)} (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂) {p q n : ℕ}
    (h : p + q = n)
    (a₁ : (TopPair.ofSubset ({e₁ 0}ᶜ : Set (TopCat.of M₁))).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) p)
    (a₂ : (TopPair.ofSubset ({e₂ 0}ᶜ : Set (TopCat.of M₂))).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) q) :
    complZeroPairCross K V₁ V₂ (λ_ (𝟙_ (ModuleCat.{w} K))).inv (λ_ (𝟙_ (ModuleCat.{w} K))).hom
        p q n h
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (X := TopCat.of V₁)
          (Y := TopCat.of M₁) (B := {0}ᶜ) (B' := {e₁ 0}ᶜ) (TopCat.ofHom e₁)
          fun _ hy h ↦ hy (he₁ h)) p a₁)
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (X := TopCat.of V₂)
          (Y := TopCat.of M₂) (B := {0}ᶜ) (B' := {e₂ 0}ᶜ) (TopCat.ofHom e₂)
          fun _ hy h ↦ hy (he₂ h)) q a₂) =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (X := TopCat.of (V₁ × V₂))
          (Y := TopCat.of (M₁ × M₂)) (B := {0}ᶜ) (B' := {e₁.prodMap e₂ 0}ᶜ)
          (TopCat.ofHom (e₁.prodMap e₂)) fun _ hy h ↦ hy ((he₁.prodMap he₂) h)) n
        (TopCat.singularRelativeCupPullback K (λ_ (𝟙_ (ModuleCat.{w} K))).inv
          (λ_ (𝟙_ (ModuleCat.{w} K))).hom
          (CartesianMonoidalCategory.fst (TopCat.of M₁) (TopCat.of M₂))
          (CartesianMonoidalCategory.snd (TopCat.of M₁) (TopCat.of M₂)) isOpen_compl_singleton
          isOpen_compl_singleton (compl_singleton_prod_subset (e₁ 0) (e₂ 0)) p q n h a₁ a₂) := by
  have hZ (z : V₁ × V₂) (hz : z ≠ 0) : e₁ z.1 ≠ e₁ 0 ∨ e₂ z.2 ≠ e₂ 0 := by
    rcases compl_zero_prod_subset V₁ V₂ hz with h | h
    exacts [Or.inl (he₁.ne h), Or.inr (he₂.ne h)]
  rw [complZeroPairCross_def]
  refine (TopCat.singularRelativeCupPullback_singularCohomologyMap K _ _ _ _ _ _
    isOpen_compl_singleton isOpen_compl_singleton isOpen_compl_singleton isOpen_compl_singleton
    _ _ _ ?hZ₁ _ _ _ _ a₁ a₂).trans ?_
  case hZ₁ => exact fun z hz ↦ hZ z hz
  refine Eq.trans ?_ (TopCat.singularCohomologyMap_singularRelativeCupPullback K _ _ _ _ _ _ _
    _ _ ?hZ₂ _ _ _ _ a₁ a₂).symm
  case hZ₂ => exact fun z hz ↦ hZ z hz
  -- Both pairs of maps are `(z₁, z₂) ↦ e₁ z₁` and `(z₁, z₂) ↦ e₂ z₂`.
  have h₁ : TopCat.ofHom (ContinuousMap.fst : C(V₁ × V₂, V₁)) ≫ TopCat.ofHom e₁ =
      TopCat.ofHom (e₁.prodMap e₂) ≫ CartesianMonoidalCategory.fst (TopCat.of M₁) (TopCat.of M₂) :=
    TopCat.ext fun _ ↦ rfl
  have h₂ : TopCat.ofHom (ContinuousMap.snd : C(V₁ × V₂, V₂)) ≫ TopCat.ofHom e₂ =
      TopCat.ofHom (e₁.prodMap e₂) ≫ CartesianMonoidalCategory.snd (TopCat.of M₁) (TopCat.of M₂) :=
    TopCat.ext fun _ ↦ rfl
  simp only [h₁, h₂]

/-- **The product of generators of local cohomology at the origin is a generator.** For
finite-dimensional real normed spaces `V₁` and `V₂` of dimensions `p` and `q` and generators `g₁` of
`Hᵖ(V₁, V₁ ∖ {0}; K) ≅ K` and `g₂` of `H^q(V₂, V₂ ∖ {0}; K) ≅ K`, the product
`pr₁^* g₁ ⌣ pr₂^* g₂` (`TauCeti.complZeroPairCross`) generates
`Hᵖ⁺^q(V₁ × V₂, (V₁ × V₂) ∖ {0}; K) ≅ K`, for every commutative ring `K`. -/
theorem span_complZeroPairCross_eq_top
    {g₁ : (TopPair.ofSubset (X := TopCat.of V₁) ({0}ᶜ : Set V₁)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ V₁)}
    {g₂ : (TopPair.ofSubset (X := TopCat.of V₂) ({0}ᶜ : Set V₂)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ V₂)}
    (hg₁ : Submodule.span K {g₁} = ⊤) (hg₂ : Submodule.span K {g₂} = ⊤) :
    Submodule.span K {(complZeroPairCross K V₁ V₂ (λ_ (𝟙_ (ModuleCat.{w} K))).inv
      (λ_ (𝟙_ (ModuleCat.{w} K))).hom _ _ _ Module.finrank_prod.symm g₁ g₂)} = ⊤ := by
  obtain ⟨M₁, _, _, e₁, he₁, μ₁, hμ₁⟩ :=
    exists_isOpenEmbedding_span_singularHomologyπ_eq_top (K := K) V₁
  obtain ⟨M₂, _, _, e₂, he₂, μ₂, hμ₂⟩ :=
    exists_isOpenEmbedding_span_singularHomologyπ_eq_top (K := K) V₂
  -- Pulling back along `e₁` and `e₂` is bijective, so `gᵢ = eᵢ^* ĝᵢ` for generators `ĝᵢ`.
  let f₁ := singularCohomologyLinearEquivOfIsOpenEmbedding (K := K) he₁ 0 (finrank ℝ V₁)
  let f₂ := singularCohomologyLinearEquivOfIsOpenEmbedding (K := K) he₂ 0 (finrank ℝ V₂)
  obtain ⟨ĝ₁, rfl⟩ := f₁.surjective g₁
  obtain ⟨ĝ₂, rfl⟩ := f₂.surjective g₂
  -- Read in the charts `eᵢ⁻¹` of `Mᵢ`, the product of `ĝ₁` and `ĝ₂` generates.
  have : Nonempty V₁ := ⟨0⟩
  have : Nonempty V₂ := ⟨0⟩
  have hA := span_singularRelativeCupPullback_fst_snd_eq_top (he₁.toOpenPartialHomeomorph e₁).symm
    (he₂.toOpenPartialHomeomorph e₂).symm (x₁ := e₁ 0) (x₂ := e₂ 0) (by simp) (by simp) μ₁ μ₂ hμ₁
    hμ₂ (f₁.span_singleton_apply_eq_top_iff.1 hg₁) (f₂.span_singleton_apply_eq_top_iff.1 hg₂)
  -- Its pull-back along the open embedding `e₁ × e₂` is the product of `g₁` and `g₂`.
  have hj : IsOpenEmbedding (e₁.prodMap e₂) := he₁.prodMap he₂
  have key := complZeroPairCross_singularCohomologyMap_ofSubsetMap (K := K) he₁.injective
    he₂.injective Module.finrank_prod.symm ĝ₁ ĝ₂
  rw [← singularCohomologyLinearEquivOfIsOpenEmbedding_apply he₁,
    ← singularCohomologyLinearEquivOfIsOpenEmbedding_apply he₂] at key
  rw [key]
  -- The isomorphism `singularCohomologyLinearEquivOfIsOpenEmbedding hj 0` is the pull-back along
  -- `e₁ × e₂` (`singularCohomologyLinearEquivOfIsOpenEmbedding_apply`), whose target pair is that
  -- of `M₁ × M₂` at `(e₁ 0, e₂ 0)`.
  exact (singularCohomologyLinearEquivOfIsOpenEmbedding hj 0 _).span_singleton_apply_eq_top_iff.2 hA

/-- **The product of generators of local cohomology at the origin is a generator**, for topological
vector spaces `W₁` and `W₂` with continuous linear equivalences `f₁ : W₁ ≃L[ℝ] V₁` and
`f₂ : W₂ ≃L[ℝ] V₂` to finite-dimensional real normed spaces, such as the fibres of real vector
bundles with model fibres `V₁` and `V₂`: for generators `g₁` of `Hᵖ(W₁, W₁ ∖ {0}; K)` and `g₂` of
`H^q(W₂, W₂ ∖ {0}; K)`, `p = dim V₁` and `q = dim V₂`, the product `pr₁^* g₁ ⌣ pr₂^* g₂`
generates `Hᵖ⁺^q(W₁ × W₂, (W₁ × W₂) ∖ {0}; K)`. -/
theorem span_complZeroPairCross_eq_top_of_continuousLinearEquiv {W₁ W₂ : Type w}
    [TopologicalSpace W₁] [AddCommMonoid W₁] [Module ℝ W₁] [T1Space W₁] [TopologicalSpace W₂]
    [AddCommMonoid W₂] [Module ℝ W₂] [T1Space W₂] (f₁ : W₁ ≃L[ℝ] V₁) (f₂ : W₂ ≃L[ℝ] V₂)
    {g₁ : (TopPair.ofSubset (X := TopCat.of W₁) ({0}ᶜ : Set W₁)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ V₁)}
    {g₂ : (TopPair.ofSubset (X := TopCat.of W₂) ({0}ᶜ : Set W₂)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ V₂)}
    (hg₁ : Submodule.span K {g₁} = ⊤) (hg₂ : Submodule.span K {g₂} = ⊤) :
    Submodule.span K {(complZeroPairCross K W₁ W₂ (λ_ (𝟙_ (ModuleCat.{w} K))).inv
      (λ_ (𝟙_ (ModuleCat.{w} K))).hom _ _ _ Module.finrank_prod.symm g₁ g₂)} = ⊤ := by
  -- Read `g₁` and `g₂` as pull-backs along `f₁` and `f₂`, isomorphisms on local cohomology.
  let ι₁ := (TopPair.singularCohomologyMapIso (R := ModuleCat.of K K) (k := K)
    (M := ModuleCat.of K K) f₁.complZeroPairIso (finrank ℝ V₁)).toLinearEquiv
  let ι₂ := (TopPair.singularCohomologyMapIso (R := ModuleCat.of K K) (k := K)
    (M := ModuleCat.of K K) f₂.complZeroPairIso (finrank ℝ V₂)).toLinearEquiv
  let ι := (TopPair.singularCohomologyMapIso (R := ModuleCat.of K K) (k := K)
    (M := ModuleCat.of K K) (f₁.prodCongr f₂).complZeroPairIso (finrank ℝ (V₁ × V₂))).toLinearEquiv
  obtain ⟨h₁, rfl⟩ := ι₁.surjective g₁
  obtain ⟨h₂, rfl⟩ := ι₂.surjective g₂
  rw [ι₁.span_singleton_apply_eq_top_iff] at hg₁
  rw [ι₂.span_singleton_apply_eq_top_iff] at hg₂
  -- The product of the pull-backs is the pull-back of the product along `f₁ × f₂`.
  simp only [ι₁, ι₂, Iso.toLinearEquiv_apply, TopPair.singularCohomologyMapIso_hom]
  rw [complZeroPairCross_singularCohomologyMap_complZeroPairIso_hom]
  have := ι.span_singleton_apply_eq_top_iff.2 (span_complZeroPairCross_eq_top hg₁ hg₂)
  simp only [ι, Iso.toLinearEquiv_apply, TopPair.singularCohomologyMapIso_hom] at this
  exact this

end VectorSpace

end TauCeti
