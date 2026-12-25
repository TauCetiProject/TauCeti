/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import TauCeti.Topology.Category.TopPair.ContinuousLinearEquiv
public import TauCeti.AlgebraicTopology.Singular.ProdThomPair

/-!
# The cross product of local classes at the origin

For spaces `V₁` and `V₂` with a zero and closed points, such as finite-dimensional real vector
spaces, a vector of `V₁ × V₂` is nonzero only if one of its components is, so the pair
`(V₁ × V₂, (V₁ × V₂) ∖ {0})` receives the relative cup product
(`TopCat.singularRelativeCupPullback`) of classes pulled back along the two projections:

`Hᵖ(V₁, V₁ ∖ {0}) × H^q(V₂, V₂ ∖ {0}) ⟶ Hᵖ⁺^q(V₁ × V₂, (V₁ × V₂) ∖ {0})`

(`TauCeti.complZeroPairCross`). Pulling the second class back to the Thom pair
`(V₁ × V₂, V₁ × (V₂ ∖ {0}))` of the product bundle instead, along `TauCeti.prodThomPairSnd`, gives
the same product (`TauCeti.singularRelativeCupPullback_fst_prodThomPairSnd`). The product is
natural under products of continuous linear equivalences
(`TauCeti.complZeroPairCross_singularCohomologyMap_complZeroPairIso_hom`) and along injective
continuous maps (`TauCeti.complZeroPairCross_singularCohomologyMap_ofSubsetMap`). On fibres of
vector bundles it is the fibre value of the product of Thom pair classes. For finite-dimensional
real vector spaces and coefficients in a commutative ring, it carries generators to a generator
(`TauCeti.span_complZeroPairCross_eq_top`, in
`TauCeti.AlgebraicTopology.Cohomology.Local.Product`).

## Main definitions

* `TauCeti.complZeroPairCross`: the product of classes of the pairs `(V₁, V₁ ∖ {0})` and
  `(V₂, V₂ ∖ {0})`, a class of `(V₁ × V₂, (V₁ × V₂) ∖ {0})`.

## Main results

* `TauCeti.compl_singleton_prod_subset` and `TauCeti.compl_zero_prod_subset`: a point of a product
  other than `(x₁, x₂)`, or a nonzero vector of `V₁ × V₂`, differs in some coordinate.
* `TauCeti.complZeroPairCross_singularCohomologyMap_complZeroPairIso_hom`: naturality of the
  product under products of continuous linear equivalences.
* `TauCeti.complZeroPairCross_singularCohomologyMap_ofSubsetMap`: naturality of the product along
  injective continuous maps into spaces with closed points.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.2 (relative cross products).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set

universe w v u

namespace TauCeti

/-- A point of `M₁ × M₂` other than `(x₁, x₂)` has a first coordinate other than `x₁` or a second
coordinate other than `x₂`. -/
theorem compl_singleton_prod_subset {M₁ M₂ : Type w} [TopologicalSpace M₁] [TopologicalSpace M₂]
    (x₁ : M₁) (x₂ : M₂) :
    ({(x₁, x₂)}ᶜ : Set ↑(TopCat.of M₁ ⊗ TopCat.of M₂)) ⊆
      CartesianMonoidalCategory.fst (TopCat.of M₁) (TopCat.of M₂) ⁻¹' {x₁}ᶜ ∪
        CartesianMonoidalCategory.snd (TopCat.of M₁) (TopCat.of M₂) ⁻¹' {x₂}ᶜ := by
  intro z hz
  by_contra hc
  simp only [mem_union, mem_preimage, mem_compl_singleton_iff, not_or, not_not] at hc
  exact hz (Prod.ext hc.1 hc.2)

/-- If a vector of a product of two spaces with zero is nonzero, then one of its components is
nonzero. -/
theorem compl_zero_prod_subset (V₁ V₂ : Type w) [TopologicalSpace V₁] [TopologicalSpace V₂]
    [Zero V₁] [Zero V₂] :
    ({0}ᶜ : Set (TopCat.of (V₁ × V₂))) ⊆
      (TopCat.ofHom (ContinuousMap.fst : C(V₁ × V₂, V₁))) ⁻¹' {0}ᶜ ∪
        (TopCat.ofHom (ContinuousMap.snd : C(V₁ × V₂, V₂))) ⁻¹' {0}ᶜ :=
  compl_singleton_prod_subset (0 : V₁) (0 : V₂)

section ComplZeroPairCross

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {R S T M N L : C} (k : Type*) [CommRing k] [Linear k C]
  [MonoidalLinear k C]

/-- **The product of classes of the pairs `(V, V ∖ {0})`.** For spaces `V₁` and `V₂` with a zero
and closed points, such as finite-dimensional real vector spaces, this is the pairing
`Hᵖ(V₁, V₁ ∖ {0}; R, M) × H^q(V₂, V₂ ∖ {0}; S, N) ⟶ Hⁿ(V₁ × V₂, (V₁ × V₂) ∖ {0}; T, L)`,
`p + q = n`, sending `(g₁, g₂)` to the relative cup product of their pull-backs along the two
projections (`TopCat.singularRelativeCupPullback`). -/
def complZeroPairCross (V₁ V₂ : Type w) [TopologicalSpace V₁] [Zero V₁] [T1Space V₁]
    [TopologicalSpace V₂] [Zero V₂] [T1Space V₂] (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L)
    (p q n : ℕ) (h : p + q = n) :
    (TopPair.ofSubset (X := TopCat.of V₁) ({0}ᶜ : Set V₁)).singularCohomology R k M p →ₗ[k]
      (TopPair.ofSubset (X := TopCat.of V₂) ({0}ᶜ : Set V₂)).singularCohomology S k N q →ₗ[k]
        (TopPair.ofSubset (X := TopCat.of (V₁ × V₂)) ({0}ᶜ : Set (V₁ × V₂))).singularCohomology T
          k L n :=
  TopCat.singularRelativeCupPullback k u μ (TopCat.ofHom (ContinuousMap.fst : C(V₁ × V₂, V₁)))
    (TopCat.ofHom (ContinuousMap.snd : C(V₁ × V₂, V₂))) isOpen_compl_singleton
    isOpen_compl_singleton (compl_zero_prod_subset V₁ V₂) p q n h

theorem complZeroPairCross_def (V₁ V₂ : Type w) [TopologicalSpace V₁] [Zero V₁] [T1Space V₁]
    [TopologicalSpace V₂] [Zero V₂] [T1Space V₂] (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L)
    (p q n : ℕ) (h : p + q = n) :
    complZeroPairCross k V₁ V₂ u μ p q n h =
      TopCat.singularRelativeCupPullback k u μ (TopCat.ofHom (ContinuousMap.fst : C(V₁ × V₂, V₁)))
        (TopCat.ofHom (ContinuousMap.snd : C(V₁ × V₂, V₂))) isOpen_compl_singleton
        isOpen_compl_singleton (compl_zero_prod_subset V₁ V₂) p q n h :=
  (rfl)

/-- The product of `a ∈ Hᵖ(V₁, V₁ ∖ {0})` with `g ∈ H^q(V₂, V₂ ∖ {0})` is the relative cup product
of the pull-back of `a` along the first projection with the pull-back of `g` to the Thom pair
`(V₁ × V₂, V₁ × (V₂ ∖ {0}))` of the product bundle (`TauCeti.prodThomPairSnd`). -/
theorem singularRelativeCupPullback_fst_prodThomPairSnd (V₁ V₂ : Type w) [TopologicalSpace V₁]
    [Zero V₁] [T1Space V₁] [TopologicalSpace V₂] [Zero V₂] [T1Space V₂] (u : T ⟶ R ⊗ S)
    (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset (X := TopCat.of V₁) ({0}ᶜ : Set V₁)).singularCohomology R k M p)
    (g : (TopPair.ofSubset (X := TopCat.of V₂) ({0}ᶜ : Set V₂)).singularCohomology S k N q) :
    TopCat.singularRelativeCupPullback k u μ (TopCat.ofHom (ContinuousMap.fst : C(V₁ × V₂, V₁)))
        (𝟙 (TopCat.of (V₁ × V₂))) (A₂ := {z | z.2 ≠ 0}) isOpen_compl_singleton
        (isOpen_compl_singleton.preimage continuous_snd) (compl_zero_prod_subset V₁ V₂) p q n h a
        (TopPair.singularCohomologyMap (prodThomPairSnd V₁ V₂) q g) =
      complZeroPairCross k V₁ V₂ u μ p q n h a g := by
  have hsndm : MapsTo (TopCat.ofHom (ContinuousMap.snd : C(V₁ × V₂, V₂)))
      {z : V₁ × V₂ | z.2 ≠ 0} ({0}ᶜ : Set V₂) := fun _ hz ↦ hz
  have hsnd : prodThomPairSnd V₁ V₂ = TopPair.ofSubsetMap
      (TopCat.ofHom (ContinuousMap.snd : C(V₁ × V₂, V₂))) hsndm :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ by
      rw [prodThomPairSnd_fst_apply, TopPair.ofSubsetMap_fst_apply]
      rfl)
  have hid : MapsTo (𝟙 (TopCat.of V₁)) ({0}ᶜ : Set V₁) ({0}ᶜ) := fun _ h ↦ h
  have e : TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of V₁)) hid) p a = a := by
    rw [TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id]
    rfl
  conv_lhs => rw [← e, hsnd]
  rw [TopCat.singularRelativeCupPullback_singularCohomologyMap k
    (f₁ := TopCat.ofHom (ContinuousMap.fst : C(V₁ × V₂, V₁))) (f₂ := 𝟙 (TopCat.of (V₁ × V₂)))
    (g₁ := 𝟙 (TopCat.of V₁)) (g₂ := TopCat.ofHom (ContinuousMap.snd : C(V₁ × V₂, V₂)))
    (A₂' := {z | z.2 ≠ 0}) (hA₁ := isOpen_compl_singleton) (hA₂ := isOpen_compl_singleton)
    (hA₂' := isOpen_compl_singleton.preimage continuous_snd) (hg₁ := hid) (hg₂ := hsndm)
    (hZ := compl_zero_prod_subset V₁ V₂) (hZ' := compl_zero_prod_subset V₁ V₂)]
  rw [complZeroPairCross_def]
  -- The two sides differ by `pr₁ ≫ 𝟙 = pr₁` in the first map of the cross product.
  rfl

end ComplZeroPairCross

section LinearEquiv

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {R S T M N L : C} (k : Type*) [CommRing k] [Linear k C]
  [MonoidalLinear k C]
  {𝕜 : Type*} [Semiring 𝕜] {V₁ V₂ W₁ W₂ : Type w}
  [TopologicalSpace V₁] [AddCommMonoid V₁] [Module 𝕜 V₁]
  [TopologicalSpace V₂] [AddCommMonoid V₂] [Module 𝕜 V₂]
  [TopologicalSpace W₁] [AddCommMonoid W₁] [Module 𝕜 W₁]
  [TopologicalSpace W₂] [AddCommMonoid W₂] [Module 𝕜 W₂]
  [T1Space V₁] [T1Space V₂] [T1Space W₁] [T1Space W₂]

/-- **Naturality of the product of local classes under product equivalences.** For continuous
linear equivalences `f₁ : V₁ ≃L W₁` and `f₂ : V₂ ≃L W₂`, the product, for `V₁ × V₂`, of the
pull-backs along `f₁` and `f₂` of classes `g₁ ∈ Hᵖ(W₁, W₁ ∖ {0})` and `g₂ ∈ H^q(W₂, W₂ ∖ {0})` is
the pull-back along `f₁ × f₂` of their product for `W₁ × W₂`. -/
theorem complZeroPairCross_singularCohomologyMap_complZeroPairIso_hom (u : T ⟶ R ⊗ S)
    (μ : M ⊗ N ⟶ L) (f₁ : V₁ ≃L[𝕜] W₁) (f₂ : V₂ ≃L[𝕜] W₂) (p q n : ℕ) (h : p + q = n)
    (g₁ : (TopPair.ofSubset (X := TopCat.of W₁) ({0}ᶜ : Set W₁)).singularCohomology R k M p)
    (g₂ : (TopPair.ofSubset (X := TopCat.of W₂) ({0}ᶜ : Set W₂)).singularCohomology S k N q) :
    complZeroPairCross k V₁ V₂ u μ p q n h
        (TopPair.singularCohomologyMap f₁.complZeroPairIso.hom p g₁)
        (TopPair.singularCohomologyMap f₂.complZeroPairIso.hom q g₂) =
      TopPair.singularCohomologyMap (f₁.prodCongr f₂).complZeroPairIso.hom n
        (complZeroPairCross k W₁ W₂ u μ p q n h g₁ g₂) := by
  -- A nonzero vector of `V₁ × V₂` has a component with nonzero image.
  have hZ (x : V₁ × V₂) (hx : x ≠ 0) : f₁ x.1 ≠ 0 ∨ f₂ x.2 ≠ 0 := by
    rcases compl_zero_prod_subset V₁ V₂ hx with h | h
    exacts [Or.inl ((map_ne_zero_iff _ f₁.injective).2 h),
      Or.inr ((map_ne_zero_iff _ f₂.injective).2 h)]
  rw [complZeroPairCross_def, complZeroPairCross_def, ContinuousLinearEquiv.complZeroPairIso_hom,
    ContinuousLinearEquiv.complZeroPairIso_hom, ContinuousLinearEquiv.complZeroPairIso_hom]
  refine (TopCat.singularRelativeCupPullback_singularCohomologyMap k u μ _ _ _ _
    isOpen_compl_singleton isOpen_compl_singleton isOpen_compl_singleton isOpen_compl_singleton
    _ _ _ ?hZ₁ p q n h g₁ g₂).trans ?_
  case hZ₁ => exact fun x hx ↦ hZ x hx
  refine Eq.trans ?_ (TopCat.singularCohomologyMap_singularRelativeCupPullback k u μ _ _ _ _ _ _
    _ ?hZ₂ p q n h g₁ g₂).symm
  case hZ₂ => exact fun x hx ↦ hZ x hx
  have h₁ : TopCat.ofHom (ContinuousMap.fst : C(V₁ × V₂, V₁)) ≫
      TopCat.ofHom (ContinuousMap.ofClass (f₁ : V₁ →L[𝕜] W₁)) =
      TopCat.ofHom (ContinuousMap.ofClass
        ((f₁.prodCongr f₂ : (V₁ × V₂) ≃L[𝕜] (W₁ × W₂)) : (V₁ × V₂) →L[𝕜] (W₁ × W₂))) ≫
        TopCat.ofHom (ContinuousMap.fst : C(W₁ × W₂, W₁)) :=
    TopCat.ext fun _ ↦ rfl
  have h₂ : TopCat.ofHom (ContinuousMap.snd : C(V₁ × V₂, V₂)) ≫
      TopCat.ofHom (ContinuousMap.ofClass (f₂ : V₂ →L[𝕜] W₂)) =
      TopCat.ofHom (ContinuousMap.ofClass
        ((f₁.prodCongr f₂ : (V₁ × V₂) ≃L[𝕜] (W₁ × W₂)) : (V₁ × V₂) →L[𝕜] (W₁ × W₂))) ≫
        TopCat.ofHom (ContinuousMap.snd : C(W₁ × W₂, W₂)) :=
    TopCat.ext fun _ ↦ rfl
  simp only [h₁, h₂]

end LinearEquiv

section Injective

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {R S T M N L : C} (k : Type*) [CommRing k] [Linear k C]
  [MonoidalLinear k C] {V₁ V₂ M₁ M₂ : Type w} [TopologicalSpace V₁] [Zero V₁] [T1Space V₁]
  [TopologicalSpace V₂] [Zero V₂] [T1Space V₂] [TopologicalSpace M₁] [T1Space M₁]
  [TopologicalSpace M₂] [T1Space M₂]

/-- **Naturality of the product of local classes along injective maps.** For injective
continuous maps `e₁ : V₁ → M₁` and `e₂ : V₂ → M₂`, the product, for `V₁ × V₂`, of the pull-backs
`e₁^* a₁` and `e₂^* a₂` of classes `a₁ ∈ Hᵖ(M₁, M₁ ∖ {e₁ 0})` and `a₂ ∈ H^q(M₂, M₂ ∖ {e₂ 0})` is
the pull-back along `e₁ × e₂` of the relative cup product `pr₁^* a₁ ⌣ pr₂^* a₂` at
`(e₁ 0, e₂ 0)`. -/
theorem complZeroPairCross_singularCohomologyMap_ofSubsetMap (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L)
    {e₁ : C(V₁, M₁)} {e₂ : C(V₂, M₂)} (he₁ : Function.Injective e₁)
    (he₂ : Function.Injective e₂) {p q n : ℕ} (h : p + q = n)
    (a₁ : (TopPair.ofSubset ({e₁ 0}ᶜ : Set (TopCat.of M₁))).singularCohomology R k M p)
    (a₂ : (TopPair.ofSubset ({e₂ 0}ᶜ : Set (TopCat.of M₂))).singularCohomology S k N q) :
    complZeroPairCross k V₁ V₂ u μ p q n h
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (X := TopCat.of V₁)
          (Y := TopCat.of M₁) (B := {0}ᶜ) (B' := {e₁ 0}ᶜ) (TopCat.ofHom e₁)
          fun _ hy h ↦ hy (he₁ h)) p a₁)
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (X := TopCat.of V₂)
          (Y := TopCat.of M₂) (B := {0}ᶜ) (B' := {e₂ 0}ᶜ) (TopCat.ofHom e₂)
          fun _ hy h ↦ hy (he₂ h)) q a₂) =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (X := TopCat.of (V₁ × V₂))
          (Y := TopCat.of (M₁ × M₂)) (B := {0}ᶜ) (B' := {e₁.prodMap e₂ 0}ᶜ)
          (TopCat.ofHom (e₁.prodMap e₂)) fun _ hy h ↦ hy ((he₁.prodMap he₂) h)) n
        (TopCat.singularRelativeCupPullback k u μ
          (CartesianMonoidalCategory.fst (TopCat.of M₁) (TopCat.of M₂))
          (CartesianMonoidalCategory.snd (TopCat.of M₁) (TopCat.of M₂)) isOpen_compl_singleton
          isOpen_compl_singleton (compl_singleton_prod_subset (e₁ 0) (e₂ 0)) p q n h a₁ a₂) := by
  -- A nonzero vector of `V₁ × V₂` has a component whose image differs from the image of `0`.
  have hZ (z : V₁ × V₂) (hz : z ≠ 0) : e₁ z.1 ≠ e₁ 0 ∨ e₂ z.2 ≠ e₂ 0 := by
    rcases compl_zero_prod_subset V₁ V₂ hz with h | h
    exacts [Or.inl (he₁.ne h), Or.inr (he₂.ne h)]
  rw [complZeroPairCross_def]
  refine (TopCat.singularRelativeCupPullback_singularCohomologyMap k u μ _ _ _ _
    isOpen_compl_singleton isOpen_compl_singleton isOpen_compl_singleton isOpen_compl_singleton
    _ _ _ ?hZ₁ p q n h a₁ a₂).trans ?_
  case hZ₁ => exact fun z hz ↦ hZ z hz
  refine Eq.trans ?_ (TopCat.singularCohomologyMap_singularRelativeCupPullback k u μ _ _ _ _
    _ _ _ ?hZ₂ p q n h a₁ a₂).symm
  case hZ₂ => exact fun z hz ↦ hZ z hz
  -- Both pairs of maps are `(z₁, z₂) ↦ e₁ z₁` and `(z₁, z₂) ↦ e₂ z₂`.
  have h₁ : TopCat.ofHom (ContinuousMap.fst : C(V₁ × V₂, V₁)) ≫ TopCat.ofHom e₁ =
      TopCat.ofHom (e₁.prodMap e₂) ≫ CartesianMonoidalCategory.fst (TopCat.of M₁) (TopCat.of M₂) :=
    TopCat.ext fun _ ↦ rfl
  have h₂ : TopCat.ofHom (ContinuousMap.snd : C(V₁ × V₂, V₂)) ≫ TopCat.ofHom e₂ =
      TopCat.ofHom (e₁.prodMap e₂) ≫ CartesianMonoidalCategory.snd (TopCat.of M₁) (TopCat.of M₂) :=
    TopCat.ext fun _ ↦ rfl
  simp only [h₁, h₂]

end Injective

end TauCeti
