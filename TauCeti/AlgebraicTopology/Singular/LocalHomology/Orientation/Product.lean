/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Local
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton

/-!
# Products of homological orientations

Let `M` and `N` be manifolds modelled on finite-dimensional real normed spaces `E` and `F`, of
dimensions `m` and `n`, with homological orientations `o₁` and `o₂`
(`TauCeti.HomologicalOrientation`). This file constructs the product orientation
`o₁.prod hm o₂` of `M × N`, modelled on `E × F` (`TauCeti.HomologicalOrientation.prod`), whose
local orientation at `(x, y)` is the cross product of the local orientations `o₁ x` and `o₂ y`.
Products of oriented manifolds occur as the faces of compactified trajectory spaces, where the
boundary orientation of a face is compared with its product orientation.

## The local cross product

For subsets `S ⊆ M` and `T ⊆ N`, the pairs `(M, M ∖ S)` and `(N, N ∖ T)` have the product pair
`(M × N, (M ∖ S) × N ∪ M × (N ∖ T))`, and the second set is the complement of `S × T`. The Künneth
map of a product of pairs (`TauCeti.singularHomologyKunnethPair`), read with integral coefficients
through `TopPair.uliftIntSingularHomologyIso`, is therefore a map of integral local homology groups

`Hₘ(M, M ∖ S; ℤ) ⊗ Hₙ(N, N ∖ T; ℤ) ⟶ Hₘ₊ₙ(M × N, M × N ∖ S × T; ℤ)`,

the local cross product (`TauCeti.localHomologyCross`). It commutes with restriction to smaller
sets (`TauCeti.localHomologyCross_comp_localHomologyRestriction`). At a point `(x, y)` with a chart
of `M` at `x`, the Künneth map is an isomorphism onto the local homology of `M × N` at `(x, y)`,
so the cross product of two local orientations is a local orientation
(`TauCeti.IsLocalOrientation.localHomologyCross`).

## The product orientation

The family of cross products of local orientations is invariant under transport. Transport along
a path inside the product `K₁ × K₂` of compact balls in charts of `M` and `N` is the comparison
through the local homology along `K₁ × K₂`, and along it every product local orientation is the
restriction of the local cross product of the fundamental classes of `o₁` along `K₁` and of `o₂`
along `K₂` (`TauCeti.HomologicalOrientation.fundamentalClassOn`). Such local invariance makes the
family an orientation (`TauCeti.HomologicalOrientation.ofLocal`). The construction uses no atlas of
`M × N` beyond the charted space structure that the orientation refers to, so it applies to every
charted space structure on `M × N` modelled on `E × F`, such as `prodChartedSpace E M F N`.

The product orientation is reversed when either factor is
(`TauCeti.HomologicalOrientation.neg_prod`, `TauCeti.HomologicalOrientation.prod_neg`), and its
fundamental class along a product `A × B` of compact sets is the local cross product of the
fundamental classes along `A` and along `B`
(`TauCeti.HomologicalOrientation.fundamentalClassOn_prod`).

The dimension of `M` is needed: in other degrees `o₁` is a family of zeros, whose cross products
are not local orientations. The dimension of `N` is not, since in other degrees the local homology
of `M × N` in degree `m + n` vanishes. The spaces live in the lowest universe, as the fundamental
classes along compact sets do.

## Main definitions

* `TauCeti.localHomologyCross`: the local cross product
  `Hₘ(M, M ∖ S; ℤ) ⊗ Hₙ(N, N ∖ T; ℤ) ⟶ Hₘ₊ₙ(M × N, M × N ∖ S × T; ℤ)`.
* `TauCeti.HomologicalOrientation.prod`: the product of two homological orientations.

## Main results

* `TauCeti.localHomologyCross_comp_localHomologyRestriction`: the local cross product commutes with
  restriction.
* `TauCeti.IsLocalOrientation.localHomologyCross`: the cross product of local orientations is a
  local orientation.
* `TauCeti.HomologicalOrientation.coe_prod_apply`: the local orientations of the product.
* `TauCeti.HomologicalOrientation.neg_prod`, `TauCeti.HomologicalOrientation.prod_neg`: reversing a
  factor reverses the product.
* `TauCeti.HomologicalOrientation.fundamentalClassOn_prod`: the fundamental class along `A × B` is
  the local cross product of the fundamental classes along `A` and `B`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3 (local
  orientations and fundamental classes) and Section 3.B (the cross product and the Künneth
  formula).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Metric Module Set Topology TopPair

namespace TauCeti

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

/-- The identity of `M × N`, read as a map from the cartesian product `TopCat.of M ⊗ TopCat.of N` of
`TopCat` to `TopCat.of (M × N)`. -/
private def tensorToProd : TopCat.of M ⊗ TopCat.of N ⟶ TopCat.of (M × N) :=
  TopCat.ofHom (X := ↑(TopCat.of M ⊗ TopCat.of N)) (Y := M × N) (ContinuousMap.id _)

/-- `tensorToProd` maps the complement of `S × T`, written through the cartesian projections, to
the complement of `S × T`. -/
private lemma mapsTo_tensorToProd (S : Set M) (T : Set N) :
    MapsTo tensorToProd (CartesianMonoidalCategory.fst (TopCat.of M) (TopCat.of N) ⁻¹' Sᶜ ∪
      CartesianMonoidalCategory.snd (TopCat.of M) (TopCat.of N) ⁻¹' Tᶜ)
      ((S ×ˢ T)ᶜ : Set (TopCat.of (M × N))) :=
  fun _ hp hST ↦ hp.elim (· hST.1) (· hST.2)

/-- The identity of `M × N`, read as a map from `TopCat.of (M × N)` to the cartesian product
`TopCat.of M ⊗ TopCat.of N` of `TopCat`. -/
private def prodToTensor : TopCat.of (M × N) ⟶ TopCat.of M ⊗ TopCat.of N :=
  TopCat.ofHom (X := M × N) (Y := ↑(TopCat.of M ⊗ TopCat.of N)) (ContinuousMap.id _)

private lemma mapsTo_prodToTensor (S : Set M) (T : Set N) :
    MapsTo prodToTensor ((S ×ˢ T)ᶜ : Set (TopCat.of (M × N)))
      (CartesianMonoidalCategory.fst (TopCat.of M) (TopCat.of N) ⁻¹' Sᶜ ∪
        CartesianMonoidalCategory.snd (TopCat.of M) (TopCat.of N) ⁻¹' Tᶜ) :=
  fun _ hp ↦ (not_and_or.1 hp).imp id id

/-- The pair `(M × N, M × N ∖ S × T)`, with `M × N` written as the cartesian product of `TopCat`
and the complement of `S × T` through its projections, is the pair `(M × N, M × N ∖ S × T)`. -/
private def prodPairIso (S : Set M) (T : Set N) :
    ofSubset (CartesianMonoidalCategory.fst (TopCat.of M) (TopCat.of N) ⁻¹' Sᶜ ∪
        CartesianMonoidalCategory.snd (TopCat.of M) (TopCat.of N) ⁻¹' Tᶜ) ≅
      ofSubset ((S ×ˢ T)ᶜ : Set (TopCat.of (M × N))) where
  hom := ofSubsetMap tensorToProd (mapsTo_tensorToProd S T)
  inv := ofSubsetMap prodToTensor (mapsTo_prodToTensor S T)
  hom_inv_id := TopPair.hom_ext_of_fst _ (by
    rw [Hom.fst_comp, ofSubsetMap_fst, ofSubsetMap_fst]
    rfl)
  inv_hom_id := TopPair.hom_ext_of_fst _ (by
    rw [Hom.fst_comp, ofSubsetMap_fst, ofSubsetMap_fst]
    rfl)

/-- **The local cross product.** For `S ⊆ M` and `T ⊆ N`, the Künneth class of the product of the
pairs `(M, M ∖ S)` and `(N, N ∖ T)`, read in the integral local homology of `M × N` along
`S × T`: a map `Hₘ(M, M ∖ S; ℤ) ⊗ Hₙ(N, N ∖ T; ℤ) ⟶ Hₘ₊ₙ(M × N, M × N ∖ S × T; ℤ)`. -/
def localHomologyCross (S : Set M) (T : Set N) (m n : ℕ) :
    localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S m ⊗
        localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) T n ⟶
      localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) (S ×ˢ T) (m + n) :=
  ((uliftIntSingularHomologyIso _ m).hom ⊗ₘ (uliftIntSingularHomologyIso _ n).hom) ≫
    GradedObject.Monoidal.ιTensorObj
      (fun p ↦ (ofSubset (Sᶜ : Set (TopCat.of M))).singularHomology (ModuleCat.of ℤ ℤ) p)
      (fun q ↦ (ofSubset (Tᶜ : Set (TopCat.of N))).singularHomology (ModuleCat.of ℤ ℤ) q)
      m n (m + n) rfl ≫
    singularHomologyKunnethPair ℤ (Sᶜ : Set (TopCat.of M)) (Tᶜ : Set (TopCat.of N)) (m + n) ≫
    TopPair.singularHomologyMap (prodPairIso S T).hom (ModuleCat.of ℤ ℤ) (m + n) ≫
    (uliftIntSingularHomologyIso _ (m + n)).inv

/-- **Restriction of a local cross product.** For `S' ⊆ S` and `T' ⊆ T`, restricting the local
cross product along `S × T` to `S' × T'` is the local cross product of the restrictions. -/
@[reassoc]
theorem localHomologyCross_comp_localHomologyRestriction {S S' : Set M} {T T' : Set N}
    (hS : S' ⊆ S) (hT : T' ⊆ T) (m n : ℕ) :
    localHomologyCross S T m n ≫
        localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) (Set.prod_mono hS hT) (m + n) =
      (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) hS m ⊗ₘ
          localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) hT n) ≫
        localHomologyCross S' T' m n := by
  have hnat := GradedObject.Monoidal.ιTensorObj
      (fun p ↦ (ofSubset (Sᶜ : Set (TopCat.of M))).singularHomology (ModuleCat.of ℤ ℤ) p)
      (fun q ↦ (ofSubset (Tᶜ : Set (TopCat.of N))).singularHomology (ModuleCat.of ℤ ℤ) q)
      m n (m + n) rfl ≫=
    singularHomologyKunnethPair_naturality ℤ _ _ (𝟙 (TopCat.of M)) (𝟙 (TopCat.of N))
      (compl_subset_compl.2 hS) (compl_subset_compl.2 hT) (m + n)
  rw [GradedObject.Monoidal.ι_tensorHom_assoc] at hnat
  simp only [localHomologyCross, localHomologyRestriction_def, Category.assoc]
  rw [← cancel_mono (uliftIntSingularHomologyIso _ (m + n)).hom]
  simp only [Category.assoc, singularHomologyMap_comp_uliftIntSingularHomologyIso_hom,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [tensorHom_comp_tensorHom_assoc, singularHomologyMap_comp_uliftIntSingularHomologyIso_hom,
    singularHomologyMap_comp_uliftIntSingularHomologyIso_hom, ← tensorHom_comp_tensorHom_assoc,
    reassoc_of% hnat, ← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp]
  congr 3
  exact congrArg (TopPair.singularHomologyMap · _ _) (TopPair.hom_ext_of_fst _ (by
    -- The restriction is induced by the identity, whose `MapsTo` proof is a subset proof, so
    -- `ofSubsetMap_fst` is applied to it explicitly rather than by rewriting.
    simp only [prodPairIso, Hom.fst_comp, ofSubsetMap_fst, id_tensorHom_id]
    exact (congrArg (tensorToProd ≫ ·) (ofSubsetMap_fst (g := 𝟙 (TopCat.of (M × N))) _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- Read with coefficients `ℤ`, the local cross product at a point is the Künneth class of the
two classes, carried to the local homology of `M × N` at `(x, y)` by isomorphisms. -/
private lemma localHomologyCross_comp_localHomologyRestriction_comp_uliftInt (x : M) (y : N)
    (m n : ℕ) :
    localHomologyCross {x} {y} m n ≫
        localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge
          (m + n) ≫ (uliftIntSingularHomologyIso _ (m + n)).hom =
      ((uliftIntSingularHomologyIso _ m).hom ⊗ₘ (uliftIntSingularHomologyIso _ n).hom) ≫
        GradedObject.Monoidal.ιTensorObj
          (fun p ↦ (ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomology (ModuleCat.of ℤ ℤ) p)
          (fun q ↦ (ofSubset ({y}ᶜ : Set (TopCat.of N))).singularHomology (ModuleCat.of ℤ ℤ) q)
          m n (m + n) rfl ≫
        singularHomologyKunnethPair ℤ ({x}ᶜ : Set (TopCat.of M)) ({y}ᶜ : Set (TopCat.of N))
          (m + n) ≫
        TopPair.singularHomologyMap (prodPairIso {x} {y}).hom (ModuleCat.of ℤ ℤ) (m + n) ≫
        localHomologyRestriction (ModuleCat.of ℤ ℤ) singleton_prod_singleton.ge (m + n) := by
  simp only [localHomologyCross, localHomologyRestriction_def, Category.assoc,
    singularHomologyMap_comp_uliftIntSingularHomologyIso_hom, Iso.inv_hom_id_assoc]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The cross product of local orientations is a local orientation.** If `z` is a local
orientation of an `m`-manifold `M` at `x` and `z'` a local orientation of `N` at `y`, in degree
`n`, then their local cross product, read in the local homology of `M × N` at `(x, y)`, is a local
orientation of `M × N` at `(x, y)` in degree `m + n`. -/
theorem IsLocalOrientation.localHomologyCross [T1Space M] [ChartedSpace E M] [T1Space N]
    {m n : ℕ} (hm : finrank ℝ E = m) {x : M} {y : N}
    {z : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m}
    {z' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) n}
    (hz : IsLocalOrientation x m z) (hz' : IsLocalOrientation y n z') :
    IsLocalOrientation (x, y) (m + n)
      (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge (m + n)
        (TauCeti.localHomologyCross {x} {y} m n (z ⊗ₜ z'))) := by
  rw [isLocalOrientation_iff_span_uliftIntSingularHomologyIso_hom_eq_top] at hz hz' ⊢
  have := congrArg (fun f ↦ f.hom (z ⊗ₜ z'))
    (localHomologyCross_comp_localHomologyRestriction_comp_uliftInt x y m n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul] at this
  rw [this]
  -- Restriction between the equal sets `{x} × {y}` and `{(x, y)}` is an isomorphism.
  have : IsIso (localHomologyRestriction (ModuleCat.of ℤ ℤ)
      (singleton_prod_singleton (a := x) (b := y)).ge (m + n)) :=
    ⟨localHomologyRestriction _ singleton_prod_singleton.le _, by
      rw [localHomologyRestriction_comp, localHomologyRestriction_refl], by
      rw [localHomologyRestriction_comp, localHomologyRestriction_refl]⟩
  have :=
    (TopPair.singularHomologyMapIso (ModuleCat.of ℤ ℤ) (prodPairIso {x} {y}) (m + n)).isIso_hom
  rw [ModuleCat.span_singleton_apply_eq_top_iff, ModuleCat.span_singleton_apply_eq_top_iff]
  subst hm
  have hP : Projective (localHomology (ModuleCat.of ℤ ℤ) ({x} : Set M) (finrank ℝ E)) :=
    Projective.of_iso (singularHomologyComplSingletonFinrankIso (ModuleCat.of ℤ ℤ) (chartAt E x)
      (mem_chart_source E x)).symm inferInstance
  exact span_singularHomologyKunnethPair_tmul_eq_top
    (fun p hp ↦ isZero_singularHomology_complSingleton_of_ne _ (chartAt E x)
      (mem_chart_source E x) rfl hp) hz hz'

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [T2Space M] [ChartedSpace E M] [T2Space N] [ChartedSpace F N] {m n : ℕ}

namespace HomologicalOrientation

/-- The local orientations of the product orientation: at `(x, y)`, the local cross product of
`o₁ x` and `o₂ y`. -/
private def prodFun (hm : finrank ℝ E = m) (o₁ : HomologicalOrientation M E m)
    (o₂ : HomologicalOrientation N F n) (p : M × N) : LocalOrientation (M × N) p (m + n) :=
  ⟨localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge (m + n)
      (TauCeti.localHomologyCross {p.1} {p.2} m n ((o₁ p.1).val ⊗ₜ (o₂ p.2).val)),
    (o₁ p.1).property.localHomologyCross hm (o₂ p.2).property⟩

private lemma coe_prodFun (hm : finrank ℝ E = m) (o₁ : HomologicalOrientation M E m)
    (o₂ : HomologicalOrientation N F n) (p : M × N) :
    (prodFun hm o₁ o₂ p).val =
      localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge (m + n)
        (TauCeti.localHomologyCross {p.1} {p.2} m n ((o₁ p.1).val ⊗ₜ (o₂ p.2).val)) :=
  rfl

/-- Along compact sets `A ⊆ M` and `B ⊆ N`, the local cross product of the fundamental classes of
`o₁` along `A` and of `o₂` along `B` restricts to the product local orientation at every point of
`A × B`. -/
private lemma localHomologyRestriction_localHomologyCross_fundamentalClassOn
    (hm : finrank ℝ E = m) (hn : finrank ℝ F = n) (o₁ : HomologicalOrientation M E m)
    (o₂ : HomologicalOrientation N F n) {A : Set M} {B : Set N} (hA : IsCompact A)
    (hB : IsCompact B) {p : M × N} (hp : p ∈ A ×ˢ B) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) (singleton_subset_iff.2 hp) (m + n)
        (TauCeti.localHomologyCross A B m n
          (o₁.fundamentalClassOn hm hA ⊗ₜ o₂.fundamentalClassOn hn hB)) =
      (prodFun hm o₁ o₂ p).val := by
  have h := congrArg (fun f ↦ f (o₁.fundamentalClassOn hm hA ⊗ₜ o₂.fundamentalClassOn hn hB))
    (localHomologyCross_comp_localHomologyRestriction (singleton_subset_iff.2 hp.1)
      (singleton_subset_iff.2 hp.2) m n)
  simp only [ConcreteCategory.comp_apply] at h
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul,
    o₁.localHomologyRestriction_fundamentalClassOn hm hA hp.1,
    o₂.localHomologyRestriction_fundamentalClassOn hn hB hp.2] at h
  rw [coe_prodFun, ← h, ← ConcreteCategory.comp_apply (localHomologyRestriction _ _ _),
    localHomologyRestriction_comp]

variable [ChartedSpace (E × F) (M × N)]

/-- Along a path inside the image under a product chart `φ × ψ` of a product `K₁ × K₂` of compact
convex sets, transport carries the product local orientation at the start to the one at the end:
along the path both are restrictions of the local cross product of the fundamental classes along
`φ⁻¹(K₁)` and `ψ⁻¹(K₂)`. -/
private lemma localOrientationTransport_prodFun_of_mem (hm : finrank ℝ E = m)
    (hn : finrank ℝ F = n) (o₁ : HomologicalOrientation M E m)
    (o₂ : HomologicalOrientation N F n) (φ : OpenPartialHomeomorph M E)
    (ψ : OpenPartialHomeomorph N F) {K₁ : Set E} {K₂ : Set F} (hK₁ : Convex ℝ K₁)
    (hK₂ : Convex ℝ K₂) (hK₁c : IsCompact K₁) (hK₂c : IsCompact K₂) (hK₁φ : K₁ ⊆ φ.target)
    (hK₂ψ : K₂ ⊆ ψ.target) {a b : M × N} (γ : Path a b)
    (hγ : ∀ t, γ t ∈ (φ.prod ψ).symm '' (K₁ ×ˢ K₂)) :
    localOrientationTransport (M × N) (E × F) (m + n)
      (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b)
      (prodFun hm o₁ o₂ a) = prodFun hm o₁ o₂ b := by
  have hA : IsCompact (φ.symm '' K₁) :=
    hK₁c.image_of_continuousOn (φ.continuousOn_symm.mono hK₁φ)
  have hB : IsCompact (ψ.symm '' K₂) :=
    hK₂c.image_of_continuousOn (ψ.continuousOn_symm.mono hK₂ψ)
  have hL : (φ.prod ψ).symm '' (K₁ ×ˢ K₂) ⊆ (φ.symm '' K₁) ×ˢ (ψ.symm '' K₂) := by
    rintro _ ⟨⟨c, c'⟩, ⟨hc, hc'⟩, rfl⟩
    exact ⟨mem_image_of_mem _ hc, mem_image_of_mem _ hc'⟩
  -- The product local orientations along `(φ × ψ)⁻¹(K₁ × K₂)` are restrictions of one class.
  have hres {e : M × N} (he : e ∈ (φ.prod ψ).symm '' (K₁ ×ˢ K₂)) :
      (prodFun hm o₁ o₂ e).val = localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_subset_iff.2 he) (m + n)
          (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) hL (m + n)
          (TauCeti.localHomologyCross _ _ m n
            (o₁.fundamentalClassOn hm hA ⊗ₜ o₂.fundamentalClassOn hn hB))) := by
    rw [← localHomologyRestriction_localHomologyCross_fundamentalClassOn hm hn o₁ o₂ hA hB
      (hL he), ← ConcreteCategory.comp_apply (localHomologyRestriction _ _ _),
      localHomologyRestriction_comp]
  have htr := localHomologyRestriction_comp_localHomologyTransport
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (φ.prod ψ) (hK₁.prod hK₂) (hK₁c.prod hK₂c)
    (by rw [OpenPartialHomeomorph.prod_target]; exact prod_mono hK₁φ hK₂ψ) γ hγ (m + n)
  apply Subtype.ext
  rw [coe_localOrientationTransport, hres (γ.source ▸ hγ 0), hres (γ.target ▸ hγ 1),
    ← ConcreteCategory.comp_apply, htr]

/-- Every point `q` of `M × N` has a neighbourhood along whose paths transport carries the product
local orientation at the start to the one at the end: a product of images of balls in the charts
at `q.1` and `q.2`. -/
private lemma exists_mem_nhds_localOrientationTransport_prodFun (hm : finrank ℝ E = m)
    (o₁ : HomologicalOrientation M E m) (o₂ : HomologicalOrientation N F n) (q : M × N) :
    ∃ U ∈ 𝓝 q, ∀ {a b : M × N} (γ : Path a b), (∀ t, γ t ∈ U) →
      localOrientationTransport (M × N) (E × F) (m + n)
        (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b)
        (prodFun hm o₁ o₂ a) = prodFun hm o₁ o₂ b := by
  -- Outside the dimension of `N` the local homology of `M × N` in degree `m + n` vanishes.
  by_cases hn : finrank ℝ F = n
  swap
  · refine ⟨univ, Filter.univ_mem, fun {a b} _ _ ↦ Subtype.ext ?_⟩
    have := ModuleCat.subsingleton_of_isZero (isZero_singularHomology_complSingleton_of_ne
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (chartAt (E × F) b) (mem_chart_source _ b) rfl
      (k := m + n) (by rw [finrank_prod, hm]; omega))
    exact Subsingleton.elim _ _
  let φ := chartAt E q.1
  let ψ := chartAt F q.2
  obtain ⟨r₁, hr₁, hr₁φ⟩ := nhds_basis_closedBall.mem_iff.1
    (φ.open_target.mem_nhds (φ.map_source (mem_chart_source E q.1)))
  obtain ⟨r₂, hr₂, hr₂ψ⟩ := nhds_basis_closedBall.mem_iff.1
    (ψ.open_target.mem_nhds (ψ.map_source (mem_chart_source F q.2)))
  refine ⟨(φ.symm '' ball (φ q.1) r₁) ×ˢ (ψ.symm '' ball (ψ q.2) r₂), prod_mem_nhds ?_ ?_,
    fun {a b} γ hγ ↦ localOrientationTransport_prodFun_of_mem hm hn o₁ o₂ φ ψ
      (convex_closedBall _ _) (convex_closedBall _ _) (isCompact_closedBall _ _)
      (isCompact_closedBall _ _) hr₁φ hr₂ψ γ fun t ↦ ?_⟩
  · simpa [φ] using φ.symm.image_mem_nhds (φ.map_source (mem_chart_source E q.1))
      (ball_mem_nhds _ hr₁)
  · simpa [ψ] using ψ.symm.image_mem_nhds (ψ.map_source (mem_chart_source F q.2))
      (ball_mem_nhds _ hr₂)
  obtain ⟨⟨c, hc, h₁⟩, ⟨c', hc', h₂⟩⟩ := hγ t
  exact ⟨(c, c'), ⟨ball_subset_closedBall hc, ball_subset_closedBall hc'⟩, Prod.ext h₁ h₂⟩

/-- **The product of two homological orientations.** For orientations `o₁` of an `m`-manifold `M`
and `o₂` of an `n`-manifold `N`, the local cross products of their local orientations form an
orientation of the product `M × N`, for any charted space structure on `M × N` modelled on `E × F`,
such as `prodChartedSpace E M F N`: its local orientation at `(x, y)` is the local cross product of
`o₁ x` and `o₂ y` (`TauCeti.HomologicalOrientation.coe_prod_apply`). -/
def prod (hm : finrank ℝ E = m) (o₁ : HomologicalOrientation M E m)
    (o₂ : HomologicalOrientation N F n) : HomologicalOrientation (M × N) (E × F) (m + n) :=
  ofLocal (prodFun hm o₁ o₂) (exists_mem_nhds_localOrientationTransport_prodFun hm o₁ o₂)

private lemma prod_apply_eq_prodFun (hm : finrank ℝ E = m) (o₁ : HomologicalOrientation M E m)
    (o₂ : HomologicalOrientation N F n) (p : M × N) :
    prod hm o₁ o₂ p = prodFun hm o₁ o₂ p := by
  rw [prod, ofLocal_apply]

/-- The local orientation of the product orientation at `(x, y)` is the local cross product of the
local orientations of `o₁` at `x` and of `o₂` at `y`, restricted from `{x} × {y}` to the point
`(x, y)`. -/
@[simp]
theorem coe_prod_apply (hm : finrank ℝ E = m) (o₁ : HomologicalOrientation M E m)
    (o₂ : HomologicalOrientation N F n) (p : M × N) :
    ((prod hm o₁ o₂ p : LocalOrientation (M × N) p (m + n)) :
        localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({p} : Set (M × N))
          (m + n)) =
      localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge (m + n)
        (TauCeti.localHomologyCross {p.1} {p.2} m n ((o₁ p.1).val ⊗ₜ (o₂ p.2).val)) := by
  rw [prod_apply_eq_prodFun, coe_prodFun]

/-- Reversing the first orientation reverses the product orientation. -/
theorem neg_prod (hm : finrank ℝ E = m) (o₁ : HomologicalOrientation M E m)
    (o₂ : HomologicalOrientation N F n) :
    prod hm (-o₁) o₂ = -prod hm o₁ o₂ :=
  ext fun p ↦ Subtype.ext <| by
    rw [neg_apply, LocalOrientation.coe_neg, coe_prod_apply, coe_prod_apply, neg_apply,
      LocalOrientation.coe_neg, TensorProduct.neg_tmul, map_neg, map_neg]

/-- Reversing the second orientation reverses the product orientation. -/
theorem prod_neg (hm : finrank ℝ E = m) (o₁ : HomologicalOrientation M E m)
    (o₂ : HomologicalOrientation N F n) :
    prod hm o₁ (-o₂) = -prod hm o₁ o₂ :=
  ext fun p ↦ Subtype.ext <| by
    rw [neg_apply, LocalOrientation.coe_neg, coe_prod_apply, coe_prod_apply, neg_apply,
      LocalOrientation.coe_neg, TensorProduct.tmul_neg, map_neg, map_neg]

/-- **The fundamental class of a product along a product of compact sets.** For compact `A ⊆ M` and
`B ⊆ N`, the fundamental class of the product orientation along `A × B` is the local cross product
of the fundamental classes of `o₁` along `A` and of `o₂` along `B`. -/
theorem fundamentalClassOn_prod (hm : finrank ℝ E = m) (hn : finrank ℝ F = n)
    (o₁ : HomologicalOrientation M E m) (o₂ : HomologicalOrientation N F n) {A : Set M}
    {B : Set N} (hA : IsCompact A) (hB : IsCompact B) :
    (prod hm o₁ o₂).fundamentalClassOn (by rw [finrank_prod, hm, hn]) (hA.prod hB) =
      TauCeti.localHomologyCross A B m n
        (o₁.fundamentalClassOn hm hA ⊗ₜ o₂.fundamentalClassOn hn hB) :=
  ((prod hm o₁ o₂).eq_fundamentalClassOn _ _ fun _ hp ↦ by
    rw [prod_apply_eq_prodFun]
    exact localHomologyRestriction_localHomologyCross_fundamentalClassOn hm hn o₁ o₂ hA hB hp).symm

end HomologicalOrientation

end TauCeti
