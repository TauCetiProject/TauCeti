/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Local
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Model
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod
import TauCeti.AlgebraicTopology.Singular.ModuleChains.HomologyCross.ULift

/-!
# Products of homological orientations

Let `M` and `N` be manifolds modelled on finite-dimensional real normed spaces `E` and `F`, of
dimensions `m` and `n`, with homological orientations `o₁` and `o₂`
(`TauCeti.HomologicalOrientation`). This file constructs the product orientation
`o₁.prod hm o₂` of `M × N`, modelled on `E × F` (`TauCeti.HomologicalOrientation.prod`), whose
local orientation at `(x, y)` is the cross product of the local orientations `o₁ x` and `o₂ y`.
Products of oriented manifolds occur as the faces of compactified trajectory spaces, where the
boundary orientation of a face is compared with its product orientation.

The local orientation at `(x, y)` is built from the local cross product
`Hₘ(M, M ∖ {x}; ℤ) ⊗ Hₙ(N, N ∖ {y}; ℤ) ⟶ Hₘ₊ₙ(M × N, M × N ∖ {x} × {y}; ℤ)`
(`TauCeti.localHomologyCross`), which carries two local orientations to a local orientation
(`TauCeti.IsLocalOrientation.localHomologyCross`).

## The product orientation

Along the product `A × B` of compact neighbourhoods of points of `M` and `N`, every product local
orientation is the restriction of the local cross product of the fundamental classes of `o₁` along
`A` and of `o₂` along `B` (`TauCeti.HomologicalOrientation.fundamentalClassOn`). Such local
consistency makes the family an orientation (`TauCeti.HomologicalOrientation.ofLocalClass`). The
construction uses no atlas of
`M × N` beyond the charted space structure that the orientation refers to, so it applies to every
charted space structure on `M × N` modelled on `E × F`, such as `prodChartedSpace E M F N`.

The product orientation is reversed when either factor is
(`TauCeti.HomologicalOrientation.neg_prod`, `TauCeti.HomologicalOrientation.prod_neg`), its
pullback along a product of open embeddings is the product of the pullbacks, by naturality of the
local cross product (`TauCeti.HomologicalOrientation.comap_prodMap_prod`), and its fundamental
class along a product `A × B` of compact sets is the local cross product of the fundamental classes
along `A` and along `B` (`TauCeti.HomologicalOrientation.fundamentalClassOn_prod`).

For compact `M` and `N` the fundamental class of the product orientation is the singular cross
product of the fundamental classes, `[M × N] = [M] × [N]`
(`TauCeti.HomologicalOrientation.fundamentalClass_prod`,
`TauCeti.HomologicalOrientation.intFundamentalClass_prod`). The local cross product is defined
through the cubical Künneth map of pairs, and on images of absolute classes it is the singular
cross product (`TauCeti.localHomologyCross_singularHomologyπ_tmul`), so both classes restrict to the
product local orientation at every point. This fixes the sign of the cross product of fundamental
classes, which is otherwise known only to generate
(`TauCeti.IsFundamentalClass.singularHomologyCross`).

The dimension of `M` is needed: in other degrees `o₁` is a family of zeros, whose cross products
are not local orientations. The dimension of `N` is not, since in other degrees the local homology
of `M × N` in degree `m + n` vanishes. The spaces live in the lowest universe, as the fundamental
classes along compact sets do.

## Main definitions

* `TauCeti.HomologicalOrientation.prod`: the product of two homological orientations.

## Main results

* `TauCeti.HomologicalOrientation.coe_prod_apply`: the local orientations of the product.
* `TauCeti.HomologicalOrientation.neg_prod`, `TauCeti.HomologicalOrientation.prod_neg`: reversing a
  factor reverses the product.
* `TauCeti.HomologicalOrientation.comap_prodMap_prod`: pulling back along a product of open
  embeddings commutes with the product.
* `TauCeti.HomologicalOrientation.fundamentalClassOn_prod`: the fundamental class along `A × B` is
  the local cross product of the fundamental classes along `A` and `B`.
* `TauCeti.HomologicalOrientation.fundamentalClass_prod`,
  `TauCeti.HomologicalOrientation.intFundamentalClass_prod`: the fundamental class of a product of
  compact oriented manifolds is the cross product of the fundamental classes.
* `TauCeti.HomologicalOrientation.map_prodMap_intFundamentalClass_prod`: a product map `f × g`
  carries `[M × N]_ℤ` to the cross product `f_*[M]_ℤ × g_*[N]_ℤ`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3 (local
  orientations and fundamental classes) and Section 3.B (the cross product and the Künneth
  formula).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Metric Module Set Topology TopPair

namespace TauCeti

variable {M N E F : Type} [TopologicalSpace M] [TopologicalSpace N] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [T2Space M] [ChartedSpace E M] [T2Space N] [ChartedSpace F N] {m n : ℕ}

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

/-- Every point of `M × N` has a neighbourhood along which the product local orientations are the
restrictions of one class: a product of compact neighbourhoods `A × B`, and the local cross product
of the fundamental classes along `A` and `B`. -/
private lemma exists_mem_nhds_localHomologyRestriction_eq_prodFun (hm : finrank ℝ E = m)
    (o₁ : HomologicalOrientation M E m) (o₂ : HomologicalOrientation N F n) (q : M × N) :
    ∃ K ∈ 𝓝 q, ∃ β : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) K (m + n),
      ∀ p (hp : p ∈ K), localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_subset_iff.2 hp) (m + n) β = (prodFun hm o₁ o₂ p).val := by
  -- Outside the dimension of `N` the local homology of `M × N` in degree `m + n` vanishes.
  by_cases hn : finrank ℝ F = n
  swap
  · refine ⟨univ, Filter.univ_mem, 0, fun p _ ↦ ?_⟩
    have := ModuleCat.subsingleton_of_isZero (isZero_singularHomology_complSingleton_of_ne
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (chartAt (E × F) p) (mem_chart_source _ p) rfl
      (k := m + n) (by rw [finrank_prod, hm]; omega))
    exact Subsingleton.elim _ _
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace F N
  obtain ⟨A, hA, hqA⟩ := exists_compact_mem_nhds q.1
  obtain ⟨B, hB, hqB⟩ := exists_compact_mem_nhds q.2
  exact ⟨A ×ˢ B, prod_mem_nhds hqA hqB, _, fun _ hp ↦
    localHomologyRestriction_localHomologyCross_fundamentalClassOn hm hn o₁ o₂ hA hB hp⟩

/-- **The product of two homological orientations.** For orientations `o₁` of an `m`-manifold `M`
and `o₂` of an `n`-manifold `N`, the local cross products of their local orientations form an
orientation of the product `M × N`, for any charted space structure on `M × N` modelled on `E × F`,
such as `prodChartedSpace E M F N`: its local orientation at `(x, y)` is the local cross product of
`o₁ x` and `o₂ y` (`TauCeti.HomologicalOrientation.coe_prod_apply`). -/
def prod (hm : finrank ℝ E = m) (o₁ : HomologicalOrientation M E m)
    (o₂ : HomologicalOrientation N F n) : HomologicalOrientation (M × N) (E × F) (m + n) :=
  ofLocalClass (prodFun hm o₁ o₂) (exists_mem_nhds_localHomologyRestriction_eq_prodFun hm o₁ o₂)

private lemma prod_apply_eq_prodFun (hm : finrank ℝ E = m) (o₁ : HomologicalOrientation M E m)
    (o₂ : HomologicalOrientation N F n) (p : M × N) :
    prod hm o₁ o₂ p = prodFun hm o₁ o₂ p := by
  rw [prod, ofLocalClass_apply]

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
@[simp]
theorem neg_prod (hm : finrank ℝ E = m) (o₁ : HomologicalOrientation M E m)
    (o₂ : HomologicalOrientation N F n) :
    prod hm (-o₁) o₂ = -prod hm o₁ o₂ :=
  ext fun p ↦ Subtype.ext <| by
    rw [neg_apply, LocalOrientation.coe_neg, coe_prod_apply, coe_prod_apply, neg_apply,
      LocalOrientation.coe_neg, TensorProduct.neg_tmul, map_neg, map_neg]

/-- Reversing the second orientation reverses the product orientation. -/
@[simp]
theorem prod_neg (hm : finrank ℝ E = m) (o₁ : HomologicalOrientation M E m)
    (o₂ : HomologicalOrientation N F n) :
    prod hm o₁ (-o₂) = -prod hm o₁ o₂ :=
  ext fun p ↦ Subtype.ext <| by
    rw [neg_apply, LocalOrientation.coe_neg, coe_prod_apply, coe_prod_apply, neg_apply,
      LocalOrientation.coe_neg, TensorProduct.tmul_neg, map_neg, map_neg]

/-- **Pulling back a product orientation along a product of open embeddings.** For open
embeddings `j : U → M` and `k : V → N`, the pullback of the product orientation of `M × N` along
`j × k` is the product of the pullbacks of `o₁` along `j` and of `o₂` along `k`. -/
theorem comap_prodMap_prod {U V : Type} [TopologicalSpace U] [T2Space U] [ChartedSpace E U]
    [TopologicalSpace V] [T2Space V] [ChartedSpace F V] [ChartedSpace (E × F) (U × V)]
    {j : U → M} {k : V → N} (hj : IsOpenEmbedding j) (hk : IsOpenEmbedding k)
    (hm : finrank ℝ E = m) (o₁ : HomologicalOrientation M E m)
    (o₂ : HomologicalOrientation N F n) :
    (prod hm o₁ o₂).comap (hj.prodMap hk) = prod hm (o₁.comap hj) (o₂.comap hk) := by
  refine ext fun p ↦ ?_
  -- Both local orientations at `p` correspond under `j × k` to the product local orientation at
  -- `(j p.1, k p.2)`, by naturality of the local cross product.
  apply ((hj.prodMap hk).localOrientationEquiv p (m + n)).injective
  refine Subtype.ext ?_
  have hj₁ : j ⁻¹' {j p.1} ⊆ {p.1} := fun z hz ↦ hj.injective hz
  have hk₂ : k ⁻¹' {k p.2} ⊆ {p.2} := fun z hz ↦ hk.injective hz
  rw [localOrientationEquiv_comap_apply, coe_prod_apply, IsOpenEmbedding.coe_localOrientationEquiv,
    coe_prod_apply, localHomologyIsoOfIsOpenEmbedding_hom, comap_apply, comap_apply]
  refine Eq.trans ?_ (localHomologyRestriction_localHomologyCross_localHomologyMap_tmul
    ⟨j, hj.continuous⟩ ⟨k, hk.continuous⟩ hj₁ hk₂ singleton_prod_singleton.ge
    (fun z hz ↦ Prod.ext (hj.injective (congrArg Prod.fst hz))
      (hk.injective (congrArg Prod.snd hz))) _ _)
  rw [hj.localHomologyMap_localOrientationEquiv_symm,
    hk.localHomologyMap_localOrientationEquiv_symm]
  -- The two sides differ only in writing `(j × k) p` as `(j p.1, k p.2)`.
  rfl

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

section CompactSpace

variable [CompactSpace M] [CompactSpace N]

/-- **The fundamental class of a product of compact oriented manifolds** is the cross product of
the fundamental classes of the factors: `[M × N] = [M] × [N]` for the product orientation, `M`
first. Here `[M] × [N]` is the singular cross product of the integral fundamental classes
(`TopCat.singularHomologyCrossBilinear`), read with the coefficients `ULift ℤ` of
`TauCeti.HomologicalOrientation.fundamentalClass` through `TauCeti.uliftIntHomologyIso`. -/
theorem fundamentalClass_prod (hm : finrank ℝ E = m) (hn : finrank ℝ F = n)
    (o₁ : HomologicalOrientation M E m) (o₂ : HomologicalOrientation N F n) :
    (prod hm o₁ o₂).fundamentalClass (by rw [finrank_prod, hm, hn]) =
      (uliftIntHomologyIso (TopCat.of (M × N)) (m + n)).inv
        (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of M) (TopCat.of N) m n (m + n) rfl
          (o₁.intFundamentalClass hm) (o₂.intFundamentalClass hn)) := by
  -- Both classes restrict to the product local orientation at every point.
  refine ((prod hm o₁ o₂).eq_fundamentalClass _ fun z ↦ ?_).symm
  rw [intFundamentalClass_def, intFundamentalClass_def, ← uliftIntHomologyIso_hom,
    ← uliftIntHomologyIso_hom, singularHomologyToLocalHomology_eq_singularHomologyπ, coe_prod_apply,
    ← o₁.singularHomologyToLocalHomology_fundamentalClass hm,
    ← o₂.singularHomologyToLocalHomology_fundamentalClass hn,
    singularHomologyToLocalHomology_eq_singularHomologyπ,
    singularHomologyToLocalHomology_eq_singularHomologyπ, localHomologyCross_singularHomologyπ_tmul]
  exact (singularHomologyπ_localHomologyRestriction_apply (M := M × N)
    (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge (m + n) _).symm

/-- **The integral fundamental class of a product of compact oriented manifolds** is the cross
product of the integral fundamental classes of the factors: `[M × N]_ℤ = [M]_ℤ × [N]_ℤ` in
`Hₘ₊ₙ(M × N; ℤ)`, for the product orientation, `M` first. -/
theorem intFundamentalClass_prod (hm : finrank ℝ E = m) (hn : finrank ℝ F = n)
    (o₁ : HomologicalOrientation M E m) (o₂ : HomologicalOrientation N F n) :
    (prod hm o₁ o₂).intFundamentalClass (by rw [finrank_prod, hm, hn]) =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of M) (TopCat.of N) m n (m + n) rfl
        (o₁.intFundamentalClass hm) (o₂.intFundamentalClass hn) := by
  rw [intFundamentalClass_def, fundamentalClass_prod hm hn, ← uliftIntHomologyIso_hom]
  exact Iso.inv_hom_id_apply (uliftIntHomologyIso (TopCat.of (M × N)) (m + n)) _

open AlgebraicTopology in
/-- **The image of the fundamental class of a product under a product map**: for maps
`f : M → X` and `g : N → Y`, the map `f × g` carries `[M × N]_ℤ` to the cross product
`f_*[M]_ℤ × g_*[N]_ℤ`, for the product orientation, `M` first. -/
theorem map_prodMap_intFundamentalClass_prod (hm : finrank ℝ E = m) (hn : finrank ℝ F = n)
    (o₁ : HomologicalOrientation M E m) (o₂ : HomologicalOrientation N F n) {X Y : TopCat.{0}}
    (f : C(M, X)) (g : C(N, Y)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + n)).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom (f.prodMap g) : TopCat.of (M × N) ⟶ X ⊗ Y)).hom
        ((prod hm o₁ o₂).intFundamentalClass (by rw [finrank_prod, hm, hn])) =
      TopCat.singularHomologyCrossBilinear ℤ X Y m n (m + n) rfl
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f)).hom (o₁.intFundamentalClass hm))
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom g)).hom (o₂.intFundamentalClass hn)) := by
  rw [intFundamentalClass_prod hm hn]
  have h := TopCat.singularHomologyCrossBilinear_naturality ℤ (TopCat.ofHom f) (TopCat.ofHom g)
    m n (m + n) rfl (o₁.intFundamentalClass hm) (o₂.intFundamentalClass hn)
  rw [ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map,
    ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map,
    ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map] at h
  exact h

open AlgebraicTopology in
/-- The cross product `f_*[M]_ℤ × g_*[N]_ℤ`, read with coefficients `ULift ℤ`, is the image of the
fundamental class of the product under `f × g`. -/
theorem uliftIntHomologyIso_inv_singularHomologyCrossBilinear_map_intFundamentalClass
    (hm : finrank ℝ E = m) (hn : finrank ℝ F = n) (o₁ : HomologicalOrientation M E m)
    (o₂ : HomologicalOrientation N F n) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(M, X)) (g : C(N, Y)) :
    (uliftIntHomologyIso (TopCat.of (X × Y)) (m + n)).inv.hom
        (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of X) (TopCat.of Y) m n (m + n) rfl
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (𝟙_ (ModuleCat.{0} ℤ))).map
            (TopCat.ofHom f)).hom (o₁.intFundamentalClass hm))
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
            (TopCat.ofHom g)).hom (o₂.intFundamentalClass hn))) =
      (prod hm o₁ o₂).mapFundamentalClass (by rw [finrank_prod, hm, hn]) (f.prodMap g) := by
  rw [mapFundamentalClass_def, fundamentalClass_prod hm hn]
  rw [← map_prodMap_uliftIntHomologyIso_inv_singularHomologyCrossBilinear rfl f g]

end CompactSpace

end HomologicalOrientation

end TauCeti
