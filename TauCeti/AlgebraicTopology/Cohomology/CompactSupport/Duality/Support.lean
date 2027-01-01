/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntCohomology
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntersectionForm
import TauCeti.Topology.Homotopy.Product

/-!
# Poincaré duals of classes carried by a subset

Let `M` be a closed manifold of dimension `n` with a homological orientation `o`, and `p + q = n`.
A homology class `x ∈ H_q(M; L)` is *carried* by a subset `A ⊆ M` when it is the image of a class
of `H_q(A; L)` under the inclusion. This file shows that the Poincaré dual of a class carried by an
open set `V` is supported in a compact subset of `V`, and conversely. It deduces that duals of
classes carried by disjoint sets, one of them open (or the other closed), have vanishing cup
pairing: such disjoint cycles have intersection number zero.

* **Support.** If `[M] ⌢ α` is carried by an open `V`, then `α ∈ Hᵖ(M; L)` is the image of a
  relative class of `Hᵖ(M, M ∖ K; L)` for a compact `K ⊆ V`
  (`TauCeti.HomologicalOrientation.exists_singularCohomologyπ_eq_of_singularCapAddHom_mem_range`).
  Indeed, by Poincaré duality for `V` with the restricted orientation, the class carried by `V` is
  the cap product of a compactly supported class of `V` with the fundamental class of `V`, and the
  duality maps commute with extending compactly supported classes from `V` to `M`
  (`TauCeti.RelativeClassFamily.capOn_comap_comp_singularHomologyMap`): capping a class extended
  from `V` with `[M]` is capping it inside `V`
  (`TauCeti.HomologicalOrientation.singularCapAddHom_singularCohomologyπ_eq_map_capOn`). Capping
  with `[M]` is injective, which identifies `α` with the extended class.
* **The converse.** If `α` restricts to zero on `M ∖ K` for a compact `K ⊆ V`, then by the exact
  sequence of the pair `(M, M ∖ K)` it comes from a relative class of `Hᵖ(M, M ∖ K; L)`, whose cap
  product with `[M]` is formed inside `V`
  (`TauCeti.HomologicalOrientation.singularCapAddHom_singularCohomologyπ_mem_range`). So `[M] ⌢ α`
  is carried by `V` exactly when `α` vanishes on `M ∖ K` for some compact `K ⊆ V`
  (`TauCeti.HomologicalOrientation.singularCapAddHom_mem_range_iff`). This also holds for integral
  classes in the convention of the cup pairing
  (`TauCeti.HomologicalOrientation.singularCapLinearMap_mem_range_iff`), and in the presentation of
  integral cohomology in which transition classes of circle bundles are formed
  (`TauCeti.HomologicalOrientation.intCohomologyPoincareDualEquiv_mem_range_iff`).
* **Restriction away from the support.** A relative class of `Hᵖ(X, S)` pulls back to zero along
  every map into `S`, since `Hᵖ(Y, Y) ⟶ Hᵖ(Y)` vanishes. So if `[M] ⌢ α` is carried by an open `V`,
  then `α` restricts to zero along every map whose range misses `V`
  (`TauCeti.HomologicalOrientation.singularCohomologyMap_eq_zero_of_singularCapAddHom_mem_range`).
  The same holds for integral classes in the convention of the cup pairing
  (`TopCat.singularCapLinearMap`, `TopCat.singularCupPairing`), reached from the convention of
  fundamental classes by the linear equivalence `TopCat.integralCohomologyEquiv`
  (`TauCeti.HomologicalOrientation.`
  `singularCohomologyMap_eq_zero_of_singularCapLinearMap_mem_range`).
* **Disjoint cycles.** Since `⟨α ⌣ β, [M]_ℤ⟩ = ⟨β, [M]_ℤ ⌢ α⟩`, the cup pairing of `α` and `β`
  vanishes when `[M]_ℤ ⌢ α` is carried by a set `A` and `[M]_ℤ ⌢ β` by an open set disjoint from
  `A` (`TauCeti.HomologicalOrientation.singularCupPairing_intFundamentalClass_eq_zero_of_disjoint`),
  or by any set disjoint from a closed `A`
  (`TauCeti.HomologicalOrientation.singularCupPairing_intFundamentalClass_eq_zero_of_isClosed`).
  In homology this reads `x · y = 0` for the intersection pairing
  (`TauCeti.HomologicalOrientation.intersectionPairing`) when `x` is carried by a closed `A` and `y`
  by a set disjoint from `A`
  (`TauCeti.HomologicalOrientation.intersectionPairing_eq_zero_of_isClosed`), and likewise for the
  intersection form of a closed oriented four-manifold on `H₂(M; ℤ)`, whose classes have chain
  coefficients `ULift ℤ` (`TauCeti.HomologicalOrientation.intersectionForm_eq_zero_of_isClosed`).
  The class `f_*[P]` of a map from a closed oriented manifold is carried by its image
  (`TauCeti.HomologicalOrientation.mapFundamentalClass_mem_range`), so closed surfaces with disjoint
  images, for instance two disjoint embedded closed pseudoholomorphic curves, have intersection
  number zero
  (`TauCeti.HomologicalOrientation.intersectionForm_mapFundamentalClass_eq_zero_of_disjoint`).
* **Products.** In a closed oriented product four-manifold `A × B` with `B` path connected and not a
  single point, two surfaces whose components in `B` are null-homotopic can be moved to disjoint
  slices `A × {b}` and `A × {b'}`, so their intersection number is zero
  (`TauCeti.HomologicalOrientation.`
  `intersectionForm_mapFundamentalClass_eq_zero_of_nullhomotopic_snd`). Likewise for the components
  in `A`, when `A` is path connected and not a single point (`TauCeti.HomologicalOrientation.`
  `intersectionForm_mapFundamentalClass_eq_zero_of_nullhomotopic_fst`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3: Poincaré duality (Theorem 3.35), the naturality of the duality maps along
  inclusions of open sets used in its proof (Lemma 3.36), and the identity
  `⟨ψ, x ⌢ φ⟩ = ⟨φ ⌣ ψ, x⟩` relating cap products to the cup pairing.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Module TopologicalSpace Topology Set AlgebraicTopology

namespace TauCeti.HomologicalOrientation

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n) (L : ModuleCat.{0} ℤ)

/-- **Capping with `[M]` a class supported in an open set.** Let `K` be a compact subset of an open
`V ⊆ M` and `β ∈ Hᵖ(V, V ∖ K; L)`. Extend `β` by excision to a class of `Hᵖ(M, M ∖ K; L)` and read
it in `Hᵖ(M; L)`. Its cap product with `[M]` is the image in `H_q(M; L)` of the cap product of `β`
with the fundamental class of `V` along `K`. -/
theorem singularCapAddHom_singularCohomologyπ_eq_map_capOn {p q : ℕ} (h : p + q = n) (V : Opens M)
    (K : Compacts (TopCat.of V))
    (β : (TopPair.ofSubset (K : Set (TopCat.of V))ᶜ).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) :
    (TopCat.of M).singularCapAddHom ℤ (ρ_ _).inv (ρ_ L).hom h (o.fundamentalClass hn)
        ((TopPair.ofSubset (K.map _ (TopCat.ofHom
          (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M))).hom.continuous : Set (TopCat.of M))ᶜ)
          |>.singularCohomologyπ _ ℤ L p
          ((TopCat.singularCohomologyComplCompactsMapIso _ ℤ L
            (V.isOpenEmbedding' : IsOpenEmbedding (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M)))
            K p).inv β)) =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of V ⟶ TopCat.of M)
        (((o.relativeClassFamily hn).comap
          (V.isOpenEmbedding' : IsOpenEmbedding (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M))))
          |>.capOn L K p q h β) := by
  have hj : IsOpenEmbedding (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M)) :=
    V.isOpenEmbedding'
  have hext := ConcreteCategory.congr_hom
    ((o.relativeClassFamily hn).capOn_comap_comp_singularHomologyMap L hj h K) β
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    (o.relativeClassFamily hn).capOn_apply L,
    relativeClassFamily_apply, ← o.singularHomologyπ_fundamentalClass hn] at hext
  -- The ambient space `(TopPair.ofSubset _).fst` of the pair is `TopCat.of M` only after unfolding
  -- `TopPair.ofSubset`, so the steps are composed with `Eq.trans` and not by rewriting.
  exact (TopCat.singularCapAddHom_apply ..).trans <| (ConcreteCategory.congr_hom
    (TopPair.singularCap_singularCohomologyπ _ ℤ (ρ_ _).inv (ρ_ L).hom p q n h
      ((TopCat.singularCohomologyComplCompactsMapIso _ ℤ L hj K p).inv β))
      (o.fundamentalClass hn)).trans <| (ConcreteCategory.comp_apply _ _ _).trans hext.symm

/-- **The Poincaré dual of a class carried by an open set is supported in it.** On a closed
oriented manifold `M`, if `[M] ⌢ α` lies in the image of `H_q(V; L)` for an open `V ⊆ M`, then
`α ∈ Hᵖ(M; L)` is the image of a relative class of `Hᵖ(M, M ∖ K; L)` for some compact `K ⊆ V`. -/
theorem exists_singularCohomologyπ_eq_of_singularCapAddHom_mem_range {p q : ℕ} (h : p + q = n)
    (V : Opens M)
    (α : (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p)
    (hα : (TopCat.of M).singularCapAddHom ℤ (ρ_ _).inv (ρ_ L).hom h (o.fundamentalClass hn) α ∈
      Set.range (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of V ⟶ TopCat.of M)).hom) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ V ∧
      ∃ γ : (TopPair.ofSubset (Kᶜ : Set (TopCat.of M))).singularCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p,
        (TopPair.ofSubset (Kᶜ : Set (TopCat.of M))).singularCohomologyπ _ ℤ L p γ = α := by
  obtain ⟨y, hy⟩ := hα
  have hj : IsOpenEmbedding (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M)) :=
    V.isOpenEmbedding'
  obtain ⟨b, rfl⟩ := (((o.isGenerating_relativeClassFamily hn).comap hj).bijective_dualityMap
    ULift.moduleEquiv hn L p q h).2 y
  obtain ⟨K, -, β, rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq b ⊥
  rw [← ConcreteCategory.comp_apply (TopCat.compactSupportCohomologyι p K),
    RelativeClassFamily.compactSupportCohomologyι_dualityMap] at hy
  refine ⟨K.map _ (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M))).hom.continuous,
    (K.map _ _).isCompact, ?_,
    (TopCat.singularCohomologyComplCompactsMapIso _ ℤ L hj K p).inv β, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.property
  · exact (o.bijective_singularCapAddHom_fundamentalClass hn L p q h).1
      ((o.singularCapAddHom_singularCohomologyπ_eq_map_capOn hn L h V K β).trans hy)

/-- **The Poincaré dual of a class supported in a compact set is carried by its open
neighbourhoods.** On a closed oriented manifold `M`, let `K` be a compact subset of an open `V`. If
`α ∈ Hᵖ(M; L)` is the image of a relative class of `Hᵖ(M, M ∖ K; L)`, then `[M] ⌢ α` lies in the
image of `H_q(V; L)`. This is the converse of
`TauCeti.HomologicalOrientation.exists_singularCohomologyπ_eq_of_singularCapAddHom_mem_range`. -/
theorem singularCapAddHom_singularCohomologyπ_mem_range {p q : ℕ} (h : p + q = n) {K : Set M}
    (hK : IsCompact K) (V : Opens M) (hKV : K ⊆ V)
    (γ : (TopPair.ofSubset (Kᶜ : Set (TopCat.of M))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) :
    (TopCat.of M).singularCapAddHom ℤ (ρ_ _).inv (ρ_ L).hom h (o.fundamentalClass hn)
        ((TopPair.ofSubset (Kᶜ : Set (TopCat.of M))).singularCohomologyπ _ ℤ L p γ) ∈
      Set.range (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of V ⟶ TopCat.of M)).hom := by
  have hj : IsOpenEmbedding (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M)) :=
    V.isOpenEmbedding'
  -- `K` is the image of a compact subset `K'` of `V`. The map `Opens.inclusion' V` of the lemma is
  -- by definition `TopCat.ofHom ⟨Subtype.val, _⟩`; the type ascription restates the lemma in this
  -- form, so that after substituting `K` the goal matches the cap product formula below.
  obtain ⟨K', rfl⟩ : ∃ K' : Compacts (TopCat.of V), (K'.map _
      (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M))).hom.continuous : Set M) = K :=
    Opens.exists_compacts_map_inclusion'_eq (X := TopCat.of M) (K := ⟨K, hK⟩) hKV
  have := o.singularCapAddHom_singularCohomologyπ_eq_map_capOn hn L h V K'
    ((TopCat.singularCohomologyComplCompactsMapIso _ ℤ L hj K' p).hom γ)
  rw [Iso.hom_inv_id_apply] at this
  exact ⟨_, this.symm⟩

/-- **When a Poincaré dual is carried by an open set.** On a closed oriented manifold `M`, the
Poincaré dual `[M] ⌢ α` of `α ∈ Hᵖ(M; L)` lies in the image of `H_q(V; L)`, for an open `V`, exactly
when `α` restricts to zero on the complement of some compact subset of `V`. -/
theorem singularCapAddHom_mem_range_iff {p q : ℕ} (h : p + q = n) (V : Opens M)
    (α : (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) :
    (TopCat.of M).singularCapAddHom ℤ (ρ_ _).inv (ρ_ L).hom h (o.fundamentalClass hn) α ∈
        Set.range (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map
          (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of V ⟶ TopCat.of M)).hom ↔
      ∃ K : Set M, IsCompact K ∧ K ⊆ V ∧ TopCat.singularCohomologyMap
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
          TopCat.of (Kᶜ : Set M) ⟶ TopCat.of M) p α = 0 := by
  -- By `TopPair.ofSubset_map`, the structure map of the pair `(M, M ∖ K)` is the subtype inclusion.
  -- The two are equal by definition, so the lemmas on the exact sequence of the pair apply to
  -- the restriction to `M ∖ K` as it is stated here.
  constructor
  · intro hα
    obtain ⟨K, hK, hKV, γ, rfl⟩ :=
      o.exists_singularCohomologyπ_eq_of_singularCapAddHom_mem_range hn L h V α hα
    exact ⟨K, hK, hKV, TopPair.singularCohomologyπ_comp_singularCohomologyMap_apply _ _ _ _ _ γ⟩
  · rintro ⟨K, hK, hKV, hα⟩
    obtain ⟨γ, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1
      ((TopPair.ofSubset (Kᶜ : Set (TopCat.of M))).singularCohomology_exact_space
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) α hα
    exact o.singularCapAddHom_singularCohomologyπ_mem_range hn L h hK V hKV γ

/- The cap product is stated with the `ℤ`-linear structure `ModuleCat.instLinear` of `ModuleCat ℤ`
as a category of modules; instance search would otherwise find the `ℤ`-linear structure
`Linear.preadditiveIntLinear` of a preadditive category instead. -/
attribute [local instance 1100] ModuleCat.instLinear in
/-- **When an integral Poincaré dual is carried by an open set.** On a closed oriented manifold `M`,
the Poincaré dual `[M]_ℤ ⌢ α` of `α ∈ Hᵖ(M; ℤ)` lies in the image of `H_q(V; ℤ)`, for an open `V`,
exactly when `α` restricts to zero on the complement of some compact subset of `V`. -/
theorem singularCapLinearMap_mem_range_iff {p q : ℕ} (h : p + q = n) (V : Opens M)
    (α : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) p) :
    (TopCat.of M).singularCapLinearMap ℤ h (o.intFundamentalClass hn) α ∈ Set.range
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of V ⟶ TopCat.of M)).hom ↔
      ∃ K : Set M, IsCompact K ∧ K ⊆ V ∧ TopCat.singularCohomologyMap
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
          TopCat.of (Kᶜ : Set M) ⟶ TopCat.of M) p α = 0 := by
  obtain ⟨α', rfl⟩ := ((TopCat.of M).integralCohomologyEquiv p).surjective α
  rw [o.singularCapLinearMap_intFundamentalClass_integralCohomologyEquiv hn h α']
  refine (o.singularCapAddHom_mem_range_iff hn _ h V α').trans ?_
  simp only [← TopCat.integralCohomologyEquiv_naturality, map_eq_zero_iff _
    (LinearEquiv.injective _)]

/-- **When a Poincaré dual is carried by an open set**, for cohomology with coefficients
`ModuleCat.of ℤ ℤ`: the Poincaré dual of `α ∈ Hᵖ(M; ℤ)` lies in the image of `H_q(V; ℤ)`, for an
open `V`, exactly when `α` restricts to zero on the complement of some compact subset of `V`. -/
theorem intCohomologyPoincareDualEquiv_mem_range_iff {p q : ℕ} (h : p + q = n) (V : Opens M)
    (α : (TopCat.of M).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) p) :
    o.intCohomologyPoincareDualEquiv hn h α ∈ Set.range
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of V ⟶ TopCat.of M)).hom ↔
      ∃ K : Set M, IsCompact K ∧ K ⊆ V ∧ TopCat.singularCohomologyMap
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
          TopCat.of (Kᶜ : Set M) ⟶ TopCat.of M) p α = 0 := by
  rw [intCohomologyPoincareDualEquiv_apply, poincareDualEquiv_apply,
    singularCapLinearMap_mem_range_iff]
  refine exists_congr fun K ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← TopCat.uliftIntegralCohomologyEquiv_naturality, map_eq_zero_iff _
    (LinearEquiv.injective _), ← ConcreteCategory.comp_apply,
    ← TopCat.uliftIntCohomologyIso_inv_naturality, ConcreteCategory.comp_apply]
  rw [← Iso.symm_hom, ← Iso.toLinearEquiv_apply, map_eq_zero_iff _ (LinearEquiv.injective _)]

/-- **The Poincaré dual of a class carried by an open set vanishes away from it.** On a closed
oriented manifold `M`, if `[M] ⌢ α` lies in the image of `H_q(V; L)` for an open `V ⊆ M`, then
`α ∈ Hᵖ(M; L)` pulls back to zero along every continuous map whose range is disjoint from `V`. -/
theorem singularCohomologyMap_eq_zero_of_singularCapAddHom_mem_range {p q : ℕ} (h : p + q = n)
    (V : Opens M)
    (α : (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p)
    (hα : (TopCat.of M).singularCapAddHom ℤ (ρ_ _).inv (ρ_ L).hom h (o.fundamentalClass hn) α ∈
      Set.range (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of V ⟶ TopCat.of M)).hom)
    {Y : TopCat.{0}} (f : Y ⟶ TopCat.of M) (hf : Disjoint (Set.range f) V) :
    TopCat.singularCohomologyMap f p α = 0 := by
  obtain ⟨K, -, hKV, γ, rfl⟩ :=
    o.exists_singularCohomologyπ_eq_of_singularCapAddHom_mem_range hn L h V α hα
  -- `f` maps all of `Y` into `M ∖ K`, so it pulls the relative class `γ` back to `Hᵖ(Y, Y)`,
  -- whose map to `Hᵖ(Y)` is the zero morphism; `exact` evaluates it at the pulled-back class.
  rw [← TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap f
    (A := (Kᶜ : Set (TopCat.of M))) (B := Set.univ)
    fun y _ hK ↦ Set.disjoint_left.1 hf ⟨y, rfl⟩ (hKV hK)]
  exact ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_ofSubset_univ _ _) _

attribute [local instance 1100] ModuleCat.instLinear in
/-- **The integral Poincaré dual of a class carried by an open set vanishes away from it.** On a
closed oriented manifold `M`, if `[M]_ℤ ⌢ α` lies in the image of `H_q(V; ℤ)` for an open
`V ⊆ M`, then `α ∈ Hᵖ(M; ℤ)` pulls back to zero along every continuous map whose range is
disjoint from `V`. -/
theorem singularCohomologyMap_eq_zero_of_singularCapLinearMap_mem_range {p q : ℕ}
    (h : p + q = n) (V : Opens M)
    (α : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) p)
    (hα : (TopCat.of M).singularCapLinearMap ℤ h (o.intFundamentalClass hn) α ∈ Set.range
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of V ⟶ TopCat.of M)).hom)
    {Y : TopCat.{0}} (f : Y ⟶ TopCat.of M) (hf : Disjoint (Set.range f) V) :
    TopCat.singularCohomologyMap f p α = 0 := by
  obtain ⟨α', rfl⟩ := ((TopCat.of M).integralCohomologyEquiv p).surjective α
  rw [o.singularCapLinearMap_intFundamentalClass_integralCohomologyEquiv hn h α'] at hα
  rw [← TopCat.integralCohomologyEquiv_naturality,
    o.singularCohomologyMap_eq_zero_of_singularCapAddHom_mem_range hn _ h V α' hα f hf, map_zero]

/- The cup pairing and the cap product use the `ℤ`-linear structure `ModuleCat.instLinear` of
`ModuleCat ℤ` as a category of modules; instance search would otherwise find the `ℤ`-linear
structure `Linear.preadditiveIntLinear` of a preadditive category instead. -/
attribute [local instance 1100] ModuleCat.instLinear in
/-- **Disjoint cycles have intersection number zero.** On a closed oriented manifold `M`, let
`[M]_ℤ ⌢ α` be carried by a subset `A` and `[M]_ℤ ⌢ β` by an open set `V` disjoint from `A`. Then
the cup pairing `⟨α ⌣ β, [M]_ℤ⟩` vanishes. -/
theorem singularCupPairing_intFundamentalClass_eq_zero_of_disjoint {p q : ℕ} (h : p + q = n)
    {A : Set M} {V : Opens M} (hAV : Disjoint A V)
    (α : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) p)
    (hα : (TopCat.of M).singularCapLinearMap ℤ h (o.intFundamentalClass hn) α ∈ Set.range
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of A ⟶ TopCat.of M)).hom)
    (β : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) q)
    (hβ : (TopCat.of M).singularCapLinearMap ℤ ((add_comm q p).trans h) (o.intFundamentalClass hn)
      β ∈ Set.range
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of V ⟶ TopCat.of M)).hom) :
    (TopCat.of M).singularCupPairing ℤ h (o.intFundamentalClass hn) α β = 0 := by
  obtain ⟨y, hy⟩ := hα
  rw [TopCat.singularCupPairing_eq_singularKronecker_singularCapLinearMap, ← hy]
  have hk := TopCat.singularKronecker_naturality
    (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of A ⟶ TopCat.of M) ℤ q β
  rw [o.singularCohomologyMap_eq_zero_of_singularCapLinearMap_mem_range hn _ V β hβ _
    (by simpa using hAV), map_zero] at hk
  exact (ConcreteCategory.congr_hom hk.symm y).trans (by simp)

/- The cup pairing and the cap product use the `ℤ`-linear structure `ModuleCat.instLinear` of
`ModuleCat ℤ` as a category of modules; instance search would otherwise find the `ℤ`-linear
structure `Linear.preadditiveIntLinear` of a preadditive category instead. -/
attribute [local instance 1100] ModuleCat.instLinear in
/-- **Disjoint cycles have intersection number zero**, for a closed carrier. On a closed oriented
manifold `M`, let `[M]_ℤ ⌢ α` be carried by a closed subset `A` and `[M]_ℤ ⌢ β` by a subset `B`
disjoint from `A`. Then the cup pairing `⟨α ⌣ β, [M]_ℤ⟩` vanishes. -/
theorem singularCupPairing_intFundamentalClass_eq_zero_of_isClosed {p q : ℕ} (h : p + q = n)
    {A B : Set M} (hA : IsClosed A) (hAB : Disjoint A B)
    (α : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) p)
    (hα : (TopCat.of M).singularCapLinearMap ℤ h (o.intFundamentalClass hn) α ∈ Set.range
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of A ⟶ TopCat.of M)).hom)
    (β : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) q)
    (hβ : (TopCat.of M).singularCapLinearMap ℤ ((add_comm q p).trans h) (o.intFundamentalClass hn)
      β ∈ Set.range
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of B ⟶ TopCat.of M)).hom) :
    (TopCat.of M).singularCupPairing ℤ h (o.intFundamentalClass hn) α β = 0 := by
  refine o.singularCupPairing_intFundamentalClass_eq_zero_of_disjoint hn h
    (V := ⟨Aᶜ, hA.isOpen_compl⟩) disjoint_compl_right α hα β ?_
  -- A class carried by `B` is carried by the open complement of `A`, which contains `B`.
  obtain ⟨y, hy⟩ := hβ
  rw [← hy]
  let i : TopCat.of B ⟶ TopCat.of (Aᶜ : Set M) := TopCat.ofHom
    ⟨Set.inclusion (Set.subset_compl_iff_disjoint_left.2 hAB), continuous_inclusion _⟩
  have hi : i ≫ TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ =
      TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ := TopCat.ext fun _ ↦ rfl
  refine ⟨((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map i y, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hi]

/- The intersection pairing is stated with the `ℤ`-linear structure `ModuleCat.instLinear` of
`ModuleCat ℤ` as a category of modules; instance search would otherwise find the `ℤ`-linear
structure `Linear.preadditiveIntLinear` of a preadditive category instead. -/
attribute [local instance 1100] ModuleCat.instLinear in
/-- **Disjoint cycles have intersection number zero**, in the intersection pairing. On a closed
oriented manifold `M` of dimension `p + p`, let `x ∈ H_p(M; ℤ)` be carried by a closed subset `A`
and `y` by a subset `B` disjoint from `A`. Then `x · y = 0`. -/
theorem intersectionPairing_eq_zero_of_isClosed {p : ℕ} (h : p + p = n) {A B : Set M}
    (hA : IsClosed A) (hAB : Disjoint A B)
    {x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of M)}
    (hx : x ∈ Set.range
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of A ⟶ TopCat.of M)).hom)
    (hy : y ∈ Set.range
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of B ⟶ TopCat.of M)).hom) :
    o.intersectionPairing hn h x y = 0 := by
  rw [intersectionPairing_apply]
  refine o.singularCupPairing_intFundamentalClass_eq_zero_of_isClosed hn h hA hAB _ ?_ _ ?_
  · rwa [← poincareDualEquiv_apply, LinearEquiv.apply_symm_apply]
  · rwa [← poincareDualEquiv_apply, LinearEquiv.apply_symm_apply]

/-- **Disjoint surfaces have intersection number zero** in a closed oriented four-manifold. Let
`x ∈ H₂(M; ℤ)` be carried by a closed subset `A` and `y` by a subset `B` disjoint from `A`, for
instance the classes of two disjoint closed embedded surfaces. Then `x · y = 0` for the
intersection form of `M`. -/
theorem intersectionForm_eq_zero_of_isClosed (h : 2 + 2 = n) {A B : Set M} (hA : IsClosed A)
    (hAB : Disjoint A B) {x y : secondHomology M}
    (hx : x ∈ Set.range
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of A ⟶ TopCat.of M)).hom)
    (hy : y ∈ Set.range
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of B ⟶ TopCat.of M)).hom) :
    o.intersectionForm hn h x y = 0 := by
  -- A class carried by `C` with chain coefficients `ULift ℤ` is carried by `C` with chain
  -- coefficients `ℤ`, since the change of coefficients is natural.
  have carried {C : Set M} {z : secondHomology M} (hz : z ∈ Set.range
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of C ⟶ TopCat.of M)).hom) :
      (uliftIntHomologyIso (TopCat.of M) 2).hom.hom z ∈ Set.range
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of C ⟶ TopCat.of M)).hom := by
    obtain ⟨z', rfl⟩ := hz
    refine ⟨(uliftIntHomologyIso (TopCat.of C) 2).hom.hom z', ?_⟩
    rw [uliftIntHomologyIso_hom, uliftIntHomologyIso_hom]
    exact (ConcreteCategory.congr_hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map
      uliftIntIso.hom).naturality (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)) z').symm
  rw [intersectionForm_apply]
  exact o.intersectionPairing_eq_zero_of_isClosed hn h hA hAB (carried hx) (carried hy)

/-! ### Classes of maps from closed manifolds -/

section Maps

variable {P G : Type} [TopologicalSpace P] [T2Space P] [CompactSpace P] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace G P]

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space A] [T2Space B]
  [CompactSpace A] [CompactSpace B] [ChartedSpace E (A × B)]
  (oAB : HomologicalOrientation (A × B) E n)

variable {P' G' : Type} [TopologicalSpace P'] [T2Space P'] [CompactSpace P']
  [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G'] [ChartedSpace G' P']
  (oP : HomologicalOrientation P G 2) (oP' : HomologicalOrientation P' G' 2)
  (hG : finrank ℝ G = 2) (hG' : finrank ℝ G' = 2)

/-- **Closed surfaces with disjoint images have intersection number zero** in a closed oriented
four-manifold. -/
theorem intersectionForm_mapFundamentalClass_eq_zero_of_disjoint (h : 2 + 2 = n) {f : C(P, M)}
    {f' : C(P', M)} (hd : Disjoint (Set.range f) (Set.range f')) :
    o.intersectionForm hn h (oP.mapFundamentalClass hG f) (oP'.mapFundamentalClass hG' f') = 0 :=
  o.intersectionForm_eq_zero_of_isClosed hn h (isCompact_range f.continuous).isClosed hd
    (oP.mapFundamentalClass_mem_range hG f) (oP'.mapFundamentalClass_mem_range hG' f')

/-- **Surfaces with null-homotopic second components have intersection number zero** in a closed
oriented product four-manifold `A × B`, for `B` path connected with more than one point: they are
homotopic to surfaces in disjoint slices `A × {b}` and `A × {b'}`. In particular the class of such a
surface has square zero. -/
theorem intersectionForm_mapFundamentalClass_eq_zero_of_nullhomotopic_snd [PathConnectedSpace B]
    [Nontrivial B] (h : 2 + 2 = n) {f : C(P, A × B)} {f' : C(P', A × B)}
    (hf : (ContinuousMap.snd.comp f).Nullhomotopic)
    (hf' : (ContinuousMap.snd.comp f').Nullhomotopic) :
    oAB.intersectionForm hn h (oP.mapFundamentalClass hG f) (oP'.mapFundamentalClass hG' f') =
      0 := by
  obtain ⟨b, b', hb⟩ := exists_pair_ne B
  rw [oP.mapFundamentalClass_eq_of_homotopic hG (hf.homotopic_prodMk_const b),
    oP'.mapFundamentalClass_eq_of_homotopic hG' (hf'.homotopic_prodMk_const b')]
  refine oAB.intersectionForm_mapFundamentalClass_eq_zero_of_disjoint hn oP oP' hG hG' h ?_
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact hb (congrArg Prod.snd hy).symm

/-- **Surfaces with null-homotopic first components have intersection number zero** in a closed
oriented product four-manifold `A × B`, for `A` path connected with more than one point: they are
homotopic to surfaces in disjoint slices `{a} × B` and `{a'} × B`. In particular the class of such a
surface has square zero. -/
theorem intersectionForm_mapFundamentalClass_eq_zero_of_nullhomotopic_fst [PathConnectedSpace A]
    [Nontrivial A] (h : 2 + 2 = n) {f : C(P, A × B)} {f' : C(P', A × B)}
    (hf : (ContinuousMap.fst.comp f).Nullhomotopic)
    (hf' : (ContinuousMap.fst.comp f').Nullhomotopic) :
    oAB.intersectionForm hn h (oP.mapFundamentalClass hG f) (oP'.mapFundamentalClass hG' f') =
      0 := by
  obtain ⟨a, a', ha⟩ := exists_pair_ne A
  rw [oP.mapFundamentalClass_eq_of_homotopic hG (hf.homotopic_const_prodMk a),
    oP'.mapFundamentalClass_eq_of_homotopic hG' (hf'.homotopic_const_prodMk a')]
  refine oAB.intersectionForm_mapFundamentalClass_eq_zero_of_disjoint hn oP oP' hG hG' h ?_
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact ha (congrArg Prod.fst hy).symm

end Maps

end TauCeti.HomologicalOrientation
