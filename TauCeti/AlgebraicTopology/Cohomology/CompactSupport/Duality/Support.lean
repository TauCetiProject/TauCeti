/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntersectionForm

/-!
# Poincaré duals of classes carried by a subset

Let `M` be a closed manifold of dimension `n` with a homological orientation `o`, and `p + q = n`.
A homology class `x ∈ H_q(M; L)` is *carried* by a subset `A ⊆ M` when it is the image of a class
of `H_q(A; L)` under the inclusion. This file shows that the Poincaré dual of a class carried by an
open set `V` is supported in a compact subset of `V`, and deduces that duals of classes carried by
disjoint sets, one of them open (or the other closed), have vanishing cup pairing: such disjoint
cycles have intersection number zero.

* **Support.** If `[M] ⌢ α` is carried by an open `V`, then `α ∈ Hᵖ(M; L)` is the image of a
  relative class of `Hᵖ(M, M ∖ K; L)` for a compact `K ⊆ V`
  (`TauCeti.HomologicalOrientation.exists_singularCohomologyπ_eq_of_singularCapAddHom_mem_range`).
  Indeed, by Poincaré duality for `V` with the restricted orientation, the class carried by `V` is
  the cap product of a compactly supported class of `V` with the fundamental class of `V`, and the
  duality maps commute with extending compactly supported classes from `V` to `M`
  (`TauCeti.RelativeClassFamily.capOn_comap_comp_singularHomologyMap`). Capping
  with `[M]` is injective, which identifies `α` with the extended class.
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
* **Products.** In a closed oriented product four-manifold `A × B`, two surfaces whose components in
  `B` are null-homotopic can be moved to disjoint slices `A × {b}` and `A × {b'}`, so their
  intersection number is zero (`TauCeti.HomologicalOrientation.`
  `intersectionForm_mapFundamentalClass_eq_zero_of_nullhomotopic_snd`), and likewise for the
  components in `A` (`TauCeti.HomologicalOrientation.`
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
  let μ := o.relativeClassFamily hn
  obtain ⟨b, rfl⟩ := (((o.isGenerating_relativeClassFamily hn).comap hj).bijective_dualityMap
    ULift.moduleEquiv hn L p q h).2 y
  obtain ⟨K, -, β, rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq b ⊥
  rw [← ConcreteCategory.comp_apply (TopCat.compactSupportCohomologyι p K),
    RelativeClassFamily.compactSupportCohomologyι_dualityMap] at hy
  have hext := ConcreteCategory.congr_hom
    (μ.capOn_comap_comp_singularHomologyMap L hj h K) β
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, μ.capOn_apply L,
    relativeClassFamily_apply, ← o.singularHomologyπ_fundamentalClass hn] at hext
  replace hext := hext.symm.trans hy
  refine ⟨K.map _ (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M))).hom.continuous,
    (K.map _ _).isCompact, ?_,
    (TopCat.singularCohomologyComplCompactsMapIso _ ℤ L hj K p).inv β, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.property
  · refine (o.bijective_singularCapAddHom_fundamentalClass hn L p q h).1 ?_
    have := ConcreteCategory.congr_hom (TopPair.singularCap_singularCohomologyπ _ ℤ (ρ_ _).inv
      (ρ_ L).hom p q n h ((TopCat.singularCohomologyComplCompactsMapIso _ ℤ L hj K p).inv β))
      (o.fundamentalClass hn)
    exact (TopCat.singularCapAddHom_apply ..).trans (this.trans hext)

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

/-- **The image of the fundamental class is carried by the image of the map**: `f_*[P]` is the
image of a class of `H_k(f(P); ℤ)` under the inclusion, since `f` factors through its image. -/
theorem mapFundamentalClass_mem_range {X : Type} [TopologicalSpace X] {k : ℕ}
    (oP : HomologicalOrientation P G k) (hG : finrank ℝ G = k) (f : C(P, X)) :
    oP.mapFundamentalClass hG f ∈ Set.range
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
          TopCat.of (Set.range f) ⟶ TopCat.of X)).hom := by
  let g : C(P, Set.range f) := ⟨Set.rangeFactorization f, f.continuous.subtype_mk _⟩
  have hg : (⟨Subtype.val, continuous_subtypeVal⟩ : C(Set.range f, X)).comp g = f :=
    ContinuousMap.ext fun _ ↦ rfl
  exact ⟨oP.mapFundamentalClass hG g, by rw [← mapFundamentalClass_comp, hg]⟩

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

omit [CompactSpace P] [T2Space P] [T2Space A] [T2Space B] [CompactSpace A] [CompactSpace B] in
/-- A map into `A × B` with null-homotopic second component is homotopic to a map into any given
slice `A × {b}`, for `B` path connected. -/
private theorem homotopic_prodMk_const_of_nullhomotopic_snd [PathConnectedSpace B] {f : C(P, A × B)}
    (hf : (ContinuousMap.snd.comp f).Nullhomotopic) (b : B) :
    f.Homotopic ((ContinuousMap.fst.comp f).prodMk (.const P b)) := by
  obtain ⟨c, hc⟩ := hf
  exact (ContinuousMap.Homotopic.refl (ContinuousMap.fst.comp f)).prodMk
    (hc.trans ⟨(PathConnectedSpace.somePath c b).toHomotopyConst⟩)

omit [CompactSpace P] [T2Space P] [T2Space A] [T2Space B] [CompactSpace A] [CompactSpace B] in
/-- A map into `A × B` with null-homotopic first component is homotopic to a map into any given
slice `{a} × B`, for `A` path connected. -/
private theorem homotopic_const_prodMk_of_nullhomotopic_fst [PathConnectedSpace A] {f : C(P, A × B)}
    (hf : (ContinuousMap.fst.comp f).Nullhomotopic) (a : A) :
    f.Homotopic ((ContinuousMap.const P a).prodMk (ContinuousMap.snd.comp f)) := by
  obtain ⟨c, hc⟩ := hf
  exact (hc.trans ⟨(PathConnectedSpace.somePath c a).toHomotopyConst⟩).prodMk
    (ContinuousMap.Homotopic.refl (ContinuousMap.snd.comp f))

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
  rw [oP.mapFundamentalClass_eq_of_homotopic hG (homotopic_prodMk_const_of_nullhomotopic_snd hf b),
    oP'.mapFundamentalClass_eq_of_homotopic hG'
      (homotopic_prodMk_const_of_nullhomotopic_snd hf' b')]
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
  rw [oP.mapFundamentalClass_eq_of_homotopic hG (homotopic_const_prodMk_of_nullhomotopic_fst hf a),
    oP'.mapFundamentalClass_eq_of_homotopic hG'
      (homotopic_const_prodMk_of_nullhomotopic_fst hf' a')]
  refine oAB.intersectionForm_mapFundamentalClass_eq_zero_of_disjoint hn oP oP' hG hG' h ?_
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact ha (congrArg Prod.fst hy).symm

end Maps

end TauCeti.HomologicalOrientation
