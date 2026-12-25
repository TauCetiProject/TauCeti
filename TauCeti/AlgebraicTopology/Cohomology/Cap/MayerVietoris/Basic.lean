/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.MayerVietoris.Local
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Compl
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.MayerVietoris
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Basic

/-! # Poincaré duality and the signed Mayer–Vietoris connecting square

Let `μ` be a compatible family of classes `μ_K ∈ H_d(M, M ∖ K; G)`, for `K ⊆ M` compact, with
coefficients in a module over a commutative ring `Λ`. For open sets `U` and `V` covering `M`,
`TauCeti.RelativeClassFamily.dualityMap_mayerVietorisδ` states that the duality maps of `M` and of
`U ∩ V` intertwine the Mayer–Vietoris connecting maps of cohomology with compact supports and of
singular homology, with sign `(-1) ^ (p + 1)` in degrees `p + (q + 1) = d`. The equality takes place
in the homology of the original intersection, for every coefficient module `L` over `Λ`. The
space `M` is only assumed Hausdorff; no manifold structure is needed.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial Topology TopologicalSpace

namespace TauCeti
namespace CapMayerVietoris

open _root_.TopCat TopPair

universe w

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {X : TopCat.{w}}

private def supportCover (U V : Opens X) (K N : Set X) : Fin 3 → Set X :=
  ![(U : Set X) ∩ V, (U : Set X) \ N, (V : Set X) \ K]

private lemma supportCover_isOpen (U V : Opens X) {K N : Set X}
    (hK : IsClosed K) (hN : IsClosed N) (i : Fin 3) :
    IsOpen (supportCover U V K N i) := by
  fin_cases i
  · exact U.isOpen.inter V.isOpen
  · exact IsOpen.sdiff U.isOpen hN
  · exact IsOpen.sdiff V.isOpen hK

private lemma supportCover_iUnion (U V : Opens X) {K N : Set X}
    (hKN : K ⊆ U) (hNV : N ⊆ V) (hUV : U ⊔ V = ⊤) :
    ⋃ i, supportCover U V K N i = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases hu : x ∈ U
  · by_cases hv : x ∈ V
    · exact Set.mem_iUnion.mpr ⟨0, hu, hv⟩
    · exact Set.mem_iUnion.mpr ⟨1, hu, fun hn ↦ hv (hNV hn)⟩
  · have hv : x ∈ V := by
      have hx : x ∈ U ⊔ V := hUV ▸ Set.mem_univ x
      exact hx.resolve_left hu
    exact Set.mem_iUnion.mpr ⟨2, hv, fun hk ↦ hu (hKN hk)⟩

private lemma supportCover_subordinate (U V : Opens X) (K N : Set X) (m : ℕ)
    (σ : (X.smallSingularSubcomplex (supportCover U V K N) : SSet) _⦋m⦌) :
    (Set.range (X.toSSetObjEquiv _ σ.val) ⊆ U ∨
      Set.range (X.toSSetObjEquiv _ σ.val) ⊆ Kᶜ) ∧
    (Set.range (X.toSSetObjEquiv _ σ.val) ⊆ V ∨
      Set.range (X.toSSetObjEquiv _ σ.val) ⊆ Nᶜ) ∧
    (Set.range (X.toSSetObjEquiv _ σ.val) ⊆ (U ⊓ V : Opens X) ∨
      Set.range (X.toSSetObjEquiv _ σ.val) ⊆ (K ∩ N)ᶜ) := by
  obtain ⟨i, hi⟩ :=
    (TopCat.mem_smallSingularSubcomplex_iff X (supportCover U V K N) σ.val).1 σ.property
  fin_cases i
  · exact ⟨Or.inl (hi.trans Set.inter_subset_left), Or.inl (hi.trans Set.inter_subset_right),
      Or.inl hi⟩
  · exact ⟨Or.inl (hi.trans Set.sdiff_subset), Or.inr (hi.trans (Set.sdiff_subset_compl _ _)),
      Or.inr fun x hx hkn ↦ (hi hx).2 hkn.2⟩
  · exact ⟨Or.inr (hi.trans (Set.sdiff_subset_compl _ _)), Or.inl (hi.trans Set.sdiff_subset),
      Or.inr fun x hx hkn ↦ (hi hx).2 hkn.1⟩

section Manifold

variable {Λ : Type w} [CommRing Λ] {G : ModuleCat.{w} Λ} {M : Type w} [TopologicalSpace M] {d : ℕ}
  (μ : RelativeClassFamily G M d)

local notation "Mₜ" => TopCat.of M

/-- The preimage in an open `W` of a compact set contained in `W`. -/
private abbrev preimageOf (W : Opens Mₜ) (K : Compacts Mₜ) (hKW : (K : Set Mₜ) ⊆ W) :
    Compacts ((Opens.toTopCat Mₜ).obj W) :=
  W.isOpenEmbedding.preimageCompacts K.isCompact fun x hx ↦ ⟨⟨x, hKW hx⟩, rfl⟩

private def openClass [T2Space M] (W : Opens Mₜ) (K : Compacts Mₜ) (hKW : (K : Set Mₜ) ⊆ W) :
    ((openSubspacePair W (K : Set Mₜ)ᶜ).singularChainComplex G).homology d :=
  -- By `openSubspacePair_compl` (rfl), this is `localHomology` along
  -- `Opens.inclusion' W ⁻¹' K`.
  (show localHomology (A := ModuleCat.{w} Λ) G (Opens.inclusion' W ⁻¹' (K : Set Mₜ)) d from
    μ.comap (j := (Opens.inclusion' W).hom) W.isOpenEmbedding (preimageOf W K hKW))

private lemma openClass_map [T2Space M] (W : Opens Mₜ) (K : Compacts Mₜ) (hKW : (K : Set Mₜ) ⊆ W) :
    TopPair.singularHomologyMap
      (openSubspaceInclusion W (K : Set Mₜ)ᶜ) G d (openClass μ W K hKW) = μ K := by
  have hy := μ.localHomologyMap_comap_of_le (j := (Opens.inclusion' W).hom) W.isOpenEmbedding
    (K := preimageOf W K hKW) (L := K) (W.isOpenEmbedding.subset_map_preimageCompacts K.isCompact
      fun x hx ↦ ⟨⟨x, hKW hx⟩, rfl⟩) subset_rfl
  erw [localHomologyMap_def] at hy
  convert hy using 1
  -- Both native pair maps have the open inclusion as their ambient component.
  congr 2

private lemma exists_small_fundamentalCycle (K : Compacts Mₜ) {ι : Type}
    (F : ι → Set Mₜ) (hF : ∀ i, IsOpen (F i)) (hcov : ⋃ i, F i = Set.univ) :
    ∃ z : (((TopPair.toSSetPair.obj (TopPair.ofSubset (K : Set Mₜ)ᶜ)).restrict
        ((Mₜ).smallSingularSubcomplex F)).chainComplex G).cycles d,
      SSetPair.homologyMap
        ((TopPair.toSSetPair.obj (TopPair.ofSubset (K : Set Mₜ)ᶜ)).restrictι
          ((Mₜ).smallSingularSubcomplex F)) G d
        (((((TopPair.toSSetPair.obj (TopPair.ofSubset (K : Set Mₜ)ᶜ)).restrict
          ((Mₜ).smallSingularSubcomplex F)).chainComplex G).homologyπ d) z) =
        μ K := by
  let P := TopPair.ofSubset (K : Set Mₜ)ᶜ
  let S := (Mₜ).smallSingularSubcomplex F
  let Q := (TopPair.toSSetPair.obj P).restrict S
  let j := SSetPair.homologyMap ((TopPair.toSSetPair.obj P).restrictι S) G d
  have : IsIso j := TopPair.isIso_homologyMap_restrictι_smallSingularSubcomplex_ofSubset
    G (K : Set Mₜ)ᶜ F hF hcov d
  obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso j).surjective
    (μ K)
  obtain ⟨z, hz⟩ :=
    (Q.chainComplex G).moduleCat_homologyπ_surjective d y
  exact ⟨z, (congrArg j hz).trans hy⟩

private lemma restriction_small_fundamentalClass (S : (TopCat.toSSet.obj Mₜ).Subcomplex)
    (K K' : Compacts Mₜ) (hKK' : K ≤ K')
    (z : (((TopPair.toSSetPair.obj
        (TopPair.ofSubset (K' : Set Mₜ)ᶜ)).restrict S).chainComplex G).homology d)
    (hz : SSetPair.homologyMap
        ((TopPair.toSSetPair.obj (TopPair.ofSubset (K' : Set Mₜ)ᶜ)).restrictι S)
        G d z = μ K') :
    SSetPair.homologyMap
        ((TopPair.toSSetPair.obj (TopPair.ofSubset (K : Set Mₜ)ᶜ)).restrictι S) G d
      (HomologicalComplex.homologyMap
        (SSetPair.chainComplexMap (restrictSubsetMap S (Set.compl_subset_compl.mpr hKK'))
          G) d z) = μ K := by
  have hc := congrArg (fun f ↦ HomologicalComplex.homologyMap f d)
    (chainComplexMap_restrictSubsetMap_comp_restrictι (R := G) S
      (Set.compl_subset_compl.mpr hKK'))
  simp only [HomologicalComplex.homologyMap_comp] at hc
  have hv := ConcreteCategory.congr_hom hc z
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hz] at hv
  have hr := μ.localHomologyRestriction_apply hKK'
  erw [localHomologyRestriction_def] at hr
  exact hv.trans hr

variable [Linear Λ (ModuleCat.{w} Λ)] (L : ModuleCat.{w} Λ)

private lemma support_excision_preimage (W : Opens Mₜ)
    (K : Compacts Mₜ) (hKW : (K : Set Mₜ) ⊆ W) (p : ℕ) :
    TopCat.singularCohomologyComplRestrict G Λ L (W.isOpenEmbedding.subset_map_preimageCompacts
      K.isCompact
      (fun x hx ↦ ⟨⟨x, hKW hx⟩, rfl⟩)) p ≫
      TopCat.singularCohomologyComplCompactsMap W.isOpenEmbedding.injective
        (preimageOf W K hKW) p =
      TopPair.singularCohomologyMap
        (R := G) (k := Λ) (M := L)
        (openSubspaceInclusion W (K : Set Mₜ)ᶜ) p := by
  -- Complement restriction and excision are defined by these native maps of pairs.
  change TopPair.singularCohomologyMap _ p ≫ TopPair.singularCohomologyMap _ p = _
  erw [← TopPair.singularCohomologyMap_comp]
  apply congrArg (fun f ↦ TopPair.singularCohomologyMap
    (R := G) (k := Λ) (M := L) f p)
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)

variable [ModuleCat.IsStandardLinear.{w} Λ] [MonoidalLinear Λ (ModuleCat.{w} Λ)]

private lemma cap_fundamentalCycle (S : (TopCat.toSSet.obj Mₜ).Subcomplex)
    (K : Compacts Mₜ) (p q : ℕ) (h : p + q = d)
    (α : ((TopPair.ofSubset (K : Set Mₜ)ᶜ).singularCochainComplex G Λ L).cycles p)
    (z : (((TopPair.toSSetPair.obj
        (TopPair.ofSubset (K : Set Mₜ)ᶜ)).restrict S).chainComplex G).cycles d)
    (hz : SSetPair.homologyMap
        ((TopPair.toSSetPair.obj (TopPair.ofSubset (K : Set Mₜ)ᶜ)).restrictι S) G d
        (((((TopPair.toSSetPair.obj
        (TopPair.ofSubset (K : Set Mₜ)ᶜ)).restrict S).chainComplex G).homologyπ d) z) =
      μ K) :
    (((TopCat.toSSet.obj Mₜ).chainComplex L).homologyπ q).hom
      ((ChainComplex.capCycles Λ
          ((TopPair.ofSubset (K : Set Mₜ)ᶜ).alexanderWhitneyDiagonal (ρ_ G).inv)
          ((TopCat.toSSet.obj Mₜ).chainComplexPairing (ρ_ L).hom) p q d h α).hom
        (HomologicalComplex.cyclesMap
          (SSetPair.chainComplexMap
            ((TopPair.toSSetPair.obj (TopPair.ofSubset (K : Set Mₜ)ᶜ)).restrictι S) G) d z)) =
      μ.capOn L K p q h
        (((TopPair.ofSubset (K : Set Mₜ)ᶜ).singularCochainComplex G Λ L).homologyπ p α) := by
  have hc := ConcreteCategory.congr_hom
    (TopPair.singularCap_homologyπ (TopPair.ofSubset (K : Set Mₜ)ᶜ) Λ
      (ρ_ G).inv (ρ_ L).hom p q d h α)
    (HomologicalComplex.cyclesMap (SSetPair.chainComplexMap
      ((TopPair.toSSetPair.obj (TopPair.ofSubset (K : Set Mₜ)ᶜ)).restrictι S) G) d z)
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ← HomologicalComplex.moduleCat_homologyMap_homologyπ, hz] at hc
  rw [RelativeClassFamily.capOn_apply]
  exact hc.symm

variable [T2Space M]

private lemma localized_cap_fundamentalClass (W : Opens Mₜ) (K : Compacts Mₜ)
    (hKW : (K : Set Mₜ) ⊆ W) {ι : Type}
    (F : ι → Set Mₜ) (hF : ∀ i, IsOpen (F i)) (hcov : ⋃ i, F i = Set.univ)
    (hSW : ∀ m (σ : ((Mₜ).smallSingularSubcomplex F : SSet) _⦋m⦌),
      Set.range ((Mₜ).toSSetObjEquiv _ σ.val) ⊆ W ∨
        Set.range ((Mₜ).toSSetObjEquiv _ σ.val) ⊆ (K : Set Mₜ)ᶜ)
    (p q : ℕ) (h : p + q = d)
    (ζ : ((TopPair.ofSubset (K : Set Mₜ)ᶜ).singularCochainComplex G Λ L).cycles p)
    (z : (((TopPair.toSSetPair.obj (TopPair.ofSubset (K : Set Mₜ)ᶜ)).restrict
      ((Mₜ).smallSingularSubcomplex F)).chainComplex G).homology d)
    (hz : SSetPair.homologyMap
        ((TopPair.toSSetPair.obj (TopPair.ofSubset (K : Set Mₜ)ᶜ)).restrictι
          ((Mₜ).smallSingularSubcomplex F)) G d z =
      μ K) :
    capIntoHomology Λ L ((Mₜ).smallSingularSubcomplex F) W
        ⟨(K : Set Mₜ)ᶜ, K.isCompact.isClosed.isOpen_compl⟩ hSW p q d h ζ z =
      (μ.comap (j := (Opens.inclusion' W).hom) W.isOpenEmbedding).capOn
        L (preimageOf W K hKW) p q h (TopPair.singularCohomologyMap
          (openSubspaceInclusion W (K : Set Mₜ)ᶜ) p
          (((TopPair.ofSubset (K : Set Mₜ)ᶜ).singularCochainComplex G Λ L).homologyπ
            p ζ)) := by
  let D : Opens Mₜ := ⟨(K : Set Mₜ)ᶜ, K.isCompact.isClosed.isOpen_compl⟩
  let S := (Mₜ).smallSingularSubcomplex F
  let P := openSubspacePair W D
  let f := openSubspaceInclusion W D
  let T := P.smallSingularSubcomplex (fun i ↦ TopPair.Hom.fst f ⁻¹' F i)
  have hT : T ≤ S.preimage (TopPair.toSSetPair.map f).right := by
    have ht := TopPair.smallSingularSubcomplex_le_preimage f F
    erw [TopPair.smallSingularSubcomplex_eq (TopPair.ofSubset (D : Set Mₜ)) F] at ht
    exact ht
  have : IsIso (SSetPair.homologyMap
      ((TopPair.toSSetPair.obj (TopPair.ofSubset (D : Set Mₜ))).restrictι S) G d) :=
    TopPair.isIso_homologyMap_restrictι_smallSingularSubcomplex_ofSubset
      G (D : Set Mₜ) F hF hcov d
  have : IsIso (SSetPair.homologyMap ((TopPair.toSSetPair.obj P).restrictι T) G d) :=
    TopPair.isIso_homologyMap_restrictι_smallSingularSubcomplex
      G P (fun i ↦ TopPair.Hom.fst f ⁻¹' F i)
      (fun i ↦ (hF i).preimage (TopPair.Hom.fst f).hom.continuous)
      (by erw [← Set.preimage_iUnion, hcov, Set.preimage_univ]) d
  have hy := openClass_map μ W K hKW
  have hc := capIntoHomology_apply_eq_singularCap Λ L S W D T hT hSW p q d h ζ z
    (openClass μ W K hKW) (hz.trans hy.symm)
  erw [RelativeClassFamily.capOn_apply]
  erw [HomologicalComplex.moduleCat_homologyMap_homologyπ]
  -- The cap-fundamental-class map uses the homology of this literal relative pair.
  convert hc using 1
  rfl

private lemma duality_excision_preimage (W : Opens Mₜ)
    (K : Compacts Mₜ) (hKW : (K : Set Mₜ) ⊆ W)
    (p q : ℕ) (h : p + q = d)
    (a : (TopPair.ofSubset (K : Set Mₜ)ᶜ).singularCohomology G Λ L p) :
    let NW := preimageOf W K hKW
    let hKI := W.isOpenEmbedding.subset_map_preimageCompacts K.isCompact
      (fun x hx ↦ ⟨⟨x, hKW hx⟩, rfl⟩)
    (μ.comap (j := (Opens.inclusion' W).hom) W.isOpenEmbedding).dualityMap L p q h
        (TopCat.compactSupportCohomologyι p NW
          (TopCat.singularCohomologyComplCompactsMap W.isOpenEmbedding.injective NW p
            (TopCat.singularCohomologyComplRestrict G Λ L hKI p a))) =
      (μ.comap (j := (Opens.inclusion' W).hom) W.isOpenEmbedding).capOn
        L (preimageOf W K hKW) p q h (TopPair.singularCohomologyMap
          (openSubspaceInclusion W (K : Set Mₜ)ᶜ)
          p a) := by
  intro NW hKI
  have hc := ConcreteCategory.congr_hom (support_excision_preimage L W K hKW p) a
  erw [ConcreteCategory.comp_apply] at hc
  have hd := RelativeClassFamily.dualityMap_compactSupportCohomologyι_apply
    (μ.comap (j := (Opens.inclusion' W).hom) W.isOpenEmbedding) L p q h NW
      (TopCat.singularCohomologyComplCompactsMap W.isOpenEmbedding.injective NW p
        (TopCat.singularCohomologyComplRestrict G Λ L hKI p a))
  erw [hc] at hd
  erw [hc]
  erw [RelativeClassFamily.capOn_apply]
  -- The native complement-preimage pair and its inclusion are the open-subspace pair/map.
  convert hd using 1

private lemma localized_duality_compact_union (U V : Opens Mₜ)
    (hUV : U ⊔ V = ⊤) (K N : Compacts Mₜ)
    (hKU : (K : Set Mₜ) ⊆ U) (hNV : (N : Set Mₜ) ⊆ V)
    {ι : Type} (F : ι → Set Mₜ) (hF : ∀ i, IsOpen (F i))
    (hcov : ⋃ i, F i = Set.univ)
    (hSW : ∀ m (σ : ((Mₜ).smallSingularSubcomplex F : SSet) _⦋m⦌),
      Set.range ((Mₜ).toSSetObjEquiv _ σ.val) ⊆ (U ⊓ V : Opens Mₜ) ∨
        Set.range ((Mₜ).toSSetObjEquiv _ σ.val) ⊆
          ((K ⊓ N : Compacts Mₜ) : Set Mₜ)ᶜ)
    (p q : ℕ) (h : p + (q + 1) = d)
    (a : (TopPair.ofSubset ((K ⊔ N : Compacts Mₜ) : Set Mₜ)ᶜ).singularCohomology G Λ L p)
    (ζ : ((TopPair.ofSubset ((K ⊓ N : Compacts Mₜ) : Set Mₜ)ᶜ).singularCochainComplex
       G Λ L).cycles (p + 1))
    (hζ : ((TopPair.ofSubset ((K ⊓ N : Compacts Mₜ) : Set Mₜ)ᶜ).singularCochainComplex
         G Λ L).homologyπ (p + 1) ζ =
      TopCat.singularCohomologyComplMayerVietorisδ G Λ L
        K.isCompact.isClosed N.isCompact.isClosed p (p + 1) rfl a)
    (z : (((TopPair.toSSetPair.obj (TopPair.ofSubset
      ((K ⊔ N : Compacts Mₜ) : Set Mₜ)ᶜ)).restrict
        ((Mₜ).smallSingularSubcomplex F)).chainComplex G).cycles d)
    (hz : SSetPair.homologyMap
      ((TopPair.toSSetPair.obj (TopPair.ofSubset
        ((K ⊔ N : Compacts Mₜ) : Set Mₜ)ᶜ)).restrictι
          ((Mₜ).smallSingularSubcomplex F)) G d
        ((((TopPair.toSSetPair.obj (TopPair.ofSubset
          ((K ⊔ N : Compacts Mₜ) : Set Mₜ)ᶜ)).restrict
            ((Mₜ).smallSingularSubcomplex F)).chainComplex G).homologyπ d z) =
      μ (K ⊔ N)) :
    let W := U ⊓ V
    let D : Opens Mₜ :=
      ⟨((K ⊓ N : Compacts Mₜ) : Set Mₜ)ᶜ,
        (K ⊓ N).isCompact.isClosed.isOpen_compl⟩
    (HomologicalComplex.cyclesMap (SSetPair.chainComplexMap
        (restrictSubsetMap ((Mₜ).smallSingularSubcomplex F)
          (Set.compl_subset_compl.mpr inf_le_sup)) G) d ≫
      capIntoCycles Λ L ((Mₜ).smallSingularSubcomplex F) W D hSW
        (p + 1) q d (by omega) ζ ≫
      ((TopCat.toSSet.obj ((Opens.toTopCat Mₜ).obj W)).chainComplex L).homologyπ q).hom
        z =
      (μ.comap (j := (Opens.inclusion' W).hom) W.isOpenEmbedding).dualityMap L
        (p + 1) q (by omega)
        (TopCat.compactSupportCohomologyMayerVietorisδ G Λ L U V hUV p (p + 1) rfl
          (TopCat.compactSupportCohomologyι p (K ⊔ N) a)) := by
  let W := U ⊓ V
  let C : Opens Mₜ :=
    ⟨((K ⊔ N : Compacts Mₜ) : Set Mₜ)ᶜ,
      (K ⊔ N).isCompact.isClosed.isOpen_compl⟩
  let D : Opens Mₜ :=
    ⟨((K ⊓ N : Compacts Mₜ) : Set Mₜ)ᶜ,
      (K ⊓ N).isCompact.isClosed.isOpen_compl⟩
  let S := (Mₜ).smallSingularSubcomplex F
  let R := ((TopPair.toSSetPair.obj (TopPair.ofSubset (C : Set Mₜ))).restrict S).chainComplex G
  have hCD : C ≤ D := Set.compl_subset_compl.mpr inf_le_sup
  let qD := SSetPair.chainComplexMap (restrictSubsetMap S hCD) G
  have hμD : SSetPair.homologyMap
      ((TopPair.toSSetPair.obj (TopPair.ofSubset (D : Set Mₜ))).restrictι S) G d
      (HomologicalComplex.homologyMap qD d (R.homologyπ d z)) =
      μ (K ⊓ N) :=
    restriction_small_fundamentalClass μ S (K ⊓ N) (K ⊔ N) inf_le_sup _ hz
  have hKW : ((K ⊓ N : Compacts Mₜ) : Set Mₜ) ⊆ W :=
    Set.inter_subset_inter hKU hNV
  have hright₀ := ConcreteCategory.congr_hom
    (homologyπ_capIntoHomology Λ L S W D hSW (p + 1) q d (by omega) ζ)
    (HomologicalComplex.cyclesMap qD d z)
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ← HomologicalComplex.moduleCat_homologyMap_homologyπ] at hright₀
  have hright := hright₀.symm.trans (localized_cap_fundamentalClass μ L W (K ⊓ N)
    hKW F hF hcov hSW (p + 1) q (by omega) ζ _ hμD)
  erw [hζ] at hright
  let NW : Compacts ((Opens.toTopCat Mₜ).obj W) :=
    preimageOf W (K ⊓ N) hKW
  have hN := W.isOpenEmbedding.subset_map_preimageCompacts (K ⊓ N).isCompact
    (fun x hx ↦ ⟨⟨x, hKW hx⟩, rfl⟩)
  have hδc := ConcreteCategory.congr_hom
    (TopCat.compactSupportCohomologyι_compactSupportCohomologyMayerVietorisδ G Λ L U V hUV (K ⊔ N)
      K.isCompact N.isCompact hKU hNV (by exact Set.Subset.rfl) NW hN p (p + 1) rfl) a
  simp only [ConcreteCategory.comp_apply, TopCat.singularCohomologyComplRestrict,
    TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id, ConcreteCategory.id_apply] at hδc
  have hdex := duality_excision_preimage μ L W (K ⊓ N) hKW (p + 1) q (by omega)
    (TopCat.singularCohomologyComplMayerVietorisδ G Λ L
      K.isCompact.isClosed N.isCompact.isClosed p (p + 1) rfl a)
  have hd := (congrArg
    ((μ.comap (j := (Opens.inclusion' W).hom) W.isOpenEmbedding).dualityMap L
      (p + 1) q (by omega)) hδc).trans hdex
  have hr := hright.trans hd.symm
  -- Evaluation of the native composite is the evaluation used in the preceding cap identity.
  change (capIntoCycles Λ L S W D hSW (p + 1) q d (by omega) ζ ≫
    ((TopCat.toSSet.obj ((Opens.toTopCat Mₜ).obj W)).chainComplex L).homologyπ q).hom
      (HomologicalComplex.cyclesMap qD d z) = _
  exact hr

private lemma signed_duality_on_compact_union (U V : Opens Mₜ)
    (hUV : U ⊔ V = ⊤) (K N : Compacts Mₜ)
    (hKU : (K : Set Mₜ) ⊆ U) (hNV : (N : Set Mₜ) ⊆ V)
    (p q : ℕ) (h : p + (q + 1) = d)
    (a : (TopPair.ofSubset
      ((K ⊔ N : Compacts Mₜ) : Set Mₜ)ᶜ).singularCohomology G Λ L p) :
    (TopCat.mayerVietorisδ L U.isOpen V.isOpen
        (congrArg (fun W : Opens Mₜ ↦ (W : Set Mₜ)) hUV)
        (q + 1) q rfl).hom
      (μ.capOn L (K ⊔ N) p (q + 1) h a) =
      ((-1 : ℤ) ^ (p + 1)) •
        ((μ.comap (j := (Opens.inclusion' (U ⊓ V)).hom) (U ⊓ V).isOpenEmbedding).dualityMap
           L (p + 1) q (by omega)
          (TopCat.compactSupportCohomologyMayerVietorisδ G Λ L U V hUV p (p + 1) rfl
            (TopCat.compactSupportCohomologyι p (K ⊔ N) a))) := by
  obtain rfl : d = p + q + 1 := by omega
  let A : Opens Mₜ := ⟨(K : Set Mₜ)ᶜ, K.isCompact.isClosed.isOpen_compl⟩
  let B : Opens Mₜ := ⟨(N : Set Mₜ)ᶜ, N.isCompact.isClosed.isOpen_compl⟩
  let C : Opens Mₜ :=
    ⟨((K ⊔ N : Compacts Mₜ) : Set Mₜ)ᶜ,
      (K ⊔ N).isCompact.isClosed.isOpen_compl⟩
  let D : Opens Mₜ :=
    ⟨((K ⊓ N : Compacts Mₜ) : Set Mₜ)ᶜ,
      (K ⊓ N).isCompact.isClosed.isOpen_compl⟩
  let F := supportCover U V (K : Set Mₜ) (N : Set Mₜ)
  let S := (Mₜ).smallSingularSubcomplex F
  have hCA : C ≤ A := Set.compl_subset_compl.mpr Set.subset_union_left
  have hCB : C ≤ B := Set.compl_subset_compl.mpr Set.subset_union_right
  have hAD : A ≤ D := Set.compl_subset_compl.mpr Set.inter_subset_left
  have hBD : B ≤ D := Set.compl_subset_compl.mpr Set.inter_subset_right
  have hS := supportCover_subordinate U V (K : Set Mₜ) (N : Set Mₜ)
  have hSU := fun m σ ↦ (hS m σ).1
  have hSV := fun m σ ↦ (hS m σ).2.1
  have hSW := fun m σ ↦ (hS m σ).2.2
  have hF := supportCover_isOpen U V K.isCompact.isClosed N.isCompact.isClosed
  have hcov := supportCover_iUnion U V hKU hNV hUV
  obtain ⟨ζ, hζ⟩ := ((TopPair.ofSubset (D : Set Mₜ)).singularCochainComplex
    G Λ L).moduleCat_homologyπ_surjective (p + 1)
      (TopCat.singularCohomologyComplMayerVietorisδ G Λ L
        K.isCompact.isClosed N.isCompact.isClosed p (p + 1) rfl a)
  obtain ⟨φ, ψ, α, hφ, hψ, hα, ha⟩ :=
    TopCat.exists_singularCohomologyComplMayerVietorisδ_representatives G Λ L
    K.isCompact.isClosed N.isCompact.isClosed p a ζ hζ
  erw [ChainComplex.linearYonedaObj_d_apply, TopPair.singularCochainComplexMap_f_apply] at hφ hψ
  simp only [ChainComplex.linearYonedaObj_X, CategoryTheory.linearYoneda_obj_obj_carrier,
    TopPair.singularCochainComplexMap_f_apply] at hα
  obtain ⟨z, hz⟩ := exists_small_fundamentalCycle μ (K ⊔ N) F hF hcov
  have hs := ConcreteCategory.congr_hom
    (capCycles_homologyπ_mayerVietorisδ Λ L S U V A B C D hUV hCA hCB hAD hBD hSU hSV hSW
      p q (p + q) rfl φ ψ α ζ hφ hψ hα) z
  have hleft := cap_fundamentalCycle μ L S (K ⊔ N) p (q + 1) h α z hz
  erw [ha] at hleft
  have hr := localized_duality_compact_union μ L U V hUV K N hKU hNV
    F hF hcov hSW p q h a ζ hζ z hz
  let Q := (TopCat.toSSet.obj ((Opens.toTopCat Mₜ).obj (U ⊓ V))).homology L q
  let ev := LinearMap.evalAddMonoidHom (σ₁₂ := RingHom.id Λ) (M₂ := Q) z
  erw [congrArg ev (ModuleCat.hom_zsmul _ _), map_zsmul ev _ _] at hs
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hs
  erw [hleft, hr] at hs
  exact hs

/-- The native duality maps intertwine the two Mayer–Vietoris connecting maps with sign
`(-1)^(p+1)`, as an equality in the actual homology of the intersection. -/
lemma _root_.TauCeti.RelativeClassFamily.dualityMap_mayerVietorisδ
    (U V : Opens Mₜ) (hUV : U ⊔ V = ⊤)
    (p q : ℕ) (h : p + (q + 1) = d) :
    μ.dualityMap L p (q + 1) h ≫
        TopCat.mayerVietorisδ L U.isOpen V.isOpen
          (congrArg (fun W : Opens Mₜ ↦ (W : Set Mₜ)) hUV)
          (q + 1) q rfl =
      ((-1 : ℤ) ^ (p + 1)) •
        (TopCat.compactSupportCohomologyMayerVietorisδ G Λ L U V hUV p (p + 1) rfl ≫
          (μ.comap (j := (Opens.inclusion' (U ⊓ V)).hom) (U ⊓ V).isOpenEmbedding).dualityMap
             L (p + 1) q (by omega)) := by
  apply TopCat.compactSupportCohomology_hom_ext
  intro C
  have hcover : (C : Set Mₜ) ⊆ (U : Set Mₜ) ∪ V := by
    simpa only [← Opens.coe_sup, hUV, Opens.coe_top] using Set.subset_univ (C : Set Mₜ)
  obtain ⟨k, n, hk, hn', hku, hnv, heq⟩ :=
    C.isCompact.binary_compact_cover U.isOpen V.isOpen hcover
  let K : Compacts Mₜ := ⟨k, hk⟩
  let N : Compacts Mₜ := ⟨n, hn'⟩
  have hC : C = K ⊔ N := SetLike.coe_injective heq
  subst C
  conv_lhs =>
    erw [← Category.assoc, μ.compactSupportCohomologyι_dualityMap L p (q + 1) h (K ⊔ N)]
  erw [Preadditive.comp_zsmul]
  ext a
  erw [ModuleCat.hom_zsmul]
  simp only [← LinearMap.evalAddMonoidHom_apply, map_zsmul]
  -- Concrete evaluation and the bundled composite have the same native ModuleCat map.
  erw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact signed_duality_on_compact_union μ L U V hUV K N hku hnv p q h a

end Manifold

end CapMayerVietoris
end TauCeti
