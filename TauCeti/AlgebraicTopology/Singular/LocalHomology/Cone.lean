/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCofiber.HomologySequence
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Closed
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.PureKSheaf
public import TauCeti.Topology.Sheaves.KSheaf.Pullback
public import TauCeti.Topology.Sheaves.KSheaf.ShortExact

/-!
# The cone of local chains of a continuous map

Let `j : N → M` be a continuous map and `S ⊆ M`. It is a map of pairs
`(N, N ∖ j⁻¹S) ⟶ (M, M ∖ S)`, so it induces a chain map of relative singular chains, whose mapping
cone is the **cone of local chains**

`[C_(p - 1 - •)(N, N ∖ j⁻¹S) ⟶ C_(p - •)(M, M ∖ S)]`

(`TauCeti.localChainCone`). For the inclusion of a codimension-zero submanifold `N` of the boundary
of an `n`-manifold `M` and `p = n`, this is the complex which Pardon uses to express duality
relative to `N`: it glues the local chains of the `n`-manifold `M` to those of the
`(n - 1)`-manifold `N`, shifted so that both have their fundamental class in degree `0`.

* **Homology sequence.** The cohomology `H^i` of the cone in degree `i = p - k` sits in the long
  exact sequence

  `Hₖ(N, N ∖ j⁻¹S) ⟶ Hₖ(M, M ∖ S) ⟶ H^i ⟶ Hₖ₋₁(N, N ∖ j⁻¹S) ⟶ Hₖ₋₁(M, M ∖ S)`,

  with maps `TauCeti.localHomologyMap`, `TauCeti.localHomologyToCone` and
  `TauCeti.coneToLocalHomology`. So `H^i` is the local homology of `M` where that of `N` vanishes,
  and that of `N` where that of `M` vanishes, as at a boundary point of `M`.
* **Homotopy K-sheaf.** Along a monotone assignment `K ↦ Z K` of closed subsets of `M` to the
  compact subsets `K` of a space `X`, the cones form a K-presheaf
  (`TauCeti.localChainConeKPresheaf`), which is a homotopy K-sheaf under the hypotheses for which
  local chains are one (`TauCeti.isHomotopyKSheaf_localChainConeKPresheaf`).
* **Purity.** It is pure (Pardon, Definition A.5.1) when the local homology of `M` along the sets
  `Z {x}` is concentrated in degree `n`, and that of `N` along their preimages in degree `n - 1`
  (`TauCeti.isPure_localChainConeKPresheaf_of_isZero`).

## Main definitions

* `TauCeti.localChainMap`: the map of local chains induced by a continuous map, with its version
  for K-presheaves `TauCeti.localChainKPresheafMap`.
* `TauCeti.localChainCone`: the cone of local chains along a set.
* `TauCeti.localHomologyToCone`, `TauCeti.coneToLocalHomology`: the maps of its homology sequence.
* `TauCeti.localChainConeKPresheaf`: the K-presheaf of cones of local chains.

## Main results

* `TauCeti.exact_localHomologyMap_localHomologyToCone`,
  `TauCeti.exact_localHomologyToCone_coneToLocalHomology`,
  `TauCeti.exact_coneToLocalHomology_localHomologyMap`: the homology sequence is exact.
* `TauCeti.isIso_localHomologyToCone`, `TauCeti.isIso_coneToLocalHomology`: its cohomology is
  local homology of `M`, or of `N`, where that of the other space vanishes.
* `TauCeti.isHomotopyKSheaf_localChainConeKPresheaf`: cones of local chains form a homotopy K-sheaf.
* `TauCeti.isPure_localChainConeKPresheaf_of_isZero`: a criterion for its purity.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Appendix A: Lemma A.2.11 (mapping
  cones of homotopy K-sheaves), Definition A.5.1 (purity), Lemma A.6.3 (relative singular chains)
  and Lemma A.6.4 (duality relative to a submanifold of the boundary).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set Topology TopologicalSpace HomologicalComplex

universe w v u

namespace TauCeti

/-! ### The map of local chains induced by a continuous map -/

section Map

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M N : Type w} [TopologicalSpace M] [TopologicalSpace N] (j : C(N, M))

/-- For a continuous map `j : N → M` and sets `T ⊆ N`, `S ⊆ M` with `j ⁻¹' S ⊆ T`, the chain map
`C(N, N ∖ T) ⟶ C(M, M ∖ S)` of relative singular chains induced by the map of pairs
`j : (N, N ∖ T) ⟶ (M, M ∖ S)`. -/
def localChainMap {T : Set N} {S : Set M} (h : j ⁻¹' S ⊆ T) :
    localChainComplex R T ⟶ localChainComplex R S :=
  TopPair.singularChainComplexMap
    (TopPair.ofSubsetMap (X := TopCat.of N) (Y := TopCat.of M) (B := Tᶜ) (B' := Sᶜ)
      (TopCat.ofHom j) ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h))) R

lemma localChainMap_def {T : Set N} {S : Set M} (h : j ⁻¹' S ⊆ T) :
    localChainMap R j h = TopPair.singularChainComplexMap
      (TopPair.ofSubsetMap (X := TopCat.of N) (Y := TopCat.of M) (B := Tᶜ) (B' := Sᶜ)
        (TopCat.ofHom j) ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h))) R :=
  (rfl)

/-- On homology, the map of local chains is the map of local homology. -/
@[simp]
lemma homologyMap_localChainMap {T : Set N} {S : Set M} (h : j ⁻¹' S ⊆ T) (k : ℕ) :
    homologyMap (localChainMap R j h) k = localHomologyMap R j h k := by
  rw [localHomologyMap_def, localChainMap_def]

/-- Restricting before the map of local chains is the map from the larger set. -/
@[reassoc (attr := simp)]
lemma localChainRestriction_comp_localChainMap {T T' : Set N} {S : Set M} (hT : T ⊆ T')
    (h : j ⁻¹' S ⊆ T) :
    localChainRestriction R hT ≫ localChainMap R j h = localChainMap R j (h.trans hT) := by
  rw [localChainRestriction_def, localChainMap, localChainMap,
    ← TopPair.singularChainComplexMap_comp]
  exact congrArg (TopPair.singularChainComplexMap · R)
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.id_comp _))

/-- Restricting after the map of local chains is the map to the smaller set. -/
@[reassoc (attr := simp)]
lemma localChainMap_comp_localChainRestriction {T : Set N} {S S' : Set M} (hS : S ⊆ S')
    (h : j ⁻¹' S' ⊆ T) :
    localChainMap R j h ≫ localChainRestriction R hS =
      localChainMap R j ((preimage_mono hS).trans h) := by
  rw [localChainRestriction_def, localChainMap, localChainMap,
    ← TopPair.singularChainComplexMap_comp]
  exact congrArg (TopPair.singularChainComplexMap · R)
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _))

variable {X : TopCat.{w}}

-- The body is exposed so that the components, and with them the mapping cones formed from them, are
-- definitionally those of `localChainMap`.
/-- The map of K-presheaves of local chains `C_(p - •)(N, N ∖ Z' K) ⟶ C_(p - •)(M, M ∖ Z K)`
induced by a continuous map `j : N → M`, for monotone assignments `Z'` and `Z` of subsets of `N`
and of `M` to the compact subsets `K` of `X` with `j ⁻¹' Z K ⊆ Z' K`. -/
@[expose]
def localChainKPresheafMap {Z' : Compacts X →o Set N} {Z : Compacts X →o Set M}
    (h : ∀ K, j ⁻¹' Z K ⊆ Z' K) (p : ℤ) :
    localChainKPresheaf R Z' p ⟶ localChainKPresheaf R Z p where
  app K := extendMap (localChainMap R j (h K.unop)) _
  naturality _ _ _ := by
    refine (extendMap_comp _ _ _).symm.trans (Eq.trans ?_ (extendMap_comp _ _ _))
    rw [localChainRestriction_comp_localChainMap, localChainMap_comp_localChainRestriction]

@[simp]
lemma localChainKPresheafMap_app {Z' : Compacts X →o Set N} {Z : Compacts X →o Set M}
    (h : ∀ K, j ⁻¹' Z K ⊆ Z' K) (p : ℤ) (K : (Compacts X)ᵒᵖ) :
    (localChainKPresheafMap R j h p).app K = extendMap (localChainMap R j (h K.unop)) _ :=
  (rfl)

end Map

/-! ### The cone of local chains -/

section Cone

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M N : Type w} [TopologicalSpace M] [TopologicalSpace N] (j : C(N, M))

/-- The **cone of local chains** `[C_(p - 1 - •)(N, N ∖ j⁻¹S) ⟶ C_(p - •)(M, M ∖ S)]` of a
continuous map `j : N → M` along a set `S ⊆ M`: the mapping cone of the map induced by `j`, where
the relative `k`-chains of `(M, M ∖ S)` sit in cochain degree `p - k` and those of
`(N, N ∖ j⁻¹S)` in degree `p - k - 1`. -/
abbrev localChainCone (S : Set M) (p : ℤ) : CochainComplex A ℤ :=
  CochainComplex.mappingCone
    (extendMap (localChainMap R j (S := S) subset_rfl) (ComplexShape.embeddingUpIntLE p))

/-- The map `Hₖ(M, M ∖ S) ⟶ H^i` to the cohomology of the cone of local chains in degree
`i = p - k`, induced by the inclusion of the target of a map in its mapping cone. -/
def localHomologyToCone (S : Set M) (p : ℤ) {k : ℕ} {i : ℤ} (hk : p - k = i) :
    localHomology R S k ⟶ (localChainCone R j S p).homology i :=
  ((localChainComplex R S).extendHomologyIso (ComplexShape.embeddingUpIntLE p) hk).inv ≫
    homologyMap (CochainComplex.mappingCone.inr _) i

/-- The connecting map `H^i ⟶ Hₗ(N, N ∖ j⁻¹S)` from the cohomology of the cone of local chains in
degree `i = p - (l + 1)`. -/
def coneToLocalHomology (S : Set M) (p : ℤ) {l : ℕ} {i : ℤ} (hl : p - l = i + 1) :
    (localChainCone R j S p).homology i ⟶ localHomology R (j ⁻¹' S) l :=
  homotopyCofiber.homologyδ _ (fun a ↦ ⟨a - 1, by simp⟩) i (i + 1) rfl ≫
    ((localChainComplex R (j ⁻¹' S)).extendHomologyIso (ComplexShape.embeddingUpIntLE p) hl).hom

variable (S : Set M) (p : ℤ)

/-- The map induced on the cohomology of the extended complexes by the map of local chains is the
map of local homology. -/
private lemma homologyMap_extendMap_localChainMap {k : ℕ} {i : ℤ} (hk : p - k = i) :
    homologyMap (extendMap (localChainMap R j (S := S) subset_rfl)
        (ComplexShape.embeddingUpIntLE p)) i ≫
      ((localChainComplex R S).extendHomologyIso (ComplexShape.embeddingUpIntLE p) hk).hom =
    ((localChainComplex R (j ⁻¹' S)).extendHomologyIso (ComplexShape.embeddingUpIntLE p) hk).hom ≫
      localHomologyMap R j (S := j ⁻¹' S) (T := S) subset_rfl k := by
  rw [extendHomologyIso_hom_naturality, homologyMap_localChainMap]

@[reassoc (attr := simp)]
lemma localHomologyMap_comp_localHomologyToCone {k : ℕ} {i : ℤ} (hk : p - k = i) :
    localHomologyMap R j (S := j ⁻¹' S) (T := S) subset_rfl k ≫ localHomologyToCone R j S p hk =
      0 := by
  rw [← cancel_epi ((localChainComplex R (j ⁻¹' S)).extendHomologyIso
    (ComplexShape.embeddingUpIntLE p) hk).hom, localHomologyToCone,
    ← reassoc_of% homologyMap_extendMap_localChainMap R j S p hk, Iso.hom_inv_id_assoc, comp_zero]
  exact homotopyCofiber.homologyMap_comp_homologyMap_inr _ (fun a ↦ ⟨a - 1, by simp⟩) i

@[reassoc (attr := simp)]
lemma localHomologyToCone_comp_coneToLocalHomology {k l : ℕ} {i : ℤ} (hk : p - k = i)
    (hl : p - l = i + 1) :
    localHomologyToCone R j S p hk ≫ coneToLocalHomology R j S p hl = 0 := by
  have h := homotopyCofiber.homologyMap_inr_comp_homologyδ
    (extendMap (localChainMap R j (S := S) subset_rfl) (ComplexShape.embeddingUpIntLE p))
    (fun a ↦ ⟨a - 1, by simp⟩) i (i + 1) rfl
  rw [localHomologyToCone, coneToLocalHomology, Category.assoc]
  exact ((_ ≫= ((Category.assoc _ _ _).symm.trans ((h =≫ _).trans zero_comp))).trans comp_zero)

@[reassoc (attr := simp)]
lemma coneToLocalHomology_comp_localHomologyMap {l : ℕ} {i : ℤ} (hl : p - l = i + 1) :
    coneToLocalHomology R j S p hl ≫ localHomologyMap R j (S := j ⁻¹' S) (T := S) subset_rfl l =
      0 := by
  have h := homotopyCofiber.homologyδ_comp_homologyMap
    (extendMap (localChainMap R j (S := S) subset_rfl) (ComplexShape.embeddingUpIntLE p))
    (fun a ↦ ⟨a - 1, by simp⟩) i (i + 1) rfl
  exact (Category.assoc _ _ _).trans ((_ ≫= (homologyMap_extendMap_localChainMap R j S p hl).symm
    ).trans ((Category.assoc _ _ _).symm.trans ((h =≫ _).trans zero_comp)))

/-- **The homology sequence of the cone of local chains** is exact at `Hₖ(M, M ∖ S)`. -/
theorem exact_localHomologyMap_localHomologyToCone {k : ℕ} {i : ℤ} (hk : p - k = i) :
    (ShortComplex.mk _ _ (localHomologyMap_comp_localHomologyToCone R j S p hk)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    (homotopyCofiber.exact_homologyMap_homologyMap_inr
      (extendMap (localChainMap R j (S := S) subset_rfl) (ComplexShape.embeddingUpIntLE p))
      (fun a ↦ ⟨a - 1, by simp⟩) i)
  exact ShortComplex.isoMk
    ((localChainComplex R (j ⁻¹' S)).extendHomologyIso (ComplexShape.embeddingUpIntLE p) hk)
    ((localChainComplex R S).extendHomologyIso (ComplexShape.embeddingUpIntLE p) hk) (Iso.refl _)
    (homologyMap_extendMap_localChainMap R j S p hk).symm
    ((Iso.hom_inv_id_assoc _ _).trans (Category.comp_id _).symm)

/-- **The homology sequence of the cone of local chains** is exact at the cohomology `H^i` of the
cone. -/
theorem exact_localHomologyToCone_coneToLocalHomology {k l : ℕ} {i : ℤ} (hk : p - k = i)
    (hl : p - l = i + 1) :
    (ShortComplex.mk _ _ (localHomologyToCone_comp_coneToLocalHomology R j S p hk hl)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    (homotopyCofiber.exact_homologyMap_inr_homologyδ
      (extendMap (localChainMap R j (S := S) subset_rfl) (ComplexShape.embeddingUpIntLE p))
      (fun a ↦ ⟨a - 1, by simp⟩) i (i + 1) rfl)
  exact ShortComplex.isoMk
    ((localChainComplex R S).extendHomologyIso (ComplexShape.embeddingUpIntLE p) hk) (Iso.refl _)
    ((localChainComplex R (j ⁻¹' S)).extendHomologyIso (ComplexShape.embeddingUpIntLE p) hl)
    ((Iso.hom_inv_id_assoc _ _).trans (Category.comp_id _).symm) (Category.id_comp _)

/-- **The homology sequence of the cone of local chains** is exact at `Hₗ(N, N ∖ j⁻¹S)`. -/
theorem exact_coneToLocalHomology_localHomologyMap {l : ℕ} {i : ℤ} (hl : p - l = i + 1) :
    (ShortComplex.mk _ _ (coneToLocalHomology_comp_localHomologyMap R j S p hl)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    (homotopyCofiber.exact_homologyδ_homologyMap
      (extendMap (localChainMap R j (S := S) subset_rfl) (ComplexShape.embeddingUpIntLE p))
      (fun a ↦ ⟨a - 1, by simp⟩) i (i + 1) rfl)
  exact ShortComplex.isoMk (Iso.refl _)
    ((localChainComplex R (j ⁻¹' S)).extendHomologyIso (ComplexShape.embeddingUpIntLE p) hl)
    ((localChainComplex R S).extendHomologyIso (ComplexShape.embeddingUpIntLE p) hl)
    (Category.id_comp _) (homologyMap_extendMap_localChainMap R j S p hl).symm

variable {S p}

/-- If the local homology `Hₖ(N, N ∖ j⁻¹S)` and `Hₗ(N, N ∖ j⁻¹S)`, for `k = l + 1`, vanishes, the
cohomology of the cone of local chains in degree `p - k` is `Hₖ(M, M ∖ S)`. -/
theorem isIso_localHomologyToCone {k l : ℕ} {i : ℤ} (hk : p - k = i) (hl : p - l = i + 1)
    (h₁ : IsZero (localHomology R (j ⁻¹' S) k)) (h₂ : IsZero (localHomology R (j ⁻¹' S) l)) :
    IsIso (localHomologyToCone R j S p hk) := by
  have : Mono (localHomologyToCone R j S p hk) :=
    (exact_localHomologyMap_localHomologyToCone R j S p hk).mono_g (h₁.eq_of_src _ _)
  have : Epi (localHomologyToCone R j S p hk) :=
    (exact_localHomologyToCone_coneToLocalHomology R j S p hk hl).epi_f (h₂.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- Along a set `S` which misses the image of `j`, the cohomology of the cone of local chains in
degree `p - k`, for `k = l + 1`, is `Hₖ(M, M ∖ S)`. -/
theorem isIso_localHomologyToCone_of_disjoint {k l : ℕ} {i : ℤ} (hk : p - k = i)
    (hl : p - l = i + 1) (hS : Disjoint S (range j)) : IsIso (localHomologyToCone R j S p hk) := by
  have hS' : j ⁻¹' S = ∅ := preimage_eq_empty hS
  exact isIso_localHomologyToCone R j hk hl (hS' ▸ isZero_localHomology_empty R k)
    (hS' ▸ isZero_localHomology_empty R l)

/-- If the local homology `Hₖ(M, M ∖ S)` and `Hₗ(M, M ∖ S)`, for `k = l + 1`, vanishes, the
cohomology of the cone of local chains in degree `p - k` is `Hₗ(N, N ∖ j⁻¹S)`. -/
theorem isIso_coneToLocalHomology {k l : ℕ} {i : ℤ} (hk : p - k = i) (hl : p - l = i + 1)
    (h₁ : IsZero (localHomology R S k)) (h₂ : IsZero (localHomology R S l)) :
    IsIso (coneToLocalHomology R j S p hl) := by
  have : Mono (coneToLocalHomology R j S p hl) :=
    (exact_localHomologyToCone_coneToLocalHomology R j S p hk hl).mono_g (h₁.eq_of_src _ _)
  have : Epi (coneToLocalHomology R j S p hl) :=
    (exact_coneToLocalHomology_localHomologyMap R j S p hl).epi_f (h₂.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The cone of local chains is exact in degree `i` if `Hₖ(M, M ∖ S)` vanishes for `p - k = i` and
`Hₗ(N, N ∖ j⁻¹S)` vanishes for `p - l = i + 1`. -/
theorem localChainCone_exactAt {i : ℤ} (hM : ∀ k : ℕ, p - k = i → IsZero (localHomology R S k))
    (hN : ∀ l : ℕ, p - l = i + 1 → IsZero (localHomology R (j ⁻¹' S) l)) :
    (localChainCone R j S p).ExactAt i :=
  CochainComplex.exactAt_mappingCone _ rfl ((localChainComplex_extend_exactAt_iff R S p i).2 hM)
    ((localChainComplex_extend_exactAt_iff R _ p (i + 1)).2 hN)

end Cone

/-! ### The K-presheaf of cones of local chains -/

section KPresheaf

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {X : TopCat.{w}} {M N : Type w} [TopologicalSpace M] [TopologicalSpace N] (j : C(N, M))

-- The body is exposed so that the values are definitionally the cones of local chains, and
-- pullbacks of these K-presheaves are definitionally of the same form.
/-- The K-presheaf `K ↦ [C_(p - 1 - •)(N, N ∖ j⁻¹(Z K)) ⟶ C_(p - •)(M, M ∖ Z K)]` of cones of
local chains of a continuous map `j : N → M`, along a monotone assignment `Z` of subsets of `M` to
the compact subsets of `X`. -/
@[expose]
def localChainConeKPresheaf (Z : Compacts X →o Set M) (p : ℤ) :
    TopCat.KPresheaf (CochainComplex A ℤ) X :=
  NatTrans.mappingConeFunctor (localChainKPresheafMap R j
    (Z' := ⟨fun K ↦ j ⁻¹' Z K, fun _ _ h ↦ preimage_mono (Z.monotone h)⟩) (fun _ ↦ subset_rfl) p)

variable (Z : Compacts X →o Set M) (p : ℤ)

@[simp]
lemma localChainConeKPresheaf_obj (K : (Compacts X)ᵒᵖ) :
    (localChainConeKPresheaf R j Z p).obj K = localChainCone R j (Z K.unop) p :=
  (rfl)

/-- The restriction maps of the cones of local chains are induced by those of the local chains of
`N` and of `M`. -/
lemma localChainConeKPresheaf_map {K L : (Compacts X)ᵒᵖ} (g : K ⟶ L) :
    (localChainConeKPresheaf R j Z p).map g =
      CochainComplex.mappingCone.map _ _ ((localChainKPresheaf R _ p).map g)
        ((localChainKPresheaf R Z p).map g)
        ((localChainKPresheafMap R j (fun _ ↦ subset_rfl) p).naturality g).symm :=
  NatTrans.mappingConeFunctor_map _ g

/-- The pullback along `g : Y → X` of the K-presheaf of cones of local chains along `K ↦ Z K` is
that of the cones of local chains along `K ↦ Z (g(K))`. -/
lemma pullback_localChainConeKPresheaf {Y : TopCat.{w}} (g : Y ⟶ X) :
    (TopCat.KPresheaf.pullback g).obj (localChainConeKPresheaf R j Z p) =
      localChainConeKPresheaf R j
        (Z.comp ⟨Compacts.map g g.hom.continuous, Compacts.map_mono g g.hom.continuous⟩) p :=
  (rfl)

/-- **Cones of local chains form a homotopy K-sheaf** (Pardon, Lemma A.6.3, and Lemma A.2.11 for
mapping cones). Let `j : N → M` be a continuous map, and let `Z` assign to each compact subset `K`
of a locally compact Hausdorff space `X` a closed subset `Z K` of `M`, monotonically, with
`Z ⊥ = ∅`, `Z (K ⊔ L) ⊆ Z K ∪ Z L` and `Z K ∩ Z L ⊆ Z (K ⊓ L)`, such that every compact subset of
`M` disjoint from `Z K` is disjoint from `Z L` for some compact neighbourhood `L` of `K`. Then
`K ↦ [C_(p - 1 - •)(N, N ∖ j⁻¹(Z K)) ⟶ C_(p - •)(M, M ∖ Z K)]` is a homotopy K-sheaf. -/
theorem isHomotopyKSheaf_localChainConeKPresheaf [T2Space X] [WeaklyLocallyCompactSpace X]
    [HasFilteredColimitsOfSize.{w, w} A] [AB5OfSize.{w, w} A] (hbot : Z ⊥ = ∅)
    (hsup : ∀ K L, Z (K ⊔ L) ⊆ Z K ∪ Z L) (hinf : ∀ K L, Z K ∩ Z L ⊆ Z (K ⊓ L))
    (hclosed : ∀ K, IsClosed (Z K))
    (hnhds : ∀ (K : Compacts X) (T : Set M), IsCompact T → Disjoint T (Z K) →
      ∃ L ∈ K.compactNhds, Disjoint T (Z L)) :
    (localChainConeKPresheaf R j Z p).IsHomotopyKSheaf := by
  refine TopCat.KPresheaf.isHomotopyKSheaf_mappingConeFunctor _
    (isHomotopyKSheaf_localChainKPresheaf R _ p ?_ (fun K L ↦ preimage_mono (hsup K L))
      (fun K L ↦ preimage_mono (hinf K L)) (fun K ↦ (hclosed K).preimage j.continuous)
      fun K T hT hTK ↦ ?_)
    (isHomotopyKSheaf_localChainKPresheaf R Z p hbot hsup hinf hclosed hnhds)
  · exact (congrArg (j ⁻¹' ·) hbot).trans preimage_empty
  · -- a compact set `T ⊆ N` misses `j⁻¹(Z L)` when its compact image in `M` misses `Z L`
    obtain ⟨L, hL, hLT⟩ := hnhds K (j '' T) (hT.image j.continuous) (disjoint_image_left.2 hTK)
    exact ⟨L, hL, disjoint_image_left.1 hLT⟩

/-- **A criterion for the purity of cones of local chains.** Let `j : N → M` be a continuous map of
locally compact Hausdorff spaces, let `Z` assign monotonically a closed subset `Z K` of `M` to each
compact subset `K` of `X`, and let `n`, `m` and `m'` be natural numbers. Suppose that the cones
`K ↦ [C_(n - 1 - •)(N, N ∖ j⁻¹(Z K)) ⟶ C_(n - •)(M, M ∖ Z K)]` form a homotopy K-sheaf, that at
every point `x` of `X` the local homology of `M` along `Z {x}` vanishes outside degree `n` and that
of `N` along `j⁻¹(Z {x})` outside degree `n - 1`, and that the local homology of `M` and of `N`
along compact sets vanishes above degrees `m` and `m'`. Then this homotopy K-sheaf is pure. -/
theorem isPure_localChainConeKPresheaf_of_isZero {Λ : Type*} [Ring Λ] (P : ModuleCat.{w} Λ)
    [T2Space X] [T2Space M] [WeaklyLocallyCompactSpace M] [T2Space N] [WeaklyLocallyCompactSpace N]
    {n m m' : ℕ} (hF : (localChainConeKPresheaf P j Z n).IsHomotopyKSheaf)
    (hclosed : ∀ K, IsClosed (Z K))
    (hM : ∀ (x : X) {k : ℕ}, k ≠ n → IsZero (localHomology P (Z {x}) k))
    (hN : ∀ (x : X) {l : ℕ}, l + 1 ≠ n → IsZero (localHomology P (j ⁻¹' Z {x}) l))
    (hKM : ∀ K : Set M, IsCompact K → ∀ k, m < k → IsZero (localHomology P K k))
    (hKN : ∀ K : Set N, IsCompact K → ∀ l, m' < l → IsZero (localHomology P K l)) :
    (localChainConeKPresheaf P j Z n).IsPure where
  toIsHomotopyKSheaf := hF
  exactAt_singleton x _ hi := localChainCone_exactAt P j
    (fun _ hk ↦ hM x fun h ↦ hi (by omega)) (fun _ hl ↦ hN x fun h ↦ hi (by omega))
  locallyBoundedBelow := TopCat.KPresheaf.locallyBoundedBelow_iff.2 fun _ ↦
    -- local homology along the closed sets `Z K` and `j⁻¹(Z K)` vanishes above `m + 1` and `m' + 1`
    ⟨univ, Filter.univ_mem, (n : ℤ) - m - m' - 3, fun K _ _ hi ↦ localChainCone_exactAt P j
      (fun _ hk ↦ isZero_localHomology_of_isClosed P hKM (hclosed K) (by omega))
      (fun _ hl ↦ isZero_localHomology_of_isClosed P hKN ((hclosed K).preimage j.continuous)
        (by omega))⟩

end KPresheaf

end TauCeti
