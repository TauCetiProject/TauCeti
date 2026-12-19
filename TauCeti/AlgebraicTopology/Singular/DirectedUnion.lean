/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coproduct
public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.Algebra.Homology.ShortComplex.Colimit
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures
public import TauCeti.Topology.Category.TopCat.Subspace
public import TauCeti.Topology.Category.TopPair
public import TauCeti.Topology.Sets.Compacts
public import Mathlib.Topology.Category.TopCat.Opens
public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.CategoryTheory.Limits.Shapes.Kernels

/-!
# Singular homology of a directed union

A singular simplex has compact image, so it lies in one member of any directed family of subspaces
whose members absorb every compact subset. Consequently the singular simplicial set of a space is
the filtered colimit of the singular simplicial sets of such a family, and, since the singular
chain complex preserves colimits and homology commutes with exact filtered colimits, singular
homology of the space is the colimit of the singular homology of the members. This is the
"compact supports" property of singular homology.

The typical family is an increasing family of open subsets covering a space: a compact set is
covered by finitely many of them, hence by one. For coefficients in modules, the colimit statement
says that a class in the homology of a member which vanishes in the whole space already vanishes in
some larger member. This is the compactness step in the computation of the homology of the
complement of an embedded cube or sphere (`TauCeti/AlgebraicTopology/Singular/CubeComplement`).

The same holds for relative singular homology of a filtered diagram of topological pairs, provided
compact subsets of both the ambient space and the subspace of the apex are absorbed.  The relative
chains are the cokernel of the chains of the subspace in the chains of the ambient space, and
cokernels commute with colimits (`TauCeti.isColimitOfIsColimitCokernelCofork`).

## Main definitions and results

* `TauCeti.exists_toSSet_map_app_eq`: for a cocone of spaces whose legs are inducing, such that
  every compact subset of the apex lies in the range of a leg, every singular simplex of the apex
  comes from a space of the diagram.
* `TauCeti.isColimitMapCoconeToSSet`: for a cocone over a filtered diagram of spaces whose legs
  are embeddings, such that every compact subset of the apex lies in the range of a leg, the
  singular simplicial sets form a colimit cocone.
* `TauCeti.isColimitMapCoconeSingularHomology`: the same cocone is a colimit cocone after applying
  singular homology, for coefficients in an abelian category whose filtered colimits are exact.
* `CategoryTheory.Limits.Cocone.exists_toSSet_map_app_eq_of_isPathConnected`,
  `CategoryTheory.Limits.Cocone.isColimitMapCoconeToSSetOfIsPathConnected` and
  `TauCeti.isColimitMapCoconeSingularHomologyOfIsPathConnected`: the same when only the compact
  path-connected subsets of the apex lie in the ranges of the legs, since the image of a singular
  simplex is compact and path connected.
* `TauCeti.exists_singularHomologyMap_inclusion_eq_zero`: with coefficients in a module, a class of
  one member of an increasing cover of a subspace by relatively open sets that vanishes in the
  subspace already vanishes in some larger member.
* `TauCeti.isColimitMapCoconeOpensInclusionCocone`: singular homology of a space covered by a
  directed family of open sets is the colimit of the singular homology of the members.
* `TauCeti.exists_singularHomologyMap_inclusion'_eq_of_iSup_eq_top` and
  `TauCeti.exists_singularHomologyMap_toTopCat_map_eq_zero_of_iSup_eq_top`: with coefficients in a
  module, the elements of the colimit over a directed open cover of a space: every class of the
  space comes from a member, and a class of a member vanishing in the space vanishes in a larger
  member.
* `TopPair.isColimitMapCoconeSingularChainComplex` and `TopPair.isColimitMapCoconeSingularHomology`:
  for a cocone over a filtered diagram of topological pairs whose legs are embeddings of the
  ambient spaces, such that every compact subset of the ambient space and of the subspace of the
  apex lies in the range of a leg, the relative singular chain complexes, and relative singular
  homology for coefficients whose filtered colimits are exact, form colimit cocones.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.1, Proposition 2.6 and the compactness argument in
  the proof of Proposition 2B.1.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Topology TopCat

universe w v u

namespace TauCeti

section SSet

variable {J : Type*} [Category J] {F : J ⥤ TopCat.{w}} (c : Cocone F)

/-- Let `c` be a cocone over a diagram of spaces whose legs are inducing, such that every compact
path-connected subset of the apex lies in the range of some leg. Then every singular simplex of
`c.pt` comes from one of the spaces of the diagram, since its image is compact and path connected.
-/
lemma _root_.CategoryTheory.Limits.Cocone.exists_toSSet_map_app_eq_of_isPathConnected
    (hc : ∀ j, IsInducing (c.ι.app j))
    (hK : ∀ K : Set c.pt, IsCompact K → IsPathConnected K → ∃ j, K ⊆ Set.range (c.ι.app j))
    {n : SimplexCategoryᵒᵖ} (σ : (toSSet.obj c.pt).obj n) :
    ∃ j τ, (toSSet.map (c.ι.app j)).app n τ = σ := by
  obtain ⟨j, hj⟩ := hK _ (isCompact_range (c.pt.toSSetObjEquiv n σ).continuous)
    (isPathConnected_range (c.pt.toSSetObjEquiv n σ).continuous)
  exact ⟨j, ((hc j).mem_range_toSSet_map_app_iff n σ).2 hj⟩

/-- Let `c` be a cocone over a diagram of spaces whose legs are inducing, such that every compact
subset of the apex lies in the range of some leg. Then every singular simplex of `c.pt` comes from
one of the spaces of the diagram, since its image is compact. -/
lemma exists_toSSet_map_app_eq (hc : ∀ j, IsInducing (c.ι.app j))
    (hK : ∀ K : Set c.pt, IsCompact K → ∃ j, K ⊆ Set.range (c.ι.app j)) {n : SimplexCategoryᵒᵖ}
    (σ : (toSSet.obj c.pt).obj n) : ∃ j τ, (toSSet.map (c.ι.app j)).app n τ = σ :=
  c.exists_toSSet_map_app_eq_of_isPathConnected hc (fun K hK' _ ↦ hK K hK') σ

/-- **Singular simplices have compact path-connected support.** Let `c` be a cocone over a
filtered diagram of spaces whose legs are embeddings, such that every compact path-connected
subset of the apex lies in the range of some leg. Then the singular simplicial sets of the diagram
form a colimit cocone with apex the singular simplicial set of `c.pt`. -/
def _root_.CategoryTheory.Limits.Cocone.isColimitMapCoconeToSSetOfIsPathConnected [IsFiltered J]
    (hc : ∀ j, IsEmbedding (c.ι.app j))
    (hK : ∀ K : Set c.pt, IsCompact K → IsPathConnected K → ∃ j, K ⊆ Set.range (c.ι.app j)) :
    IsColimit (toSSet.mapCocone c) :=
  evaluationJointlyReflectsColimits _ fun n ↦ by
    refine Types.FilteredColimit.isColimitOf' _ _ (fun σ ↦ ?_) (fun j x y hxy ↦ ?_)
    · obtain ⟨j, τ, hτ⟩ :=
        c.exists_toSSet_map_app_eq_of_isPathConnected (fun j ↦ (hc j).isInducing) hK σ
      exact ⟨j, τ, hτ.symm⟩
    · refine ⟨j, 𝟙 j, ?_⟩
      have : Mono (c.ι.app j) := (TopCat.mono_iff_injective _).2 (hc j).injective
      have : Mono ((((evaluation _ _).obj n).mapCocone (toSSet.mapCocone c)).ι.app j) :=
        inferInstanceAs (Mono ((toSSet.map (c.ι.app j)).app n))
      rw [(CategoryTheory.mono_iff_injective _).1 this hxy]

/-- **Singular simplices have compact support.** Let `c` be a cocone over a filtered diagram of
spaces whose legs are embeddings, such that every compact subset of the apex lies in the range of
some leg. Then the singular simplicial sets of the diagram form a colimit cocone with apex the
singular simplicial set of `c.pt`. -/
def isColimitMapCoconeToSSet [IsFiltered J] (hc : ∀ j, IsEmbedding (c.ι.app j))
    (hK : ∀ K : Set c.pt, IsCompact K → ∃ j, K ⊆ Set.range (c.ι.app j)) :
    IsColimit (toSSet.mapCocone c) :=
  c.isColimitMapCoconeToSSetOfIsPathConnected hc fun K hK' _ ↦ hK K hK'

end SSet

section Homology

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (n : ℕ)
  {J : Type*} [Category J] [IsFiltered J] [HasColimitsOfShape J (Type w)]
  [HasColimitsOfShape J C] [HasExactColimitsOfShape J C] {F : J ⥤ TopCat.{w}} (c : Cocone F)

/-- **Singular homology has compact path-connected supports.** For a cocone over a filtered
diagram of spaces whose legs are embeddings, such that every compact path-connected subset of the
apex lies in the range of some leg, singular homology of the apex is the colimit of singular
homology of the diagram, provided filtered colimits of the coefficient category are exact. Only
compact path-connected sets need to be absorbed, since these contain the images of singular
simplices: for instance the parts of the stages over the path components of compatible base
points, which need not absorb every compact set. -/
def isColimitMapCoconeSingularHomologyOfIsPathConnected (hc : ∀ j, IsEmbedding (c.ι.app j))
    (hK : ∀ K : Set c.pt, IsCompact K → IsPathConnected K → ∃ j, K ⊆ Set.range (c.ι.app j)) :
    IsColimit (((singularHomologyFunctor C n).obj R).mapCocone c) :=
  isColimitOfPreserves
    ((SSet.chainComplexFunctor C).obj R ⋙ HomologicalComplex.homologyFunctor C _ n)
    (c.isColimitMapCoconeToSSetOfIsPathConnected hc hK)

/-- **Singular homology has compact supports.** For a cocone over a filtered diagram of spaces
whose legs are embeddings, such that every compact subset of the apex lies in the range of some
leg, singular homology of the apex is the colimit of singular homology of the diagram, provided
filtered colimits of the coefficient category are exact. -/
def isColimitMapCoconeSingularHomology (hc : ∀ j, IsEmbedding (c.ι.app j))
    (hK : ∀ K : Set c.pt, IsCompact K → ∃ j, K ⊆ Set.range (c.ι.app j)) :
    IsColimit (((singularHomologyFunctor C n).obj R).mapCocone c) :=
  isColimitMapCoconeSingularHomologyOfIsPathConnected R n c hc fun K hK' _ ↦ hK K hK'

end Homology

section Module

variable {A : Type w} [Ring A] (M : ModuleCat.{w} A) (n : ℕ) {Y : TopCat.{w}} {J : Type}
  [Preorder J] [IsDirected J (· ≤ ·)] {U : J → Set Y} (hU : Monotone U)
  {V : Set Y} (hUV : ∀ j, U j ⊆ V) (hopen : ∀ j, IsOpen (Subtype.val ⁻¹' U j : Set V))
  (hcover : V ⊆ ⋃ j, U j)

include hopen hcover in
/-- **Vanishing of a homology class is detected in a member of an increasing open cover.** With
coefficients in a module, a singular homology class of one member `U i` of an increasing cover of
`V` by subsets open in `V` that vanishes in `V` already vanishes in some larger member `U j`. -/
theorem exists_singularHomologyMap_inclusion_eq_zero {i : J}
    (x : ((singularHomologyFunctor (ModuleCat.{w} A) n).obj M).obj (of (U i)))
    (hx : ((singularHomologyFunctor _ n).obj M).map (ofHom (ContinuousMap.inclusion (hUV i))) x =
      0) :
    ∃ j, ∃ hij : i ≤ j,
      ((singularHomologyFunctor _ n).obj M).map (ofHom (ContinuousMap.inclusion (hU hij))) x =
        0 := by
  have : Nonempty J := ⟨i⟩
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{w} A)) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  -- The subspaces `U j` and their inclusions into `V` form a cocone of embeddings.
  let c : Cocone ({ obj j := of (U j)
                    map f := ofHom (ContinuousMap.inclusion (hU f.le)) } : J ⥤ TopCat.{w}) :=
    { pt := of V, ι := { app j := ofHom (ContinuousMap.inclusion (hUV j)) } }
  -- A compact subset of `V` is covered by finitely many of the `U j`, hence by one.
  have hK (K : Set c.pt) (hK : IsCompact K) : ∃ j, K ⊆ Set.range (c.ι.app j) := by
    obtain ⟨j, hj⟩ := hK.elim_directed_cover (fun j ↦ (Subtype.val ⁻¹' U j : Set V)) hopen
      (fun x _ ↦ Set.mem_iUnion.2 (Set.mem_iUnion.1 (hcover x.property) : ∃ j, x.val ∈ U j))
      (Monotone.directed_le fun _ _ h ↦ Set.preimage_mono (hU h))
    exact ⟨j, fun x hx ↦ ⟨⟨x.val, hj hx⟩, rfl⟩⟩
  obtain ⟨j, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq (j := i) _
    (isColimitMapCoconeSingularHomology M n c (fun j ↦ IsEmbedding.inclusion (hUV j)) hK) x 0
    (by rw [map_zero]; exact hx)
  rw [map_zero] at hfg
  exact ⟨j, f.le, hfg⟩

end Module

section Opens

open TopologicalSpace

variable {A : Type w} [Ring A] (M : ModuleCat.{w} A) (n : ℕ) {X : TopCat.{w}} {J : Type}
  [Preorder J] {U : J → Opens X} (hU : Monotone U) (hcover : ⨆ j, U j = ⊤)

/-- The inclusions of the members of a monotone family of open sets of `X`, as a cocone with apex
`X`. -/
-- Its point and legs must compute, so that the legs are the inclusions on the nose.
@[expose, simps]
def opensInclusionCocone : Cocone (hU.functor ⋙ Opens.toTopCat X) where
  pt := X
  ι := { app j := Opens.inclusion' (U j) }

include hcover in
/-- **Singular homology of a directed union of open sets.** Singular homology of a space covered by
a directed family of open sets is the colimit of the singular homology of its members, along the
inclusions. -/
def isColimitMapCoconeOpensInclusionCocone [IsDirected J (· ≤ ·)] [Nonempty J] :
    IsColimit (((singularHomologyFunctor (ModuleCat.{w} A) n).obj M).mapCocone
      (opensInclusionCocone hU)) :=
  isColimitMapCoconeSingularHomology M n _ (fun j ↦ (U j).isOpenEmbedding.isEmbedding)
    fun K hK ↦ by
      obtain ⟨j, hj⟩ :=
        Compacts.exists_subset_of_iSup_eq_top hU.directed_le hcover ⟨K, hK⟩
      exact ⟨j, fun x hx ↦ ⟨⟨x, hj hx⟩, rfl⟩⟩

include hU hcover in
/-- **Every homology class comes from a member of a directed open cover.** With coefficients in a
module, every singular homology class of a space covered by a directed family of open sets is the
image of a class of one of its members. -/
theorem exists_singularHomologyMap_inclusion'_eq_of_iSup_eq_top [IsDirected J (· ≤ ·)]
    [Nonempty J] (x : ((singularHomologyFunctor (ModuleCat.{w} A) n).obj M).obj X) :
    ∃ j y, ((singularHomologyFunctor _ n).obj M).map (Opens.inclusion' (U j)) y = x := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{w} A)) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  exact Concrete.isColimit_exists_rep _ (isColimitMapCoconeOpensInclusionCocone M n hU hcover) x

include hcover in
/-- **Vanishing of a homology class is detected in a member of a directed open cover.** With
coefficients in a module, a singular homology class of one member `U i` of a directed open cover of
a space that vanishes in the space already vanishes in some larger member `U j`. -/
theorem exists_singularHomologyMap_toTopCat_map_eq_zero_of_iSup_eq_top [IsDirected J (· ≤ ·)]
    {i : J}
    (y : ((singularHomologyFunctor (ModuleCat.{w} A) n).obj M).obj ((Opens.toTopCat X).obj (U i)))
    (hy : ((singularHomologyFunctor _ n).obj M).map (Opens.inclusion' (U i)) y = 0) :
    ∃ j, ∃ hij : i ≤ j,
      ((singularHomologyFunctor _ n).obj M).map ((Opens.toTopCat X).map (homOfLE (hU hij))) y =
        0 := by
  have : Nonempty J := ⟨i⟩
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{w} A)) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  obtain ⟨j, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq (j := i) _
    (isColimitMapCoconeOpensInclusionCocone M n hU hcover) y 0 (by rw [map_zero]; exact hy)
  rw [map_zero] at hfg
  exact ⟨j, f.le, hfg⟩

end Opens

end TauCeti

namespace TopPair

section Relative

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] (R : C)
  {J : Type*} [Category J] [IsFiltered J] [HasColimitsOfShape J (Type w)]
  {F : J ⥤ TopPair.{w}} (c : Cocone F)

/-- **Relative singular chains have compact supports.** Let `c` be a cocone over a filtered
diagram of topological pairs whose legs are embeddings of the ambient spaces, such that every
compact subset of the ambient space of the apex, and every compact subset of its subspace, lies in
the range of some leg. Then the relative singular chain complexes form a colimit cocone with apex
the relative singular chain complex of `c.pt`. -/
def isColimitMapCoconeSingularChainComplex (hfst : ∀ j, IsEmbedding (Hom.fst (c.ι.app j)))
    (hfstK : ∀ K : Set c.pt.fst, IsCompact K → ∃ j, K ⊆ Set.range (Hom.fst (c.ι.app j)))
    (hsndK : ∀ K : Set c.pt.snd, IsCompact K → ∃ j, K ⊆ Set.range (Hom.snd (c.ι.app j))) :
    IsColimit (((singularChainComplexFunctor C).obj R).mapCocone c) := by
  rw [singularChainComplexFunctor_obj_eq_toSSetPair_comp]
  -- The relative chains of each pair, and of the apex, are the cokernel of the chains of the
  -- subspace in the chains of the ambient space, and both of these have compact supports; the
  -- legs are embeddings on the subspaces too, since the subspaces are embedded.
  refine TauCeti.isColimitOfIsColimitCokernelCofork
    (α := Functor.whiskerLeft (F ⋙ toSSetPair)
      ((SSetPair.chainComplexFunctorLeftToRight C).app R))
    (π := Functor.whiskerLeft (F ⋙ toSSetPair) ((SSetPair.chainComplexFunctorπ C).app R))
    (w := fun j ↦ (toSSetPair.obj (F.obj j)).chainComplex_condition R)
    (wp := (toSSetPair.obj c.pt).chainComplex_condition R)
    (fun j ↦ (toSSetPair.obj (F.obj j)).isColimitCokernelCoforkChainComplex R)
    (isColimitOfPreserves ((SSet.chainComplexFunctor C).obj R)
      (TauCeti.isColimitMapCoconeToSSet (proj₂.mapCocone c)
        (fun j ↦ isEmbedding_snd_of_isEmbedding_fst _ (hfst j)) hsndK))
    (isColimitOfPreserves ((SSet.chainComplexFunctor C).obj R)
      (TauCeti.isColimitMapCoconeToSSet (proj₁.mapCocone c) hfst hfstK))
    (fun j ↦ ?_) (fun j ↦ singularChainComplexπ_pair_naturality (c.ι.app j) R)
    (c.pt.isColimitCokernelCoforkSingularChainComplex R)
  -- The remaining goal is, by definition of the components involved, the square of chain maps
  -- induced by the commuting square of the leg at `j`.
  have h : SSet.chainComplexMap (TopCat.toSSet.map (Hom.snd (c.ι.app j))) R ≫
      SSet.chainComplexMap (TopCat.toSSet.map c.pt.map) R =
        SSet.chainComplexMap (TopCat.toSSet.map (F.obj j).map) R ≫
          SSet.chainComplexMap (TopCat.toSSet.map (Hom.fst (c.ι.app j))) R := by
    simp only [← Functor.map_comp]
    exact congrArg _ (congrArg _ (Hom.w (c.ι.app j)))
  exact h

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (n : ℕ)
  {J : Type*} [Category J] [IsFiltered J] [HasColimitsOfShape J (Type w)]
  [HasColimitsOfShape J C] [HasExactColimitsOfShape J C] {F : J ⥤ TopPair.{w}} (c : Cocone F)

/-- **Relative singular homology has compact supports.** For a cocone over a filtered diagram of
topological pairs whose legs are embeddings of the ambient spaces, such that every compact subset
of the ambient space of the apex, and every compact subset of its subspace, lies in the range of
some leg, relative singular homology of the apex is the colimit of relative singular homology of
the diagram, provided filtered colimits of the coefficient category are exact. -/
def isColimitMapCoconeSingularHomology (hfst : ∀ j, IsEmbedding (Hom.fst (c.ι.app j)))
    (hfstK : ∀ K : Set c.pt.fst, IsCompact K → ∃ j, K ⊆ Set.range (Hom.fst (c.ι.app j)))
    (hsndK : ∀ K : Set c.pt.snd, IsCompact K → ∃ j, K ⊆ Set.range (Hom.snd (c.ι.app j))) :
    IsColimit ((singularHomologyFunctor R n).mapCocone c) := by
  rw [singularHomologyFunctor_eq_chainComplexFunctor]
  exact isColimitOfPreserves (HomologicalComplex.homologyFunctor C _ n)
    (isColimitMapCoconeSingularChainComplex R c hfst hfstK hsndK)

end Relative

end TopPair
