/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.Topology.WedgeSum
import Mathlib.Algebra.Category.ModuleCat.AB
import TauCeti.AlgebraicTopology.Singular.Additivity
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.RelativeHomeomorphism

/-!
# The reduced homology of a wedge sum

Let `(X i, x i)` be a family of based spaces whose basepoints are closed and have neighbourhoods
that deform into them, for instance CW complexes based at a vertex. The collapse of the basepoints
of the disjoint union `Σ i, X i` to the wedge point is a relative homeomorphism
`(Σ i, X i, {x i}) → (⋁ᵢ X i, *)`, so by excision and additivity the reduced homology of the wedge
sum is the coproduct of the reduced homologies of the summands
(`TauCeti.WedgeSum.isColimitCofanReducedSingularHomology`), with coefficients in any object of an
abelian category in which coproducts indexed by the family are exact. For coefficients in a module
it is the direct sum, with the maps induced by the projections as the components
(`TauCeti.WedgeSum.reducedSingularHomologyEquivDirectSum`).

## References

* A. Hatcher, *Algebraic Topology*, Corollary 2.25.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology unitInterval

universe w' w v u

namespace TauCeti.WedgeSum

variable {ι : Type w'} {X : ι → Type (max w' w)} [∀ i, TopologicalSpace (X i)] {x : ∀ i, X i}

variable (x) in
/-- The pairs `(X i, {x i})`, indexed in the universe of the spaces. -/
private abbrev basePair (i : ULift.{w} ι) : TopPair.{max w' w} :=
  TopPair.ofSubset (X := TopCat.of (X i.down)) {x i.down}

variable (x) in
/-- The disjoint union of the pairs `(X i, {x i})`. -/
private abbrev sigmaPair : TopPair.{max w' w} :=
  TopPair.sigma (basePair x)

variable (x) in
/-- The inclusion of a summand, as a map of pairs `(X i, {x i}) ⟶ (⋁ᵢ X i, {*})`. -/
private abbrev inclPair (i : ULift.{w} ι) : basePair x i ⟶
    TopPair.ofSubset (X := TopCat.of (WedgeSum x)) {base x} :=
  TopPair.ofSubsetMap (TopCat.ofHom (incl x i.down)) fun _ hy ↦ incl_eq_base_iff.2 hy

variable (x) in
/-- The map of pairs `(Σ i, X i, {x i}) ⟶ (⋁ᵢ X i, {*})` gluing the basepoints. -/
private abbrev sigmaPairMap :
    sigmaPair x ⟶ TopPair.ofSubset (X := TopCat.of (WedgeSum x)) {base x} :=
  Cofan.IsColimit.desc (TopPair.sigmaCofanIsColimit _) (inclPair x)

private theorem sigmaPairMap_fst_apply (i : ULift.{w} ι) (y : X i.down) :
    TopPair.Hom.fst (sigmaPairMap x) ⟨i, y⟩ = incl x i.down y :=
  (TopPair.sigmaCofanIsColimit_desc_fst_apply _ (inclPair x) ⟨i, y⟩).trans
    (TopPair.ofSubsetMap_fst_apply _ _ _)

/-- Gluing the basepoints is a homeomorphism away from the wedge point. -/
private theorem isHomeomorph_restrictPreimage_sigmaPairMap (hx : ∀ i, IsClosed {x i}) :
    IsHomeomorph (({base x} : Set (WedgeSum x))ᶜ.restrictPreimage
      (TopPair.Hom.fst (sigmaPairMap x))) := by
  let f : (Σ i : ULift.{w} ι, X i.down) → WedgeSum x := fun p ↦ incl x p.1.down p.2
  have hf : Continuous f := continuous_sigma fun i ↦ (incl x i.down).continuous
  have hfst : ⇑(TopPair.Hom.fst (sigmaPairMap x)) = f :=
    funext fun p ↦ sigmaPairMap_fst_apply p.1 p.2
  rw [hfst]
  refine ⟨hf.restrictPreimage, fun O hO ↦ ?_, ?_, ?_⟩
  · have hb : IsOpen ({base x} : Set (WedgeSum x))ᶜ :=
      (isClosed_singleton_base_iff.2 hx).isOpen_compl
    have hO' := isOpen_sigma_iff.1 ((hb.preimage hf).isOpenMap_subtypeVal _ hO)
    have h : Subtype.val '' (({base x} : Set (WedgeSum x))ᶜ.restrictPreimage f '' O) =
        ⋃ i : ULift.{w} ι, incl x i.down '' (Sigma.mk (β := fun i : ULift.{w} ι ↦ X i.down) i ⁻¹'
          (Subtype.val '' O)) := by
      ext w
      simp only [mem_image, mem_iUnion, mem_preimage, exists_exists_and_eq_and]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨⟨i, y⟩, hy⟩, hp, rfl⟩
        exact ⟨i, y, ⟨_, hp, rfl⟩, rfl⟩
      · rintro ⟨i, y, ⟨p, hp, hpy⟩, rfl⟩
        exact ⟨p, hp, congrArg f hpy⟩
    refine hb.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.2 (h ▸ isOpen_iUnion fun i ↦
      isOpen_image_incl (hO' i) ?_)
    rintro ⟨p, -, hp⟩
    exact p.property (incl_eq_base_iff.2 rfl |> (congrArg f hp).trans)
  · rintro ⟨⟨⟨i⟩, y⟩, hy⟩ ⟨⟨⟨j⟩, z⟩, hz⟩ h
    obtain h | h := incl_eq_incl_iff.1 (congrArg Subtype.val h)
    · exact (hy (incl_eq_base_iff.2 h.1)).elim
    · cases h
      rfl
  · rintro ⟨w, hw⟩
    induction w using ind with
    | base => exact (hw rfl).elim
    | incl i y => exact ⟨⟨⟨⟨i⟩, y⟩, hw⟩, rfl⟩

variable {C : Type u} [Category.{v} C] [HasCoproducts.{max w' w} C] [Abelian C] (R : C)

/-- Gluing the basepoints induces isomorphisms on relative homology. -/
private theorem isIso_singularHomologyMap_sigmaPairMap (hx : ∀ i, IsClosed {x i})
    (N : ∀ i, NeighborhoodDeformation ({x i} : Set (X i))) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (sigmaPairMap x) R n) := by
  let H : C(I × (Σ i : ULift.{w} ι, X i.down), Σ i : ULift.{w} ι, X i.down) :=
    (ContinuousMap.uncurry (ContinuousMap.sigma fun i ↦ (((ContinuousMap.sigmaMk i).comp
      (N i.down).deformation).comp .prodSwap).curry)).comp .prodSwap
  have hH (t : I) (i : ULift.{w} ι) (y : X i.down) :
      H (t, ⟨i, y⟩) = ⟨i, (N i.down).deformation (t, y)⟩ := rfl
  have hr := TopPair.range_ofSubset_map (B := ({base x} : Set (TopCat.of (WedgeSum x))))
  obtain ⟨N', hN'⟩ : ∃ N' : NeighborhoodDeformation (range
      (TopPair.ofSubset (X := TopCat.of (WedgeSum x)) {base x}).map),
      ∀ p, N'.deformation p = (neighborhoodDeformation N).deformation p := by
    rw [hr]
    exact ⟨neighborhoodDeformation N, fun _ ↦ rfl⟩
  refine TopPair.isIso_singularHomologyMap_of_neighborhoodDeformation R (sigmaPairMap x)
    ?_ ?_ ?_ N' H ?_ ?_ n
  · rintro ⟨i, y⟩ hy
    rw [hr, mem_preimage, sigmaPairMap_fst_apply, mem_singleton_iff, incl_eq_base_iff] at hy
    exact TopPair.mem_range_sigma_map _ |>.2 (TopPair.range_ofSubset_map.superset hy)
  · rw [hr]
    exact isClosed_singleton_base_iff.2 hx
  · rw [hr]
    exact isHomeomorph_restrictPreimage_sigmaPairMap hx
  · rintro ⟨i, y⟩
    exact (hH 0 i y).trans (congrArg (Sigma.mk i) ((N i.down).deformation_zero y))
  · rintro t ⟨i, y⟩
    rw [hN', sigmaPairMap_fst_apply]
    exact (sigmaPairMap_fst_apply i _).trans
      (neighborhoodDeformation_deformation_incl N t i.down y).symm

/-- The composite of the maps of pairs `(X i, {x i}) ⟶ (Σ i, X i, {x i}) ⟶ (⋁ᵢ X i, {*})` acts on
reduced homology by the inclusion of the summand. -/
private theorem reducedSingularHomologyπ_comp_sigmaι_comp_sigmaPairMap (i : ULift.{w} ι) (n : ℕ) :
    ((basePair x i).reducedSingularHomologyπ R n ≫
      TopPair.singularHomologyMap (TopPair.sigmaι (basePair x) i) R n) ≫
        TopPair.singularHomologyMap (sigmaPairMap x) R n =
      (reducedSingularHomologyFunctor R n).map (TopCat.ofHom (incl x i.down)) ≫
        (TopPair.ofSubset (X := TopCat.of (WedgeSum x))
          {base x}).reducedSingularHomologyπ R n := by
  have hi : TopPair.sigmaι (basePair x) i ≫ sigmaPairMap x = inclPair x i :=
    Cofan.IsColimit.fac (TopPair.sigmaCofanIsColimit _) _ i
  have hφ : (reducedSingularHomologyFunctor R n).map (TopPair.Hom.fst (inclPair x i)) =
      (reducedSingularHomologyFunctor R n).map (TopCat.ofHom (incl x i.down)) :=
    congrArg (reducedSingularHomologyFunctor R n).map (TopPair.ofSubsetMap_fst _ _)
  have h := TopPair.reducedSingularHomologyπ_naturality R (inclPair x i) n
  rw [hφ, ← hi, TopPair.singularHomologyMap_comp] at h
  exact (Category.assoc _ _ _).trans h

variable (x) in
/-- **The reduced homology of a wedge sum is the coproduct of the reduced homologies of the
summands**, with the maps induced by the inclusions as the legs, when the basepoints are closed and
have neighbourhoods that deform into them. -/
def isColimitCofanReducedSingularHomology [HasColimitsOfShape (Discrete ι) C]
    [HasExactColimitsOfShape (Discrete ι) C]
    (hx : ∀ i, IsClosed {x i}) (hN : ∀ i, Nonempty (NeighborhoodDeformation ({x i} : Set (X i))))
    (n : ℕ) :
    IsColimit (Cofan.mk ((reducedSingularHomologyFunctor R n).obj (TopCat.of (WedgeSum x)))
      fun i ↦ (reducedSingularHomologyFunctor R n).map (TopCat.ofHom (incl x i)) :
      Cofan fun i ↦ (reducedSingularHomologyFunctor R n).obj (TopCat.of (X i))) := by
  have := isIso_singularHomologyMap_sigmaPairMap R hx (fun i ↦ (hN i).some) n
  have := HasExactColimitsOfShape.of_domain_equivalence (C := C)
    (Discrete.equivalence Equiv.ulift.{w} : Discrete (ULift.{w} ι) ≌ Discrete ι).symm
  let Q := TopPair.ofSubset (X := TopCat.of (WedgeSum x)) {base x}
  have (i : ULift.{w} ι) : IsIso ((basePair x i).reducedSingularHomologyπ R n) :=
    TopPair.isIso_reducedSingularHomologyπ_ofSubset R (X := TopCat.of (X i.down)) {x i.down} n
  have : IsIso (Q.reducedSingularHomologyπ R n) :=
    TopPair.isIso_reducedSingularHomologyπ_ofSubset R (X := TopCat.of (WedgeSum x)) {base x} n
  -- Reduced homology is the homology relative to the basepoint, and the relative homology of the
  -- disjoint union of the pairs `(X i, {x i})` is the coproduct.
  have hP := TopPair.isColimitCofanSingularHomology (basePair x) C R n
  let e : Discrete.functor (fun i ↦ (basePair x i).singularHomology R n) ≅ Discrete.functor
      fun i : ULift.{w} ι ↦ (reducedSingularHomologyFunctor R n).obj (TopCat.of (X i.down)) :=
    Discrete.natIso fun i ↦ (asIso ((basePair x i.as).reducedSingularHomologyπ R n)).symm
  have hQ : IsColimit (Cofan.mk ((reducedSingularHomologyFunctor R n).obj (TopCat.of (WedgeSum x)))
      fun i : ULift.{w} ι ↦
        (reducedSingularHomologyFunctor R n).map (TopCat.ofHom (incl x i.down))) := by
    refine ((IsColimit.precomposeInvEquiv e _).symm hP).ofIsoColimit (Cofan.ext
      (asIso (TopPair.singularHomologyMap (sigmaPairMap x) R n) ≪≫
        (asIso (Q.reducedSingularHomologyπ R n)).symm) fun i ↦ ?_)
    -- The legs of the cofans are by definition the composites in the previous lemma.
    exact (Category.assoc _ _ _).symm.trans ((IsIso.comp_inv_eq _).2
      (reducedSingularHomologyπ_comp_sigmaι_comp_sigmaPairMap R i n))
  exact Cofan.IsColimit.mk _ (fun s ↦ Cofan.IsColimit.desc hQ fun i ↦ s.inj i.down)
    (fun s i ↦ Cofan.IsColimit.fac hQ _ ⟨i⟩)
    fun s m hm ↦ Cofan.IsColimit.hom_ext hQ _ _ fun i ↦
      (hm i.down).trans (Cofan.IsColimit.fac hQ (fun i ↦ s.inj i.down) i).symm

section Module

open DirectSum

variable {k : Type (max w' w)} [Ring k] (M : ModuleCat.{max w' w} k)

variable (ι k) in
/-- Coproducts of modules indexed by a type in a smaller universe are exact. -/
private local instance hasExactColimitsOfShape_moduleCat :
    HasExactColimitsOfShape (Discrete ι) (ModuleCat.{max w' w} k) :=
  .of_domain_equivalence _ (Discrete.equivalence Equiv.ulift.{w} :
    Discrete (ULift.{w} ι) ≌ Discrete ι)

variable (x) in
/-- **The reduced homology of a wedge sum with module coefficients is the direct sum of the reduced
homologies of the summands**. The components of the isomorphism are induced by the projections
(`TauCeti.WedgeSum.reducedSingularHomologyEquivDirectSum_apply`). -/
def reducedSingularHomologyEquivDirectSum (hx : ∀ i, IsClosed {x i})
    (hN : ∀ i, Nonempty (NeighborhoodDeformation ({x i} : Set (X i)))) (n : ℕ) :
    (reducedSingularHomologyFunctor M n).obj (TopCat.of (WedgeSum x)) ≃ₗ[k]
      ⨁ i, (reducedSingularHomologyFunctor M n).obj (TopCat.of (X i)) :=
  letI := Classical.decEq ι
  ((isColimitCofanReducedSingularHomology x M hx hN n).coconePointUniqueUpToIso
    (ModuleCat.coproductCoconeIsColimit _)).toLinearEquiv

/-- The inverse of the isomorphism is given by the maps induced by the inclusions. -/
@[simp]
theorem reducedSingularHomologyEquivDirectSum_symm_lof [DecidableEq ι] (hx : ∀ i, IsClosed {x i})
    (hN : ∀ i, Nonempty (NeighborhoodDeformation ({x i} : Set (X i)))) (n : ℕ) (i : ι)
    (y : (reducedSingularHomologyFunctor M n).obj (TopCat.of (X i))) :
    (reducedSingularHomologyEquivDirectSum x M hx hN n).symm
      (lof k ι (fun i ↦ (reducedSingularHomologyFunctor M n).obj (TopCat.of (X i))) i y) =
      (reducedSingularHomologyFunctor M n).map (TopCat.ofHom (incl x i)) y := by
  obtain rfl : ‹DecidableEq ι› = Classical.decEq ι := Subsingleton.elim _ _
  let := Classical.decEq ι
  exact ConcreteCategory.congr_hom
    ((isColimitCofanReducedSingularHomology x M hx hN n).comp_coconePointUniqueUpToIso_inv
      (ModuleCat.coproductCoconeIsColimit _) ⟨i⟩) y

/-- The components of the isomorphism are the maps induced by the projections. -/
@[simp]
theorem reducedSingularHomologyEquivDirectSum_apply (hx : ∀ i, IsClosed {x i})
    (hN : ∀ i, Nonempty (NeighborhoodDeformation ({x i} : Set (X i)))) (n : ℕ)
    (z : (reducedSingularHomologyFunctor M n).obj (TopCat.of (WedgeSum x))) (i : ι) :
    reducedSingularHomologyEquivDirectSum x M hx hN n z i =
      (reducedSingularHomologyFunctor M n).map (TopCat.ofHom (proj x i)) z := by
  classical
  obtain ⟨d, rfl⟩ := (reducedSingularHomologyEquivDirectSum x M hx hN n).symm.surjective z
  rw [LinearEquiv.apply_symm_apply]
  induction d using DirectSum.induction_on with
  | zero => simp
  | add d d' hd hd' => simp [hd, hd']
  | of j y =>
    rw [← lof_eq_of k, reducedSingularHomologyEquivDirectSum_symm_lof,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← TopCat.ofHom_comp]
    obtain rfl | hij := eq_or_ne j i
    · rw [proj_comp_incl, TopCat.ofHom_id, CategoryTheory.Functor.map_id, lof_apply]
      rfl
    · have hc : (proj x i).comp (incl x j) = .const _ (x i) :=
        ContinuousMap.ext fun z ↦ proj_incl_of_ne hij z
      rw [hc, reducedSingularHomologyFunctor_map_const, lof_eq_of, of_eq_of_ne _ _ _ hij.symm]
      rfl

end Module

end TauCeti.WedgeSum
