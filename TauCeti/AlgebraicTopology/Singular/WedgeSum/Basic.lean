/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.Topology.WedgeSum
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.AlgebraicTopology.Singular.Additivity
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.RelativeHomeomorphism
import TauCeti.CategoryTheory.Limits.Shapes.Products
import TauCeti.Topology.Homotopy.Sigma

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
  refine isHomeomorph_iff_isQuotientMap_injective.2 ⟨?_, ?_⟩
  · cases isEmpty_or_nonempty ι with
    | inl h =>
      have : IsEmpty ↥({base x} : Set (WedgeSum x))ᶜ := ⟨fun w ↦ w.property (Subsingleton.elim _ _)⟩
      have : IsEmpty ↥(f ⁻¹' ({base x} : Set (WedgeSum x))ᶜ) := ⟨fun p ↦ h.false p.val.1.down⟩
      convert (Homeomorph.empty : ↥(f ⁻¹' ({base x} : Set (WedgeSum x))ᶜ) ≃ₜ
        ↥({base x} : Set (WedgeSum x))ᶜ).isQuotientMap
    | inr h =>
      -- The wedge point is the image of a basepoint, so the summands alone cover the wedge sum.
      let i₀ := Classical.arbitrary ι
      let r : Unit ⊕ (Σ i, X i) → Σ i : ULift.{w} ι, X i.down :=
        Sum.elim (fun _ ↦ ⟨⟨i₀⟩, x i₀⟩) fun q ↦ ⟨⟨q.1⟩, q.2⟩
      have hr : Continuous r := continuous_const.sumElim (continuous_sigma fun i ↦
        (continuous_sigmaMk : Continuous (Sigma.mk (β := fun i : ULift.{w} ι ↦ X i.down) ⟨i⟩)))
      have hfr : f ∘ r = Sum.elim (fun _ ↦ base x) fun q : Σ i, X i ↦ incl x q.1 q.2 :=
        funext (Sum.rec (fun _ ↦ incl_apply_self i₀) fun _ ↦ rfl)
      exact (IsQuotientMap.of_comp hr hf (hfr ▸ isQuotientMap_sumElim)).restrictPreimage_isOpen
        (isClosed_singleton_base_iff.2 hx).isOpen_compl
  · rintro ⟨⟨⟨i⟩, y⟩, hy⟩ ⟨⟨⟨j⟩, z⟩, hz⟩ h
    obtain h | h := incl_eq_incl_iff.1 (congrArg Subtype.val h)
    · exact (hy (incl_eq_base_iff.2 h.1)).elim
    · cases h
      rfl

variable {C : Type u} [Category.{v} C] [HasCoproducts.{max w' w} C] [Abelian C] (R : C)

/-- Gluing the basepoints induces isomorphisms on relative homology. -/
private theorem isIso_singularHomologyMap_sigmaPairMap (hx : ∀ i, IsClosed {x i})
    (N : ∀ i, NeighborhoodDeformation ({x i} : Set (X i))) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (sigmaPairMap x) R n) := by
  let F (i : ULift.{w} ι) := (ContinuousMap.Homotopy.refl (ContinuousMap.sigmaMk
    (X := fun i : ULift.{w} ι ↦ X i.down) i)).comp (N i.down).homotopy
  let H := (ContinuousMap.Homotopy.sigma F).toContinuousMap
  have hH (t : I) (i : ULift.{w} ι) (y : X i.down) :
      H (t, ⟨i, y⟩) = ⟨i, (N i.down).deformation (t, y)⟩ :=
    (ContinuousMap.Homotopy.sigma_apply F t i y).trans
      (congrArg (Sigma.mk i) ((N i.down).homotopy_apply (t, y)))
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
    exact (congrArg _ (hH t i y)).trans ((sigmaPairMap_fst_apply i _).trans
      (neighborhoodDeformation_deformation_incl N t i.down y).symm)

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
    TopPair.isIso_reducedSingularHomologyπ_ofSubset_of_contractibleSpace R _ n
  have : IsIso (Q.reducedSingularHomologyπ R n) :=
    TopPair.isIso_reducedSingularHomologyπ_ofSubset_of_contractibleSpace R _ n
  -- Reduced homology is the homology relative to the basepoint, and the relative homology of the
  -- disjoint union of the pairs `(X i, {x i})` is the coproduct.
  have hP := TopPair.isColimitCofanSingularHomology (basePair x) C R n
  let e (i : ULift.{w} ι) := asIso ((basePair x i).reducedSingularHomologyπ R n)
  refine (Cofan.isColimitOfEquiv _ hP Equiv.ulift.symm fun i ↦ e ⟨i⟩).ofIsoColimit (Cofan.ext
      (asIso (TopPair.singularHomologyMap (sigmaPairMap x) R n) ≪≫
        (asIso (Q.reducedSingularHomologyπ R n)).symm) fun i ↦ ?_)
  -- The legs of the cofans are by definition the composites in the previous lemma.
  exact (Category.assoc _ _ _).symm.trans ((IsIso.comp_inv_eq _).2
    (reducedSingularHomologyπ_comp_sigmaι_comp_sigmaPairMap R ⟨i⟩ n))

section Module

open DirectSum

variable {k : Type v} [Ring k] (M : ModuleCat.{max w' w} k)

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
  -- By definition the isomorphism is the comparison of two colimit cofans, whose legs are `lof` and
  -- the maps induced by `incl`.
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
    · rw [proj_comp_incl, TopCat.ofHom_id, CategoryTheory.Functor.map_id, lof_apply,
        ModuleCat.id_apply]
    · have hc : (proj x i).comp (incl x j) = .const _ (x i) :=
        ContinuousMap.ext fun z ↦ proj_incl_of_ne hij z
      rw [hc, reducedSingularHomologyFunctor_map_const_eq_zero, lof_eq_of,
        of_eq_of_ne _ _ _ hij.symm]
      simp

end Module

end TauCeti.WedgeSum
