/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.ReducedRelative
public import TauCeti.Topology.Homotopy.Extension.NeighborhoodDeformation
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Relative homeomorphisms and singular homology

A map of pairs `f : (X, A) ⟶ (Y, B)` that restricts to a homeomorphism `X ∖ A ≃ₜ Y ∖ B` need not
induce isomorphisms on relative singular homology. It does when a neighbourhood of the closed
subspace `B` deforms into `B` (`TauCeti.NeighborhoodDeformation`) and the deformation lifts along
`f` to `X` (`TopPair.isIso_singularHomologyMap_of_neighborhoodDeformation`). Write `V` for the set
of points that the deformation of `Y` carries into `B` at time `1`.

* The set `V` is a neighbourhood of `B`, so `B` can be excised from `(Y, V)` and its preimage from
  `(X, f⁻¹ V)`. What remains are homeomorphic pairs, so `(X, f⁻¹ V) ⟶ (Y, V)` induces isomorphisms
  (`TopPair.isIso_singularHomologyMap_ofSubsetMap_preimage`).
* The inclusions `(X, A) ⟶ (X, f⁻¹ V)` and `(Y, B) ⟶ (Y, V)` have the ends of the two deformations
  as left inverses up to homotopy. So on homology `f` is a retract of the map above, and a retract
  of an isomorphism is an isomorphism (`TopPair.isIso_singularHomologyMap_of_retract`).

The main example is the quotient map `X ⟶ X / A` that collapses a closed subspace `A` to a point. A
deformation of a neighbourhood of `A` descends to `X / A`, so `Hₙ(X, A) ⟶ Hₙ(X / A, *)` is an
isomorphism (`TopPair.isIso_singularHomologyMap_ofSubsetMap_of_isQuotientMap`). Hence `Hₙ(X, A)` is
the reduced homology of `X / A` (`TopPair.singularHomologyIsoOfIsQuotientMap`), and if `A` is
contractible, `X ⟶ X / A` induces isomorphisms on reduced homology
(`TopPair.isIso_reducedSingularHomologyFunctor_map_of_isQuotientMap_of_contractibleSpace`).

The retract argument does not need the deformation to keep `V` inside `V`, which homotopy invariance
for the inclusion `(Y, B) ⟶ (Y, V)` would require.

Here `f` need not be injective on `A`, so the deformation is given on `Y`. When `f` is a closed
embedding, a deformation of `X` fixing `A` pointwise extends to `Y` by the identity of `B`; that
case is `TopPair.isIso_singularHomologyMap_of_attach`, in
`TauCeti.AlgebraicTopology.Singular.Attach`.

As an application, the excision map `(A × Y, A × B) ⟶ (A × Y ∪ X × B, X × B)` of a product of pairs
induces isomorphisms when `B` is closed in `Y` and a neighbourhood of it deforms into it, with no
hypothesis on `(X, A)`
(`TopPair.isIso_singularHomologyMap_prodExcisionMap_of_neighborhoodDeformation`). This is the
hypothesis of the Künneth theorem for a product of pairs.

If moreover `A` is a retract of `X`, the map
`Hₙ(X × Y, X × B) ⟶ Hₙ(X × Y, A × Y ∪ X × B)` is an epimorphism
(`TopPair.epi_singularHomologyMap_prodLeftToProdSubspace`). So if the homology of `(X × Z) × Y`
maps onto that of `(X × Z) × (Y, B)`, the homology of `Z × (Y × X)` maps onto that of
`Z × (Y × X, B × X ∪ Y × A)` (`TopPair.epi_singularHomologyπ_prodLeft_prodSubspace`). When the
hypothesis holds for every space `Z`, it therefore passes from `(Y, B)` to its product with
`(X, A)`.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.1, Proposition 2.22.
* S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*, Chapter X, Section 5, relative
  homeomorphisms.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set Topology unitInterval

universe w v u

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

variable {X Y : TopCat.{w}} (f : X ⟶ Y) {A : Set X} {B V : Set Y}

/-- **Excision along a relative homeomorphism.** Let `B ⊆ V ⊆ Y` with the closure of `B` in the
interior of `V`, and let `f : X ⟶ Y` restrict to a homeomorphism over the complement of `B`. Then
`f : (X, f⁻¹ V) ⟶ (Y, V)` induces isomorphisms on relative singular homology. -/
theorem isIso_singularHomologyMap_ofSubsetMap_preimage
    (hBV : closure B ⊆ interior V) (hf : IsHomeomorph (Bᶜ.restrictPreimage f)) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (ofSubsetMap f (mapsTo_preimage f V)) R n) := by
  have hU : closure (f ⁻¹' B) ⊆ interior (f ⁻¹' V) :=
    (f.hom.continuous.closure_preimage_subset B).trans
      ((preimage_mono hBV).trans (preimage_interior_subset_interior_preimage f.hom.continuous))
  have hc : MapsTo f (f ⁻¹' B)ᶜ Bᶜ := fun _ hx ↦ hx
  let e : interPair (f ⁻¹' B)ᶜ (f ⁻¹' V) ⟶ interPair Bᶜ V := interPairMap f hc (mapsTo_preimage f V)
  have : IsIso e := by
    let i : TopCat.of ↥(f ⁻¹' B)ᶜ ≅ TopCat.of ↥Bᶜ := TopCat.isoOfHomeo hf.homeomorph
    have he : Hom.fst e = i.hom := TopCat.ext fun x ↦ Subtype.ext (interPairMap_fst_apply ..)
    have : IsIso (Hom.fst e) := he ▸ i.isIso_hom
    refine isIso_of_isIso_fst_of_surjective_snd _ fun ⟨y, hy⟩ ↦ ?_
    obtain ⟨x, rfl⟩ := hf.surjective y
    exact ⟨⟨x, hy⟩, Subtype.ext (Subtype.ext (interPairMap_snd_apply ..))⟩
  have := isIso_singularHomologyMap_excisionMap_compl R V B hBV n
  have := isIso_singularHomologyMap_excisionMap_compl R (f ⁻¹' V) (f ⁻¹' B) hU n
  have : IsIso (TopPair.singularHomologyMap e R n) :=
    (singularHomologyMapIso R (asIso e) n).isIso_hom
  have h := congrArg (TopPair.singularHomologyMap · R n)
    (interPairMap_comp_excisionMap f hc (mapsTo_preimage f V))
  simp only [singularHomologyMap_comp] at h
  exact IsIso.of_isIso_fac_left h.symm

/-- **Relative homeomorphisms induce isomorphisms on relative homology**, for subsets `A ⊆ X` and
`B ⊆ Y`. Let `f : X ⟶ Y` be a map with `f⁻¹ B = A`, restricting to a homeomorphism over the
complement of the closed set `B`. If a neighbourhood of `B` deforms into `B`, and the deformation
lifts along `f` to a homotopy `H` of the identity of `X`, then `f : (X, A) ⟶ (Y, B)` induces
isomorphisms on relative singular homology. -/
theorem isIso_singularHomologyMap_ofSubsetMap_of_neighborhoodDeformation (hA : MapsTo f A B)
    (hAB : f ⁻¹' B ⊆ A) (hB : IsClosed B) (hf : IsHomeomorph (Bᶜ.restrictPreimage f))
    (N : TauCeti.NeighborhoodDeformation B) (H : C(I × X, X)) (H₀ : ∀ x, H (0, x) = x)
    (hH : ∀ t x, f (H (t, x)) = N.deformation (t, f x)) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (ofSubsetMap f hA) R n) := by
  let r : X ⟶ X := TopCat.ofHom (H.curry 1)
  let r' : Y ⟶ Y := TopCat.ofHom N.endpoint
  let V : Set Y := N.endpoint ⁻¹' B
  have hBV : B ⊆ interior V := subset_interior_iff_mem_nhdsSet.2 N.preimage_endpoint_mem_nhdsSet
  have hfr (x : X) : f (r x) = N.endpoint (f x) :=
    (congrArg f (H.curry_apply 1 x)).trans ((hH 1 x).trans (N.endpoint_apply _).symm)
  have hr : f ≫ r' = r ≫ f := TopCat.ext fun x ↦ (hfr x).symm
  have hHA (t : I) (x : X) (hx : x ∈ A) : H (t, x) ∈ A :=
    hAB ((hH t x).symm ▸ N.mapsTo_deformation t (hA hx) : f (H (t, x)) ∈ B)
  have hiY : MapsTo (𝟙 Y) B V := hBV.trans interior_subset
  have hiX : MapsTo (𝟙 X) A (f ⁻¹' V) := fun _ hx ↦ hiY (hA hx)
  have hrX : MapsTo r (f ⁻¹' V) A := fun x hx ↦
    hAB (mem_preimage.2 (mem_of_eq_of_mem (hfr x) hx))
  have hrY : MapsTo r' V B := mapsTo_preimage N.endpoint B
  have := isIso_singularHomologyMap_ofSubsetMap_preimage R f (hB.closure_eq.trans_subset hBV) hf n
  let FX : (𝟙 X : X ⟶ X).hom.Homotopy (𝟙 X ≫ r).hom :=
    .ofApplyZero (f := .id X) H H₀
  let FY : (𝟙 Y : Y ⟶ Y).hom.Homotopy (𝟙 Y ≫ r').hom := N.homotopy
  have hFX (t : I) (x : X) (hx : x ∈ A) : FX (t, x) ∈ A :=
    mem_of_eq_of_mem (ContinuousMap.Homotopy.ofApplyZero_apply _ _ (t, x)) (hHA t x hx)
  have hFY (t : I) (y : Y) (hy : y ∈ B) : FY (t, y) ∈ B :=
    mem_of_eq_of_mem (N.homotopy_apply (t, y)) (N.mapsTo_deformation t hy)
  refine isIso_singularHomologyMap_of_retract
    (g := ofSubsetMap f (mapsTo_preimage f V)) (i := ofSubsetMap (𝟙 X) hiX) (r := ofSubsetMap r hrX)
    (i' := ofSubsetMap (𝟙 Y) hiY) (r' := ofSubsetMap r' hrY) ?_ ?_ ?_ ?_ R n
  · exact ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by simp)
  · exact ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ hr.symm
  · rw [ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (hrX.comp hiX) rfl,
      ← ofSubsetMap_id (mapsTo_id A)]
    exact ⟨(ofSubsetHomotopy FX hFX).symm⟩
  · rw [ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (hrY.comp hiY) rfl,
      ← ofSubsetMap_id (mapsTo_id B)]
    exact ⟨(ofSubsetHomotopy FY hFY).symm⟩

/-- **Collapsing a subspace to a point induces isomorphisms on relative homology**: if a
neighbourhood of the closed subset `A` of `X` deforms into `A`, and `f : X ⟶ Y` is the quotient map
collapsing `A` to the point `y`, then `(X, A) ⟶ (Y, {y})` induces isomorphisms on relative singular
homology. So the reduced homology of `X / A` is the homology of the pair `(X, A)`. -/
theorem isIso_singularHomologyMap_ofSubsetMap_of_isQuotientMap {y : Y} (hf : IsQuotientMap f)
    (hfA : ∀ x, f x = y ↔ x ∈ A) (hinj : InjOn f Aᶜ) (hA : IsClosed A)
    (N : TauCeti.NeighborhoodDeformation A) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (ofSubsetMap f (B' := {y}) fun x hx ↦ (hfA x).2 hx) R n) := by
  have hpre : f ⁻¹' {y} = A := ext hfA
  have hy : IsClosed {y} := hf.isClosed_preimage.1 (hpre ▸ hA)
  refine isIso_singularHomologyMap_ofSubsetMap_of_neighborhoodDeformation R f _ hpre.subset hy ?_
    (N.collapse (f := f.hom) hf hfA hinj) N.deformation N.deformation_zero
    (fun t x ↦ (N.collapse_deformation_apply (f := f.hom) hf hfA hinj t x).symm) n
  refine isHomeomorph_iff_isQuotientMap_injective.2
    ⟨hf.restrictPreimage_isOpen hy.isOpen_compl, fun x x' h ↦ Subtype.ext ?_⟩
  exact hinj (fun hx ↦ x.property ((hfA _).2 hx)) (fun hx ↦ x'.property ((hfA _).2 hx))
    (congrArg Subtype.val h)

section Collapse

open TauCeti

variable {y : Y} (hf : IsQuotientMap f)
  (hfA : ∀ x, f x = y ↔ x ∈ A) (hinj : InjOn f Aᶜ) (hA : IsClosed A)
  (hN : Nonempty (NeighborhoodDeformation A)) (k : ℕ)

/-- **The homology of a pair is the reduced homology of the quotient**: if a neighbourhood of the
closed subset `A` of `X` deforms into `A`, and `f : X ⟶ Y` is the quotient map collapsing `A` to a
point, then `Hₖ(X, A) ≅ H~ₖ(Y)`. -/
def singularHomologyIsoOfIsQuotientMap :
    (ofSubset A).singularHomology R k ≅ (reducedSingularHomologyFunctor R k).obj Y :=
  have := isIso_singularHomologyMap_ofSubsetMap_of_isQuotientMap R f hf hfA hinj hA hN.some k
  asIso (TopPair.singularHomologyMap (ofSubsetMap f (B' := {y}) fun x hx ↦ (hfA x).2 hx) R k) ≪≫
    (asIso ((ofSubset {y}).reducedSingularHomologyπ R k)).symm

/-- The isomorphism `Hₖ(X, A) ≅ H~ₖ(Y)` is induced by the map of pairs `(X, A) ⟶ (Y, {y})`, under
the identification of `H~ₖ(Y)` with `Hₖ(Y, {y})`. -/
@[reassoc (attr := simp)]
theorem singularHomologyIsoOfIsQuotientMap_hom_comp_reducedSingularHomologyπ :
    (singularHomologyIsoOfIsQuotientMap R f hf hfA hinj hA hN k).hom ≫
      (ofSubset {y}).reducedSingularHomologyπ R k =
        TopPair.singularHomologyMap (ofSubsetMap f (B' := {y}) fun x hx ↦ (hfA x).2 hx) R k := by
  simp [singularHomologyIsoOfIsQuotientMap]

/-- On reduced homology the isomorphism `Hₖ(X, A) ≅ H~ₖ(Y)` is induced by the collapse `X ⟶ Y`. -/
@[reassoc (attr := simp)]
theorem reducedSingularHomologyπ_comp_singularHomologyIsoOfIsQuotientMap_hom :
    (ofSubset A).reducedSingularHomologyπ R k ≫
      (singularHomologyIsoOfIsQuotientMap R f hf hfA hinj hA hN k).hom =
        (reducedSingularHomologyFunctor R k).map f := by
  rw [← cancel_mono ((ofSubset {y}).reducedSingularHomologyπ R k), Category.assoc,
    singularHomologyIsoOfIsQuotientMap_hom_comp_reducedSingularHomologyπ,
    reducedSingularHomologyπ_naturality]
  exact congrArg (· ≫ _)
    (congrArg (reducedSingularHomologyFunctor R k).map (ofSubsetMap_fst f _))

include hf hfA hinj hA hN in
/-- **Collapsing a contractible subspace induces isomorphisms on reduced homology**: if a
neighbourhood of the closed contractible subset `A` of `X` deforms into `A`, and `f : X ⟶ Y` is the
quotient map collapsing `A` to a point, then `H~ₖ(X) ⟶ H~ₖ(Y)` is an isomorphism. -/
theorem isIso_reducedSingularHomologyFunctor_map_of_isQuotientMap_of_contractibleSpace
    [ContractibleSpace A] :
    IsIso ((reducedSingularHomologyFunctor R k).map f) := by
  rw [← reducedSingularHomologyπ_comp_singularHomologyIsoOfIsQuotientMap_hom R f hf hfA hinj hA hN]
  infer_instance

end Collapse

section Pair

variable {P Q : TopPair.{w}} (f : P ⟶ Q)

/-- **Relative homeomorphisms induce isomorphisms on relative homology.** Let
`f : (X, A) ⟶ (Y, B)` be a map of pairs with `f⁻¹ B = A`, restricting to a homeomorphism over the
complement of the closed subspace `B`. If a neighbourhood of `B` deforms into `B`, and the
deformation lifts along `f` to a homotopy `H` of the identity of `X`, then `f` induces isomorphisms
on relative singular homology. -/
theorem isIso_singularHomologyMap_of_neighborhoodDeformation
    (hPQ : Hom.fst f ⁻¹' range Q.map ⊆ range P.map) (hQ : IsClosed (range Q.map))
    (hf : IsHomeomorph ((range Q.map)ᶜ.restrictPreimage (Hom.fst f)))
    (N : TauCeti.NeighborhoodDeformation (range Q.map)) (H : C(I × P.fst, P.fst))
    (H₀ : ∀ x, H (0, x) = x) (hH : ∀ t x, Hom.fst f (H (t, x)) = N.deformation (t, Hom.fst f x))
    (n : ℕ) : IsIso (TopPair.singularHomologyMap f R n) := by
  have := isIso_singularHomologyMap_ofSubsetMap_of_neighborhoodDeformation R (Hom.fst f)
    (mapsTo_range_map f) hPQ hQ hf N H H₀ hH n
  have hsq : (isoOfSubsetRange P).hom ≫ ofSubsetMap (Hom.fst f) (mapsTo_range_map f) =
      f ≫ (isoOfSubsetRange Q).hom := by
    have hfst : Hom.fst (f ≫ (isoOfSubsetRange Q).hom) = Hom.fst f := by
      rw [Hom.fst_comp, isoOfSubsetRange_hom_fst]
      exact Category.comp_id _
    simpa only [hfst] using isoOfSubsetRange_hom_comp_ofSubsetMap (f ≫ (isoOfSubsetRange Q).hom)
  have h := congrArg (TopPair.singularHomologyMap · R n) hsq
  simp only [singularHomologyMap_comp] at h
  have := (singularHomologyMapIso R (isoOfSubsetRange P) n).isIso_hom
  have := (singularHomologyMapIso R (isoOfSubsetRange Q) n).isIso_hom
  exact IsIso.of_isIso_fac_right h.symm

variable (P Q) in
/-- **Excision for a product with a deformable pair.** For pairs `P = (X, A)` and `Q = (Y, B)`, if
`B` is closed in `Y` and a neighbourhood of it deforms into it, as for a closed cofibration, then
the excision map of pairs `(A × Y, A × B) ⟶ (A × Y ∪ X × B, X × B)` (`TopPair.prodExcisionMap`)
induces isomorphisms on relative singular homology. No hypothesis is placed on `(X, A)`. -/
theorem isIso_singularHomologyMap_prodExcisionMap_of_neighborhoodDeformation
    (hQ : IsClosed (range Q.map)) (N : TauCeti.NeighborhoodDeformation (range Q.map)) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (P.prodExcisionMap Q) R n) := by
  let p₁ (p : P.prodSubspace Q) : P.fst := (p.val : P.fst × Q.fst).1
  let p₂ (p : P.prodSubspace Q) : Q.fst := (p.val : P.fst × Q.fst).2
  have hp₁ : Continuous p₁ := continuous_fst.comp continuous_subtypeVal
  have hp₂ : Continuous p₂ := continuous_snd.comp continuous_subtypeVal
  -- The subspace is defined as the set of points satisfying this condition.
  have hmem (p : P.prodSubspace Q) : p₁ p ∈ range P.map ∨ p₂ p ∈ range Q.map := p.property
  have hrange (p : P.prodSubspace Q) :
      p ∈ range (P.prodExcisionPair Q).map ↔ p₂ p ∈ range Q.map := by
    refine ⟨?_, fun ⟨b, hb⟩ ↦ ⟨(p₁ p, b), Subtype.ext
      ((P.coe_prodSubspaceInr_apply Q _).trans (Prod.ext rfl hb))⟩⟩
    rintro ⟨x, rfl⟩
    exact ⟨x.2, (congrArg Prod.snd (P.coe_prodSubspaceInr_apply Q x)).symm⟩
  let N' : TauCeti.NeighborhoodDeformation (range (P.prodExcisionPair Q).map) :=
    { deformation :=
        ⟨fun p ↦ ⟨(p₁ p.2, N.deformation (p.1, p₂ p.2)),
          (hmem p.2).imp_right (N.mapsTo_deformation p.1 ·)⟩,
          ((hp₁.comp continuous_snd).prodMk (N.deformation.continuous.comp
            (continuous_fst.prodMk (hp₂.comp continuous_snd)))).subtype_mk _⟩
      deformation_zero := fun p ↦ Subtype.ext (Prod.ext rfl (N.deformation_zero _))
      mapsTo_deformation := fun t p hp ↦
        (hrange _).2 (N.mapsTo_deformation t ((hrange p).1 hp))
      preimage_deformation_one_mem_nhdsSet := by
        filter_upwards [hp₂.tendsto_nhdsSet (fun p hp ↦ (hrange p).1 hp)
          N.preimage_deformation_one_mem_nhdsSet] with p hp using (hrange _).2 hp }
  have hmap (x : P.snd × Q.fst) :
      ((Hom.fst (P.prodExcisionMap Q) x).val : P.fst × Q.fst) = (P.map x.1, x.2) :=
    (congrArg Subtype.val (P.prodExcisionMap_fst_apply Q x)).trans (P.coe_prodSubspaceInl_apply Q x)
  refine isIso_singularHomologyMap_of_neighborhoodDeformation R (P.prodExcisionMap Q)
    ?_ ?_ ?_ N' (N.preimageSnd P.snd).deformation (N.preimageSnd P.snd).deformation_zero
    (fun t x ↦ Subtype.ext ?_) n
  · intro x hx
    obtain ⟨b, hb⟩ := (hrange _).1 hx
    exact ⟨(x.1, b), Prod.ext rfl (hb.trans (congrArg Prod.snd (hmap x)))⟩
  · rw [show range (P.prodExcisionPair Q).map = p₂ ⁻¹' range Q.map from Set.ext hrange]
    exact hQ.preimage hp₂
  · refine isHomeomorph_iff_isEmbedding_surjective.2 ⟨.restrictPreimage _ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
    · rw [prodExcisionMap_fst]
      exact P.isEmbedding_prodSubspaceInl Q
    · obtain ⟨a, ha⟩ := (hmem p).resolve_right fun h ↦ hp ((hrange p).2 h)
      have hap : Hom.fst (P.prodExcisionMap Q) (a, p₂ p) = p :=
        Subtype.ext ((hmap _).trans (Prod.ext ha rfl))
      have hap' : Hom.fst (P.prodExcisionMap Q) (a, p₂ p) ∈
          (range (P.prodExcisionPair Q).map)ᶜ := by rwa [hap]
      exact ⟨⟨(a, p₂ p), hap'⟩, Subtype.ext hap⟩
  · refine (congrArg (fun y : P.snd × Q.fst ↦
      ((Hom.fst (P.prodExcisionMap Q) y).val : P.fst × Q.fst))
        (N.preimageSnd_deformation_apply P.snd (t, x))).trans ?_
    exact (hmap _).trans (Prod.ext (congrArg Prod.fst (hmap x)).symm
      (congrArg (fun y ↦ N.deformation (t, y)) (congrArg Prod.snd (hmap x))).symm)

/-- Let `P = (X, A)` and `Q = (Y, B)` be pairs such that `A` is a retract of `X` and `B` is closed
in `Y` with a neighbourhood deforming into it. Then the map
`Hₙ(X × Y, X × B) ⟶ Hₙ(X × Y, A × Y ∪ X × B)` is an epimorphism. -/
theorem epi_singularHomologyMap_prodLeftToProdSubspace {P Q : TopPair.{w}} {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 _) (hQ : IsClosed (range Q.map))
    (N : TauCeti.NeighborhoodDeformation (range Q.map)) (n : ℕ) :
    Epi (TopPair.singularHomologyMap (P.prodLeftToProdSubspace Q) R n) := by
  let T : TauCeti.TopTriple.{w} := .of (P.prodSubspaceInr Q) (ofSubset (P.prodSubspace Q)).map
    (P.isEmbedding_prodSubspaceInr Q) (ofSubset _).isEmbedding_map
  -- the pair `(X × Y, X × B)` of the triple is `Q.prodLeft P.fst`, with another name for its map
  let i : TauCeti.TopTriple.totalPair.obj T ⟶ Q.prodLeft P.fst :=
    TopPair.ofHom (𝟙 _) (𝟙 _) ((Category.id_comp _).trans
      ((P.prodSubspaceInr_comp_map Q).symm.trans (Category.comp_id _).symm))
  -- by definition of `TopPair.ofHom`, `i` is the identity on the ambient spaces
  have hi₁ : Hom.fst i = 𝟙 _ := rfl
  have hi : i ≫ P.prodLeftToProdSubspace Q = TauCeti.TopTriple.totalToOuter.app T :=
    hom_ext_of_fst _ (by
      rw [Hom.fst_comp, prodLeftToProdSubspace_fst, TauCeti.TopTriple.totalToOuter_app_fst, hi₁]
      -- the ambient spaces of these pairs are by definition all `X × Y`
      exact Category.comp_id _)
  suffices Epi (TopPair.singularHomologyMap (TauCeti.TopTriple.totalToOuter.app T) R n) by
    rw [← hi, singularHomologyMap_comp] at this
    exact epi_of_epi (TopPair.singularHomologyMap i R n) _
  cases n with
  | zero => infer_instance
  | succ m =>
    -- In the long exact sequence of the triple `(X × Y, A × Y ∪ X × B, X × B)`, the map
    -- `Hₘ(A × Y ∪ X × B, X × B) ⟶ Hₘ(X × Y, X × B)` is a monomorphism, because its source is
    -- `Hₘ(A × (Y, B))` by excision and the retraction induces a left inverse.
    refine (T.singularHomology_exact_outer R (m + 1) m).epi_f ?_
    have : Mono (TopPair.singularHomologyMap (TauCeti.TopTriple.innerToTotal.app T) R m) := by
      have := isIso_singularHomologyMap_prodExcisionMap_of_neighborhoodDeformation R P Q hQ N m
      have hinner : TauCeti.TopTriple.innerToTotal.app T ≫ i = P.prodExcisionPairToProdLeft Q :=
        hom_ext_of_fst _ (by
          rw [Hom.fst_comp, TauCeti.TopTriple.innerToTotal_app_fst, prodExcisionPairToProdLeft_fst,
            hi₁, TauCeti.TopTriple.of_outerMap]
          -- the ambient spaces of the last two pairs are by definition both `X × Y`
          exact Category.comp_id _)
      have hret : (P.prodExcisionMap Q ≫ TauCeti.TopTriple.innerToTotal.app T) ≫
          i ≫ prodLeftMap (𝟙 Q) r = 𝟙 _ := by
        rw [Category.assoc, reassoc_of% hinner,
          prodExcisionMap_comp_prodExcisionPairToProdLeft_assoc, ← prodLeftMap_comp, hr,
          Category.comp_id, prodLeftMap_id]
      have h := congrArg (TopPair.singularHomologyMap · R m) hret
      simp only [singularHomologyMap_comp, singularHomologyMap_id] at h
      exact (mono_comp_iff_of_isIso _ _).1 (mono_of_mono_fac h)
    exact (cancel_mono _).1 ((T.singularHomologyδ_comp R (m + 1) m).trans zero_comp.symm)

/-- **Products of pairs whose homology comes from the ambient space.** Let `P = (Y, B)` and
`Q = (X, A)` be pairs such that `B` is closed in `Y` with a neighbourhood deforming into it, and `A`
is a retract of `X`, and let `Z` be a space. If the homology of `(X × Z) × Y` maps onto that of
`(X × Z) × (Y, B)`, then the homology of `Z × (Y × X)` maps onto that of
`Z × (Y × X, B × X ∪ Y × A)`. -/
theorem epi_singularHomologyπ_prodLeft_prodSubspace {P Q : TopPair.{w}} {r : Q.fst ⟶ Q.snd}
    (hr : Q.map ≫ r = 𝟙 _) (hP : IsClosed (range P.map))
    (N : TauCeti.NeighborhoodDeformation (range P.map))
    (Z : TopCat.{w}) {n : ℕ} (h : Epi ((P.prodLeft (Q.fst ⊗ Z)).singularHomologyπ R n)) :
    Epi (((ofSubset (P.prodSubspace Q)).prodLeft Z).singularHomologyπ R n) := by
  have hrange : range (P.prodLeft Z).map = Prod.snd ⁻¹' range P.map :=
    Set.ext fun _ ↦ mem_range_prodLeft_map
  -- `(X × Z) × (Y, B)` and `X × (Z × (Y, B))` are isomorphic
  let e : P.prodLeft (Q.fst ⊗ Z) ≅ (P.prodLeft Z).prodLeft Q.fst :=
    isoOfHomeo (Homeomorph.prodAssoc Q.fst Z P.fst) fun x ↦
      -- both conditions are on the last component, which the associator keeps
      (mem_range_prodLeft_map (x := x)).trans ((mem_range_prodLeft_map (P := P.prodLeft Z)
        (x := Homeomorph.prodAssoc _ _ _ x)).trans mem_range_prodLeft_map).symm
  -- `X × (Z × Y)` and `Z × (Y × X)` are homeomorphic, matching the subspaces of the two products
  let e' : ofSubset (Q.prodSubspace (P.prodLeft Z)) ≅ (ofSubset (P.prodSubspace Q)).prodLeft Z :=
    isoOfHomeo ((Homeomorph.prodComm Q.fst (Z × P.fst)).trans
      (Homeomorph.prodAssoc Z P.fst Q.fst)) fun x ↦ by
        refine Iff.trans ?_ (mem_range_prodLeft_map (P := ofSubset (P.prodSubspace Q))
          (x := ((x.2.1, (x.2.2, x.1)) : Z × (P.fst × Q.fst)))).symm
        rw [range_ofSubset_map, range_ofSubset_map]
        -- by definition a point lies in `prodSubspace` when one of its components lies in the
        -- subspace of the corresponding pair
        exact (or_congr_right (mem_range_prodLeft_map (P := P) (x := x.2))).trans or_comm
  refine (epi_singularHomologyπ_iff_of_iso R e').1 <|
    epi_singularHomologyπ_of_epi_singularHomologyMap (Q.prodLeftToProdSubspace (P.prodLeft Z)) R
      ((epi_singularHomologyπ_iff_of_iso R e).1 h) ?_
  exact epi_singularHomologyMap_prodLeftToProdSubspace R hr
    (hrange ▸ hP.preimage continuous_snd) (hrange ▸ N.preimageSnd Z) n

end Pair

end TopPair
