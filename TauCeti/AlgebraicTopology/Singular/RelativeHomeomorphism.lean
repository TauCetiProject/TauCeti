/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.Topology.Homotopy.Extension.NeighborhoodDeformation
import Mathlib.CategoryTheory.MorphismProperty.Retract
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

The retract argument does not need the deformation to keep `V` inside `V`, which homotopy invariance
for the inclusion `(Y, B) ⟶ (Y, V)` would require.

When `f` is a closed embedding, a deformation of `X` fixing `A` pointwise extends to `Y` by the
identity of `B`; that case is `TopPair.isIso_singularHomologyMap_of_attach`, in
`TauCeti.AlgebraicTopology.Singular.Attach`. Here `f` need not be injective on `A`, so the
deformation is given on `Y`.

As an application, the excision map `(A × Y, A × B) ⟶ (A × Y ∪ X × B, X × B)` of a product of pairs
induces isomorphisms when `B` is closed in `Y` and a neighbourhood of it deforms into it, with no
hypothesis on `(X, A)`
(`TopPair.isIso_singularHomologyMap_prodExcisionMap_of_neighborhoodDeformation`). This is the
hypothesis of the Künneth theorem for a product of pairs.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.1, Proposition 2.22.
* S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*, Chapter X, Section 5, relative
  homeomorphisms.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology unitInterval

universe w v u

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- **Retracts up to homotopy of maps of pairs.** Let `f` be a retract of a map of pairs `g`, by
maps `i, r` of the sources and `i', r'` of the targets whose composites `i ≫ r` and `i' ≫ r'` are
homotopic to identities. If `g` induces an isomorphism on relative singular homology in degree `n`,
so does `f`. -/
theorem isIso_singularHomologyMap_of_retract {P P' Q Q' : TopPair.{w}} {f : P ⟶ P'} {g : Q ⟶ Q'}
    {i : P ⟶ Q} {r : Q ⟶ P} {i' : P' ⟶ Q'} {r' : Q' ⟶ P'} (hi : i ≫ g = f ≫ i')
    (hr : r ≫ f = g ≫ r') (H : Homotopic (i ≫ r) (𝟙 P)) (H' : Homotopic (i' ≫ r') (𝟙 P')) (n : ℕ)
    [hg : IsIso (TopPair.singularHomologyMap g R n)] :
    IsIso (TopPair.singularHomologyMap f R n) := by
  have key {P Q : TopPair.{w}} {i : P ⟶ Q} {r : Q ⟶ P} (H : Homotopic (i ≫ r) (𝟙 P)) :
      TopPair.singularHomologyMap i R n ≫ TopPair.singularHomologyMap r R n = 𝟙 _ := by
    rw [← singularHomologyMap_comp, H.some.congr_singularHomologyMap R n, singularHomologyMap_id]
  refine MorphismProperty.of_retract (P := .isomorphisms C) (g := TopPair.singularHomologyMap g R n)
    { i := Arrow.homMk (TopPair.singularHomologyMap i R n) (TopPair.singularHomologyMap i' R n) ?_
      r := Arrow.homMk (TopPair.singularHomologyMap r R n) (TopPair.singularHomologyMap r' R n) ?_
      retract := ?_ } hg
  · exact (singularHomologyMap_comp ..).symm.trans
      ((congrArg (TopPair.singularHomologyMap · R n) hi).trans (singularHomologyMap_comp ..))
  · exact (singularHomologyMap_comp ..).symm.trans
      ((congrArg (TopPair.singularHomologyMap · R n) hr).trans (singularHomologyMap_comp ..))
  · ext
    · exact key H
    · exact key H'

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
  let r : X ⟶ X := TopCat.ofHom (H.comp (.prodMk (.const X 1) (.id X)))
  let r' : Y ⟶ Y := TopCat.ofHom N.endpoint
  let V : Set Y := N.endpoint ⁻¹' B
  have hBV : B ⊆ interior V := subset_interior_iff_mem_nhdsSet.2 N.preimage_endpoint_mem_nhdsSet
  have hr : f ≫ r' = r ≫ f := TopCat.ext fun x ↦ (N.endpoint_apply _).trans (hH 1 x).symm
  have hHA (t : I) (x : X) (hx : x ∈ A) : H (t, x) ∈ A :=
    hAB ((hH t x).symm ▸ N.mapsTo_deformation t (hA hx) : f (H (t, x)) ∈ B)
  have hiY : MapsTo (𝟙 Y) B V := hBV.trans interior_subset
  have hiX : MapsTo (𝟙 X) A (f ⁻¹' V) := fun _ hx ↦ hiY (hA hx)
  have hrX : MapsTo r (f ⁻¹' V) A := fun x hx ↦
    hAB (ConcreteCategory.congr_hom hr x ▸ hx : f (r x) ∈ B)
  have hrY : MapsTo r' V B := fun _ hy ↦ hy
  have := isIso_singularHomologyMap_ofSubsetMap_preimage R f (hB.closure_eq.trans_subset hBV) hf n
  let FX : (𝟙 X : X ⟶ X).hom.Homotopy (𝟙 X ≫ r).hom :=
    { toContinuousMap := H, map_zero_left := H₀, map_one_left := fun _ ↦ rfl }
  let FY : (𝟙 Y : Y ⟶ Y).hom.Homotopy (𝟙 Y ≫ r').hom := N.homotopy
  have hFY (t : I) (y : Y) (hy : y ∈ B) : FY (t, y) ∈ B :=
    (N.homotopy_apply (t, y)).symm ▸ N.mapsTo_deformation t hy
  refine isIso_singularHomologyMap_of_retract R
    (g := ofSubsetMap f (mapsTo_preimage f V)) (i := ofSubsetMap (𝟙 X) hiX) (r := ofSubsetMap r hrX)
    (i' := ofSubsetMap (𝟙 Y) hiY) (r' := ofSubsetMap r' hrY) ?_ ?_ ?_ ?_ n
  · exact ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by simp)
  · exact ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ hr.symm
  · rw [ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (hrX.comp hiX) rfl,
      ← ofSubsetMap_id (mapsTo_id A)]
    exact ⟨(ofSubsetHomotopy FX hHA).symm⟩
  · rw [ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (hrY.comp hiY) rfl,
      ← ofSubsetMap_id (mapsTo_id B)]
    exact ⟨(ofSubsetHomotopy FY hFY).symm⟩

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
  have hmaps : MapsTo (Hom.fst f) (range P.map) (range Q.map) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨Hom.snd f a, Hom.w_apply f a⟩
  have := isIso_singularHomologyMap_ofSubsetMap_of_neighborhoodDeformation R (Hom.fst f) hmaps hPQ
    hQ hf N H H₀ hH n
  have hsq : (isoOfSubsetRange P).hom ≫ ofSubsetMap (Hom.fst f) hmaps =
      f ≫ (isoOfSubsetRange Q).hom := hom_ext_of_fst _ <| by
    rw [Hom.fst_comp, Hom.fst_comp, isoOfSubsetRange_hom_fst, isoOfSubsetRange_hom_fst]
    exact (Category.id_comp _).trans ((ofSubsetMap_fst _ _).trans (Category.comp_id _).symm)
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
  have hrange (p : P.prodSubspace Q) :
      p ∈ range (P.prodExcisionPair Q).map ↔ p₂ p ∈ range Q.map := by
    refine ⟨?_, fun ⟨b, hb⟩ ↦ ⟨(p₁ p, b), Subtype.ext
      ((P.coe_prodSubspaceInr_apply Q _).trans (Prod.ext rfl hb))⟩⟩
    rintro ⟨x, rfl⟩
    exact ⟨x.2, (congrArg Prod.snd (P.coe_prodSubspaceInr_apply Q x)).symm⟩
  let N' : TauCeti.NeighborhoodDeformation (range (P.prodExcisionPair Q).map) :=
    { deformation :=
        ⟨fun p ↦ ⟨(p₁ p.2, N.deformation (p.1, p₂ p.2)),
          p.2.property.imp_right (N.mapsTo_deformation p.1 ·)⟩,
          ((hp₁.comp continuous_snd).prodMk (N.deformation.continuous.comp
            (continuous_fst.prodMk (hp₂.comp continuous_snd)))).subtype_mk _⟩
      deformation_zero := fun p ↦ Subtype.ext (Prod.ext rfl (N.deformation_zero _))
      mapsTo_deformation := fun t p hp ↦
        (hrange _).2 (N.mapsTo_deformation t ((hrange p).1 hp))
      preimage_deformation_one_mem_nhdsSet := by
        filter_upwards [hp₂.tendsto_nhdsSet (fun p hp ↦ (hrange p).1 hp)
          N.preimage_deformation_one_mem_nhdsSet] with p hp using (hrange _).2 hp }
  let H : C(I × (P.snd × Q.fst), P.snd × Q.fst) :=
    ⟨fun p ↦ (p.2.1, N.deformation (p.1, p.2.2)), by fun_prop⟩
  have hmap (x : P.snd × Q.fst) :
      ((Hom.fst (P.prodExcisionMap Q) x).val : P.fst × Q.fst) = (P.map x.1, x.2) :=
    (congrArg Subtype.val (P.prodExcisionMap_fst_apply Q x)).trans (P.coe_prodSubspaceInl_apply Q x)
  refine isIso_singularHomologyMap_of_neighborhoodDeformation R (P.prodExcisionMap Q)
    ?_ ?_ ?_ N' H (fun x ↦ Prod.ext rfl (N.deformation_zero _)) (fun t x ↦ Subtype.ext ?_) n
  · intro x hx
    obtain ⟨b, hb⟩ := (hrange _).1 hx
    exact ⟨(x.1, b), Prod.ext rfl (hb.trans (congrArg Prod.snd (hmap x)))⟩
  · rw [show range (P.prodExcisionPair Q).map = p₂ ⁻¹' range Q.map from Set.ext hrange]
    exact hQ.preimage hp₂
  · refine isHomeomorph_iff_isEmbedding_surjective.2 ⟨.restrictPreimage _ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
    · rw [prodExcisionMap_fst]
      exact P.isEmbedding_prodSubspaceInl Q
    · obtain ⟨a, ha⟩ := p.property.resolve_right fun h ↦ hp ((hrange p).2 h)
      have hap : Hom.fst (P.prodExcisionMap Q) (a, p₂ p) = p :=
        Subtype.ext ((hmap _).trans (Prod.ext ha rfl))
      have hap' : Hom.fst (P.prodExcisionMap Q) (a, p₂ p) ∈
          (range (P.prodExcisionPair Q).map)ᶜ := by rwa [hap]
      exact ⟨⟨(a, p₂ p), hap'⟩, Subtype.ext hap⟩
  · exact (hmap _).trans (Prod.ext (congrArg Prod.fst (hmap x)).symm
      (congrArg (fun y ↦ N.deformation (t, y)) (congrArg Prod.snd (hmap x))).symm)

end Pair

end TopPair
