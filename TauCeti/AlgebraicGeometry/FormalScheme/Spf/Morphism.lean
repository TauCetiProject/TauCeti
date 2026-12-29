/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Functoriality
public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Quotient

import TauCeti.Topology.Sheaves.Functors

/-!
# Morphisms of formal spectra

A continuous homomorphism of adic rings induces a morphism of locally ringed spaces
in the opposite direction. The underlying continuous map pulls back open primes and the
structure-sheaf map is obtained from the maps of quotient thickenings.

This file proves that the resulting stalk maps are local: after composing with an
ideal-of-definition quotient, they agree with the stalk maps of morphisms of ordinary
schemes. It also records the compatibility with every quotient thickening and the induced
map on global sections. The identities `map_id` and `map_comp` make this construction
contravariantly functorial, and `mapIso` sends bicontinuous ring isomorphisms to isomorphisms
of formal spectra. No noetherian hypothesis is needed.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*,
  Ch. I, 10.2.1–10.2.2.
* [Stacks Project, Tag 0AHY](https://stacks.math.columbia.edu/tag/0AHY).
-/

public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace TauCeti.FormalScheme.Spf

section Map

variable {A B : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsAdicRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B]
  (φ : B →+* A) (hφ : Continuous φ) {K : Ideal B} {L : Ideal A}

/-- The continuous map and the inverse-limit sheaf map, before checking locality. -/
private noncomputable def mapPresheafedSpace :
    (Spf A).toPresheafedSpace ⟶ (Spf B).toPresheafedSpace where
  base := TopCat.ofHom (comap φ hφ)
  c := (structureSheafMap φ hφ (IsAdicRing.ideal_spec B).2.1
    (IsAdicRing.ideal_spec A).2.1).hom

-- The extra restriction `i` accounts for the equality, rather than definitional equality,
-- of the base maps in the square of quotient thickenings.
omit [IsTopologicalRing A] [IsAdicRing A] [IsTopologicalRing B] [IsAdicRing B] in
private theorem specQuotientMap_c_app (hK : IsAdic K) (hL : IsAdic L)
    (hKL : K ≤ L.comap φ) (U : Opens (carrier B))
    (i : (Opens.map (quotientInclusion hL)).obj
        ((Opens.map (TopCat.ofHom (comap φ hφ))).obj U) ⟶
      (Opens.map (Spec.topMap (CommRingCat.ofHom (Ideal.quotientMap L φ hKL)))).obj
        ((Opens.map (quotientInclusion hK)).obj U)) :
    (Spec.locallyRingedSpaceMap (CommRingCat.ofHom (Ideal.quotientMap L φ hKL))).c.app
        (op ((Opens.map (quotientInclusion hK)).obj U)) ≫
      (Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ L))).presheaf.map i.op =
        (quotientMap φ hφ hK hL hKL).hom.app (op U) := by
  refine CommRingCat.hom_ext ?_
  rw [CommRingCat.hom_comp]
  have hc : ((Spec.locallyRingedSpaceMap (CommRingCat.ofHom (Ideal.quotientMap L φ hKL))).c.app
      (op ((Opens.map (quotientInclusion hK)).obj U))).hom =
      StructureSheaf.comap (Ideal.quotientMap L φ hKL)
        ((Opens.map (quotientInclusion hK)).obj U) _ fun _ ↦ id :=
    rfl
  have hmap := congrArg CommRingCat.Hom.hom
    (Spec.locallyRingedSpaceObj_presheaf_map (CommRingCat.of (A ⧸ L)) i.op)
  have hquot := congrArg CommRingCat.Hom.hom (quotientMap_hom_app φ hφ hK hL hKL (op U))
  exact (congrArg₂ RingHom.comp hmap hc).trans
    ((StructureSheaf.map_comp_comap (Ideal.quotientMap L φ hKL)
      ((Opens.map (quotientInclusion hK)).obj U) _ i).trans hquot.symm)

/-- On every compatible pair of thickenings the constructed map is the ordinary spectrum map. -/
private theorem fromSpecQuotient_comp_mapPresheafedSpace (hK : IsAdic K) (hL : IsAdic L)
    (hKL : K ≤ L.comap φ) :
    (fromSpecQuotient hL).toHom ≫ mapPresheafedSpace φ hφ =
      (Spec.locallyRingedSpaceMap (CommRingCat.ofHom (Ideal.quotientMap L φ hKL)) ≫
        fromSpecQuotient hK).toHom := by
  let f₁ := (Spec.locallyRingedSpaceMap (CommRingCat.ofHom (Ideal.quotientMap L φ hKL))).toHom
  let g₁ : (Spec.locallyRingedSpaceObj (CommRingCat.of (B ⧸ K))).toPresheafedSpace ⟶
      (Spf B).toPresheafedSpace :=
    { base := quotientInclusion hK
      c := (toQuotientSheaf (IsAdicRing.ideal_spec B).2.1 hK).hom }
  let f₂ : (Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ L))).toPresheafedSpace ⟶
      (Spf A).toPresheafedSpace :=
    { base := quotientInclusion hL
      c := (toQuotientSheaf (IsAdicRing.ideal_spec A).2.1 hL).hom }
  have hbase : (f₁ ≫ g₁).base = (f₂ ≫ mapPresheafedSpace φ hφ).base := by
    apply ConcreteCategory.hom_ext
    intro q
    exact (comap_quotientInclusion φ hφ hK hL hKL q).symm
  rw [LocallyRingedSpace.comp_toHom, fromSpecQuotient_toHom hK, fromSpecQuotient_toHom hL]
  symm
  refine PresheafedSpace.Hom.ext _ _ hbase ?_
  ext ⟨U⟩ : 2
  refine CommRingCat.hom_ext ?_
  rw [NatTrans.comp_app, Functor.whiskerRight_app, CommRingCat.hom_comp]
  have hcomp₁ := (congrArg CommRingCat.Hom.hom
    (PresheafedSpace.comp_c_app f₁ g₁ (op U))).trans (CommRingCat.hom_comp _ _)
  have hcomp₂ := (congrArg CommRingCat.Hom.hom
    (PresheafedSpace.comp_c_app f₂ (mapPresheafedSpace φ hφ) (op U))).trans
      (CommRingCat.hom_comp _ _)
  have hspec := congrArg CommRingCat.Hom.hom (specQuotientMap_c_app φ hφ hK hL hKL U
    (eqToHom (congrArg (fun f ↦ (Opens.map f).obj U) hbase.symm)))
  have hsheaf := congrArg (fun η ↦ (η.hom.app (op U)).hom)
    (structureSheafMap_comp_toQuotientSheaf φ hφ (IsAdicRing.ideal_spec B).2.1
      (IsAdicRing.ideal_spec A).2.1 hK hL hKL).symm
  exact (congrArg (RingHom.comp _) hcomp₁).trans <| (RingHom.comp_assoc _ _ _).symm.trans <|
    (congrArg₂ RingHom.comp ((CommRingCat.hom_comp _ _).symm.trans hspec) rfl).trans <|
      hsheaf.trans hcomp₂.symm

/-- Locality can be checked after passing to a quotient thickening through every point. -/
private theorem mapPresheafedSpace_isLocalHom (p : carrier A) :
    IsLocalHom ((mapPresheafedSpace φ hφ).stalkMap p).hom := by
  let L := IsAdicRing.ideal A
  have hL : IsAdic L := (IsAdicRing.ideal_spec A).2.1
  obtain ⟨n, hn⟩ := IsAdic.exists_pow_succ_le_comap (IsAdicRing.ideal_spec B).2.1
    (by simpa using hL.isOpen_pow 1) hφ
  let K := IsAdicRing.ideal B ^ (n + 1)
  have hK : IsAdic K := is_ideal_adic_pow (IsAdicRing.ideal_spec B).2.1 n.succ_pos
  let q := homeomorphSpecQuotient hL p
  have hp : (fromSpecQuotient hL).base q = p := by
    rw [fromSpecQuotient_points]
    exact (homeomorphSpecQuotient hL).symm_apply_apply p
  have hlocal : IsLocalHom
      (((fromSpecQuotient hL).toHom ≫ mapPresheafedSpace φ hφ).stalkMap q).hom := by
    rw [fromSpecQuotient_comp_mapPresheafedSpace φ hφ hK hL hn]
    exact LocallyRingedSpace.isLocalHomStalkMap'
      (Spec.locallyRingedSpaceMap (CommRingCat.ofHom (Ideal.quotientMap L φ hn)) ≫
        fromSpecQuotient hK) q
  have hcomp : (((fromSpecQuotient hL).toHom ≫ mapPresheafedSpace φ hφ).stalkMap q).hom =
      ((fromSpecQuotient hL).stalkMap q).hom.comp
        ((mapPresheafedSpace φ hφ).stalkMap ((fromSpecQuotient hL).base q)).hom :=
    (congrArg CommRingCat.Hom.hom
      (PresheafedSpace.stalkMap.comp (fromSpecQuotient hL).toHom (mapPresheafedSpace φ hφ) q)).trans
      (CommRingCat.hom_comp _ _)
  have : IsLocalHom (((fromSpecQuotient hL).stalkMap q).hom.comp
      ((mapPresheafedSpace φ hφ).stalkMap ((fromSpecQuotient hL).base q)).hom) :=
    hcomp ▸ hlocal
  have := isLocalHom_of_comp
    ((mapPresheafedSpace φ hφ).stalkMap ((fromSpecQuotient hL).base q)).hom
    ((fromSpecQuotient hL).stalkMap q).hom
  rwa [hp] at this

/-- The morphism of locally ringed spaces induced contravariantly by a continuous ring
homomorphism. On points it pulls back open primes, and on quotient thickenings it is induced
by the corresponding quotient ring homomorphisms (EGA I, Ch. I, 10.2.1). -/
noncomputable def map : Spf A ⟶ Spf B where
  toHom := mapPresheafedSpace φ hφ
  prop := mapPresheafedSpace_isLocalHom φ hφ

/-- The underlying map of `Spf.map` pulls back open prime ideals. -/
@[simp]
theorem map_base : (map φ hφ).base = TopCat.ofHom (comap φ hφ) :=
  (rfl)

/-- On points, `Spf.map φ` pulls open primes back along `φ`. -/
theorem map_base_apply (p : carrier A) : (map φ hφ).base p = comap φ hφ p :=
  (rfl)

/-- The preimage of the basic open set `D(b)` of `Spf B` under `Spf.map φ` is the basic open set
`D(φ b)` of `Spf A`. -/
theorem map_preimage_basicOpen (b : B) :
    (Opens.map (map φ hφ).base).obj (basicOpen b) = basicOpen (φ b) :=
  comap_basicOpen φ hφ b

/-- The image of `p` under `Spf.map φ` lies in `D(b)` exactly when `p` lies in `D(φ b)`. -/
theorem map_base_mem_basicOpen_iff {p : carrier A} {b : B} :
    (map φ hφ).base p ∈ basicOpen b ↔ φ b ∉ (p : PrimeSpectrum A).asIdeal := by
  rw [← mem_basicOpen, ← map_preimage_basicOpen φ hφ b]
  exact (Opens.mem_map (f := (map φ hφ).base)).symm

/-- The underlying presheafed-space morphism of `Spf.map`, including its sheaf component. -/
theorem map_toHom : (map φ hφ).toHom =
    { base := TopCat.ofHom (comap φ hφ)
      c := (structureSheafMap φ hφ (IsAdicRing.ideal_spec B).2.1
        (IsAdicRing.ideal_spec A).2.1).hom } :=
  (rfl)

/-- `Spf.map` commutes with every compatible pair of ideal-of-definition quotient inclusions. -/
@[reassoc]
theorem fromSpecQuotient_comp_map (hK : IsAdic K) (hL : IsAdic L)
    (hKL : K ≤ L.comap φ) :
    fromSpecQuotient hL ≫ map φ hφ =
      Spec.locallyRingedSpaceMap (CommRingCat.ofHom (Ideal.quotientMap L φ hKL)) ≫
        fromSpecQuotient hK := by
  apply LocallyRingedSpace.Hom.ext'
  exact fromSpecQuotient_comp_mapPresheafedSpace φ hφ hK hL hKL

/-- Under the global-section comparisons, the map induced by `Spf.map φ` is `φ`
(EGA I, Ch. I, 10.2.2). -/
@[reassoc]
theorem map_globalSections :
    have := (IsAdicRing.ideal_spec A).2.2
    have := (IsAdicRing.ideal_spec B).2.2
    (map φ hφ).c.app (op ⊤) ≫ (globalSectionsIso (IsAdicRing.ideal_spec A).2.1).hom =
      (globalSectionsIso (IsAdicRing.ideal_spec B).2.1).hom ≫ CommRingCat.ofHom φ := by
  intro _ _
  exact structureSheafMap_hom_app_top_comp_globalSectionsIso_hom φ hφ
    (IsAdicRing.ideal_spec B).2.1 (IsAdicRing.ideal_spec A).2.1

/-- A morphism of formal spectra determines the continuous ring homomorphism that induces it. -/
theorem map_injective {φ ψ : B →+* A} {hφ : Continuous φ} {hψ : Continuous ψ}
    (h : map φ hφ = map ψ hψ) : φ = ψ := by
  have := (IsAdicRing.ideal_spec A).2.2
  have := (IsAdicRing.ideal_spec B).2.2
  have hglobal :
      (globalSectionsIso (IsAdicRing.ideal_spec B).2.1).hom ≫ CommRingCat.ofHom φ =
        (globalSectionsIso (IsAdicRing.ideal_spec B).2.1).hom ≫ CommRingCat.ofHom ψ := by
    rw [← map_globalSections φ hφ, h, map_globalSections ψ hψ]
  have hmaps := (cancel_epi (globalSectionsIso (IsAdicRing.ideal_spec B).2.1).hom).mp hglobal
  exact congrArg CommRingCat.Hom.hom hmaps

/-- The identity homomorphism induces the identity morphism of formal spectra. -/
@[simp]
theorem map_id : map (RingHom.id A) continuous_id = 𝟙 (Spf A) := by
  have hid : TopCat.ofHom (comap (RingHom.id A) continuous_id) = 𝟙 (TopCat.of (carrier A)) := by
    simp
  apply LocallyRingedSpace.Hom.ext'
  rw [map_toHom, LocallyRingedSpace.id_toHom]
  refine PresheafedSpace.Hom.ext _ _ hid ?_
  rw [structureSheafMap_id]
  exact TopCat.Sheaf.eqToHom_hom_comp_whiskerRight_of_eq_id hid _ _

variable {C : Type u} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C]
  [IsAdicRing C] (ψ : C →+* B) (hψ : Continuous ψ)

/-- Composition of continuous homomorphisms induces composition in the opposite order. -/
@[reassoc]
theorem map_comp : map (φ.comp ψ) (hφ.comp hψ) = map φ hφ ≫ map ψ hψ := by
  have hfg : TopCat.ofHom (comap (φ.comp ψ) (hφ.comp hψ)) =
      TopCat.ofHom (comap φ hφ) ≫ TopCat.ofHom (comap ψ hψ) := by
    rw [comap_comp, TopCat.ofHom_comp]
  apply LocallyRingedSpace.Hom.ext'
  rw [LocallyRingedSpace.comp_toHom, map_toHom, map_toHom, map_toHom]
  refine PresheafedSpace.Hom.ext _ _ hfg ?_
  have h := congrArg InducedCategory.Hom.hom (structureSheafMap_comp φ hφ ψ hψ
    (IsAdicRing.ideal_spec C).2.1 (IsAdicRing.ideal_spec B).2.1 (IsAdicRing.ideal_spec A).2.1).symm
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    TopCat.Sheaf.pushforward_map, TopCat.Sheaf.eqToHom_hom_eq_whiskerRight_of_eq_comp hfg _ _] at h
  exact h

end Map

section MapIso

variable {A B : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B]

/-- A ring isomorphism `e : A ≃+* B` that is continuous in both directions induces an isomorphism
of formal spectra `Spf B ≅ Spf A`. -/
noncomputable def mapIso (e : A ≃+* B) (h₁ : Continuous e) (h₂ : Continuous e.symm) :
    Spf B ≅ Spf A where
  hom := map e.toRingHom h₁
  inv := map e.symm.toRingHom h₂
  hom_inv_id := by rw [← map_comp e.toRingHom h₁ e.symm.toRingHom h₂]; simp
  inv_hom_id := by rw [← map_comp e.symm.toRingHom h₂ e.toRingHom h₁]; simp

@[simp] theorem mapIso_hom (e : A ≃+* B) (h₁ : Continuous e) (h₂ : Continuous e.symm) :
    (mapIso e h₁ h₂).hom = map e.toRingHom h₁ := (rfl)
@[simp] theorem mapIso_inv (e : A ≃+* B) (h₁ : Continuous e) (h₂ : Continuous e.symm) :
    (mapIso e h₁ h₂).inv = map e.symm.toRingHom h₂ := (rfl)

end MapIso

end TauCeti.FormalScheme.Spf
