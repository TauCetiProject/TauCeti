/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.SpectralObject
public import TauCeti.Algebra.Homology.SpectralObject.Stabilization
public import TauCeti.Algebra.Homology.Subobject

/-!
# Stabilization of the pages of the spectral sequence of a filtered complex

Let `F : ℤ → Subobject K` be an increasing filtration of a cochain complex `K`. On the spectral
sequence of `CochainComplex.filtrationFunctor F hF`, the object at `(p, q)` on page `r ≥ 2` is
isomorphic to the limit object `E^{p+q}(⊥ ≤ q ≤ q + 1 ≤ ⊤)` as soon as
`H^{p+q+1}(F_{q-r+2}) = 0` and `H^{p+q-1}(K / F_{q+r-1}) = 0`
(`CochainComplex.filtrationSpectralSequencePageXIsoEInfty`). For a finite filtration,
`F_a = ⊥` and `F_b = ⊤`, this holds on every page `r` with `q - r + 2 ≤ a` and
`b ≤ q + r - 1` (`CochainComplex.filtrationSpectralSequencePageXIsoEInftyOfFinite`).

## Main results

* `CochainComplex.spectralObjectHBotIso`: `H^m(⊥ ≤ a)` is the cohomology of the object at `a`
  when the object at `⊥` is zero, for instance the piece at `a` of a filtration. It is natural in
  `a` (`CochainComplex.spectralObject_H_map_comp_spectralObjectHBotIso_hom`).
* `CochainComplex.isZero_spectralObject_H_bot`, `CochainComplex.isZero_spectralObject_H_top`: the
  vanishing of `H^m(⊥ ≤ a)` and `H^m(b ≤ ⊤)` for the spectral object of a filtration, from the
  vanishing of `H^m(F_a)` and `H^m(K / F_b)`;
  `CochainComplex.isZero_spectralObject_H_bot_of_isZero_X` derives the first from the vanishing of
  a stage in degree `m`.
* `CochainComplex.isZero_spectralObject_H_of_eq`: the vanishing of `H^m(a ≤ b)` when the pieces
  at `a` and `b` agree.
* `CochainComplex.isZero_spectralSequence_page_X_of_eq`: the vanishing of the object at `(p, q)` of
  every page when `F_{q+1} = F_q`.
* `CochainComplex.filtrationSpectralSequencePageXIsoEInfty`: identification of the page objects
  with `EInfty` under the two vanishing conditions; it is the epimorphism
  `spectralSequencePageXToEInfty` (`CochainComplex.filtrationSpectralSequencePageXIsoEInfty_hom`).
* `CochainComplex.filtrationSpectralSequencePageXIsoEInftyOfFinite`: the case of a finite
  filtration.
-/

public section

open CategoryTheory Limits ComposableArrows

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C]

section HBot

variable (F : EInt ⥤ CochainComplex C ℤ) (hF : IsZero (F.obj ⊥))

/-- `H^m(⊥ ≤ a)` for the spectral object of a functor `F : EInt ⥤ CochainComplex C ℤ` whose value
at `⊥` is zero, for instance the functor of a filtration (`isZero_filtrationFunctor_obj_bot`), is
the cohomology `H^m` of `F.obj a`: the transition map from the zero object at `⊥` vanishes, so its
cokernel is the object at `a`. -/
noncomputable def spectralObjectHBotIso (a : EInt) (m : ℤ) :
    ((spectralObject F).H m).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ a))) ≅
      (F.obj a).homology m :=
  have := mono_of_source_iso_zero (F.map (homOfLE (bot_le : (⊥ : EInt) ≤ a))) hF.isoZero
  spectralObjectHIsoCokernel _ _ m ≪≫ (HomologicalComplex.homologyFunctor C _ m).mapIso
    (cokernelIsoOfEq (hF.eq_of_src _ _) ≪≫ cokernelZeroIsoTarget)

/-- The isomorphism `spectralObjectHBotIso` is `spectralObjectHIsoCokernel` followed by the map in
cohomology induced by the identification of the cokernel of the zero map with its target. -/
lemma spectralObjectHBotIso_hom (a : EInt) (m : ℤ) :
    have := mono_of_source_iso_zero (F.map (homOfLE (bot_le : (⊥ : EInt) ≤ a))) hF.isoZero
    (spectralObjectHBotIso F hF a m).hom = (spectralObjectHIsoCokernel _ _ m).hom ≫
      HomologicalComplex.homologyMap ((cokernelIsoOfEq (hF.eq_of_src _ _)).hom ≫
        cokernelZeroIsoTarget.hom) m :=
  (rfl)

/-- Through `spectralObjectHBotIso`, the map `H^m(⊥ ≤ a) ⟶ H^m(⊥ ≤ b)` of the spectral object is
the map in cohomology of `F.obj a ⟶ F.obj b`. -/
@[reassoc]
lemma spectralObject_H_map_comp_spectralObjectHBotIso_hom {a b : EInt} (f : a ⟶ b) (m : ℤ) :
    ((spectralObject F).H m).map (twoδ₂Toδ₁ (homOfLE (bot_le : (⊥ : EInt) ≤ a)) f
        (homOfLE bot_le) (Subsingleton.elim _ _)) ≫ (spectralObjectHBotIso F hF b m).hom =
      (spectralObjectHBotIso F hF a m).hom ≫ HomologicalComplex.homologyMap (F.map f) m := by
  have := mono_of_source_iso_zero (F.map (homOfLE (bot_le : (⊥ : EInt) ≤ a))) hF.isoZero
  have := mono_of_source_iso_zero (F.map (homOfLE (bot_le : (⊥ : EInt) ≤ b))) hF.isoZero
  rw [spectralObjectHBotIso_hom, spectralObjectHBotIso_hom, ← Category.assoc,
    spectralObject_H_map_comp_spectralObjectHIsoCokernel_hom, Category.assoc, Category.assoc,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  congr 2
  rw [← cancel_epi (cokernel.π _)]
  simp

end HBot

variable {K : CochainComplex C ℤ} (F : ℤ → Subobject K) (hF : Monotone F)

/-- `H^m(a ≤ b)` vanishes for the spectral object of a filtration when the pieces at `a` and `b`
agree: the transition map is then an isomorphism, so its cokernel is zero. -/
lemma isZero_spectralObject_H_of_eq {a b : EInt} (f : a ⟶ b)
    (h : filtrationEInt F a = filtrationEInt F b) (m : ℤ) :
    IsZero (((spectralObject (filtrationFunctor F hF)).H m).obj (mk₁ f)) := by
  have := isIso_filtrationFunctor_map_of_eq F hF f h
  exact IsZero.of_iso
    (HomologicalComplex.acyclic_of_isZero _ (isZero_cokernel_of_epi _) m).isZero_homology
    (spectralObjectHIsoCokernel _ f m)

/-- **A constant step contributes nothing to the spectral sequence of a filtered complex.** If
`F_{q+1} = F_q`, the object at `(p, q)` of every page vanishes. -/
theorem isZero_spectralSequence_page_X_of_eq (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ)
    (h : F (pq.2 + 1) = F pq.2) :
    IsZero (((spectralSequence (filtrationFunctor F hF)).page r).X pq) :=
  (spectralObject (filtrationFunctor F hF)).isZero_spectralSequence_page_X_of_isZero_H'
    Abelian.SpectralObject.coreE₂Cohomological r hr pq
    (isZero_spectralObject_H_of_eq F hF _ (by simpa using h.symm) _)

/-- `H^m(⊥ ≤ a)` vanishes for the spectral object of a filtration when `H^m(F_a)` does. -/
lemma isZero_spectralObject_H_bot (a m : ℤ)
    (h : IsZero ((F a : CochainComplex C ℤ).homology m)) :
    IsZero (((spectralObject (filtrationFunctor F hF)).H m).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ a)))) := by
  refine IsZero.of_iso ?_ (spectralObjectHBotIso _ (isZero_filtrationFunctor_obj_bot F hF) a m)
  rw [filtrationFunctor_obj_coe]
  exact h

/-- `H^m(⊥ ≤ i)` vanishes for the spectral object of a filtration when the stage `F_s` of some
`s ≥ i` vanishes in degree `m`: the filtration is then bounded below in degree `m`. -/
lemma isZero_spectralObject_H_bot_of_isZero_X {s m : ℤ}
    (hs : IsZero ((F s : CochainComplex C ℤ).X m)) {i : ℤ} (hi : i ≤ s) :
    IsZero (((spectralObject (filtrationFunctor F hF)).H m).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i)))) :=
  isZero_spectralObject_H_bot F hF i m
    (((F i : CochainComplex C ℤ).sc m).isZero_homology_of_isZero_X₂
      (hs.of_mono ((Subobject.ofLE _ _ (hF hi)).f m)))

/-- `H^m(b ≤ ⊤)` vanishes for the spectral object of a filtration when `H^m(K / F_b)` does. -/
lemma isZero_spectralObject_H_top (b m : ℤ)
    (h : IsZero ((cokernel (F b).arrow).homology m)) :
    IsZero (((spectralObject (filtrationFunctor F hF)).H m).obj
      (mk₁ (homOfLE (le_top : (b : EInt) ≤ ⊤)))) := by
  refine IsZero.of_iso ?_ (spectralObjectHIsoCokernel _ _ m)
  -- The transition map to `⊤` followed by the inclusion `K ≅ ⊤ ⟶ K` is the inclusion of `F_b`.
  have e : (filtrationFunctor F hF).map (homOfLE (le_top : (b : EInt) ≤ ⊤)) ≫
      (filtrationFunctorObjIso F hF ⊤).hom ≫ (filtrationEInt F ⊤).arrow =
      (filtrationFunctorObjIso F hF b).hom ≫ (filtrationEInt F b).arrow := by
    rw [reassoc_of% filtrationFunctor_map_comp_objIso_hom, Subobject.ofLE_arrow]
  refine IsZero.of_iso ?_ ((HomologicalComplex.homologyFunctor C _ m).mapIso
    ((cokernelCompIsIso (filtrationFunctorArrow F hF ⊤) _).symm ≪≫ cokernelIsoOfEq e ≪≫
      cokernelEpiComp _ _))
  rw [HomologicalComplex.homologyFunctor_obj]
  convert h using 1
  rw [filtrationEInt_coe]

/-- **Stabilization of the pages of the spectral sequence of a filtered complex.** The object at
`pq = (p, q)` on page `r ≥ 2` is `E^{p+q}(⊥ ≤ q ≤ q + 1 ≤ ⊤)` when `H^{p+q+1}(F_{q-r+2})` and
`H^{p+q-1}(K / F_{q+r-1})` vanish. -/
noncomputable def filtrationSpectralSequencePageXIsoEInfty (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ)
    (n : ℤ) (hn : n = pq.1 + pq.2)
    (h₀ : IsZero ((F (pq.2 - r + 2) : CochainComplex C ℤ).homology (n + 1)))
    (h₃ : IsZero ((cokernel (F (pq.2 + r - 1)).arrow).homology (n - 1))) :
    ((spectralSequence (filtrationFunctor F hF)).page r).X pq ≅
      (spectralObject (filtrationFunctor F hF)).EInfty pq.2 n :=
  (spectralObject _).spectralSequencePageXIsoEInfty r hr pq n hn
    (isZero_spectralObject_H_bot F hF _ _ h₀) (isZero_spectralObject_H_top F hF _ _ h₃)

/-- The isomorphism `filtrationSpectralSequencePageXIsoEInfty` is the epimorphism
`spectralSequencePageXToEInfty` from the page object onto `E^n(⊥ ≤ q ≤ q + 1 ≤ ⊤)`. -/
lemma filtrationSpectralSequencePageXIsoEInfty_hom (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ)
    (n : ℤ) (hn : n = pq.1 + pq.2)
    (h₀ : IsZero ((F (pq.2 - r + 2) : CochainComplex C ℤ).homology (n + 1)))
    (h₃ : IsZero ((cokernel (F (pq.2 + r - 1)).arrow).homology (n - 1))) :
    (filtrationSpectralSequencePageXIsoEInfty F hF r hr pq n hn h₀ h₃).hom =
      (spectralObject _).spectralSequencePageXToEInfty r hr pq n hn
        (isZero_spectralObject_H_bot F hF _ _ h₀) :=
  (spectralObject _).spectralSequencePageXIsoEInfty_hom ..

/-- **Stabilization for a finite filtration.** If `F_a = ⊥` and `F_b = ⊤`, then the object at
`pq = (p, q)` on every page `r ≥ 2` with `q - r + 2 ≤ a` and `b ≤ q + r - 1` is
`E^{p+q}(⊥ ≤ q ≤ q + 1 ≤ ⊤)`. -/
noncomputable def filtrationSpectralSequencePageXIsoEInftyOfFinite {a b : ℤ} (ha : F a = ⊥)
    (hb : F b = ⊤) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a)
    (hrb : b ≤ pq.2 + r - 1) :
    ((spectralSequence (filtrationFunctor F hF)).page r).X pq ≅
      (spectralObject (filtrationFunctor F hF)).EInfty pq.2 (pq.1 + pq.2) :=
  filtrationSpectralSequencePageXIsoEInfty F hF r hr pq _ rfl
    ((F _).isZero_homology_of_eq_bot (eq_bot_iff.2 ((hF hra).trans ha.le)) _)
    ((F _).isZero_homology_cokernel_of_eq_top (eq_top_iff.2 (hb.ge.trans (hF hrb))) _)

/-- The isomorphism `filtrationSpectralSequencePageXIsoEInftyOfFinite` is the epimorphism
`spectralSequencePageXToEInfty` from the page object onto `E^n(⊥ ≤ q ≤ q + 1 ≤ ⊤)`. -/
lemma filtrationSpectralSequencePageXIsoEInftyOfFinite_hom {a b : ℤ} (ha : F a = ⊥)
    (hb : F b = ⊤) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a)
    (hrb : b ≤ pq.2 + r - 1) :
    (filtrationSpectralSequencePageXIsoEInftyOfFinite F hF ha hb r hr pq hra hrb).hom =
      (spectralObject _).spectralSequencePageXToEInfty r hr pq _ rfl
        (isZero_spectralObject_H_bot F hF _ _
          ((F _).isZero_homology_of_eq_bot (eq_bot_iff.2 ((hF hra).trans ha.le)) _)) :=
  filtrationSpectralSequencePageXIsoEInfty_hom ..

end CochainComplex
