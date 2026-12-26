/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.AlmostCycle.Comparison

/-!
# The morphism of spectral sequences of a filtered map on almost cycles

Let `f : K ⟶ L` be a map of cochain complexes of `R`-modules sending stage `F^s K` of a filtration
by submodules into stage `G^s L` for every `s`. It induces a morphism
`CochainComplex.SubmoduleFiltration.spectralSequenceMap` between the spectral sequences of the two
filtrations, the morphism `CochainComplex.decreasingFiltrationSpectralSequenceMap` of the
corresponding filtrations by subcomplexes, and maps
`CochainComplex.SubmoduleFiltration.pageMap` between the pages of almost cycles
`E_r^{s,n} = Z_r^{s,n} / (Z_{r-1}^{s+1,n} + B_{r-1}^{s,n})`, which apply `f` to a representative.

The two agree: the identifications
`CochainComplex.SubmoduleFiltration.spectralSequencePageXIso` of the objects of the spectral
sequences with the pages of almost cycles carry one to the other
(`CochainComplex.SubmoduleFiltration.spectralSequencePageXIso_hom_naturality`).

## Main definitions

* `CochainComplex.SubmoduleFiltration.spectralSequenceMap`: the morphism of spectral sequences.

## Main results

* `CochainComplex.SubmoduleFiltration.factors_extendSubobject_of_forall_mem`: a map with values in
  `G^s L` factors through the subobject of stage `s`; so maps from filtrations given by subobjects
  can be compared with a filtration by submodules.
* `CochainComplex.SubmoduleFiltration.spectralSequenceMap_id`,
  `CochainComplex.SubmoduleFiltration.spectralSequenceMap_comp`: the morphism of spectral sequences
  is functorial.
* `CochainComplex.SubmoduleFiltration.spectralSequencePageXIso_hom_naturality`: on the pages of
  almost cycles, the morphism of spectral sequences is `pageMap`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Section 5.4.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe u v

namespace CochainComplex

variable {R : Type u} [CommRing R]

namespace SubmoduleFiltration

variable {K L : CochainComplex (ModuleCat.{v} R) ℕ} {𝓕 : SubmoduleFiltration K}
  {𝓖 : SubmoduleFiltration L} (f : K ⟶ L)
  (hf : ∀ (s : ℤ) (n : ℕ) {x : K.X n}, x ∈ 𝓕.F s n → (f.f n).hom x ∈ 𝓖.F s n)

/-- The projections `CochainComplex.SubmoduleFiltration.quotientHomologyToPage` of `Hⁿ(F^s/F^{s+r})`
onto page `r` are natural in the filtered complex. -/
theorem quotientHomologyToPage_homologyMap_mapQuotient {r s : ℤ} (hr : 1 ≤ r) (a b : ℤ)
    (ha : a = s) (hb : b = s + r) (n : ℕ) (y : (𝓕.quotient a b).homology n) :
    𝓖.quotientHomologyToPage hr a b ha hb n (homologyMap (mapQuotient f hf a b) n y) =
      pageMap f hf r s n (𝓕.quotientHomologyToPage hr a b ha hb n y) := by
  obtain ⟨x, rfl⟩ := 𝓕.toQuotientHomology_surjective a b ha hb n y
  rw [homologyMap_mapQuotient_toQuotientHomology, quotientHomologyToPage_toQuotientHomology,
    quotientHomologyToPage_toQuotientHomology, pageMap_mk]

/-! ### The morphism of spectral sequences -/

/-- The extension to degrees `ℤ` of a chain map with values in `G^s L` factors through the stage `s`
of the filtration by subobjects. -/
theorem factors_extendSubobject_of_forall_mem (s : ℤ)
    (h : ∀ (n : ℕ) (x : K.X n), (f.f n).hom x ∈ 𝓖.F s n) :
    (𝓖.extendSubobject s).Factors (extendMap f ComplexShape.embeddingUpNat) := by
  rw [extendSubobject_eq_mk]
  have e : extendMap (liftSubcomplex f s h) ComplexShape.embeddingUpNat ≫
      extendMap (𝓖.subcomplexι s) ComplexShape.embeddingUpNat = extendMap f _ := by
    rw [← extendMap_comp, liftSubcomplex_comp_subcomplexι]
  exact (Subobject.mk_factors_iff _ _).2 ⟨_, e⟩

include hf in
/-- The extension to degrees `ℤ` of a filtered map sends each stage of the filtration by
subobjects into the corresponding stage. -/
theorem factors_extendSubobject (s : ℤ) :
    (𝓖.extendSubobject s).Factors
      ((𝓕.extendSubobject s).arrow ≫ extendMap f ComplexShape.embeddingUpNat) := by
  have h : (Subobject.mk (𝓖.subcomplexι s)).Factors
      ((Subobject.mk (𝓕.subcomplexι s)).arrow ≫ f) :=
    (Subobject.mk_factors_iff _ _).2 ⟨(Subobject.underlyingIso (𝓕.subcomplexι s)).hom ≫
      mapSubcomplex f hf s, by simp [mapSubcomplex_comp_subcomplexι]⟩
  -- Express both stages in terms of extension of subobjects before applying functoriality.
  rw [𝓕.extendSubobject_eq_mk, 𝓖.extendSubobject_eq_mk, ← Subobject.extend_mk,
    ← Subobject.extend_mk]
  exact Subobject.extend_factors ComplexShape.embeddingUpNat f h

/-- **The morphism of spectral sequences induced by a filtered map** `f`, the morphism
`CochainComplex.decreasingFiltrationSpectralSequenceMap` of the filtrations by subcomplexes. -/
abbrev spectralSequenceMap : 𝓕.spectralSequence ⟶ 𝓖.spectralSequence :=
  decreasingFiltrationSpectralSequenceMap 𝓕.antitone_extendSubobject 𝓖.antitone_extendSubobject
    (extendMap f ComplexShape.embeddingUpNat) (factors_extendSubobject f hf)

/-- The identity of a filtered complex induces the identity of its spectral sequence. -/
@[simp]
theorem spectralSequenceMap_id :
    spectralSequenceMap (𝓕 := 𝓕) (𝟙 K) (fun _ _ _ hx ↦ hx) = 𝟙 𝓕.spectralSequence :=
  (decreasingFiltrationSpectralSequenceMap_congr (extendMap_id K _) _).trans
    (decreasingFiltrationSpectralSequenceMap_id _)

/-- A composite of filtered maps induces the composite of the morphisms of spectral sequences. -/
theorem spectralSequenceMap_comp {M : CochainComplex (ModuleCat.{v} R) ℕ}
    {𝓗 : SubmoduleFiltration M} (g : L ⟶ M)
    (hg : ∀ (s : ℤ) (n : ℕ) {x : L.X n}, x ∈ 𝓖.F s n → (g.f n).hom x ∈ 𝓗.F s n) :
    spectralSequenceMap (f ≫ g) (fun s n _ hx ↦ hg s n (hf s n hx)) =
      spectralSequenceMap f hf ≫ spectralSequenceMap g hg :=
  (decreasingFiltrationSpectralSequenceMap_congr (extendMap_comp f g _) _).trans
    (decreasingFiltrationSpectralSequenceMap_comp _ _ _ _ _)

/-- The morphism between the functors of the increasing filtrations `t ↦ F^{-t}` and `t ↦ G^{-t}`
induced by a filtered map. -/
abbrev extendFiltrationFunctorMap : 𝓕.extendFiltrationFunctor ⟶ 𝓖.extendFiltrationFunctor :=
  filtrationFunctorMap _ _ (extendMap f ComplexShape.embeddingUpNat)
    fun t ↦ factors_extendSubobject f hf (-t)

/-- The isomorphisms `CochainComplex.SubmoduleFiltration.cokernelExtendIso` between the quotients
of the increasing filtrations `t ↦ F^{-t}` and the quotient complexes `F^{-q}/F^{-p}` are natural in
the filtered complex. -/
theorem cokernel_map_comp_cokernelExtendIso_hom_mapQuotient {p q : ℤ} (hpq : p ≤ q) (w) :
    cokernel.map (𝓕.extendFiltrationFunctor.map (TauCeti.eIntHomOfLE hpq))
        (𝓖.extendFiltrationFunctor.map (TauCeti.eIntHomOfLE hpq))
        ((extendFiltrationFunctorMap f hf).app p) ((extendFiltrationFunctorMap f hf).app q) w ≫
        (𝓖.cokernelExtendIso hpq).hom =
      (𝓕.cokernelExtendIso hpq).hom ≫
        extendMap (mapQuotient f hf (-q) (-p)) ComplexShape.embeddingUpNat := by
  have hstage : (extendFiltrationFunctorMap f hf).app q ≫
      (filtrationFunctorObjIsoOfEqMk (𝓖.extendSubobject ∘ fun t ↦ -t)
        𝓖.monotone_extendSubobject_comp_neg (p := q)
        (extendMap (𝓖.subcomplexι (-q)) _) (𝓖.extendSubobject_eq_mk (-q))).hom =
      (filtrationFunctorObjIsoOfEqMk (𝓕.extendSubobject ∘ fun t ↦ -t)
        𝓕.monotone_extendSubobject_comp_neg (p := q)
        (extendMap (𝓕.subcomplexι (-q)) _) (𝓕.extendSubobject_eq_mk (-q))).hom ≫
        extendMap (mapSubcomplex f hf (-q)) ComplexShape.embeddingUpNat := by
    apply filtrationFunctorMap_app_comp_objIsoOfEqMk_hom
    rw [← extendMap_comp, mapSubcomplex_comp_subcomplexι, extendMap_comp]
  refine (cancel_epi (cokernel.π _)).1 ?_
  rw [cokernel.π_desc_assoc, Category.assoc, π_cokernelExtendIso_hom, reassoc_of% hstage,
    ← extendMap_comp, ← subcomplexπ_comp_mapQuotient, extendMap_comp,
    π_cokernelExtendIso_hom_assoc]

variable {r : ℤ} (hr : 1 ≤ r) (s : ℤ) (n : ℕ)

/-- The projections `CochainComplex.SubmoduleFiltration.cokernelHomologyToPage` onto page `r` are
natural in the filtered complex. -/
theorem homologyMap_comp_cokernelHomologyToPage :
    homologyMap (cokernel.map
        (𝓕.extendFiltrationFunctor.map (TauCeti.eIntHomOfLE (show -(s + r) ≤ -s by omega)))
        (𝓖.extendFiltrationFunctor.map (TauCeti.eIntHomOfLE (show -(s + r) ≤ -s by omega)))
        ((extendFiltrationFunctorMap f hf).app (-(s + r) : ℤ))
        ((extendFiltrationFunctorMap f hf).app (-s : ℤ))
        ((extendFiltrationFunctorMap f hf).naturality _).symm) (n : ℤ) ≫
        𝓖.cokernelHomologyToPage hr s n =
      𝓕.cokernelHomologyToPage hr s n ≫ ModuleCat.ofHom (pageMap f hf r s n) := by
  ext y
  have h₁ := congrArg (homologyMap · (n : ℤ))
    (cokernel_map_comp_cokernelExtendIso_hom_mapQuotient f hf
      (show -(s + r) ≤ -s by omega) ((extendFiltrationFunctorMap f hf).naturality _).symm)
  have h₂ := congrArg (fun g ↦ g.hom
      ((homologyMap (𝓕.cokernelExtendIso (show -(s + r) ≤ -s by omega)).hom (n : ℤ)).hom y))
    (extendHomologyIso_hom_naturality (mapQuotient f hf (-(-s)) (-(-(s + r))))
      ComplexShape.embeddingUpNat (show ComplexShape.embeddingUpNat.f n = (n : ℤ) from rfl))
  simp only [homologyMap_comp] at h₁
  replace h₁ := congrArg (fun g ↦ g.hom y) h₁
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₁ h₂
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hom_cokernelHomologyToPage,
    ModuleCat.hom_ofHom]
  rw [h₁, h₂]
  exact quotientHomologyToPage_homologyMap_mapQuotient f hf hr _ _ _ _ n _

/-- **The morphism of spectral sequences on almost cycles.** Under the identifications
`CochainComplex.SubmoduleFiltration.spectralSequencePageXIso` of the objects of page `r ≥ 1` with
the pages of almost cycles, the morphism of spectral sequences induced by a filtered map `f` is the
map of pages `CochainComplex.SubmoduleFiltration.pageMap`, which applies `f` to a representative. -/
@[reassoc]
theorem spectralSequencePageXIso_hom_naturality (t : ℤ) (hn : s + t = n) :
    ((spectralSequenceMap f hf).hom r hr).f (s, t) ≫ (𝓖.spectralSequencePageXIso hr s n t hn).hom =
      (𝓕.spectralSequencePageXIso hr s n t hn).hom ≫ ModuleCat.ofHom (pageMap f hf r s n) := by
  refine (cancel_epi (toSpectralSequencePageX 𝓕.extendFiltrationFunctor (r + 1) (by omega)
    (2 * s + t + 1, -s - 1) (-(s + r)) (-s) (by dsimp; omega) (by dsimp; omega) (n : ℤ)
    (by dsimp; omega) ≫
      (decreasingFiltrationSpectralSequencePageXIso _ _ r (r + 1) hr rfl s t _ _ rfl rfl).inv)).1 ?_
  have h := decreasingFiltrationSpectralSequencePageXIso_hom_naturality
    (hF := 𝓕.antitone_extendSubobject) (hG := 𝓖.antitone_extendSubobject)
    (extendMap f ComplexShape.embeddingUpNat) (factors_extendSubobject f hf) r (r + 1) hr rfl s t
    _ _ rfl rfl
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at h
  rw [Category.assoc, Category.assoc, reassoc_of% h, toSpectralSequencePageX_naturality_assoc]
  exact (congrArg (homologyMap _ _ ≫ ·)
    (𝓖.toSpectralSequencePageX_comp_spectralSequencePageXIso_hom hr s n t hn)).trans
      ((homologyMap_comp_cokernelHomologyToPage f hf hr s n).trans
        (𝓕.toSpectralSequencePageX_comp_spectralSequencePageXIso_hom_assoc hr s n t hn _).symm)

/-- On elements, the morphism of spectral sequences induced by a filtered map `f` is, under the
identifications of the objects with the pages of almost cycles, the map of pages
`CochainComplex.SubmoduleFiltration.pageMap`, which applies `f` to a representative. -/
theorem spectralSequencePageXIso_hom_spectralSequenceMap_apply
    {K L : CochainComplex (ModuleCat.{v} R) ℕ} {𝓕 : SubmoduleFiltration K}
    {𝓖 : SubmoduleFiltration L} (f : K ⟶ L)
    (hf : ∀ (s : ℤ) (n : ℕ) {x : K.X n}, x ∈ 𝓕.F s n → (f.f n).hom x ∈ 𝓖.F s n)
    {r : ℤ} (hr : 1 ≤ r) {s t : ℤ} {n : ℕ} (hn : s + t = n)
    (x : (𝓕.spectralSequence.page r).X (s, t)) :
    (𝓖.spectralSequencePageXIso hr s n t hn).hom.hom
        ((((spectralSequenceMap f hf).hom r hr).f (s, t)).hom x) =
      pageMap f hf r s n ((𝓕.spectralSequencePageXIso hr s n t hn).hom.hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (spectralSequencePageXIso_hom_naturality f hf hr s n t hn)) x

end SubmoduleFiltration

end CochainComplex
