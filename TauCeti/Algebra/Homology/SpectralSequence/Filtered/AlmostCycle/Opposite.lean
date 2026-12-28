/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologySequenceOpposite
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.AlmostCycle.Comparison

/-!
# The spectral sequence of the dual filtration in the opposite category

Let `K` be an `ℕ`-indexed cochain complex of modules over a commutative ring with a decreasing
filtration `F^s` by subcomplexes (`CochainComplex.SubmoduleFiltration`), and let `L` be a chain
complex in the opposite of the category of modules with an isomorphism `e : L ≅ K.op`. The
subcomplexes

`G_s = ker (L ⟶ (F^s)ᵒᵖ)`

form an increasing filtration of `L` (`CochainComplex.SubmoduleFiltration.opFiltration`), the
opposite of the quotients `K/F^s`. Placing the chain degree `n` in degree `-n`, it has a spectral
sequence `CochainComplex.spectralSequence` in the opposite category. Spectral sequences of double
complexes of cochains arise in this way when they are built from double complexes with homological
differentials, as is Dress's spectral sequence of a fibration.

This file identifies its pages with the opposites of the pages of almost cycles of `F`
(`CochainComplex.SubmoduleFiltration.page`), on which products can be defined on representatives.
For `a ≤ b`, the quotient `G_b/G_a` is the opposite of `F^a/F^b`
(`CochainComplex.SubmoduleFiltration.cokernelOpIso`), and the connecting maps of these quotients are
the opposites of those of the quotients of `F`
(`CochainComplex.SubmoduleFiltration.δ_comp_homologyCokernelOpIso_hom`). For `r ≥ 1`, page `r` of
`F` in filtration degree `s` and total degree `n` is the image of

`Hⁿ(F^s/F^{s+r}) ⟶ Hⁿ(F^{s-r+1}/F^{s+1})`,

and the object at `(-n - s, s)` of the page numbered `r + 1` of the spectral sequence of `G` is the
image of the opposite of this map. So the two are opposite to each other
(`CochainComplex.SubmoduleFiltration.spectralSequencePageXIsoOp`), and the differential of the
spectral sequence is the opposite of `CochainComplex.SubmoduleFiltration.pageD`
(`CochainComplex.SubmoduleFiltration.spectralSequence_d_comp_spectralSequencePageXIsoOp_hom`).

The filtration of `L` is given as a family `G` with a proof that it is
`CochainComplex.SubmoduleFiltration.opFiltration`, so that the results apply without transport to
filtrations defined in another way.

## Main definitions

In the namespace `CochainComplex.SubmoduleFiltration`:

* `opRestrict`: the map `L ⟶ (F^s)ᵒᵖ` which restricts to the subcomplex `F^s`.
* `opFiltration`: the filtration of `L` by the kernels of these maps.
* `cokernelOpIso`, `homologyCokernelOpIso`: the quotient `G_b/G_a` is `(F^a/F^b)ᵒᵖ`, and its
  cohomology in degree `-n` is the opposite of `Hⁿ(F^a/F^b)`.
* `spectralSequencePageXIsoOp`: the objects of the pages of the spectral sequence of `G`.

## Main results

In the namespace `CochainComplex.SubmoduleFiltration`:

* `δ_comp_homologyCokernelOpIso_hom`: the connecting maps of the quotients of `G`.
* `spectralSequencePageXIsoOp_hom_comp_op`: the identification of the pages is the one induced by
  the identification of `H^{-n}(G_{s+r}/G_s)` with the opposite of `Hⁿ(F^s/F^{s+r})`.
* `spectralSequence_d_comp_spectralSequencePageXIsoOp_hom`: the differentials.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 58, Cambridge University Press, 2001, §2.2, proof of Theorem 2.6.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Opposite

universe u v

namespace CochainComplex

variable {R : Type u} [CommRing R]

namespace SubmoduleFiltration

variable {K : CochainComplex (ModuleCat.{v} R) ℕ} (𝓕 : SubmoduleFiltration K)
  {L : ChainComplex (ModuleCat.{v} R)ᵒᵖ ℕ} (e : L ≅ K.op)

/-! ### The dual filtration -/

/-- The map `L ⟶ (F^s)ᵒᵖ` which restricts to the subcomplex `F^s` of `K`, for a complex `L` in the
opposite category identified with the opposite of `K`. -/
def opRestrict (s : ℤ) : L ⟶ (𝓕.subcomplex s).op :=
  e.hom ≫ opMap (𝓕.subcomplexι s)

@[reassoc]
lemma opRestrict_f (s : ℤ) (n : ℕ) :
    (𝓕.opRestrict e s).f n = e.hom.f n ≫ ((𝓕.subcomplexι s).f n).op := by
  rw [opRestrict, comp_f, opMap_f]

instance (s : ℤ) : Epi (𝓕.opRestrict e s) := by
  have : Mono (𝓕.subcomplexι s) := inferInstance
  have : Epi (opMap (𝓕.subcomplexι s)) := inferInstance
  exact epi_comp _ _

/-- The restrictions to `F^s` and to `F^{s'}` are compatible, for `s ≤ s'`. -/
@[reassoc (attr := simp)]
lemma opRestrict_comp_opMap_subcomplexMap {s s' : ℤ} (h : s ≤ s') :
    𝓕.opRestrict e s ≫ opMap (𝓕.subcomplexMap h) = 𝓕.opRestrict e s' := by
  rw [opRestrict, Category.assoc, ← opMap_comp, subcomplexMap_comp_subcomplexι, opRestrict]

/-- **The dual filtration** `G_s = ker (L ⟶ (F^s)ᵒᵖ)` of a complex `L` in the opposite category
identified with the opposite of `K`, the chain degree `n` being placed in degree `-n`. -/
def opFiltration (s : ℤ) : Subobject (L.extend ComplexShape.embeddingDownNat) :=
  kernelSubobject (extendMap (𝓕.opRestrict e s) ComplexShape.embeddingDownNat)

lemma opFiltration_eq (s : ℤ) :
    𝓕.opFiltration e s =
      kernelSubobject (extendMap (𝓕.opRestrict e s) ComplexShape.embeddingDownNat) :=
  (rfl)

/-- The restriction to `F^b` factors through that to `F^a`, for `a ≤ b`. -/
private lemma opFiltration_eq_comp {a b : ℤ} (hab : a ≤ b) :
    𝓕.opFiltration e b = kernelSubobject
      (extendMap (𝓕.opRestrict e a) ComplexShape.embeddingDownNat ≫
        extendMap (opMap (𝓕.subcomplexMap hab)) ComplexShape.embeddingDownNat) := by
  rw [← extendMap_comp, opRestrict_comp_opMap_subcomplexMap, opFiltration]

/-- The dual filtration is increasing. -/
lemma monotone_opFiltration : Monotone (𝓕.opFiltration e) := fun _ _ hab ↦
  (kernelSubobject_comp_le _ _).trans_eq (𝓕.opFiltration_eq_comp e hab).symm

/-! ### The quotients of the dual filtration -/

variable {G : ℤ → Subobject (L.extend ComplexShape.embeddingDownNat)} (hGm : Monotone G)
  (hG : ∀ s, G s = 𝓕.opFiltration e s)

/-- The opposite of `F^b ⟶ F^a ⟶ F^a/F^b`, with the chain degree `n` placed in degree `-n`. -/
private lemma shortExact_extendMap_opMap_subcomplexπ {a b : ℤ} (hab : a ≤ b) :
    (ShortComplex.mk (extendMap (opMap (𝓕.subcomplexπ a b)) ComplexShape.embeddingDownNat)
      (extendMap (opMap (𝓕.subcomplexMap hab)) ComplexShape.embeddingDownNat)
      (by rw [← extendMap_comp, ← opMap_comp, subcomplexMap_comp_subcomplexπ, opMap_zero,
        extendMap_zero])).ShortExact :=
  (shortExact_opMap (𝓕.shortExact_subcomplex hab)).extend ComplexShape.embeddingDownNat

/-- **The quotients of the dual filtration**: for `a ≤ b`, the quotient `G_b/G_a` is the opposite of
the quotient complex `F^a/F^b`, the chain degree `n` being placed in degree `-n`. -/
def cokernelOpIso {a b : ℤ} (hab : a ≤ b) :
    cokernel ((filtrationFunctor G hGm).map (TauCeti.eIntHomOfLE hab)) ≅
      ((𝓕.quotient a b).op : ChainComplex (ModuleCat.{v} R)ᵒᵖ ℕ).extend
        ComplexShape.embeddingDownNat :=
  cokernelFiltrationFunctorMapIso _ _ _ ≪≫
    TauCeti.cokernelOfLEKernelSubobjectIso
      (extendMap (𝓕.opRestrict e a) ComplexShape.embeddingDownNat)
      (extendMap (opMap (𝓕.subcomplexMap hab)) ComplexShape.embeddingDownNat)
      (by rw [filtrationEInt_coe, hG, opFiltration])
      (by rw [filtrationEInt_coe, hG, opFiltration_eq_comp]) _ ≪≫
    (kernelIsKernel _).conePointUniqueUpToIso
      (𝓕.shortExact_extendMap_opMap_subcomplexπ hab).fIsKernel

/-- The isomorphism `CochainComplex.SubmoduleFiltration.cokernelOpIso` is induced by the restriction
to `F^a`: an element of `G_b` restricts to a functional on `F^a` which vanishes on `F^b`. -/
@[reassoc]
lemma π_cokernelOpIso_hom {a b : ℤ} (hab : a ≤ b) :
    cokernel.π _ ≫ (𝓕.cokernelOpIso e hGm hG hab).hom ≫
        extendMap (opMap (𝓕.subcomplexπ a b)) ComplexShape.embeddingDownNat =
      filtrationFunctorArrow G hGm b ≫
        extendMap (𝓕.opRestrict e a) ComplexShape.embeddingDownNat := by
  have h := (kernelIsKernel (extendMap (opMap (𝓕.subcomplexMap hab))
      ComplexShape.embeddingDownNat)).conePointUniqueUpToIso_hom_comp
    (𝓕.shortExact_extendMap_opMap_subcomplexπ hab).fIsKernel WalkingParallelPair.zero
  dsimp at h
  simp [cokernelOpIso, h]

/-- The map of quotients `G_{i₂}/G_{i₀} ⟶ G_{i₃}/G_{i₁}` of the dual filtration is the opposite of
the map `F^{i₁}/F^{i₃} ⟶ F^{i₀}/F^{i₂}` induced by the inclusions. -/
@[reassoc]
lemma cokernel_map_comp_cokernelOpIso_hom {i₀ i₁ i₂ i₃ : ℤ} (h₀₁ : i₀ ≤ i₁) (h₀₂ : i₀ ≤ i₂)
    (h₁₃ : i₁ ≤ i₃) (h₂₃ : i₂ ≤ i₃) (w) :
    cokernel.map ((filtrationFunctor G hGm).map (TauCeti.eIntHomOfLE h₀₂))
        ((filtrationFunctor G hGm).map (TauCeti.eIntHomOfLE h₁₃))
        ((filtrationFunctor G hGm).map (TauCeti.eIntHomOfLE h₀₁))
        ((filtrationFunctor G hGm).map (TauCeti.eIntHomOfLE h₂₃)) w ≫
        (𝓕.cokernelOpIso e hGm hG h₁₃).hom =
      (𝓕.cokernelOpIso e hGm hG h₀₂).hom ≫
        extendMap (opMap (𝓕.quotientMap h₀₁ h₂₃)) ComplexShape.embeddingDownNat := by
  rw [← cancel_epi (cokernel.π _),
    ← cancel_mono (extendMap (opMap (𝓕.subcomplexπ i₁ i₃)) ComplexShape.embeddingDownNat)]
  simp only [Category.assoc, ← extendMap_comp, ← opMap_comp, subcomplexπ_comp_quotientMap]
  rw [opMap_comp, extendMap_comp, cokernel.map, cokernel.π_desc_assoc, Category.assoc,
    π_cokernelOpIso_hom, π_cokernelOpIso_hom_assoc, ← extendMap_comp,
    opRestrict_comp_opMap_subcomplexMap, ← Category.assoc, filtrationFunctor_map_comp_arrow]
  exact Category.assoc _ _ _

/-- The morphism from the short exact sequence `G_b/G_a ⟶ G_c/G_a ⟶ G_c/G_b` to the opposite of the
short exact sequence `F^b/F^c ⟶ F^a/F^c ⟶ F^a/F^b`, whose components are the isomorphisms
`CochainComplex.SubmoduleFiltration.cokernelOpIso`. -/
private def cokernelCompSequenceToOp {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    TauCeti.cokernelCompSequence ((filtrationFunctor G hGm).map (TauCeti.eIntHomOfLE hab))
        ((filtrationFunctor G hGm).map (TauCeti.eIntHomOfLE hbc)) ⟶
      (ShortComplex.mk (opMap (𝓕.shortComplex a b b c hab rfl hbc).g)
        (opMap (𝓕.shortComplex a b b c hab rfl hbc).f)
        (by rw [← opMap_comp, ShortComplex.zero, opMap_zero])).map
        (ComplexShape.embeddingDownNat.extendFunctor _) :=
  ShortComplex.homMk (𝓕.cokernelOpIso e hGm hG hab).hom
    (cokernel.map _ ((filtrationFunctor G hGm).map (TauCeti.eIntHomOfLE (hab.trans hbc))) (𝟙 _)
      (𝟙 _) (by
        rw [Category.comp_id, Category.id_comp, Functor.map_eIntHomOfLE_comp]) ≫
      (𝓕.cokernelOpIso e hGm hG (hab.trans hbc)).hom)
    (𝓕.cokernelOpIso e hGm hG hbc).hom
    (by
      have h := 𝓕.cokernel_map_comp_cokernelOpIso_hom e hGm hG (le_refl a) hab (hab.trans hbc)
        hbc (by rw [Functor.map_eIntHomOfLE_comp, Functor.map_eIntHomOfLE_comp])
      dsimp
      rw [← h, ← Category.assoc]
      congr 1
      apply coequalizer.hom_ext
      simp)
    (by
      have h := 𝓕.cokernel_map_comp_cokernelOpIso_hom e hGm hG hab (hab.trans hbc) hbc
        (le_refl c) (by rw [Functor.map_eIntHomOfLE_comp, Functor.map_eIntHomOfLE_comp])
      dsimp
      rw [Category.assoc, ← h, ← Category.assoc]
      congr 1
      apply coequalizer.hom_ext
      simp)

/-- The cohomology in degree `m = -n` of the quotient `G_b/G_a` of the dual filtration is the
opposite of `Hⁿ(F^a/F^b)`. -/
def homologyCokernelOpIso {a b : ℤ} (hab : a ≤ b) (n : ℕ) (m : ℤ) (hm : m = -n) :
    (cokernel ((filtrationFunctor G hGm).map (TauCeti.eIntHomOfLE hab))).homology m ≅
      op ((𝓕.quotient a b).homology n) :=
  homologyMapIso (𝓕.cokernelOpIso e hGm hG hab) m ≪≫
    extendHomologyIso (K := ((𝓕.quotient a b).op : ChainComplex (ModuleCat.{v} R)ᵒᵖ ℕ))
      ComplexShape.embeddingDownNat (j := n) (by simp [hm]) ≪≫
    (𝓕.quotient a b).homologyOp n

/-- The identification of the cohomology of `G_b/G_a` is the composite of the map induced by
`CochainComplex.SubmoduleFiltration.cokernelOpIso` with the identifications of the homology of an
extended complex and of an opposite complex. -/
lemma homologyCokernelOpIso_hom {a b : ℤ} (hab : a ≤ b) (n : ℕ) (m : ℤ) (hm : m = -n) :
    (𝓕.homologyCokernelOpIso e hGm hG hab n m hm).hom =
      homologyMap (𝓕.cokernelOpIso e hGm hG hab).hom m ≫
        (extendHomologyIso (K := ((𝓕.quotient a b).op : ChainComplex (ModuleCat.{v} R)ᵒᵖ ℕ))
          ComplexShape.embeddingDownNat (j := n) (by simp [hm])).hom ≫
        ((𝓕.quotient a b).homologyOp n).hom :=
  (rfl)

/-- On cohomology, the map of quotients `G_{i₂}/G_{i₀} ⟶ G_{i₃}/G_{i₁}` of the dual filtration is
the opposite of the map `Hⁿ(F^{i₁}/F^{i₃}) ⟶ Hⁿ(F^{i₀}/F^{i₂})` induced by the inclusions. -/
@[reassoc]
lemma homologyMap_cokernel_map_comp_homologyCokernelOpIso_hom {i₀ i₁ i₂ i₃ : ℤ} (h₀₁ : i₀ ≤ i₁)
    (h₀₂ : i₀ ≤ i₂) (h₁₃ : i₁ ≤ i₃) (h₂₃ : i₂ ≤ i₃) (w) (n : ℕ) (m : ℤ) (hm : m = -n) :
    homologyMap (cokernel.map ((filtrationFunctor G hGm).map (TauCeti.eIntHomOfLE h₀₂))
        ((filtrationFunctor G hGm).map (TauCeti.eIntHomOfLE h₁₃))
        ((filtrationFunctor G hGm).map (TauCeti.eIntHomOfLE h₀₁))
        ((filtrationFunctor G hGm).map (TauCeti.eIntHomOfLE h₂₃)) w) m ≫
        (𝓕.homologyCokernelOpIso e hGm hG h₁₃ n m hm).hom =
      (𝓕.homologyCokernelOpIso e hGm hG h₀₂ n m hm).hom ≫
        (homologyMap (𝓕.quotientMap h₀₁ h₂₃) n).op := by
  simp only [homologyCokernelOpIso_hom, Category.assoc]
  rw [← homologyMap_comp_assoc, cokernel_map_comp_cokernelOpIso_hom, homologyMap_comp_assoc,
    extendHomologyIso_hom_naturality_assoc, homologyMap_opMap_comp_homologyOp_hom]

/-- Pasting of three commutative squares. -/
private lemma comp_eq_of_three_squares {D : Type*} [Category* D] {A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : D}
    {d₀ : A₀ ⟶ B₀} {d₁ : A₁ ⟶ B₁} {d₂ : A₂ ⟶ B₂} {d₃ : A₃ ⟶ B₃} {a₁ : A₀ ⟶ A₁} {a₂ : A₁ ⟶ A₂}
    {a₃ : A₂ ⟶ A₃} {b₁ : B₀ ⟶ B₁} {b₂ : B₁ ⟶ B₂} {b₃ : B₂ ⟶ B₃} (h₁ : d₀ ≫ b₁ = a₁ ≫ d₁)
    (h₂ : d₁ ≫ b₂ = a₂ ≫ d₂) (h₃ : d₂ ≫ b₃ = a₃ ≫ d₃) :
    d₀ ≫ b₁ ≫ b₂ ≫ b₃ = (a₁ ≫ a₂ ≫ a₃) ≫ d₃ := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, Category.assoc, Category.assoc]

/-- **The connecting maps of the quotients of the dual filtration.** The connecting map
`H^{-(n+1)}(G_c/G_b) ⟶ H^{-n}(G_b/G_a)` is the opposite of the connecting map
`Hⁿ(F^a/F^b) ⟶ Hⁿ⁺¹(F^b/F^c)`. -/
@[reassoc]
lemma δ_comp_homologyCokernelOpIso_hom {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) (n : ℕ)
    (m m' : ℤ) (hm : m = -(n + 1 : ℕ)) (hm' : m' = -n) (h : (ComplexShape.up ℤ).Rel m m') :
    (TauCeti.cokernelCompSequence_shortExact
        ((filtrationFunctor G hGm).map (TauCeti.eIntHomOfLE hab))
        ((filtrationFunctor G hGm).map (TauCeti.eIntHomOfLE hbc))).δ m m' h ≫
      (𝓕.homologyCokernelOpIso e hGm hG hab n m' hm').hom =
    (𝓕.homologyCokernelOpIso e hGm hG hbc (n + 1) m hm).hom ≫
      ((𝓕.shortExact a b b c hab rfl hbc).δ n (n + 1) rfl).op := by
  have hS := shortExact_opMap (𝓕.shortExact a b b c hab rfl hbc)
  rw [homologyCokernelOpIso_hom, homologyCokernelOpIso_hom]
  -- Pass to the opposites of the quotients of `F`, then to their degrees in `ℕ`, then to `F`.
  exact comp_eq_of_three_squares
    (HomologySequence.δ_naturality (𝓕.cokernelCompSequenceToOp e hGm hG hab hbc)
      (TauCeti.cokernelCompSequence_shortExact _ _) (hS.extend ComplexShape.embeddingDownNat)
      m m' h)
    (hS.extend_δ_comp_extendHomologyIso_hom ComplexShape.embeddingDownNat
      (i := n + 1) (j := n) rfl (i' := m) (j' := m') (by simp [hm]) (by simp [hm']) h)
    (shortExact_opMap_δ_comp_homologyOp_hom (𝓕.shortExact a b b c hab rfl hbc) n)

/-! ### The pages of the spectral sequence of the dual filtration -/

section Page

variable {r : ℤ} (hr : 1 ≤ r) (s : ℤ) (n : ℕ)

/-- `CochainComplex.SubmoduleFiltration.quotientHomologyToPage` as a morphism of modules. -/
private def pageOfHomology (a b : ℤ) (ha : a = s) (hb : b = s + r) :
    (𝓕.quotient a b).homology n ⟶ ModuleCat.of R (𝓕.page r s n) :=
  ModuleCat.ofHom (𝓕.quotientHomologyToPage hr a b ha hb n)

private instance (a b : ℤ) (ha : a = s) (hb : b = s + r) :
    Epi (𝓕.pageOfHomology hr s n a b ha hb) :=
  (ModuleCat.epi_iff_surjective _).2 (𝓕.quotientHomologyToPage_surjective hr a b ha hb n)

/-- `CochainComplex.SubmoduleFiltration.pageToQuotientHomology` as a morphism of modules. -/
private def homologyOfPage (c d : ℤ) (hc : c = s - r + 1) (hd : d = s + 1) :
    ModuleCat.of R (𝓕.page r s n) ⟶ (𝓕.quotient c d).homology n :=
  ModuleCat.ofHom (𝓕.pageToQuotientHomology hr c d hc hd n)

private instance (c d : ℤ) (hc : c = s - r + 1) (hd : d = s + 1) :
    Mono (𝓕.homologyOfPage hr s n c d hc hd) :=
  (ModuleCat.mono_iff_injective _).2 (𝓕.pageToQuotientHomology_injective hr c d hc hd n)

private lemma pageOfHomology_comp_homologyOfPage (a b c d : ℤ) (ha : a = s) (hb : b = s + r)
    (hc : c = s - r + 1) (hd : d = s + 1) :
    𝓕.pageOfHomology hr s n a b ha hb ≫ 𝓕.homologyOfPage hr s n c d hc hd =
      homologyMap (𝓕.quotientMap (show c ≤ a by omega) (show d ≤ b by omega)) n :=
  ModuleCat.hom_ext
    (𝓕.pageToQuotientHomology_comp_quotientHomologyToPage hr a b c d ha hb hc hd n)

private lemma δ_comp_pageOfHomology (a b c : ℤ) (ha : a = s) (hb : b = s + r)
    (hc : c = s + r + r) :
    (𝓕.shortExact a b b c (by omega) rfl (by omega)).δ n (n + 1) rfl ≫
        𝓕.pageOfHomology hr (s + r) (n + 1) b c hb hc =
      𝓕.pageOfHomology hr s n a b ha hb ≫ ModuleCat.ofHom (𝓕.pageD r s (s + r) rfl n) :=
  ModuleCat.hom_ext (LinearMap.ext (𝓕.quotientHomologyToPage_δ hr rfl a b c ha hb hc n))

/-- The epimorphism from `H^{-n}(G_{s+1}/G_{s-r+1})` onto the opposite of page `r`. -/
private def homologyToOpPage (m : ℤ) (hm : m = -n) (c d : ℤ) (hc : c = s - r + 1)
    (hd : d = s + 1) :
    (cokernel ((filtrationFunctor G hGm).map
      (TauCeti.eIntHomOfLE (show c ≤ d by omega)))).homology m ⟶
        op (ModuleCat.of R (𝓕.page r s n)) :=
  (𝓕.homologyCokernelOpIso e hGm hG (show c ≤ d by omega) n m hm).hom ≫
    (𝓕.homologyOfPage hr s n c d hc hd).op

private instance (m : ℤ) (hm : m = -n) (c d : ℤ) (hc : c = s - r + 1) (hd : d = s + 1) :
    Epi (𝓕.homologyToOpPage e hGm hG hr s n m hm c d hc hd) :=
  epi_comp _ _

/-- The monomorphism from the opposite of page `r` to `H^{-n}(G_{s+r}/G_s)`. -/
private def opPageToHomology (m : ℤ) (hm : m = -n) (a b : ℤ) (ha : a = s) (hb : b = s + r) :
    op (ModuleCat.of R (𝓕.page r s n)) ⟶
      (cokernel ((filtrationFunctor G hGm).map
        (TauCeti.eIntHomOfLE (show a ≤ b by omega)))).homology m :=
  (𝓕.pageOfHomology hr s n a b ha hb).op ≫
    (𝓕.homologyCokernelOpIso e hGm hG (show a ≤ b by omega) n m hm).inv

private instance (m : ℤ) (hm : m = -n) (a b : ℤ) (ha : a = s) (hb : b = s + r) :
    Mono (𝓕.opPageToHomology e hGm hG hr s n m hm a b ha hb) :=
  mono_comp _ _

private lemma homologyToOpPage_comp_opPageToHomology (m : ℤ) (hm : m = -n) (a b c d : ℤ)
    (ha : a = s) (hb : b = s + r) (hc : c = s - r + 1) (hd : d = s + 1) :
    𝓕.homologyToOpPage e hGm hG hr s n m hm c d hc hd ≫
        𝓕.opPageToHomology e hGm hG hr s n m hm a b ha hb =
      homologyMap (cokernel.map
        ((filtrationFunctor G hGm).map (TauCeti.eIntHomOfLE (show c ≤ d by omega)))
        ((filtrationFunctor G hGm).map (TauCeti.eIntHomOfLE (show a ≤ b by omega)))
        ((filtrationFunctor G hGm).map (TauCeti.eIntHomOfLE (show c ≤ a by omega)))
        ((filtrationFunctor G hGm).map (TauCeti.eIntHomOfLE (show d ≤ b by omega)))
        (by rw [Functor.map_eIntHomOfLE_comp, Functor.map_eIntHomOfLE_comp])) m := by
  rw [homologyToOpPage, opPageToHomology, Category.assoc, ← op_comp_assoc,
    pageOfHomology_comp_homologyOfPage, ← Category.assoc, Iso.comp_inv_eq,
    homologyMap_cokernel_map_comp_homologyCokernelOpIso_hom]

/-- **The objects of the pages of the spectral sequence of the dual filtration** are the opposites
of the pages of almost cycles. For `r ≥ 1`, the object at `(p, s)` of the page numbered
`r' = r + 1`, where `p + s = -n`, is the opposite of
`CochainComplex.SubmoduleFiltration.page r s n`, the page `r` in filtration degree `s` and total
degree `n`. -/
def spectralSequencePageXIsoOp (r' : ℤ) (hr' : r + 1 = r') (p : ℤ) (hp : -n = p + s) :
    ((CochainComplex.spectralSequence (filtrationFunctor G hGm)).page r').X (p, s) ≅
      op (ModuleCat.of R (𝓕.page r s n)) :=
  have := strongEpi_of_epi
    (𝓕.homologyToOpPage e hGm hG hr s n (-n) rfl (s - r + 1) (s + 1) rfl rfl)
  spectralSequencePageXIsoImage (filtrationFunctor G hGm) r' (by omega) (p, s) (s - r + 1) s
      (s + 1) (s + r) (by dsimp; omega) rfl rfl (by dsimp; omega) (-n) hp ≪≫
    (image.isoStrongEpiMono _ _
      (𝓕.homologyToOpPage_comp_opPageToHomology e hGm hG hr s n (-n) rfl s (s + r) (s - r + 1)
        (s + 1) rfl rfl rfl rfl)).symm

@[reassoc]
private lemma spectralSequencePageXIsoOp_hom_comp_opPageToHomology (r' : ℤ) (hr' : r + 1 = r')
    (p : ℤ) (hp : -n = p + s) (m : ℤ) (hm : m = -n) (a b : ℤ) (ha : a = s) (hb : b = s + r) :
    (𝓕.spectralSequencePageXIsoOp e hGm hG hr s n r' hr' p hp).hom ≫
        𝓕.opPageToHomology e hGm hG hr s n m hm a b ha hb =
      fromSpectralSequencePageX (filtrationFunctor G hGm) r' (by omega) (p, s) a b ha
        (by dsimp; omega) m (by dsimp; omega) := by
  subst hm ha hb
  have := strongEpi_of_epi
    (𝓕.homologyToOpPage e hGm hG hr a n (-n) rfl (a - r + 1) (a + 1) rfl rfl)
  rw [spectralSequencePageXIsoOp]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, image.isoStrongEpiMono_inv_comp_mono,
    spectralSequencePageXIsoImage_hom_ι]

/-- The isomorphism `CochainComplex.SubmoduleFiltration.spectralSequencePageXIsoOp` is
characterized by the inclusion `CochainComplex.fromSpectralSequencePageX` of the page into
`H^{-n}(G_{s+r}/G_s)`, the opposite of `Hⁿ(F^s/F^{s+r})`: it corresponds to the opposite of the
projection `CochainComplex.SubmoduleFiltration.quotientHomologyToPage` onto page `r`. -/
theorem spectralSequencePageXIsoOp_hom_comp_op (r' : ℤ) (hr' : r + 1 = r') (p : ℤ)
    (hp : -n = p + s) :
    (𝓕.spectralSequencePageXIsoOp e hGm hG hr s n r' hr' p hp).hom ≫
        Quiver.Hom.op (X := (𝓕.quotient s (s + r)).homology n)
          (ModuleCat.ofHom (𝓕.quotientHomologyToPage hr s (s + r) rfl rfl n)) =
      fromSpectralSequencePageX (filtrationFunctor G hGm) r' (by omega) (p, s) s (s + r) rfl
          (by dsimp; omega) (-n) hp ≫
        (𝓕.homologyCokernelOpIso e hGm hG (show s ≤ s + r by omega) n (-n) rfl).hom := by
  rw [← 𝓕.spectralSequencePageXIsoOp_hom_comp_opPageToHomology e hGm hG hr s n r' hr' p hp (-n) rfl
    s (s + r) rfl rfl, opPageToHomology, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rfl

private lemma opPageToHomology_comp_δ (m m' : ℤ) (hm : m = -(n + 1 : ℕ)) (hm' : m' = -n)
    (a b c : ℤ) (ha : a = s) (hb : b = s + r) (hc : c = s + r + r)
    (h : (ComplexShape.up ℤ).Rel m m') :
    𝓕.opPageToHomology e hGm hG hr (s + r) (n + 1) m hm b c hb hc ≫
      (TauCeti.cokernelCompSequence_shortExact
        ((filtrationFunctor G hGm).map (TauCeti.eIntHomOfLE (show a ≤ b by omega)))
        ((filtrationFunctor G hGm).map (TauCeti.eIntHomOfLE (show b ≤ c by omega)))).δ m m' h =
    (ModuleCat.ofHom (𝓕.pageD r s (s + r) rfl n)).op ≫
      𝓕.opPageToHomology e hGm hG hr s n m' hm' a b ha hb := by
  have h₁ := congrArg Quiver.Hom.op (𝓕.δ_comp_pageOfHomology hr s n a b c ha hb hc)
  rw [op_comp, op_comp] at h₁
  rw [opPageToHomology, opPageToHomology, ← reassoc_of% h₁, Category.assoc]
  refine congrArg _ ?_
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, δ_comp_homologyCokernelOpIso_hom]

/-- **The differentials of the spectral sequence of the dual filtration** are the opposites of the
differentials `CochainComplex.SubmoduleFiltration.pageD : E_r^{s,n} ⟶ E_r^{s+r,n+1}` of the pages of
almost cycles. -/
@[reassoc]
theorem spectralSequence_d_comp_spectralSequencePageXIsoOp_hom (r' : ℤ) (hr' : r + 1 = r')
    (p p' s' : ℤ) (hs : s + r = s') (hp : -n = p + s) (hp' : -(n + 1 : ℕ) = p' + s') :
    ((CochainComplex.spectralSequence (filtrationFunctor G hGm)).page r').d (p', s') (p, s) ≫
        (𝓕.spectralSequencePageXIsoOp e hGm hG hr s n r' hr' p hp).hom =
      (𝓕.spectralSequencePageXIsoOp e hGm hG hr s' (n + 1) r' hr' p' hp').hom ≫
        (ModuleCat.ofHom (𝓕.pageD r s s' hs n)).op := by
  subst hs
  -- The differential of `CochainComplex.spectralSequence` followed by the inclusion of its target,
  -- with the target bidegree and degree given by equations.
  have key : ∀ (pq : ℤ × ℤ) (m : ℤ) (hpq : pq = (p' + r', s + r - r' + 1))
      (hm : m = -((n + 1 : ℕ) : ℤ) + 1),
      ((CochainComplex.spectralSequence (filtrationFunctor G hGm)).page r').d (p', s + r) pq ≫
        fromSpectralSequencePageX (filtrationFunctor G hGm) r' (by omega) pq s (s + r)
          (by subst hpq; dsimp; omega) (by subst hpq; dsimp; omega) m
          (by subst hpq hm; dsimp; omega) =
      fromSpectralSequencePageX (filtrationFunctor G hGm) r' (by omega) (p', s + r) (s + r)
          (s + r + r) rfl (by dsimp; omega) (-(n + 1 : ℕ)) hp' ≫
        (TauCeti.cokernelCompSequence_shortExact
          ((filtrationFunctor G hGm).map (TauCeti.eIntHomOfLE (show s ≤ s + r by omega)))
          ((filtrationFunctor G hGm).map
            (TauCeti.eIntHomOfLE (show s + r ≤ s + r + r by omega)))).δ _ m
              (by simp; omega) := by
    rintro _ _ rfl rfl
    exact d_fromSpectralSequencePageX _ r' (by omega) _ _ _ _ _ (by omega) rfl (by omega) _
      (by omega)
  -- Both sides are determined by their composites with the inclusion into `H^{-n}(G_{s+r}/G_s)`.
  rw [← cancel_mono (𝓕.opPageToHomology e hGm hG hr s n (-n) rfl s (s + r) rfl rfl),
    Category.assoc, spectralSequencePageXIsoOp_hom_comp_opPageToHomology,
    key _ _ (by ext <;> dsimp <;> omega) (by push_cast; omega), Category.assoc,
    ← 𝓕.opPageToHomology_comp_δ e hGm hG hr s n _ _ rfl rfl s (s + r) (s + r + r) rfl rfl rfl
      (by simp),
    spectralSequencePageXIsoOp_hom_comp_opPageToHomology_assoc]

end Page

end SubmoduleFiltration

end CochainComplex
