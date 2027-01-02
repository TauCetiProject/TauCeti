/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Limit.Basic
public import TauCeti.Algebra.Homology.SpectralSequence.LimitPage

/-!
# The limit page of a limit of spectral sequences

Let `s` be a cone of spectral sequences which is a limit on every page. The cycles of the limit are
computed by the terms: a morphism to an entry of the first page lands in `Z_r(pq)`, or in
`Z_∞(pq)`, if and only if its projections to the terms do. The boundaries are not, since images do
not commute with limits. If from some page on, the same for all terms, no differential enters `pq`,
then after discarding the earlier pages `E_∞(pq) = Z_∞(pq)`, and so the limit page of the limit is
the limit of the limit pages.

## Main definitions

* `CategoryTheory.SpectralSequence.limitPageDiagram` and
  `CategoryTheory.SpectralSequence.limitPageCone`: the limit pages at `pq` of a diagram of spectral
  sequences, and the cone over them given by the limit page of the vertex of a cone.

## Main results

* `CategoryTheory.SpectralSequence.cyclesSubobject_factors_iff_of_isLimit` and
  `CategoryTheory.SpectralSequence.infiniteCycles_factors_iff_of_isLimit`: the cycles of a limit.
* `CategoryTheory.SpectralSequence.isLimitLimitPageCone`: the limit page of a limit is the limit of
  the limit pages at a position that is uniformly coregular.
-/

public section

namespace CategoryTheory.SpectralSequence

open Limits TauCeti

variable {C : Type*} [Category* C] [Abelian C] {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  {J : Type*} [Category* J] [HasLimitsOfShape J C] {F : J ⥤ SpectralSequence C c r₀} {s : Cone F}
  (pq : κ)

section Cycles

/-- Morphisms into an entry of a page of a limit of spectral sequences are determined by their
composites with the projections. -/
private lemma page_hom_ext {r : ℤ} {hr : r₀ ≤ r}
    (hs : IsLimit ((pageFunctor C c r₀ r hr).mapCone s)) {T : C} {f g : T ⟶ (s.pt.page r hr).X pq}
    (h : ∀ j, f ≫ ((s.π.app j).hom r hr).f pq = g ≫ ((s.π.app j).hom r hr).f pq) : f = g :=
  (isLimitOfPreserves (HomologicalComplex.eval C (c r) pq) hs).hom_ext h

/-- If the entering differentials at `pq` of the page `r` of all terms vanish, so does the one of
the limit. -/
theorem dTo_eq_zero_of_isLimit {r : ℤ} (hr : r₀ ≤ r)
    (hs : IsLimit ((pageFunctor C c r₀ r hr).mapCone s))
    (h : ∀ j, ((F.obj j).page r hr).dTo pq = 0) : (s.pt.page r hr).dTo pq = 0 :=
  page_hom_ext pq hs fun j ↦ by
    have hj := HomologicalComplex.Hom.comm_to (((s.π.app j).hom r hr :) : s.pt.page r hr ⟶ _) pq
    rw [h j, comp_zero] at hj
    rw [zero_comp]
    exact hj

variable (hs : ∀ (r : ℤ) (hr : r₀ ≤ r), IsLimit ((pageFunctor C c r₀ r hr).mapCone s))

include hs

/-- **The cycles of a limit of spectral sequences.** A morphism into the entry at `pq` of the first
page of the limit lands in `Z_r(pq)` exactly when all its composites with the projections land in
the cycles `Z_r(pq)` of the terms. -/
theorem cyclesSubobject_factors_iff_of_isLimit (r : ℤ) (hr : r₀ ≤ r) {T : C}
    (f : T ⟶ (s.pt.page r₀).X pq) :
    (s.pt.cyclesSubobject pq r hr).Factors f ↔
      ∀ j, ((F.obj j).cyclesSubobject pq r hr).Factors (f ≫ ((s.π.app j).hom r₀).f pq) := by
  refine ⟨fun h j ↦ (pullback_factors_iff _ _ _).1
    (Subobject.factors_of_le f (cyclesSubobject_le_pullback pq (s.π.app j) r hr) h), fun h ↦ ?_⟩
  induction r, hr using Int.leInduction with
  | base => rw [cyclesSubobject_self]; exact Subobject.top_factors f
  | succ r hr ih =>
    -- `f` lands in `Z_r(pq)` by induction; let `g` be its factorisation
    have hf : (s.pt.pagePresentation pq r hr).Z.Factors f := by
      rw [pagePresentation_Z]
      exact ih fun j ↦
        Subobject.factors_of_le _ ((F.obj j).cyclesSubobject_add_one_le pq r hr) (h j)
    obtain ⟨g, rfl⟩ : ∃ g, g ≫ (s.pt.pagePresentation pq r hr).Z.arrow = f :=
      ⟨_, Subobject.factorThru_arrow _ _ hf⟩
    rw [cyclesSubobject_add_one _ _ r hr, SubquotientPresentation.factors_preimage_iff,
      kernelSubobject_factors_iff]
    refine page_hom_ext _ (hs r hr) fun j ↦ ?_
    obtain ⟨ψ, hψ, hψπ⟩ :=
      SubquotientPresentation.mapsTo_iff.1 (pagePresentation_mapsTo (E := s.pt) pq (s.π.app j) r hr)
    have hj := h j
    rw [Category.assoc, ← hψ, ← Category.assoc, cyclesSubobject_add_one _ _ r hr,
      SubquotientPresentation.factors_preimage_iff, kernelSubobject_factors_iff, Category.assoc,
      Category.assoc, reassoc_of% hψπ] at hj
    rw [zero_comp, ← hj, Category.assoc, Category.assoc]
    exact congrArg (g ≫ _ ≫ ·) (((s.π.app j).hom r hr).comm_from pq).symm

/-- **The infinite cycles of a limit of spectral sequences.** A morphism into the entry at `pq` of
the first page of the limit lands in `Z_∞(pq)` exactly when all its composites with the projections
land in the infinite cycles `Z_∞(pq)` of the terms. -/
theorem infiniteCycles_factors_iff_of_isLimit [s.pt.HasInfiniteCyclesAt pq]
    [∀ j, (F.obj j).HasInfiniteCyclesAt pq] {T : C} (f : T ⟶ (s.pt.page r₀).X pq) :
    (s.pt.infiniteCycles pq).Factors f ↔
      ∀ j, ((F.obj j).infiniteCycles pq).Factors (f ≫ ((s.π.app j).hom r₀).f pq) := by
  simp only [infiniteCycles_factors_iff, cyclesSubobject_factors_iff_of_isLimit pq hs]
  exact ⟨fun h j r hr ↦ h r hr j, fun h r hr j ↦ h j r hr⟩

end Cycles

section LimitPage

variable (F) in
/-- The limit pages at `pq` of the terms of a diagram of spectral sequences, as a diagram. -/
@[expose, simps]
noncomputable def limitPageDiagram [∀ j, (F.obj j).HasLimitPageAt pq] : J ⥤ C where
  obj j := (F.obj j).limitPage pq
  map f := (F.map f).limitPageMap pq

/-- The limit page at `pq` of the vertex of a cone of spectral sequences, as a cone over the limit
pages of the terms. -/
@[expose, simps]
noncomputable def limitPageCone (s : Cone F) (pq : κ) [∀ j, (F.obj j).HasLimitPageAt pq]
    [s.pt.HasLimitPageAt pq] : Cone (limitPageDiagram F pq) where
  pt := s.pt.limitPage pq
  π :=
    { app j := Hom.limitPageMap (E := s.pt) (s.π.app j) pq
      naturality i j f := by
        refine (Category.id_comp _).trans ?_
        rw [← s.w f]
        exact limitPageMap_comp (E := s.pt) _ _ pq }

variable (hs : ∀ (r : ℤ) (hr : r₀ ≤ r), IsLimit ((pageFunctor C c r₀ r hr).mapCone s))
  [∀ j, (F.obj j).HasLimitPageAt pq] [s.pt.HasLimitPageAt pq]

private noncomputable def isLimitLimitPageConeAux
    (h : ∀ j (r : ℤ) (hr : r₀ ≤ r), ((F.obj j).page r hr).dTo pq = 0) :
    IsLimit (limitPageCone s pq) :=
  have h' : ∀ (r : ℤ) (hr : r₀ ≤ r), (s.pt.page r hr).dTo pq = 0 := fun r hr ↦
    dTo_eq_zero_of_isLimit pq hr (hs r hr) fun j ↦ h j r hr
  have hcomm (j : J) := Hom.limitPageMap_comp_limitPageToPageX (E := s.pt) (s.π.app j) pq h' (h j)
  let hX := isLimitOfPreserves (HomologicalComplex.eval C (c r₀) pq) (hs r₀ le_rfl)
  have hmono (j : J) := (F.obj j).mono_limitPageToPageX pq (h j)
  -- the legs of a cone over the limit pages, as morphisms to limit pages
  let a (t : Cone (limitPageDiagram F pq)) (j : J) : t.pt ⟶ (F.obj j).limitPage pq := t.π.app j
  have ha (t) {i j : J} (f : i ⟶ j) : a t i ≫ (F.map f).limitPageMap pq = a t j := t.w f
  let t' (t : Cone (limitPageDiagram F pq)) :
      Cone ((F ⋙ pageFunctor C c r₀ r₀) ⋙ HomologicalComplex.eval C (c r₀) pq) :=
    { pt := t.pt
      π :=
        { app j := a t j ≫ (F.obj j).limitPageToPageX pq (h j)
          naturality i j f := by
            dsimp
            rw [Category.id_comp, ← ha t f, Category.assoc, Category.assoc,
              Hom.limitPageMap_comp_limitPageToPageX _ _ (h i) (h j)] } }
  have hfac (t : Cone (limitPageDiagram F pq)) :
      ∃ l : t.pt ⟶ s.pt.limitPage pq, l ≫ s.pt.limitPageToPageX pq h' = hX.lift (t' t) := by
    refine (Subobject.mk_factors_iff _ _).1 ?_
    rw [mk_limitPageToPageX,
      infiniteCycles_factors_iff_of_isLimit pq hs]
    intro j
    rw [← mk_limitPageToPageX _ _ (h j)]
    exact (Subobject.mk_factors_iff _ _).2 ⟨a t j, (hX.fac (t' t) j).symm⟩
  let l (t : Cone (limitPageDiagram F pq)) : t.pt ⟶ s.pt.limitPage pq := (hfac t).choose
  have hl (t) : l t ≫ s.pt.limitPageToPageX pq h' = hX.lift (t' t) := (hfac t).choose_spec
  have hl' (t j) : l t ≫ Hom.limitPageMap (E := s.pt) (s.π.app j) pq = a t j := by
    rw [← cancel_mono ((F.obj j).limitPageToPageX pq (h j)), Category.assoc, hcomm,
      reassoc_of% hl t]
    exact hX.fac (t' t) j
  have huniq (t) (m : t.pt ⟶ s.pt.limitPage pq)
      (hm : ∀ j, m ≫ Hom.limitPageMap (E := s.pt) (s.π.app j) pq = a t j) : m = l t := by
    rw [← cancel_mono (s.pt.limitPageToPageX pq h')]
    refine page_hom_ext pq (hs r₀ le_rfl) fun j ↦ ?_
    rw [Category.assoc, Category.assoc, ← hcomm, ← Category.assoc, hm, ← Category.assoc, hl']
  { lift := l, fac := hl', uniq := huniq }

/-- **The limit page of a limit of spectral sequences.** Let `s` be a cone of spectral sequences
which is a limit on every page. If from some page `r₁` on, the same for all terms, no differential
enters the position `pq`, the limit page `E_∞(pq)` of the vertex is the limit of the limit pages
`E_∞(pq)` of the terms. -/
noncomputable def isLimitLimitPageCone (r₁ : ℤ) (hr₁ : r₀ ≤ r₁)
    (h : ∀ j (r : ℤ) (hr : r₁ ≤ r), ((F.obj j).page r (hr₁.trans hr)).dTo pq = 0) :
    IsLimit (limitPageCone s pq) :=
  let F' := F ⋙ fromPageFunctor C c r₀ r₁ hr₁
  let s' : Cone F' := (fromPageFunctor C c r₀ r₁ hr₁).mapCone s
  have (j : J) : (F'.obj j).HasLimitPageAt pq :=
    ((F.obj j).hasLimitPageAt_fromPage_iff pq r₁ hr₁).2 inferInstance
  have (j : J) : ((F.obj j).fromPage r₁ hr₁).HasLimitPageAt pq := this j
  have : (s.pt.fromPage r₁ hr₁).HasLimitPageAt pq :=
    (s.pt.hasLimitPageAt_fromPage_iff pq r₁ hr₁).2 inferInstance
  have : s'.pt.HasLimitPageAt pq := (s.pt.hasLimitPageAt_fromPage_iff pq r₁ hr₁).2 inferInstance
  have hs' (r : ℤ) (hr : r₁ ≤ r) : IsLimit ((pageFunctor C c r₁ r hr).mapCone s') :=
    let e : pageFunctor C c r₀ r (hr₁.trans hr) ≅
        fromPageFunctor C c r₀ r₁ hr₁ ⋙ pageFunctor C c r₁ r hr :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
        (Category.comp_id _).trans
          ((f.fromPage_hom r₁ hr₁ r hr).symm.trans (Category.id_comp _).symm)
    IsLimit.mapConeEquiv e (hs r (hr₁.trans hr))
  have hnat {E E' : SpectralSequence C c r₀} (f : E ⟶ E') [E.HasLimitPageAt pq]
      [E'.HasLimitPageAt pq] [(E.fromPage r₁ hr₁).HasLimitPageAt pq]
      [(E'.fromPage r₁ hr₁).HasLimitPageAt pq] :
      (f.fromPage r₁ hr₁).limitPageMap pq ≫ (E'.limitPageIsoFromPage pq r₁ hr₁).inv =
        (E.limitPageIsoFromPage pq r₁ hr₁).inv ≫ f.limitPageMap pq := by
    rw [Iso.comp_inv_eq, Category.assoc, Hom.limitPageMap_comp_limitPageIsoFromPage_hom,
      Iso.inv_hom_id_assoc]
  let e : limitPageDiagram F' pq ≅ limitPageDiagram F pq :=
    NatIso.ofComponents (fun j ↦ ((F.obj j).limitPageIsoFromPage pq r₁ hr₁).symm) fun f ↦
      hnat (F.map f)
  let e' : (Cone.postcompose e.hom).obj (limitPageCone s' pq) ≅ limitPageCone s pq :=
    Cone.ext (s.pt.limitPageIsoFromPage pq r₁ hr₁).symm fun j ↦ hnat (E := s.pt) (s.π.app j)
  IsLimit.equivOfNatIsoOfIso e _ _ e' (isLimitLimitPageConeAux pq hs' h)

end LimitPage

end CategoryTheory.SpectralSequence
