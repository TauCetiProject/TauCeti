/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Category.ModuleCat.Sections

/-!
# Homology of cofiltered limits of complexes of finite modules

Cofiltered limits of modules are not exact in general, so homology does not commute with them. They
are exact on systems of finite modules, by Kőnig's lemma
(`nonempty_sections_of_finite_cofiltered_system`), and this file draws the consequences for
complexes. If `F` is a cofiltered system of complexes of modules whose terms in the degree before
`i` are finite sets, then `Hᵢ(lim F) = lim Hᵢ(F)`; no other term need be finite. Likewise the limit
of a cofiltered system of short exact sequences of complexes is short exact if the first complexes
consist of finite modules.

The typical application is to the completed chains of a profinite group, which are the limit of
the finite chain complexes of its finite quotients.

## Main results

* `CategoryTheory.ShortComplex.preservesLimit_homologyFunctor_of_finite`: homology of short
  complexes of modules commutes with cofiltered limits of systems with finite first terms.
* `HomologicalComplex.preservesLimit_homologyFunctor_of_finite`: the same for the homology of
  complexes in a fixed degree.
* `CategoryTheory.ShortComplex.shortExact_pt_of_isLimit_of_finite`,
  `HomologicalComplex.shortExact_pt_of_isLimit_of_finite`: limits of cofiltered systems of short
  exact sequences of modules, or of complexes of modules, with finite first terms are short exact.
-/

public section

open CategoryTheory Limits

universe t v w u

variable {R : Type u} [Ring R] {J : Type v} [Category.{t} J] [Small.{w} J]

namespace CategoryTheory.ShortComplex

variable {F : J ⥤ ShortComplex (ModuleCat.{w} R)}

/-- The cycles of short complexes of modules commute with limits: a compatible family of cycles is
the family of projections of a unique cycle. -/
private lemma existsUnique_cyclesMap_eq {c : Cone F} (hc : IsLimit c)
    (s : ModuleCat.sectionsSubmodule (F ⋙ cyclesFunctor (ModuleCat.{w} R))) :
    ∃! x : c.pt.cycles, ∀ j, cyclesMap (c.π.app j) x = s.val j := by
  have := ModuleCat.hasLimitsOfShape.{t, v, w} (R := R) (J := J)
  have h₂ := (ModuleCat.nonempty_isLimit_iff _).1 ⟨isLimitOfPreserves π₂ hc⟩
  have h₃ := (ModuleCat.nonempty_isLimit_iff _).1 ⟨isLimitOfPreserves π₃ hc⟩
  have hi (S : ShortComplex (ModuleCat.{w} R)) : Function.Injective S.iCycles :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hπ (j : J) (x : c.pt.cycles) :
      (F.obj j).iCycles (cyclesMap (c.π.app j) x) = (c.π.app j).τ₂ (c.pt.iCycles x) :=
    ConcreteCategory.congr_hom (cyclesMap_i (c.π.app j)) x
  let ι : F ⋙ cyclesFunctor (ModuleCat.{w} R) ⟶ F ⋙ π₂ :=
    Functor.whiskerLeft F (iCyclesNatTrans _)
  have hs (j : J) : (ModuleCat.sectionsMap ι s).val j = (F.obj j).iCycles (s.val j) :=
    ModuleCat.sectionsMap_apply ι s j
  obtain ⟨y, hy, hy'⟩ := h₂ (ModuleCat.sectionsMap ι s)
  replace hy (j : J) : (c.π.app j).τ₂ y = (F.obj j).iCycles (s.val j) := (hy j).trans (hs j)
  have hgy : c.pt.g y = 0 := (h₃ 0).unique (fun j ↦
    (ConcreteCategory.congr_hom (c.π.app j).comm₂₃ y).symm.trans <|
      (congrArg (F.obj j).g (hy j)).trans <|
        ConcreteCategory.congr_hom (F.obj j).iCycles_g (s.val j)) fun j ↦ map_zero _
  obtain ⟨x, hx⟩ : ∃ x : c.pt.cycles, c.pt.iCycles x = y :=
    ⟨c.pt.moduleCatCyclesIso.inv ⟨y, hgy⟩,
      ConcreteCategory.congr_hom c.pt.moduleCatCyclesIso_inv_iCycles ⟨y, hgy⟩⟩
  refine ⟨x, fun j ↦ hi _ ?_, fun x' hx' ↦ hi _ ?_⟩
  · rw [hπ, hx, hy]
  · rw [hx]
    exact hy' _ fun j ↦ (hπ j x').symm.trans ((congrArg _ (hx' j)).trans (hs j).symm)

/-- **Homology commutes with cofiltered limits of systems of finite modules**: the homology of
short complexes of modules preserves the limit of a cofiltered system `F` whose first terms are
finite sets. The other terms may be infinite. -/
theorem preservesLimit_homologyFunctor_of_finite [IsCofilteredOrEmpty J]
    (hF : ∀ j, Finite (F.obj j).X₁) :
    PreservesLimit F (homologyFunctor (ModuleCat.{w} R)) := by
  have := ModuleCat.hasLimitsOfShape.{t, v, w} (R := R) (J := J)
  refine ⟨fun {c} hc ↦ (ModuleCat.nonempty_isLimit_iff _).2 fun s ↦ ?_⟩
  have h₁ := (ModuleCat.nonempty_isLimit_iff _).1 ⟨isLimitOfPreserves π₁ hc⟩
  -- The first terms, the cycles and the homology form exact sequences, whose sections are exact.
  let α : F ⋙ π₁ ⟶ F ⋙ cyclesFunctor (ModuleCat.{w} R) := Functor.whiskerLeft F (toCyclesNatTrans _)
  let β : F ⋙ cyclesFunctor (ModuleCat.{w} R) ⟶ F ⋙ homologyFunctor (ModuleCat.{w} R) :=
    Functor.whiskerLeft F (homologyπNatTrans _)
  have hex (S : ShortComplex (ModuleCat.{w} R)) : Function.Exact S.toCycles S.homologyπ :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (exact_of_g_is_cokernel (.mk _ _ S.toCycles_comp_homologyπ) S.homologyIsCokernel)
  have hsurj (S : ShortComplex (ModuleCat.{w} R)) : Function.Surjective S.homologyπ :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hαβ (j : J) : Function.Exact (α.app j) (β.app j) := hex (F.obj j)
  have hα (j : J) : Finite (LinearMap.ker (α.app j).hom) :=
    have : Finite ((F ⋙ π₁).obj j) := hF j
    inferInstance
  have hβ (j : J) : Finite (LinearMap.ker (β.app j).hom) := by
    have : Finite ((F ⋙ π₁).obj j) := hF j
    rw [(hαβ j).linearMap_ker_eq]
    exact Finite.of_surjective _ (α.app j).hom.surjective_rangeRestrict
  have hπ (j : J) (x : c.pt.cycles) : homologyMap (c.π.app j) (c.pt.homologyπ x) =
      (F.obj j).homologyπ (cyclesMap (c.π.app j) x) :=
    ConcreteCategory.congr_hom (homologyπ_naturality (c.π.app j)) x
  have hβs (z : ModuleCat.sectionsSubmodule (F ⋙ cyclesFunctor (ModuleCat.{w} R))) (j : J) :
      (ModuleCat.sectionsMap β z).val j = (F.obj j).homologyπ (z.val j) :=
    ModuleCat.sectionsMap_apply β z j
  obtain ⟨z, rfl⟩ := ModuleCat.sectionsMap_surjective (α := β) (fun j ↦ hsurj _) hβ s
  obtain ⟨x, hx, -⟩ := existsUnique_cyclesMap_eq hc z
  refine ⟨c.pt.homologyπ x, fun j ↦ ?_, fun y hy ↦ ?_⟩
  · exact (hπ j x).trans ((congrArg _ (hx j)).trans (hβs z j).symm)
  -- A cycle whose class vanishes at every stage is a compatible family of boundaries.
  obtain ⟨x', rfl⟩ := hsurj _ y
  rw [← sub_eq_zero, ← map_sub]
  let d : ModuleCat.sectionsSubmodule (F ⋙ cyclesFunctor (ModuleCat.{w} R)) :=
    ⟨fun j ↦ cyclesMap (c.π.app j) (x' - x), fun f ↦
      ConcreteCategory.congr_hom (((cyclesFunctor _).mapCone c).w f) (x' - x)⟩
  have hd : ModuleCat.sectionsMap β d = 0 := ModuleCat.sectionsSubmodule_ext fun j ↦ by
    rw [hβs, ← hπ, map_sub, map_sub]
    exact sub_eq_zero.2 <| (hy j).trans ((hβs z j).trans ((hπ j x).trans (congrArg _ (hx j))).symm)
  obtain ⟨r, hr⟩ := (ModuleCat.exact_sectionsMap hαβ hα d).1 hd
  obtain ⟨y, hy, -⟩ := h₁ r
  refine (hex _ _).2 ⟨y, (existsUnique_cyclesMap_eq hc d).unique (fun j ↦ ?_) fun j ↦ rfl⟩
  rw [← hr]
  exact (ConcreteCategory.congr_hom (toCycles_naturality (c.π.app j)) y).trans <|
    (congrArg (F.obj j).toCycles (hy j)).trans (ModuleCat.sectionsMap_apply α r j).symm

/-- Limits of cofiltered systems of short exact sequences of modules are short exact if the first
terms are finite sets. -/
theorem shortExact_pt_of_isLimit_of_finite [IsCofilteredOrEmpty J] {c : Cone F} (hc : IsLimit c)
    (hF : ∀ j, (F.obj j).ShortExact) (hfin : ∀ j, Finite (F.obj j).X₁) : c.pt.ShortExact := by
  have := ModuleCat.hasLimitsOfShape.{t, v, w} (R := R) (J := J)
  have h₂ := (ModuleCat.nonempty_isLimit_iff _).1 ⟨isLimitOfPreserves π₂ hc⟩
  have h₃ := (ModuleCat.nonempty_isLimit_iff _).1 ⟨isLimitOfPreserves π₃ hc⟩
  have := preservesLimit_homologyFunctor_of_finite hfin
  have hH := (ModuleCat.nonempty_isLimit_iff _).1 ⟨isLimitOfPreserves (homologyFunctor _) hc⟩
  refine .mk' ?_ ?_ ?_
  · rw [exact_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton]
    refine ⟨fun x y ↦ (hH 0).unique (fun j ↦ ?_) fun j ↦ ?_⟩ <;>
    exact (ModuleCat.isZero_iff_subsingleton.1
      ((exact_iff_isZero_homology _).1 (hF j).exact)).elim _ _
  · refine ⟨fun u v huv ↦ (isLimitOfPreserves π₁ hc).hom_ext fun j ↦ ?_⟩
    have := (hF j).mono_f
    have h : c.pt.f ≫ (c.π.app j).τ₂ = (c.π.app j).τ₁ ≫ (F.obj j).f := (c.π.app j).comm₁₂.symm
    refine (cancel_mono (F.obj j).f).1 ?_
    simp only [Functor.mapCone_π_app, π₁_map, Category.assoc]
    rw [← h, reassoc_of% huv]
  · rw [ModuleCat.epi_iff_surjective]
    intro z
    let γ : F ⋙ π₂ ⟶ F ⋙ π₃ := Functor.whiskerLeft F π₂Toπ₃
    have hγ (j : J) : Finite (LinearMap.ker (γ.app j).hom) := by
      have := hfin j
      have h : Function.Exact (F.obj j).f (γ.app j) :=
        (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hF j).exact
      rw [h.linearMap_ker_eq]
      exact Finite.of_surjective _ (F.obj j).f.hom.surjective_rangeRestrict
    let s : ModuleCat.sectionsSubmodule (F ⋙ π₃) :=
      ⟨fun j ↦ (c.π.app j).τ₃ z, fun f ↦ ConcreteCategory.congr_hom ((π₃.mapCone c).w f) z⟩
    obtain ⟨r, hr⟩ := ModuleCat.sectionsMap_surjective (α := γ)
      (fun j ↦ (hF j).moduleCat_surjective_g) hγ s
    obtain ⟨y, hy, -⟩ := h₂ r
    refine ⟨y, (h₃ s).unique (fun j ↦ ?_) fun j ↦ rfl⟩
    rw [← hr]
    exact (ConcreteCategory.congr_hom (c.π.app j).comm₂₃ y).symm.trans <|
      (congrArg (F.obj j).g (hy j)).trans (ModuleCat.sectionsMap_apply γ r j).symm

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {ι : Type*} {c : ComplexShape ι}

/-- **Homology commutes with cofiltered limits of complexes of finite modules**: the homology of
complexes of modules in degree `i` preserves the limit of a cofiltered system `F` whose terms in the
preceding degree are finite sets. The terms in the other degrees may be infinite. -/
theorem preservesLimit_homologyFunctor_of_finite [IsCofilteredOrEmpty J]
    {F : J ⥤ HomologicalComplex (ModuleCat.{w} R) c} {i : ι}
    (hF : ∀ j, Finite ((F.obj j).X (c.prev i))) :
    PreservesLimit F (homologyFunctor (ModuleCat.{w} R) c i) := by
  have := ModuleCat.hasLimitsOfShape.{t, v, w} (R := R) (J := J)
  have := ShortComplex.preservesLimit_homologyFunctor_of_finite
    (F := F ⋙ shortComplexFunctor (ModuleCat.{w} R) c i) hF
  exact preservesLimit_of_natIso F (homologyFunctorIso (ModuleCat.{w} R) c i).symm

/-- Limits of cofiltered systems of short exact sequences of complexes of modules are short exact if
the terms of the first complexes are finite sets. -/
theorem shortExact_pt_of_isLimit_of_finite [IsCofilteredOrEmpty J]
    {F : J ⥤ ShortComplex (HomologicalComplex (ModuleCat.{w} R) c)} {s : Cone F} (hs : IsLimit s)
    (hF : ∀ j, (F.obj j).ShortExact) (hfin : ∀ j i, Finite ((F.obj j).X₁.X i)) :
    s.pt.ShortExact := by
  have := ModuleCat.hasLimitsOfShape.{t, v, w} (R := R) (J := J)
  refine shortExact_of_degreewise_shortExact _ fun i ↦ ?_
  have hs' : IsLimit ((eval _ c i).mapShortComplex.mapCone s) :=
    ShortComplex.isLimitOfIsLimitπ _
      (isLimitOfPreserves (ShortComplex.π₁ ⋙ eval _ c i) hs)
      (isLimitOfPreserves (ShortComplex.π₂ ⋙ eval _ c i) hs)
      (isLimitOfPreserves (ShortComplex.π₃ ⋙ eval _ c i) hs)
  exact ShortComplex.shortExact_pt_of_isLimit_of_finite hs'
    (fun j ↦ (hF j).map_of_exact (eval _ c i)) fun j ↦ hfin j i

end HomologicalComplex
