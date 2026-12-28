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
import TauCeti.Algebra.Homology.ShortComplex.Limit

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

/-- In an exact sequence `M ⟶ N ⟶ P` with `M` finite, the kernel of `N ⟶ P` is finite. -/
private lemma finite_ker_of_exact {M N P : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [Module R M] [Module R N] [Module R P] [Finite M] {f : M →ₗ[R] N}
    {g : N →ₗ[R] P} (h : Function.Exact f g) : Finite (LinearMap.ker g) := by
  rw [h.linearMap_ker_eq]
  exact Finite.of_surjective _ f.surjective_rangeRestrict

/-- **Homology commutes with cofiltered limits of systems of finite modules**: the homology of
short complexes of modules preserves the limit of a cofiltered system `F` whose first terms are
finite sets. The other terms may be infinite. -/
theorem preservesLimit_homologyFunctor_of_finite [IsCofilteredOrEmpty J]
    (hF : ∀ j, Finite (F.obj j).X₁) :
    PreservesLimit F (homologyFunctor (ModuleCat.{w} R)) := by
  have := ModuleCat.hasLimitsOfShape.{t, v, w} (R := R) (J := J)
  refine ⟨fun {c} hc ↦ ?_⟩
  have hex (S : ShortComplex (ModuleCat.{w} R)) : Function.Exact S.toCycles S.homologyπ :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (exact_of_g_is_cokernel (.mk _ _ S.toCycles_comp_homologyπ) S.homologyIsCokernel)
  have hsurj (S : ShortComplex (ModuleCat.{w} R)) : Function.Surjective S.homologyπ :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  -- The limit of the sequences formed by the first terms, the cycles and the homology is exact.
  let l := limit.isLimit (F ⋙ homologyFunctor (ModuleCat.{w} R))
  let φ := l.lift ((homologyFunctor (ModuleCat.{w} R)).mapCone c)
  have h₁ := isLimitOfPreserves π₁ hc
  have h₂ := isLimitOfPreserves (cyclesFunctor (ModuleCat.{w} R)) hc
  let α : F ⋙ π₁ ⟶ F ⋙ cyclesFunctor (ModuleCat.{w} R) := Functor.whiskerLeft F (toCyclesNatTrans _)
  let β : F ⋙ cyclesFunctor (ModuleCat.{w} R) ⟶ F ⋙ homologyFunctor (ModuleCat.{w} R) :=
    Functor.whiskerLeft F (homologyπNatTrans _)
  have hφ (j : J) : (c.pt.homologyπ ≫ φ) ≫ limit.π _ j =
      cyclesMap (c.π.app j) ≫ (F.obj j).homologyπ := by
    rw [Category.assoc, ← homologyπ_naturality]
    exact congrArg _ (l.fac _ j)
  have hfin (j : J) : Finite ((F ⋙ π₁).obj j) := hF j
  have hexφ : Function.Exact c.pt.toCycles (c.pt.homologyπ ≫ φ) :=
    ModuleCat.exact_of_isLimit (α := α) (β := β) h₁ h₂ l
      (fun j ↦ toCycles_naturality (c.π.app j)) hφ (fun j ↦ hex _) fun j ↦ inferInstance
  have hsurjφ : Function.Surjective (c.pt.homologyπ ≫ φ) :=
    ModuleCat.surjective_of_isLimit (β := β) h₂ l hφ (fun j ↦ hsurj _) fun j ↦
      finite_ker_of_exact (f := (α.app j).hom) (hex _)
  -- So the homology of the limit and the limit of the homology are the same quotient of the cycles.
  have : IsIso φ := by
    rw [ConcreteCategory.isIso_iff_bijective, Function.Bijective, injective_iff_map_eq_zero]
    refine ⟨fun y hy ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := hsurj _ y
      exact (hex _ x).2 ((hexφ x).1 hy)
    · obtain ⟨x, hx⟩ := hsurjφ z
      exact ⟨c.pt.homologyπ x, hx⟩
  exact ⟨IsLimit.ofPointIso l⟩

/-- Limits of cofiltered systems of short exact sequences of modules are short exact if the first
terms are finite sets. -/
theorem shortExact_pt_of_isLimit_of_finite [IsCofilteredOrEmpty J] {c : Cone F} (hc : IsLimit c)
    (hF : ∀ j, (F.obj j).ShortExact) (hfin : ∀ j, Finite (F.obj j).X₁) : c.pt.ShortExact := by
  have := ModuleCat.hasLimitsOfShape.{t, v, w} (R := R) (J := J)
  have h₁ := isLimitOfPreserves π₁ hc
  have h₂ := isLimitOfPreserves π₂ hc
  have h₃ := isLimitOfPreserves π₃ hc
  let α : F ⋙ π₁ ⟶ F ⋙ π₂ := Functor.whiskerLeft F π₁Toπ₂
  let β : F ⋙ π₂ ⟶ F ⋙ π₃ := Functor.whiskerLeft F π₂Toπ₃
  have hf (j : J) : c.pt.f ≫ (c.π.app j).τ₂ = (c.π.app j).τ₁ ≫ (F.obj j).f :=
    (c.π.app j).comm₁₂.symm
  have hg (j : J) : c.pt.g ≫ (c.π.app j).τ₃ = (c.π.app j).τ₂ ≫ (F.obj j).g :=
    (c.π.app j).comm₂₃.symm
  have hex (j : J) : Function.Exact (F.obj j).f (F.obj j).g :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hF j).exact
  have (j : J) : Finite ((F ⋙ π₁).obj j) := hfin j
  refine .mk' ?_ ?_ ?_
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 <|
      ModuleCat.exact_of_isLimit (α := α) (β := β) h₁ h₂ h₃ hf hg hex fun j ↦ inferInstance
  · refine ⟨fun u v huv ↦ h₁.hom_ext fun j ↦ ?_⟩
    have := (hF j).mono_f
    refine (cancel_mono (F.obj j).f).1 ?_
    simp only [Functor.mapCone_π_app, π₁_map, Category.assoc]
    rw [← hf, reassoc_of% huv]
  · exact (ModuleCat.epi_iff_surjective _).2 <|
      ModuleCat.surjective_of_isLimit (β := β) h₂ h₃ hg (fun j ↦ (hF j).moduleCat_surjective_g)
        fun j ↦ finite_ker_of_exact (f := (α.app j).hom) (hex j)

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
