/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import TauCeti.Algebra.Homology.TotalComplex.ShortExact

/-!
# Short exact sequences of flag totals

A short exact sequence of interval diagrams on a finite poset induces a short exact sequence
of flag complexes and hence of flag totals. This lets one pass from the boundary sequence on
each interval of an implicit atlas to a sequence of virtual complexes.

We use the description of the flag complex by coproducts in
`TauCeti.IntervalDiagram.isColimitFlagComplexCofan` and Mathlib's exact colimit API.
The second coproduct, over the bidegrees of a fixed total degree, is handled by
`HomologicalComplex₂.totalShortComplex_shortExact_of_hasExactColimitsOfShape`.
-/

public section

open CategoryTheory Limits Opposite Finset

universe w v u

namespace TauCeti.IntervalDiagram

variable {S : Type w} [PartialOrder S]

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]

instance : (flagComplexFunctor S C).PreservesZeroMorphisms where
  map_zero _ _ := flagComplexMap_zero

/-- The map on flag totals is the total map of the induced morphism of flag bicomplexes. -/
theorem totalMap_eq [HasFiniteCoproducts C] {A B : IntervalDiagram S (ChainComplex C ℕ)}
    (f : A ⟶ B) :
    totalMap f = HomologicalComplex₂.total.map (flagComplexMap f) (.down ℕ) := by
  ext n : 1
  exact HomologicalComplex₂.total.hom_ext _ fun p q h ↦
    (ιTotal_totalMap f p q n h).trans (HomologicalComplex₂.ιTotal_map _ _ _ _ _ _ _ _).symm

end Preadditive

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [Finite S]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- On a finite poset the flag complex preserves short exact sequences. In degree `p` the
sequence is the finite coproduct of the interval sequences over flags of length `p`. -/
theorem shortExact_map_flagComplexFunctor {D : ShortComplex (IntervalDiagram S C)}
    (hD : D.ShortExact) : (D.map (flagComplexFunctor S C)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p ↦ ?_
  let F := {s : Finset (LinearExtension S) // IsFlag s ∧ #s = p + 1}
  let i (s : F) := op (flagInterval s.property.1)
  let T : ShortComplex (Discrete F ⥤ C) :=
    ShortComplex.mk (X₁ := Discrete.functor fun s ↦ D.X₁.obj (i s))
      (X₂ := Discrete.functor fun s ↦ D.X₂.obj (i s))
      (X₃ := Discrete.functor fun s ↦ D.X₃.obj (i s))
      (Discrete.natTrans fun s ↦ D.f.app (i s.as))
      (Discrete.natTrans fun s ↦ D.g.app (i s.as))
      (by ext s; exact NatTrans.congr_app D.zero (i s.as))
  have hT : T.ShortExact := ShortComplex.shortExact_of_forall_evaluation T fun s ↦
    hD.map_of_exact ((evaluation _ C).obj (i s.as))
  have : Fintype (LinearExtension S) := Fintype.ofFinite _
  have := hT.mono_f
  have (j : Discrete F) : Epi (T.g.app j) :=
    (hT.map_of_exact ((evaluation _ C).obj j)).epi_g
  let c₁ := D.X₁.isColimitFlagComplexCofan p
  let c₂ := D.X₂.isColimitFlagComplexCofan p
  let c₃ := D.X₃.isColimitFlagComplexCofan p
  have hf := fun s : Discrete F ↦ flagComplexι_flagComplexMap_f D.f
    s.as.property.1 s.as.property.2
  have hg := fun s : Discrete F ↦ flagComplexι_flagComplexMap_f D.g
    s.as.property.1 s.as.property.2
  exact ShortComplex.ShortExact.mk'
    (colim.exact_mapShortComplex hT.exact c₁ c₂ c₃ ((flagComplexMap D.f).f p)
      ((flagComplexMap D.g).f p) hf hg)
    (colim.map_mono' T.f c₁ c₂ ((flagComplexMap D.f).f p) hf)
    (colim.map_epi' T.g
      (Cofan.mk _ fun s : F ↦ D.X₂.flagComplexι s.property.1 s.property.2) c₃
      ((flagComplexMap D.g).f p) hg)

/-- **Flag totals preserve short exact sequences** of interval diagrams of chain complexes
on a finite poset. No splitting of the interval sequences is required. -/
theorem shortExact_map_totalFunctor {D : ShortComplex (IntervalDiagram S (ChainComplex C ℕ))}
    (hD : D.ShortExact) : (D.map (totalFunctor S C)).ShortExact := by
  have h := shortExact_map_flagComplexFunctor hD
  have (n : ℕ) : Finite (ComplexShape.π (.down ℕ) (.down ℕ) (.down ℕ) ⁻¹' {n}) :=
    inferInstanceAs (Finite ((fun i : ℕ × ℕ ↦ i.1 + i.2) ⁻¹' {n}))
  refine ShortComplex.shortExact_of_iso ?_
    (HomologicalComplex₂.totalShortComplex_shortExact_of_hasExactColimitsOfShape
      (.down ℕ) (D.map (flagComplexFunctor S (ChainComplex C ℕ))) fun p q ↦ ?_)
  · refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
    · exact (Category.id_comp _).trans ((totalMap_eq D.f).trans (Category.comp_id _).symm)
    · exact (Category.id_comp _).trans ((totalMap_eq D.g).trans (Category.comp_id _).symm)
  exact (h.map_of_exact (HomologicalComplex.eval _ _ p)).map_of_exact
    (HomologicalComplex.eval _ _ q)

end TauCeti.IntervalDiagram
