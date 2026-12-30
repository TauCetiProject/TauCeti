/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.AlmostSplit.Sequence
public import TauCeti.CategoryTheory.Exact.Injective

/-!
# Endpoints of almost split conflations

In an exact category, a right almost split deflation has nonprojective target
and a left almost split inflation has noninjective source. Each obstruction
holds independently of the other map in the conflation.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] {E : ExactStructure C}

namespace TauCeti

variable {X Y : C}

/-- The target of a right almost split deflation of `E` is nonprojective relative to `E`. -/
theorem IsRightAlmostSplit.not_isProjective {g : X ⟶ Y} (hg : IsRightAlmostSplit g)
    (h : E.IsDeflation g) : ¬ E.isProjective Y := by
  obtain ⟨_, _, _, hc⟩ := (E.isDeflation_iff g).mp h
  exact fun hp ↦ hg.not_isSplitEpi (E.splittingOfProjective hc hp).isSplitEpi_g

/-- The source of a left almost split inflation of `E` is noninjective relative to `E`. -/
theorem IsLeftAlmostSplit.not_isInjective {f : X ⟶ Y} (hf : IsLeftAlmostSplit f)
    (h : E.IsInflation f) : ¬ E.isInjective X := by
  obtain ⟨_, _, _, hc⟩ := (E.isInflation_iff f).mp h
  exact fun hi ↦ hf.not_isSplitMono (E.splittingOfInjective hc hi).isSplitMono_f

end TauCeti

namespace CategoryTheory.ShortComplex.IsAlmostSplit

variable {S : ShortComplex C}

/-- An almost split conflation of `E` starts at a noninjective object and ends at a
nonprojective object relative to `E`. -/
theorem not_isInjective_and_not_isProjective (hc : E.Conflation S) (hS : S.IsAlmostSplit) :
    ¬ E.isInjective S.X₁ ∧ ¬ E.isProjective S.X₃ :=
  ⟨hS.isLeftAlmostSplit_f.not_isInjective (E.isInflation_f hc),
    hS.isRightAlmostSplit_g.not_isProjective (E.isDeflation_g hc)⟩

end CategoryTheory.ShortComplex.IsAlmostSplit
