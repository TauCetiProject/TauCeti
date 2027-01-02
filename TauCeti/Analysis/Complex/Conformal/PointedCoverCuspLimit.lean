/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.PointedCoverFuchsian
public import TauCeti.Analysis.Complex.Fuchsian.Cusp.Finite

/-!
# Cusp-to-puncture limit interface

For a pointed cover `F` of a plane domain, a cusp of the deck group is expected to tend to a
puncture of the base as one goes out the cusp. This file records that limit as a predicate and
shows that, if every cusp has a puncture limit in a finite set and distinct cusp orbits have
distinct limits, then the deck group has finitely many cusp orbits.

The analytic existence of the limit is the remaining cusp-comparison input; the file isolates it
as a small interface.
-/

public noncomputable section

open Set Topology Filter
open _root_.UpperHalfPlane
open scoped OnePoint ContDiff Manifold MatrixGroups Pointwise

namespace TauCeti

namespace PointedCover

variable {Ω : Set ℂ} {a : ℂ} (F : PointedCover Ω a)

/-- The cusp represented by `D` tends to the puncture `s` of the Riemann sphere along its cusp
region. -/
def deckPSLSubgroupCuspTendsTo (D : (deckPSLSubgroup F).CuspDatum) (s : OnePoint ℂ) : Prop :=
  Tendsto
    (fun z : ℍ =>
      ((F.coverMap (UnitDiscHyperbolic.cayleyHomeomorph z) : ℂ) : OnePoint ℂ))
    (Filter.comap (fun z : ℍ => (D.scaling • z).im) Filter.atTop)
    (𝓝 s)

/-- The defining limit property of `deckPSLSubgroupCuspTendsTo`, exposed for downstream use. -/
theorem deckPSLSubgroup_cuspTendsTo_iff (D : (deckPSLSubgroup F).CuspDatum) (s : OnePoint ℂ) :
    deckPSLSubgroupCuspTendsTo F D s ↔
      Tendsto
        (fun z : ℍ =>
          ((F.coverMap (UnitDiscHyperbolic.cayleyHomeomorph z) : ℂ) : OnePoint ℂ))
        (Filter.comap (fun z : ℍ => (D.scaling • z).im) Filter.atTop)
        (𝓝 s) :=
  Iff.rfl

/-- Every cusp has a limit in the finite set `S` of Riemann-sphere punctures (possibly `∞`). -/
def HasCuspPunctureLimits (S : Set (OnePoint ℂ)) : Prop :=
  ∀ D : (deckPSLSubgroup F).CuspDatum, ∃ s ∈ S,
    deckPSLSubgroupCuspTendsTo F D s

/-- Distinct cusp orbits have distinct puncture limits on the Riemann sphere (possibly `∞`). -/
def CuspPunctureLimitSeparated : Prop :=
  ∀ D D' : (deckPSLSubgroup F).CuspDatum, ∀ s : OnePoint ℂ,
    deckPSLSubgroupCuspTendsTo F D s →
      deckPSLSubgroupCuspTendsTo F D' s →
        D.cuspOrbit = D'.cuspOrbit

/-- If every cusp has a puncture limit in a finite set `S` of points of the Riemann sphere and
limits separate cusp orbits, then the deck group has finitely many cusp orbits. -/
theorem finiteCuspOrbit_of_cuspPunctureLimits {S : Set (OnePoint ℂ)} (hS : S.Finite)
    (hlim : HasCuspPunctureLimits F S) (hsep : CuspPunctureLimitSeparated F) :
    Finite (deckPSLSubgroup F).CuspOrbit := by
  classical
  have hD : ∀ C : (deckPSLSubgroup F).CuspOrbit,
      ∃ D : (deckPSLSubgroup F).CuspDatum, D.cuspOrbit = C :=
    fun C => _root_.Subgroup.CuspDatum.cuspOrbit_surjective C
  let D : (deckPSLSubgroup F).CuspOrbit → (deckPSLSubgroup F).CuspDatum :=
    fun C => Classical.choose (hD C)
  have hDprop : ∀ C, (D C).cuspOrbit = C := fun C => Classical.choose_spec (hD C)
  let s : (deckPSLSubgroup F).CuspOrbit → S := fun C =>
    ⟨Classical.choose (hlim (D C)), (Classical.choose_spec (hlim (D C))).1⟩
  have hsprop : ∀ C, deckPSLSubgroupCuspTendsTo F (D C) ((s C : S) : OnePoint ℂ) := by
    intro C
    simpa using (Classical.choose_spec (hlim (D C))).2
  have hinj : Function.Injective s := by
    intro C₁ C₂ hEq
    have hc₁ := hsprop C₁
    rw [hEq] at hc₁
    have hsepEq := hsep (D C₁) (D C₂) ((s C₂ : S) : OnePoint ℂ) hc₁ (hsprop C₂)
    rw [hDprop C₁, hDprop C₂] at hsepEq
    exact hsepEq
  have : Finite S := hS
  exact Finite.of_injective s hinj

end PointedCover

end TauCeti
