/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.AlmostCRep
public import TauCeti.RepresentationTheory.Continuous.BanachRep.Exact
public import TauCeti.RepresentationTheory.Continuous.BanachRep.Extension

/-!
# Almost-split extensions of almost `ℂ_p`-representations

Given presentations of the two ends of an almost-split extension, the middle term has a
presentation whose dimension and signed height are the sums of the corresponding integers.
In particular the middle term is an almost `ℂ_p`-representation. These statements concern
the given presentations and use no independence theorem for dimension or height.

## References

* J.-M. Fontaine, *Presque C_p-représentations*, Documenta Mathematica, Extra Volume Kato
  (2003), §1.4, Théorème D(i) and §5.2.
-/

public section

open CategoryTheory

namespace TauCeti

open BanachRep

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {m n : ℕ}
  {S : ShortComplex (BanachRep.{0} ℚ_[p] (PadicAlgCl p ≃ₐ[K] PadicAlgCl p))}

/-- An almost-split extension admits a presentation of dimension and height the sums of
those of the given presentations of its ends. -/
theorem exists_almostIso_padicComplexPow_of_isAlmostSplit (hS : exactStructure.Conflation S)
    (hs : IsAlmostSplit S.g) (a : AlmostIso S.X₁ (padicComplexPow p K m))
    (b : AlmostIso S.X₃ (padicComplexPow p K n)) :
    ∃ e : AlmostIso S.X₂ (padicComplexPow p K (m + n)), e.height = a.height + b.height := by
  obtain ⟨hi, -, hex⟩ := (exactStructure_conflation_iff S).mp hS
  obtain ⟨e, he⟩ := hs.exists_almostIso_prod hi hex
  exact ⟨(e.trans (a.prod b)).trans (.ofIso (padicComplexPowAddIso p K m n).symm), by simp [he]⟩

/-- **Fontaine's almost-split extension criterion, sufficient direction.** An almost-split
extension of almost `ℂ_p`-representations is an almost `ℂ_p`-representation. -/
theorem isAlmostCRep_of_isAlmostSplit (hS : exactStructure.Conflation S)
    (hs : IsAlmostSplit S.g) (h₁ : IsAlmostCRep p K S.X₁) (h₃ : IsAlmostCRep p K S.X₃) :
    IsAlmostCRep p K S.X₂ := by
  obtain ⟨hi, -, hex⟩ := (exactStructure_conflation_iff S).mp hS
  obtain ⟨e, -⟩ := hs.exists_almostIso_prod hi hex
  exact (h₁.prod h₃).of_almostIso e

end TauCeti
