/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.ClassFormation
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Triple

/-!
# The Tate–Nakayama triple of a layer of a class formation

Let `L` be a finite normal layer of a class formation, with Galois group `Γ`, coefficient module
`C` and fundamental class `u ∈ H²(Γ, C)`. Then `(ℤ, C, u)` is a Tate–Nakayama triple for `Γ`
(`TauCeti.ClassFieldTheory.ClassFormation.isTateNakayamaTriple`). For the formation of a local field
this is the triple `(ℤ, K^×, α(K/F))` of Kottwitz, and for the idele classes of a number field it
is Tate's triple `(X₁, A₁, α₁)`.

## References

* R. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728, §5.1 and §6.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Rep

namespace TauCeti.ClassFieldTheory.ClassFormation

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F : Formation G}

/-- **The fundamental class of a layer gives a Tate–Nakayama triple** `(ℤ, C, u)`, where `C` is the
coefficient module of the layer and `u` is viewed in `H²(Γ, Hom(ℤ, C))` through
`C ≅ Hom(ℤ, C)`. -/
theorem isTateNakayamaTriple (cf : ClassFormation F) (L : NormalLayer G) :
    TateCohomology.IsTateNakayamaTriple (Rep.trivial ℤ L.Gal ℤ) (L.rep F)
      (groupCohomology.map (MonoidHom.id L.Gal) (MonoidalClosed.unitIsoSelf (X := L.rep F)).inv 2
        (cf.fundamentalClass L)) := by
  refine TateCohomology.isTateNakayamaTriple_trivial (L.rep F) (cf.fundamentalClass L)
    (fun _ _ H _ ↦ ?_) ?_ (fun _ _ H _ ↦ ?_)
  · rw [← L.range_galHom_subgroupRestriction H]
    have := cf.h1_subgroupLayer L H
    exact (ModuleCat.isZero_of_subsingleton _).of_iso
      ((L.subgroupRestriction H).cohomologyRangeIso F 1).symm
  · rw [cf.addOrderOf_fundamentalClass, L.degree_eq_natCard_gal]
  · rw [← L.range_galHom_subgroupRestriction H]
    refine (Nat.card_congr
      ((L.subgroupRestriction H).cohomologyRangeIso F 2).toLinearEquiv.toEquiv.symm).trans ?_
    rw [L.range_galHom_subgroupRestriction H]
    exact cf.card_H2_subgroupLayer L H

end TauCeti.ClassFieldTheory.ClassFormation
