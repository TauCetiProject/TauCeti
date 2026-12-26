/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Cup.Excisive
public import TauCeti.AlgebraicTopology.Singular.Fibration.Excision

/-!
# Relative cup products with local coefficients over subcomplexes of the base of a Serre fibration

Let `p : E ⟶ B` be a Serre fibration and `A₁`, `A₂` subcomplexes of a relative CW complex
`C ⊆ B`. The preimages `p⁻¹(A₁)` and `p⁻¹(A₂)` are in general not open in their union, but they form
an excisive couple for twisted chains with coefficients in every local system
(`TauCeti.TopCat.quasiIso_smallTwistedChainComplexι_preimage_sup`). This file gives the
corresponding statements for cochains with values in a local system.

* Restricting the cochains of `p⁻¹(A₁ ∪ A₂)` with values in a local system to the pairs of a cochain
  on `p⁻¹(A₁)` and a cochain on `p⁻¹(A₂)` agreeing on `p⁻¹(A₁ ∩ A₂)` is a quasi-isomorphism
  (`TauCeti.TopCat.quasiIso_cochainComplexToSmall_preimage_sup`).
* For a local system `L` on `E`, the inclusion of the cochains of `E` relative to
  `p⁻¹(A₁) ∪ p⁻¹(A₂)` into the cochains of `E` vanishing on the singular simplices of `p⁻¹(A₁)` and
  on those of `p⁻¹(A₂)` is a quasi-isomorphism
  (`TauCeti.TopCat.quasiIso_directCochainComplexToSmallRelative_preimage_sup`).

The second statement is the hypothesis of the relative cup product
`TauCeti.LocalCoefficientSystem.directRelativeCup`, which therefore gives, for a pairing
`L ⊗ K ⟶ N` of local systems on `E`, the products

`Hⁱ(E, p⁻¹(A₁); L) × Hʲ(E, p⁻¹(A₂); K) ⟶ Hⁿ(E, p⁻¹(A₁) ∪ p⁻¹(A₂); N)`, `i + j = n`.

No condition is placed on the fibres of the local systems, and `C` may have infinitely many cells in
every dimension. The statements with constant coefficients are in
`TauCeti.AlgebraicTopology.Cohomology.Fibration.Excision`.

Two consequences on absolute cohomology:

* the cup product of a class of `Hⁱ(E; L)` coming from `Hⁱ(E, p⁻¹(A₁); L)` and a class of
  `Hʲ(E; K)` coming from `Hʲ(E, p⁻¹(A₂); K)` comes from `Hⁿ(E, p⁻¹(A₁) ∪ p⁻¹(A₂); N)`
  (`TauCeti.TopCat.cup_mem_range_directCohomologyπ_preimage_sup`);
* if `A₁` and `A₂` cover `B`, the cup product of a class restricting to `0` on `p⁻¹(A₁)` and a class
  restricting to `0` on `p⁻¹(A₂)` is `0`
  (`TauCeti.TopCat.cup_eq_zero_of_preimage_union_eq_univ`).

## Main results

* `TauCeti.TopCat.quasiIso_cochainComplexToSmall_preimage_sup`: the preimages of two subcomplexes
  under a Serre fibration are an excisive couple for cochains with values in a local system on the
  part of the total space over their union.
* `TauCeti.TopCat.quasiIso_directCochainComplexToSmallRelative_preimage_sup`: the same for cochains
  of the total space relative to the two preimages.
* `TauCeti.TopCat.cup_mem_range_directCohomologyπ_preimage_sup`: cup products of classes vanishing
  on the two preimages come from the cohomology relative to their union.
* `TauCeti.TopCat.cup_eq_zero_of_preimage_union_eq_univ`: they are zero when the two subcomplexes
  cover the base.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw-Hill, 1966, Chapter 4, Section 6, excisive couples,
  and Chapter 5, Section 6, the relative cup product of an excisive couple.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, relative cup products, and Section 3.H, local coefficients.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 5, the multiplicative structure of the Serre spectral sequence.
-/

public section

open CategoryTheory MonoidalCategory Topology Topology.RelCWComplex
open TauCeti.LocalCoefficientSystem

universe u

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] {C D : Set B} [RelCWComplex C D]

/-- **Preimages of two subcomplexes form an excisive couple for cochains with values in a local
system.** Let `p : E ⟶ B` be a Serre fibration and `A₁`, `A₂` subcomplexes of a relative CW complex
`C ⊆ B`. For every local coefficient system `L` on the part `p⁻¹(A₁ ∪ A₂)` of `E` over their union,
restricting the cochains of `p⁻¹(A₁ ∪ A₂)` with values in `L` to the cochains subordinate to
`p⁻¹(A₁)` and `p⁻¹(A₂)` is a quasi-isomorphism. -/
theorem quasiIso_cochainComplexToSmall_preimage_sup (hp : serreFibrations p)
    (A₁ A₂ : Subcomplex C) {R : Type u} [Ring R]
    (L : LocalCoefficientSystem.{u, u, u} R
      (_root_.TopCat.of (p ⁻¹' (A₁ ⊔ A₂ : Subcomplex C)))) :
    QuasiIso (cochainComplexToSmall L (Subtype.val ⁻¹' (p ⁻¹' A₁)) (Subtype.val ⁻¹' (p ⁻¹' A₂))) :=
  quasiIso_cochainComplexToSmall_of_quasiIso.{u, u, u} L fun _ ↦
    quasiIso_smallTwistedChainComplexι_preimage_sup hp A₁ A₂ _

/-- **Preimages of two subcomplexes form an excisive couple for relative cochains with values in a
local system.** Let `p : E ⟶ B` be a Serre fibration and `A₁`, `A₂` subcomplexes of a relative CW
complex `C ⊆ B`. For every local coefficient system `L` on `E`, the inclusion of the cochains of
`E` relative to `p⁻¹(A₁) ∪ p⁻¹(A₂)` with values in `L` into the cochains of `E` vanishing on the
singular simplices of `p⁻¹(A₁)` and on those of `p⁻¹(A₂)` is a quasi-isomorphism. This is the
hypothesis of the relative cup product `TauCeti.LocalCoefficientSystem.directRelativeCup` for the
couple `p⁻¹(A₁)`, `p⁻¹(A₂)`. -/
theorem quasiIso_directCochainComplexToSmallRelative_preimage_sup (hp : serreFibrations p)
    (A₁ A₂ : Subcomplex C) {R : Type u} [Ring R] (L : LocalCoefficientSystem.{u, u, u} R E) :
    QuasiIso (directCochainComplexToSmallRelative.{u, u, u} L (p ⁻¹' A₁) (p ⁻¹' A₂)) := by
  refine quasiIso_directCochainComplexToSmallRelative_of_quasiIso.{u, u, u} L _ _ ?_
  have h := quasiIso_cochainComplexToSmall_preimage_sup hp A₁ A₂ (R := R)
  rw [Subcomplex.coe_sup, Set.preimage_union] at h
  exact h _

section Cup

variable {R : Type u} [CommRing R] {L K N : LocalCoefficientSystem.{u, u, u} R E} (μ : L ⊗ K ⟶ N)

/-- **Cup products of classes vanishing on the preimages of two subcomplexes.** Let `p : E ⟶ B` be a
Serre fibration and `A₁`, `A₂` subcomplexes of a relative CW complex `C ⊆ B`. If `α ∈ Hⁱ(E; L)`
comes from `Hⁱ(E, p⁻¹(A₁); L)` and `β ∈ Hʲ(E; K)` comes from `Hʲ(E, p⁻¹(A₂); K)`, then their cup
product comes from `Hⁿ(E, p⁻¹(A₁) ∪ p⁻¹(A₂); N)`: it is the image of their relative cup product
`TauCeti.LocalCoefficientSystem.directRelativeCup`. -/
theorem cup_mem_range_directCohomologyπ_preimage_sup (hp : serreFibrations p)
    (A₁ A₂ : Subcomplex C) {i j n : ℕ} (h : i + j = n) {α : L.cohomology i} {β : K.cohomology j}
    (hα : α ∈ Set.range ((TopPair.ofSubset (p ⁻¹' A₁)).directCohomologyπ L i).hom)
    (hβ : β ∈ Set.range ((TopPair.ofSubset (p ⁻¹' A₂)).directCohomologyπ K j).hom) :
    cup μ i j n h α β ∈
      Set.range ((TopPair.ofSubset (p ⁻¹' A₁ ∪ p ⁻¹' A₂)).directCohomologyπ N n).hom :=
  cup_mem_range_directCohomologyπ.{u, u} μ
    (quasiIso_directCochainComplexToSmallRelative_preimage_sup hp A₁ A₂ N) h hα hβ

/-- **Cup products of classes vanishing over a cover by two subcomplexes are zero.** Let
`p : E ⟶ B` be a Serre fibration and `A₁`, `A₂` subcomplexes of a relative CW complex `C ⊆ B`
which cover `B`. If `α ∈ Hⁱ(E; L)` restricts to `0` on `p⁻¹(A₁)` and `β ∈ Hʲ(E; K)` restricts to
`0` on `p⁻¹(A₂)`, then `α ⌣ β = 0`. -/
theorem cup_eq_zero_of_preimage_union_eq_univ (hp : serreFibrations p) {A₁ A₂ : Subcomplex C}
    (hA : (A₁ : Set B) ∪ A₂ = Set.univ) {i j n : ℕ} (h : i + j = n) {α : L.cohomology i}
    {β : K.cohomology j}
    (hα : (cohomologyPullback
      (_root_.TopCat.ofHom (ContinuousMap.subtypeVal (p ⁻¹' A₁))) L i).hom α = 0)
    (hβ : (cohomologyPullback
      (_root_.TopCat.ofHom (ContinuousMap.subtypeVal (p ⁻¹' A₂))) K j).hom β = 0) :
    cup μ i j n h α β = 0 :=
  cup_eq_zero_of_union_eq_univ_of_quasiIso.{u, u} μ
    (quasiIso_directCochainComplexToSmallRelative_preimage_sup hp A₁ A₂ N)
    (by rw [← Set.preimage_union, hA, Set.preimage_univ]) h hα hβ

end Cup

end TauCeti.TopCat
