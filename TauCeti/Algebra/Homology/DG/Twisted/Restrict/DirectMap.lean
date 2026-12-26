/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Restrict.Map

/-!
# Restricting direct maps of twisted complexes

Let `f : A → B` be a morphism of differential graded algebras, `m` a twisting cocycle over `A` on
generators `P`, `m₁` its image `f ∘ m`, and `ν` a continuation cocycle over `B` from `m₁` to a
twisting cocycle `mQ` on generators `Q`. For every DG right module `M` over `B`, `ν` induces the
direct map `f^* M ⊗ ⟨P⟩ → M ⊗ ⟨Q⟩` (`TauCeti.ContinuationCocycle.directHom`).

If `ν` never leaves the subcomplexes of sets `S ⊆ P` and `S' ⊆ Q` of generators, the direct map
restricts to them; if it never enters quotient complexes from outside, it descends to them. Both
are the direct maps of the restrictions of `ν`, through the restricted form
(`TauCeti.TwistingCocycle.map_restrict_eq`) of the equation `m.map f = m₁`, so no transport along
equalities of cocycles appears in their statements.

## Main results

* `TauCeti.ContinuationCocycle.ofRestrict_continuationHom_comp_directHom`,
  `TauCeti.ContinuationCocycle.directHom_comp_toRestrict_continuationHom`: the direct map commutes
  with the inclusions of subcomplexes and with the projections onto quotient complexes.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 9.
-/

public section

open CategoryTheory

namespace TauCeti

universe uR uA uB uM uP

variable {R : Type uR} {A : Type uA} {B : Type uB}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
  {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
  {P : Type uP} [Fintype P] {ind : P → ℤ}
  (f : DGAlgHom hA hB) {m : TwistingCocycle 𝒜 dA P ind} {m₁ : TwistingCocycle ℬ dB P ind}

namespace ContinuationCocycle

variable {Q : Type uP} [Fintype Q] {indQ : Q → ℤ} {mQ : TwistingCocycle ℬ dB Q indQ}
  (e : m.map f = m₁) (ν : ContinuationCocycle m₁ mQ) [DecidableEq P] [DecidableEq Q]

/-- **The direct map restricts to subcomplexes it never leaves.** If `m` and `m₁` never leave `S`,
`mQ` never leaves `S'`, and `ν x y = 0` for `x ∈ S` and `y ∉ S'`, then the inclusion of the
subcomplex of `S` followed by the direct map of `ν` is the direct map of the restriction of `ν`
followed by the inclusion of the subcomplex of `S'`. -/
@[reassoc]
theorem ofRestrict_continuationHom_comp_directHom (S : Set P) [DecidablePred (· ∈ S)]
    (hS : ∀ x y, x ∈ S → y ∉ S → m.m x y = 0) (hS₁ : ∀ x y, x ∈ S → y ∉ S → m₁.m x y = 0)
    (S' : Set Q) [DecidablePred (· ∈ S')] (hS' : ∀ x y, x ∈ S' → y ∉ S' → mQ.m x y = 0)
    (hν : ∀ x y, x ∈ S → y ∉ S' → ν.ν x y = 0) (M : DGRightModuleCat.{uR, uB, uM} hB) :
    (ofRestrict m hA.map_one_eq_zero S hS).continuationHom
          ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule ≫ ν.directHom f e M =
      (ν.restrictSubcomplex S hS₁ S' hS' hν).directHom f
          (TwistingCocycle.map_restrict_eq f e S _ _) M ≫
        (ofRestrict mQ hB.map_one_eq_zero S' hS').continuationHom M.isDGRightModule := by
  rw [directHom_def, directHom_def,
    ofRestrict_continuationHom_comp_twistedCochainComplexIsoOfMapEq_hom_assoc f e M S hS hS₁,
    ofRestrict_continuationHom_comp hB ν S hS₁ S' hS' hν, Category.assoc]

/-- **The direct map descends to quotient complexes it never enters from outside.** If `m` and `m₁`
never enter `T` from outside, `mQ` never enters `T'` from outside, and `ν x y = 0` for `x ∉ T` and
`y ∈ T'`, then the direct map of `ν` followed by the projection onto the quotient complex of `T'` is
the projection onto the quotient complex of `T` followed by the direct map of the restriction of
`ν`. -/
@[reassoc]
theorem directHom_comp_toRestrict_continuationHom (T : Set P) [DecidablePred (· ∈ T)]
    (hT : ∀ x y, x ∉ T → y ∈ T → m.m x y = 0) (hT₁ : ∀ x y, x ∉ T → y ∈ T → m₁.m x y = 0)
    (T' : Set Q) [DecidablePred (· ∈ T')] (hT' : ∀ x y, x ∉ T' → y ∈ T' → mQ.m x y = 0)
    (hν : ∀ x y, x ∉ T → y ∈ T' → ν.ν x y = 0) (M : DGRightModuleCat.{uR, uB, uM} hB) :
    ν.directHom f e M ≫
        (toRestrict mQ hB.map_one_eq_zero T' hT').continuationHom M.isDGRightModule =
      (toRestrict m hA.map_one_eq_zero T hT).continuationHom
          ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule ≫
        (ν.restrictQuotient T hT₁ T' hT' hν).directHom f
          (TwistingCocycle.map_restrict_eq f e T _ _) M := by
  rw [directHom_def, directHom_def,
    toRestrict_continuationHom_comp_twistedCochainComplexIsoOfMapEq_hom_assoc f e M T hT hT₁,
    toRestrict_continuationHom_comp hB ν _ T hT₁ T' hT' hν, Category.assoc]

end ContinuationCocycle

end TauCeti
