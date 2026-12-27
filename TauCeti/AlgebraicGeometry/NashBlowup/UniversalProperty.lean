/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NashBlowup.Basic

/-!
# The universal property of the Nash blowup

Let `X` be a scheme locally of finite presentation over `Spec R`, with Nash blowup `ν : X* ⟶ X` in
dimension `d` and Nash cotangent bundle `ν^* Ω_{X/R} ⟶ L`. Let `h : Z ⟶ X` be a morphism for which
the inverse image of the smooth locus of dimension `d` is scheme-theoretically dense in `Z`; for
reduced `Z` it is enough that it is dense. A locally free quotient of rank `d` of `h^* Ω_{X/R}`
determines the lift `Z ⟶ X*` of `h` (`TauCeti.AlgebraicGeometry.nashBlowupLift`), along which `L`
pulls back to the given quotient. The lift is the only morphism `Z ⟶ X*` over `X`, and the locally
free quotient of rank `d` of `h^* Ω_{X/R}` is unique up to a unique isomorphism. This is the
universal property of the Nash modification of `Ω_{X/R}`.

For `X` pure of dimension `d` over a field `k`, the smooth locus of dimension `d` is the smooth
locus `X_sm`, and for reduced `Z` the condition holds if `h⁻¹(X_sm)` is dense
(`TauCeti.AlgebraicGeometry.isSchemeTheoreticallyDominant_preimage_smoothLocusOfDim_ι`). It cannot
be dropped: a morphism from
`Spec k` to a singular point `x` is defined for every `X`, but `Ω_{X/k} ⊗ k` has many quotients of
dimension `d`, and usually only some of them are fibres of `L` at points over `x`.

Over a reduced ring `R`, a surjective `p : X₁ ⟶ X` with such a quotient is the Nash blowup exactly
when the morphism from `X₁` to the Grassmannian of rank-`d` quotients of `Ω_{X/R}` is a closed
immersion. The blowup of the
affine plane at a point, with the pullback of `Ω` as quotient, is projective and birational over
the plane but does not satisfy this.

## Main definitions

* `TauCeti.AlgebraicGeometry.nashBlowupLift`: the lift to the Nash blowup defined by a locally free
  quotient of rank `d` of the pulled-back differentials. It is an abbreviation for
  `AlgebraicGeometry.Scheme.Modules.nashModificationLift`, whose lemmas apply to it.

## Main results

* `TauCeti.AlgebraicGeometry.isIso_nashBlowupLift_iff`: the lift is an isomorphism exactly when the
  classifying morphism to the Grassmannian is a closed immersion.
* `TauCeti.AlgebraicGeometry.isIso_nashBlowupLift_of_existsUnique`: the universal property
  characterizes the Nash blowup with its Nash cotangent bundle, up to a unique isomorphism over `X`.
* `TauCeti.AlgebraicGeometry.existsUnique_comp_nashBlowupHom_eq`: the universal property.
* `existsUnique_iso_comp_eq_of_isSchemeTheoreticallyDominant_preimage_smoothLocusOfDim`: uniqueness
  of the quotient.
* `TauCeti.AlgebraicGeometry.isSchemeTheoreticallyDominant_preimage_smoothLocusOfDim_ι`: the density
  hypothesis, for `X` pure of dimension `d` over a field and reduced `Z`.

## References

* A. Nobile, *Notes on Nash modification*, arXiv:2404.09102, Section 2.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

section Ring

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [LocallyOfFinitePresentation (X ↘ Spec (.of R))] (d : ℕ)

section Lift

variable {Z : Scheme.{u}} (h : Z ⟶ X)
  [IsSchemeTheoreticallyDominant (h ⁻¹ᵁ smoothLocusOfDim R X d).ι] {Q : FiniteLocallyFreeSheaf Z}
  (q : (Scheme.Modules.pullback h).obj (X.relativeDifferentials R) ⟶ Q.obj) [Epi q]
  (hq : ∀ x, Q.rank x = d)

/-- **The lift to the Nash blowup.** For a morphism `h : Z ⟶ X` such that the inverse image of the
smooth locus of dimension `d` is scheme-theoretically dense in `Z`, the morphism `Z ⟶ X*` over `X`
defined by a locally free quotient of rank `d` of `h^* Ω_{X/R}`. -/
abbrev nashBlowupLift : Z ⟶ nashBlowup R X d :=
  Scheme.Modules.nashModificationLift (X.relativeDifferentials R) d (smoothLocusOfDim R X d)
    (isFiniteLocallyFree_pullback_relativeDifferentials R _)
    (rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d _) h q hq

/-- **When a scheme is the Nash blowup.** Over a reduced ring, for a surjective morphism
`h : Z ⟶ X` with a locally free quotient of rank `d` of `h^* Ω_{X/R}`, the lift `Z ⟶ X*` is an
isomorphism exactly when the morphism from `Z` to the Grassmannian of rank-`d` quotients of
`Ω_{X/R}` that classifies the quotient is a closed immersion. -/
theorem isIso_nashBlowupLift_iff [_root_.IsReduced R] [Surjective h] :
    IsIso (nashBlowupLift R d h q hq) ↔ IsClosedImmersion (q.grassmannianClassifyingHom hq) :=
  Scheme.Modules.isIso_nashModificationLift_iff _ _ _ _ _ h q hq

include hq

/-- **The universal property of the Nash blowup.** Let `h : Z ⟶ X` be a morphism such that the
inverse image of the smooth locus of dimension `d` is scheme-theoretically dense in `Z`. A locally
free quotient of rank `d` of `h^* Ω_{X/R}` determines a unique morphism `Z ⟶ X*` over `X` along
which the Nash cotangent bundle pulls back to the given quotient. For `X` pure of dimension `d` over
a field and reduced `Z` the hypothesis follows from density of the inverse image of the smooth locus
(`TauCeti.AlgebraicGeometry.isSchemeTheoreticallyDominant_preimage_smoothLocusOfDim_ι`). -/
theorem existsUnique_comp_nashBlowupHom_eq :
    ∃! l : Z ⟶ nashBlowup R X d, ∃ hl : l ≫ nashBlowupHom R X d = h,
      ∃ e : Q.obj ≅ (Scheme.Modules.pullback l).obj (nashCotangent R X d).obj,
        q ≫ e.hom = (Scheme.Modules.pullbackCongr hl.symm).hom.app _ ≫
          (Scheme.Modules.pullbackComp l (nashBlowupHom R X d)).inv.app _ ≫
          (Scheme.Modules.pullback l).map (nashCotangentπ R X d) :=
  Scheme.Modules.existsUnique_comp_nashModificationToBase_eq _ _ _ _ _ h q hq

/-- **Uniqueness of the quotient.** Let `h : Z ⟶ X` be a morphism such that the inverse image of the
smooth locus of dimension `d` is scheme-theoretically dense in `Z`. Two locally free quotients of
rank `d` of `h^* Ω_{X/R}` differ by a unique isomorphism. -/
theorem existsUnique_iso_comp_eq_of_isSchemeTheoreticallyDominant_preimage_smoothLocusOfDim
    {Q' : FiniteLocallyFreeSheaf Z}
    (q' : (Scheme.Modules.pullback h).obj (X.relativeDifferentials R) ⟶ Q'.obj) [Epi q']
    (hq' : ∀ x, Q'.rank x = d) : ∃! e : Q.obj ≅ Q'.obj, q ≫ e.hom = q' :=
  Scheme.Modules.existsUnique_iso_comp_eq_of_isSchemeTheoreticallyDominant_preimage _ _ _
    (isFiniteLocallyFree_pullback_relativeDifferentials R _)
    (rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d _) h q hq q' hq'

end Lift

/-- **The universal property characterizes the Nash blowup.** Let `X` be a scheme over a reduced
ring `R` and `X₁` a reduced scheme with a morphism `p : X₁ ⟶ X` for which the inverse image of the
smooth locus of dimension `d` of `X` is scheme-theoretically dense, and
`q₁ : p^* Ω_{X/R} ⟶ Q₁` a locally free quotient of rank `d`. If `(X₁, p, q₁)` has the universal
property of the Nash blowup, then the lift `X₁ ⟶ X*` is an isomorphism. It is the only morphism
over `X`. -/
theorem isIso_nashBlowupLift_of_existsUnique [_root_.IsReduced R] {X₁ : Scheme.{u}} [IsReduced X₁]
    (p : X₁ ⟶ X) [IsSchemeTheoreticallyDominant (p ⁻¹ᵁ smoothLocusOfDim R X d).ι]
    {Q₁ : FiniteLocallyFreeSheaf X₁}
    (q₁ : (Scheme.Modules.pullback p).obj (X.relativeDifferentials R) ⟶ Q₁.obj) [Epi q₁]
    (hq₁ : ∀ x, Q₁.rank x = d)
    (H : ∀ {Z : Scheme.{u}} [IsReduced Z] (g : Z ⟶ X),
      Dense (g ⁻¹ᵁ smoothLocusOfDim R X d : Set Z) → ∀ {Q : FiniteLocallyFreeSheaf Z}
        (q : (Scheme.Modules.pullback g).obj (X.relativeDifferentials R) ⟶ Q.obj) [Epi q],
        (∀ x, Q.rank x = d) → ∃! l : Z ⟶ X₁, ∃ hl : l ≫ p = g,
          ∃ e : Q.obj ≅ (Scheme.Modules.pullback l).obj Q₁.obj, q ≫ e.hom =
            (Scheme.Modules.pullbackCongr hl.symm).hom.app _ ≫
              (Scheme.Modules.pullbackComp l p).inv.app _ ≫ (Scheme.Modules.pullback l).map q₁) :
    IsIso (nashBlowupLift R d p q₁ hq₁) :=
  Scheme.Modules.isIso_nashModificationLift_of_existsUnique _ _ _ _ _ p q₁ hq₁ H

end Ring

section Field

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] {d : ℕ} (hd : IsPureDimensional d X)
  {Z : Scheme.{u}} [IsReduced Z] (h : Z ⟶ X)
  (hZ : Dense (h ⁻¹ᵁ (X ↘ Spec (.of k)).smoothLocus : Set Z))

include hd hZ in
/-- For `X` pure of dimension `d` over a field and a reduced scheme `Z` over `X` in which the
inverse image of the smooth locus is dense, that of the smooth locus of dimension `d` is
scheme-theoretically dense. This is the condition under which
`TauCeti.AlgebraicGeometry.nashBlowupLift` is defined and its universal property holds. -/
theorem isSchemeTheoreticallyDominant_preimage_smoothLocusOfDim_ι :
    IsSchemeTheoreticallyDominant (h ⁻¹ᵁ smoothLocusOfDim k X d).ι := by
  rw [smoothLocusOfDim_eq_smoothLocus hd]
  have := Opens.isDominant_ι hZ
  exact .of_isDominant _

end Field

end

end TauCeti.AlgebraicGeometry
