/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Charted
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Fppf

import TauCeti.AlgebraicGeometry.Limits.Coproduct.KernelPair

/-!
# Galois coverings of schemes

A morphism of schemes `c : W ⟶ Z`, with a finite group `Δ` acting on `W` by automorphisms
through `a : Δ →* Aut W`, is a *Galois covering* if every element of `Δ` acts over `Z`, `c` is
surjective, and on points with values in fields of characteristic zero, two points with the same
image under `c` differ by a unique element of `Δ`. This is a pointwise condition, made for
coverings whose geometry is only controlled through such points; it does not ask `c` to be finite
or etale.

## Main definitions and results

* `TauCeti.SchemeAction.IsGaloisCovering`: Galois coverings with a finite group.
* `TauCeti.SchemeAction.IsGaloisCovering.eq_one_of_comp_eq`: the action is free on points with
  values in fields of characteristic zero.
* `TauCeti.SchemeAction.IsGaloisCovering.of_isIso`: an isomorphism is a Galois covering with a
  trivial group.
* `TauCeti.SchemeAction.isGaloisCovering_of_isPullback_sigmaDesc`: a surjective morphism with
  the pullback square of a constant-group torsor is a Galois covering.
* `TauCeti.SchemeAction.isGaloisCovering_projection_of_free`: the quotient projection of a free
  action of a finite group is a Galois covering.
* `TauCeti.SchemeAction.IsGaloisCovering.existsUnique_pointsAlong_map_app_eq`: for a Galois
  covering of schemes over `R`, two points along `f : R → k`, `k` a field of characteristic zero,
  with the same image differ by a unique element of the group.

## Attribution

Adapted from `New.Variety.IsGaloisCovering` in `grh-lean` (commit 72fead1), file
`grh/src/Lib/Cohomology/Etale/Basic.lean`,
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/Basic.lean;
Apache 2.0, Copyright 2026 Anthropic, PBC. There the covering is a morphism of schemes over a base
`Spec R` and the group acts through endomorphisms over the base; here it is a morphism of schemes,
the group acts through automorphisms (`Aut W`), and the test fields live in the universe of the
schemes.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.InvariantQuotient

universe u v

namespace TauCeti.SchemeAction

variable {W Z : Scheme.{u}} (c : W ⟶ Z) {Δ : Type v} [Group Δ] (a : Δ →* Aut W)

/-- `c : W ⟶ Z` is a Galois covering with the finite group `Δ`, which acts on `W` by
automorphisms through `a`: every automorphism `a δ` lies over `Z`, `c` is surjective, and two
points of `W` with values in a field of characteristic zero and with the same image under `c`
differ by a unique element of `Δ`. -/
structure IsGaloisCovering [Finite Δ] : Prop where
  /-- Every `δ ∈ Δ` acts over `Z`: the automorphism `a δ` followed by `c` is `c`. -/
  comp_eq (δ : Δ) : (a δ).asIso.hom ≫ c = c
  /-- The morphism `c` is surjective. -/
  surjective : Surjective c
  /-- Two points with values in a field of characteristic zero with the same image under `c`
  differ by a unique element of `Δ`. -/
  existsUnique_comp_eq_of_comp_eq (k : Type u) [Field k] [CharZero k]
    (x y : Spec (CommRingCat.of k) ⟶ W) : x ≫ c = y ≫ c → ∃! δ : Δ, x ≫ (a δ).asIso.hom = y

namespace IsGaloisCovering

attribute [reassoc (attr := simp)] comp_eq

variable {c a} [Finite Δ]

/-- The action of `Δ` is free on points with values in fields of characteristic zero: an element
fixing such a point is the identity. -/
theorem eq_one_of_comp_eq (h : IsGaloisCovering c a) {k : Type u} [Field k] [CharZero k]
    {x : Spec (CommRingCat.of k) ⟶ W} {δ : Δ} (hδ : x ≫ (a δ).asIso.hom = x) : δ = 1 :=
  (h.existsUnique_comp_eq_of_comp_eq k x x rfl).unique hδ (by simp)

/-- An isomorphism is a Galois covering with a trivial group. -/
theorem of_isIso [IsIso c] [Subsingleton Δ] : IsGaloisCovering c a where
  comp_eq δ := by simp [Subsingleton.elim δ 1]
  surjective := inferInstance
  existsUnique_comp_eq_of_comp_eq k _ _ x y hxy :=
    ⟨1, by simpa using (cancel_mono c).1 hxy, fun δ _ ↦ Subsingleton.elim δ 1⟩

end IsGaloisCovering

/-- A surjective morphism whose kernel pair is the coproduct of the graphs of a finite group
action is a Galois covering. In particular this applies to a finite étale torsor under a
constant group. -/
theorem isGaloisCovering_of_isPullback_sigmaDesc {c : W ⟶ Z} {a : Δ →* Aut W}
    [Finite Δ] [Surjective c]
    (h : IsPullback (Sigma.desc fun _ : Δ ↦ 𝟙 W)
      (Sigma.desc fun δ : Δ ↦ (a δ).asIso.hom) c c) : IsGaloisCovering c a where
  comp_eq δ := by
    simpa [Category.assoc] using
      congrArg (fun m ↦ Sigma.ι (fun _ : Δ ↦ W) δ ≫ m) h.w.symm
  surjective := inferInstance
  existsUnique_comp_eq_of_comp_eq k _ _ x y hxy :=
    h.existsUnique_index_comp_eq_of_sigmaDesc hxy

variable {X : Scheme.{u}} {G : Type v} [Group G] [Finite G] {σ : G →* Aut X}

/-- **The quotient projection of a free action is a Galois covering.** If a finite group acts on
`X` by automorphisms, with an invariant affine cover by opens on which the action is free (every
`g ≠ 1` generates the unit ideal by the differences `g • f - f`), then the quotient projection
`X ⟶ X/G` is a Galois covering with the group `G`. -/
theorem isGaloisCovering_projection_of_free (hσ : HasInvariantAffineCover σ)
    (hG : ∀ x : X, ∃ U : InvariantAffineOpens σ, x ∈ U.val ∧
      letI := Scheme.sectionsMulSemiringAction σ U.property.2
      ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun f : Γ(X, U.val) ↦ g • f - f) = ⊤) :
    IsGaloisCovering (projection σ hσ) σ :=
  isGaloisCovering_of_isPullback_sigmaDesc (isPullback_projection_of_free hσ hG)

end TauCeti.SchemeAction

namespace TauCeti

/-- **Points of a Galois covering.** Let `c : W ⟶ Z` be a morphism of schemes over `R` that is a
Galois covering with the group `Δ` acting through `a`. Two points of `W` along `f : R → k`, for a
field `k` of characteristic zero, with the same image under `c` differ by a unique `δ ∈ Δ`. -/
theorem SchemeAction.IsGaloisCovering.existsUnique_pointsAlong_map_app_eq {R k : Type u}
    [CommRing R] [Field k] [CharZero k] (f : R →+* k) {W Z : Over (Spec (CommRingCat.of R))}
    {c : W ⟶ Z} {Δ : Type*} [Group Δ] [Finite Δ] {a : Δ →* Aut W}
    (hc : SchemeAction.IsGaloisCovering c.left (((Over.forget _).mapAut W).comp a))
    {x y : (f.pointsAlong.obj W).obj (.of k k)}
    (h : (f.pointsAlong.map c).app _ x = (f.pointsAlong.map c).app _ y) :
    ∃! δ : Δ, (f.pointsAlong.map (a δ).asIso.hom).app _ x = y := by
  let _ := f.toAlgebra
  -- a point along `f` is a morphism from `Spec k` over `Spec R`
  let x' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R k))) ⟶ W := x
  let y' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R k))) ⟶ W := y
  rw [RingHom.pointsAlong_map_app_apply, RingHom.pointsAlong_map_app_apply] at h
  simp only [RingHom.pointsAlong_map_app_apply]
  obtain ⟨δ, hδ, hδ'⟩ := hc.existsUnique_comp_eq_of_comp_eq k x'.left y'.left
    (congrArg Over.Hom.left h)
  exact ⟨δ, Over.OverMorphism.ext hδ, fun ε hε ↦ hδ' ε (congrArg Over.Hom.left hε)⟩

end TauCeti
