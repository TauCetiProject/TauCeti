/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup

/-!
# Isomorphisms of character groups induced by conjugation

Let `π` and `ρ` be the coordinate maps of homomorphisms `D(X) → G` and `D(Y) → G` from
diagonalizable groups to an affine group over a commutative semiring `R`. An isomorphism
`u : X ≃* Y` is *induced by conjugation* if there is a rational point `g` of `G` such that
conjugation by `g` carries `D(Y)` to `D(X)` through the isomorphism `D(Y) ≃ D(X)` dual to `u`. If
`D(X)` and `D(Y)` are two split maximal tori, these are the isomorphisms between their character
groups that respect the position of the tori in `G`. The definition and the lemmas on inverses and
composites do not use inverses of characters, so they are stated for commutative monoids `X` and
`Y`.

For `ρ = π` a closed immersion, over a base with connected spectrum, they form the Weyl group of
`D(X)` (`BialgHom.isConjugationEquiv_self_iff`). In general two of them differ by an element of the
Weyl group (`BialgHom.IsConjugationEquiv.symm_trans_mem_weylGroup`), and all of them match the
nontrivial adjoint weights (`BialgHom.IsConjugationEquiv.apply_mem_nontrivialAdjointWeights_iff`).

The predicate `BialgHom.ConjugatesBy` describes how one given point acts on one subgroup `D(X)`.
Here the point is existentially quantified, and there are two subgroups.

## Main definitions

* `BialgHom.IsConjugationEquiv`: an isomorphism of character groups is induced by conjugation.

## Main results

* `BialgHom.isConjugationEquiv_refl`, `BialgHom.IsConjugationEquiv.symm` and
  `BialgHom.IsConjugationEquiv.trans`: these isomorphisms form a groupoid.
* `BialgHom.IsConjugationEquiv.comp_right`: homomorphisms of affine groups preserve them.
* `BialgHom.exists_domCongrBialgEquiv_comp_eq`: over a base with connected spectrum, two
  parametrizations of one closed diagonalizable subgroup differ by an isomorphism of characters.
* `BialgHom.IsConjugationEquiv.exists_conjCocharacter_cocharacter_eq`: they match the cocharacters
  of the two subgroups up to conjugation in `G`.
* `BialgHom.exists_isConjugationEquiv`: they exist for conjugate closed diagonalizable
  subgroups over a base with connected spectrum.
* `BialgHom.isConjugationEquiv_self_iff`: for one subgroup they are the Weyl group.
* `BialgHom.IsConjugationEquiv.symm_trans_trans_mem_weylGroup_iff`: they match the Weyl groups.
* `BialgHom.symm_trans_trans_mem_weylGroup_iff_of_comp_eq`: an isomorphism of groups matches the
  Weyl groups of corresponding closed diagonalizable subgroups.
  `BialgHom.mem_weylGroup_comp_bialgEquiv_iff` is the case where the characters are the same.
* `BialgHom.IsConjugationEquiv.apply_mem_nontrivialAdjointWeights_iff`: they match the nontrivial
  adjoint weights.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.1.
-/

public section

open TauCeti WithConv

namespace BialgHom

section Groupoid

variable {R H X Y Z : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [CommMonoid X] [CommMonoid Y] [CommMonoid Z]

/-- An isomorphism `u : X ≃* Y` of character groups is **induced by conjugation**, for homomorphisms
`D(X) → G` and `D(Y) → G` with coordinate maps `π` and `ρ`, if conjugation by some rational point
`g` of `G` carries `D(Y)` to `D(X)` through the isomorphism dual to `u`. -/
def IsConjugationEquiv (π : H →ₐc[R] MonoidAlgebra R X) (ρ : H →ₐc[R] MonoidAlgebra R Y)
    (u : X ≃* Y) : Prop :=
  ∃ g : WithConv (H →ₐ[R] R), ρ.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g) =
    (MonoidAlgebra.domCongr R R u).toAlgHom.comp π.toAlgHom

variable {π : H →ₐc[R] MonoidAlgebra R X} {ρ : H →ₐc[R] MonoidAlgebra R Y}
  {τ : H →ₐc[R] MonoidAlgebra R Z}

/-- An isomorphism of character groups is induced by conjugation exactly when it satisfies the
equation of coordinate maps for some rational point. -/
theorem isConjugationEquiv_iff {u : X ≃* Y} :
    π.IsConjugationEquiv ρ u ↔ ∃ g : WithConv (H →ₐ[R] R),
      ρ.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g) =
        (MonoidAlgebra.domCongr R R u).toAlgHom.comp π.toAlgHom :=
  Iff.rfl

variable (π) in
/-- The identity of the character group is induced by conjugation. -/
theorem isConjugationEquiv_refl : π.IsConjugationEquiv π (.refl X) :=
  ⟨1, by ext; simp⟩

variable (π) in
/-- Relabelling the characters of `D(X)` along `u` is induced by conjugation. -/
theorem isConjugationEquiv_domCongr (u : X ≃* Y) :
    π.IsConjugationEquiv ((MonoidAlgebra.domCongrBialgEquiv R R u).toBialgHom.comp π) u :=
  ⟨1, by
    rw [HopfAlgebra.pointConjugationAlgHom_one, AlgHom.comp_id, comp_toAlgHom,
      MonoidAlgebra.domCongrBialgEquiv_toAlgHom]⟩

/-- The inverse of an isomorphism induced by conjugation is induced by conjugation. -/
theorem IsConjugationEquiv.symm {u : X ≃* Y} (h : π.IsConjugationEquiv ρ u) :
    ρ.IsConjugationEquiv π u.symm := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g⁻¹, ?_⟩
  rw [← MonoidAlgebra.domCongr_symm]
  exact HopfAlgebra.comp_pointConjugationAlgHom_eq_symm_comp π.toAlgHom g⁻¹ _ (by rwa [inv_inv])

/-- Isomorphisms induced by conjugation compose. -/
theorem IsConjugationEquiv.trans {u : X ≃* Y} {v : Y ≃* Z} (hu : π.IsConjugationEquiv ρ u)
    (hv : ρ.IsConjugationEquiv τ v) : π.IsConjugationEquiv τ (u.trans v) := by
  obtain ⟨g, hg⟩ := hu
  obtain ⟨h, hh⟩ := hv
  refine ⟨g * h, ?_⟩
  rw [HopfAlgebra.pointConjugationAlgHom_mul, ← AlgHom.comp_assoc, hh, AlgHom.comp_assoc, hg,
    ← MonoidAlgebra.trans_domCongr_domCongr]
  exact AlgHom.ext fun x ↦ by
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply]

/-- **A homomorphism of affine groups preserves the isomorphisms induced by conjugation**: if
conjugation by `g` carries `D(Y)` to `D(X)` in `G`, and `f : G → G'` is a homomorphism, then
conjugation by `f(g)` carries the image of `D(Y)` to that of `D(X)`. -/
theorem IsConjugationEquiv.comp_right {H' : Type*} [CommSemiring H'] [HopfAlgebra R H'] {u : X ≃* Y}
    (h : π.IsConjugationEquiv ρ u) (f : H' →ₐc[R] H) :
    (π.comp f).IsConjugationEquiv (ρ.comp f) u := by
  obtain ⟨g, hg⟩ := h
  refine ⟨mapDomain f g, ?_⟩
  rw [comp_toAlgHom, comp_toAlgHom, AlgHom.comp_assoc, comp_pointConjugationAlgHom_mapDomain,
    ← AlgHom.comp_assoc, hg, AlgHom.comp_assoc]

variable (π) in
/-- **Conjugating a diagonalizable subgroup does not change its characters**: if `c` is the
coordinate map of the conjugation by a rational point, then the identity of `X` is induced by
conjugation, from `π.comp c` to `π`. -/
theorem isConjugationEquiv_comp_of_toAlgHom_eq {c : H →ₐc[R] H} {g : WithConv (H →ₐ[R] R)}
    (hc : c.toAlgHom = HopfAlgebra.pointConjugationAlgHom g) :
    (π.comp c).IsConjugationEquiv π (.refl X) :=
  ⟨g, by ext; simp [← hc]⟩

end Groupoid

section Cocharacter

variable {R H X Y : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X] [CommGroup Y]
  {π : H →ₐc[R] MonoidAlgebra R X} {ρ : H →ₐc[R] MonoidAlgebra R Y}

/-- **Isomorphisms induced by conjugation match the cocharacters up to conjugation in `G`**: if `u`
is induced by conjugation, then one rational point of `G` conjugates the cocharacter `ψ` of `D(Y)`
to the cocharacter `ψ ∘ u` of `D(X)`, for all `ψ`. -/
theorem IsConjugationEquiv.exists_conjCocharacter_cocharacter_eq {u : X ≃* Y}
    (h : π.IsConjugationEquiv ρ u) :
    ∃ g : WithConv (H →ₐ[R] R), ∀ ψ : Y →* Multiplicative ℤ,
      (ρ.cocharacter ψ).conjCocharacter g = π.cocharacter (ψ.comp u.toMonoidHom) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, fun ψ ↦ ?_⟩
  rw [conjCocharacter_def]
  refine cocharacter_comp_of_comp_eq _ (coe_toAlgHom_injective ?_) ψ
  rw [comp_toAlgHom, comp_toAlgHom, HopfAlgebra.pointConjugationBialgEquiv_toAlgHom, hg,
    ← MonoidAlgebra.domCongrBialgEquiv_toAlgHom, MonoidAlgebra.domCongrBialgEquiv_toBialgHom]

end Cocharacter

section Existence

variable {R H X Y : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X] [CommGroup Y]
  [ConnectedSpace (PrimeSpectrum R)] {π : H →ₐc[R] MonoidAlgebra R X}
  {ρ : H →ₐc[R] MonoidAlgebra R Y}

/-- **Over a base with connected spectrum, two parametrizations of one diagonalizable subgroup
differ by an isomorphism of the character groups**: if the closed subgroups `D(X)` and `D(Y)` of `G`
are equal, then their coordinate maps differ by the relabelling of characters along some
`X ≃* Y`. -/
theorem exists_domCongrBialgEquiv_comp_eq (hπ : Function.Surjective π) (hρ : Function.Surjective ρ)
    (h : HopfIdeal.kerOfSurjective π hπ = HopfIdeal.kerOfSurjective ρ hρ) :
    ∃ u : X ≃* Y, (MonoidAlgebra.domCongrBialgEquiv R R u).toBialgHom.comp π = ρ := by
  let e : MonoidAlgebra R X ≃ₐc[R] MonoidAlgebra R Y :=
    (HopfIdeal.kerLiftBialgEquivOfEq π hπ h).symm.trans (HopfIdeal.kerLiftBialgEquiv ρ hρ)
  obtain ⟨u, hu⟩ := MonoidAlgebra.domCongrBialgEquiv_surjective R e
  refine ⟨u, BialgHom.ext fun x ↦ ?_⟩
  simp only [hu, e, BialgHom.comp_apply, BialgEquiv.coe_toBialgHom, BialgEquiv.trans_apply,
    HopfIdeal.kerLiftBialgEquivOfEq_symm_apply, HopfIdeal.kerLiftBialgEquiv_apply,
    HopfIdeal.kerLiftBialgHom_mk]

/-- **Over a base with connected spectrum, conjugate diagonalizable subgroups have isomorphic
character groups**, through an isomorphism induced by conjugation: here `D(X)` and `D(Y)` are closed
subgroups of `G` with `D(X) = g D(Y) g⁻¹`. -/
theorem exists_isConjugationEquiv (hπ : Function.Surjective π) (hρ : Function.Surjective ρ)
    {g : WithConv (H →ₐ[R] R)}
    (h : HopfIdeal.kerOfSurjective π hπ = (HopfIdeal.kerOfSurjective ρ hρ).conjugate g) :
    ∃ u, π.IsConjugationEquiv ρ u := by
  -- The subgroup `g D(Y) g⁻¹` is parametrized by `ρ` followed by conjugation by `g`.
  have hρ' :
      Function.Surjective (ρ.comp (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom) := by
    rw [coe_comp]
    exact hρ.comp (HopfAlgebra.pointConjugationBialgEquiv_surjective g)
  obtain ⟨u, hu⟩ := exists_domCongrBialgEquiv_comp_eq hπ hρ' <| h.trans <| HopfIdeal.ext fun x ↦ by
    rw [HopfIdeal.mem_conjugate, HopfIdeal.mem_kerOfSurjective, HopfIdeal.mem_kerOfSurjective,
      comp_apply, ← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom, coe_toAlgHom]
  refine ⟨u, isConjugationEquiv_iff.mpr ⟨g, ?_⟩⟩
  rw [← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom, ← comp_toAlgHom, ← hu, comp_toAlgHom,
    MonoidAlgebra.domCongrBialgEquiv_toAlgHom]

end Existence

section WeylGroup

variable {R H X Y : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X] [CommGroup Y]
  [ConnectedSpace (PrimeSpectrum R)] {π : H →ₐc[R] MonoidAlgebra R X}
  {ρ : H →ₐc[R] MonoidAlgebra R Y}

/-- **The automorphisms of the character group induced by conjugation are the Weyl group.** -/
theorem isConjugationEquiv_self_iff (hπ : Function.Surjective π) {w : MulAut X} :
    π.IsConjugationEquiv π w ↔ w ∈ weylGroup π hπ :=
  ((Equiv.inv _).exists_congr_left.trans (by simp)).trans (mem_weylGroup_iff π hπ).symm

/-- **Two isomorphisms induced by conjugation differ by an element of the Weyl group.** -/
theorem IsConjugationEquiv.symm_trans_mem_weylGroup (hρ : Function.Surjective ρ) {u v : X ≃* Y}
    (hu : π.IsConjugationEquiv ρ u) (hv : π.IsConjugationEquiv ρ v) :
    u.symm.trans v ∈ weylGroup ρ hρ :=
  (isConjugationEquiv_self_iff hρ).mp (hu.symm.trans hv)

/-- **An isomorphism induced by conjugation matches the Weyl groups**, by conjugation in the
automorphisms of the character groups. -/
theorem IsConjugationEquiv.symm_trans_trans_mem_weylGroup_iff (hπ : Function.Surjective π)
    (hρ : Function.Surjective ρ) {u : X ≃* Y} (hu : π.IsConjugationEquiv ρ u) {w : MulAut X} :
    (u.symm.trans w).trans u ∈ weylGroup ρ hρ ↔ w ∈ weylGroup π hπ := by
  rw [← isConjugationEquiv_self_iff, ← isConjugationEquiv_self_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ (hu.symm.trans h).trans hu⟩
  have hw : (u.trans ((u.symm.trans w).trans u)).trans u.symm = w := by
    ext1
    simp
  exact hw ▸ (hu.trans h).trans hu.symm

/-- **An isomorphism of groups does not change the Weyl group of a closed diagonalizable
subgroup.** The coordinate map of `D(X)` in the group of `H` is that in the group of `L`, composed
with the isomorphism `f` of coordinate algebras. -/
theorem mem_weylGroup_comp_bialgEquiv_iff {L : Type*} [CommRing L] [HopfAlgebra R L]
    {σ : L →ₐc[R] MonoidAlgebra R X} (hσ : Function.Surjective σ) (f : H ≃ₐc[R] L) {w : MulAut X} :
    w ∈ weylGroup (σ.comp f.toBialgHom) (hσ.comp f.surjective) ↔ w ∈ weylGroup σ hσ := by
  have hf : Function.Surjective (f.toBialgHom.mapDomain (A := R)) := fun g ↦
    ⟨f.symm.toBialgHom.mapDomain g, by rw [← MonoidHom.comp_apply, ← mapDomain_comp]; simp⟩
  refine (mem_weylGroup_iff_exists_conjugatesBy _ _).trans ?_
  rw [mem_weylGroup_iff_exists_conjugatesBy, hf.exists]
  exact exists_congr fun g ↦ conjugatesBy_comp_iff f.surjective

/-- **An isomorphism of groups matches the Weyl groups of corresponding closed diagonalizable
subgroups.** Let `f` be an isomorphism of groups which restricts to an isomorphism of `D(X)` and
`D(Y)`, given by `u : X ≃* Y` on the characters. Then conjugation by `u` matches the two Weyl
groups. -/
theorem symm_trans_trans_mem_weylGroup_iff_of_comp_eq {L : Type*} [CommRing L] [HopfAlgebra R L]
    {σ : L →ₐc[R] MonoidAlgebra R Y} (hπ : Function.Surjective π) (hσ : Function.Surjective σ)
    {f : H ≃ₐc[R] L} {u : X ≃* Y}
    (h : σ.comp f.toBialgHom = (MonoidAlgebra.domCongrBialgEquiv R R u).toBialgHom.comp π)
    {w : MulAut X} : (u.symm.trans w).trans u ∈ weylGroup σ hσ ↔ w ∈ weylGroup π hπ := by
  have hσf : Function.Surjective (σ.comp f.toBialgHom) := hσ.comp f.surjective
  have hu : π.IsConjugationEquiv (σ.comp f.toBialgHom) u := h ▸ isConjugationEquiv_domCongr π u
  rw [← hu.symm_trans_trans_mem_weylGroup_iff hπ hσf, mem_weylGroup_comp_bialgEquiv_iff hσ f]

end WeylGroup

section AdjointWeight

variable {R H X Y : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X] [CommGroup Y]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {π : H →ₐc[R] MonoidAlgebra R X} {ρ : H →ₐc[R] MonoidAlgebra R Y}

/-- **Isomorphisms induced by conjugation match the nontrivial adjoint weights.** For split maximal
tori these are the roots. -/
theorem IsConjugationEquiv.apply_mem_nontrivialAdjointWeights_iff {u : X ≃* Y}
    (hu : π.IsConjugationEquiv ρ u) {α : X} :
    u α ∈ Derivation.nontrivialAdjointWeights ρ ↔
      α ∈ Derivation.nontrivialAdjointWeights π := by
  obtain ⟨g, hg⟩ := hu
  exact Derivation.mem_nontrivialAdjointWeights_apply_iff π g⁻¹ u (by rwa [inv_inv]) α

end AdjointWeight

end BialgHom
