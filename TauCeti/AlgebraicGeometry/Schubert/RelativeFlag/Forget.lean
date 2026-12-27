/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Forget
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Basic

/-!
# Forgetting steps of flags in flag bundles

Let `E` be a quasi-coherent `𝒪_X`-module on a scheme `X` and `q : Fin n → ℕ` a list of quotient
ranks. For a monotone `e : Fin m → Fin n`, forgetting the steps of a flag that are not indexed by
`e` gives the morphisms `TauCeti.AlgebraicGeometry.flagSchemeForget` of the flag schemes of the
sections `Γ(E, U)` over the affine opens `U` of `X`. They commute with the comparison morphisms
`AlgebraicGeometry.Scheme.Modules.flagBundleChartMap`
(`AlgebraicGeometry.Scheme.Modules.flagBundleChartMap_flagSchemeForget`), because those are base
changes, so they glue to a morphism `AlgebraicGeometry.Scheme.Modules.flagBundleForget` of flag
bundles over `X`.

A family of retained flags `F : X ⟶ flagBundle E (q ∘ e)` admits a scheme of refinements,
the pullback of the forgetful morphism along `F`. To identify this scheme with a flag bundle
of a sheaf `G`, one can give a compatible insertion map on each affine open and check the
pullback property there. The insertion is then unique with these restrictions.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.flagBundleForget E q he`: the morphism
  `flagBundle E q ⟶ flagBundle E (q ∘ e)` keeping the steps indexed by a monotone `e`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.flagBundleι_flagBundleForget`: over an affine open `U`, the
  forgetful morphism is the forgetful morphism of the flag schemes of `Γ(E, U)`.
* `AlgebraicGeometry.Scheme.Modules.isPullback_flagBundleForget`: for an affine open `U`, the part
  of `flagBundle E q` over the part of `flagBundle E (q ∘ e)` over `U` is the flag scheme of
  `Γ(E, U)`.
* `AlgebraicGeometry.Scheme.Modules.isPullback_flagBundleForget_iff`: a flag bundle represents the
  refinements of a family precisely when the flag schemes of its sections do so on affine opens.
* `AlgebraicGeometry.Scheme.Modules.existsUnique_isPullback_flagBundleForget_iff`: local insertion
  maps give a unique global insertion with the pullback property exactly when they commute with
  restriction and have the pullback property on each affine open.
* `AlgebraicGeometry.Scheme.Modules.flagBundleForget_toBase` and
  `AlgebraicGeometry.Scheme.Modules.flagBundleForget_flagBundleπ`: the forgetful morphisms lie over
  `X`, and the `i`th step of the forgotten flag is the step `e i` of the original flag.
* `AlgebraicGeometry.Scheme.Modules.flagBundleForget_id` and
  `AlgebraicGeometry.Scheme.Modules.flagBundleForget_comp`: forgetful morphisms are functorial.
* `AlgebraicGeometry.Scheme.Modules.isIso_flagBundleForget`: keeping every step, possibly
  with repetitions, gives an isomorphism.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.9, for
  the morphisms of flag bundles forgetting steps.

## Source

The construction is adapted from `Grassmannians.Refinement.relativeFlagForget` in Richard Eager's
unpublished Lean formalization of Grassmannians. The refinement criteria adapt the gluing
argument in his `Grassmannians.Refinement.GapGluing` and `Grassmannians.Refinement.GapComparison`
to the flag bundle of the given sheaf. The motivating example of a single block is the classical
case of Q. Jiang, *Derived Grassmannians and derived Schur functors*,
[arXiv:2212.10488v3](https://arxiv.org/abs/2212.10488v3), Corollary 4.34.
-/

public section

universe u

open CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] {n : ℕ} (q : Fin n → ℕ)

variable {m : ℕ} {e : Fin m → Fin n}

/-- The comparison morphisms of the flag schemes of the sections commute with forgetting steps,
because they are base changes. -/
@[reassoc (attr := simp)]
theorem flagBundleChartMap_flagSchemeForget (he : Monotone e) {U V : X.affineOpens}
    (h : V.val ≤ U.val) :
    flagBundleChartMap E q h ≫ (flagSchemeForget Γ(X, U.val) Γ(E, U.val) q he).left =
      (flagSchemeForget Γ(X, V.val) Γ(E, V.val) q he).left ≫ flagBundleChartMap E (q ∘ e) h := by
  let _ := restrictionAlgebra h
  let _ := restrictionModule E h
  have _ := isScalarTower_restriction E h
  rw [flagBundleChartMap_eq, flagBundleChartMap_eq,
    IsBaseChange.flagSchemeHom_comp_flagSchemeForget]

-- On the flag schemes of the sections, the forgetful morphisms followed by the inclusions of the
-- parts of `flagBundle E (q ∘ e)` are compatible with the comparison morphisms.
private lemma flagBundleChartMap_flagSchemeForget_flagBundleι (he : Monotone e)
    {U V : X.affineOpens} (h : V.val ≤ U.val) :
    flagBundleChartMap E q h ≫ (flagSchemeForget Γ(X, U.val) Γ(E, U.val) q he).left ≫
        flagBundleι E (q ∘ e) U =
      (flagSchemeForget Γ(X, V.val) Γ(E, V.val) q he).left ≫ flagBundleι E (q ∘ e) V := by
  rw [flagBundleChartMap_flagSchemeForget_assoc, flagBundleChartMap_flagBundleι]

/-- The morphism of flag bundles along a monotone `e : Fin m → Fin n`, keeping the steps indexed
by `e`. Over an affine open `U` it is the morphism `flagSchemeForget` of the flag schemes of
`Γ(E, U)` (`AlgebraicGeometry.Scheme.Modules.flagBundleι_flagBundleForget`). -/
noncomputable def flagBundleForget (he : Monotone e) : flagBundle E q ⟶ flagBundle E (q ∘ e) :=
  (flagBundleOpenCover E q).glueMorphismsOfLocallyDirected
    (fun U : X.affineOpens ↦
      (flagSchemeForget Γ(X, U.val) Γ(E, U.val) q he).left ≫ flagBundleι E (q ∘ e) U)
    fun h ↦ flagBundleChartMap_flagSchemeForget_flagBundleι E q he (leOfHom h)

/-- Over an affine open `U`, the forgetful morphism of flag bundles is the forgetful morphism of
the flag schemes of `Γ(E, U)`. -/
@[reassoc (attr := simp)]
theorem flagBundleι_flagBundleForget (he : Monotone e) (U : X.affineOpens) :
    flagBundleι E q U ≫ flagBundleForget E q he =
      (flagSchemeForget Γ(X, U.val) Γ(E, U.val) q he).left ≫ flagBundleι E (q ∘ e) U :=
  flagBundleι_glueMorphismsOfLocallyDirected E q _
    (flagBundleChartMap_flagSchemeForget_flagBundleι E q he) U

/-- The forgetful morphisms lie over `X`. -/
@[reassoc (attr := simp)]
theorem flagBundleForget_toBase (he : Monotone e) :
    flagBundleForget E q he ≫ flagBundleToBase E (q ∘ e) = flagBundleToBase E q :=
  flagBundle_hom_ext fun U ↦ by
    rw [flagBundleι_flagBundleForget_assoc, flagBundleι_toBase, flagBundleι_toBase, Over.w_assoc]

/-- The `i`th step of the forgotten flag is the step `e i` of the original flag. -/
@[reassoc (attr := simp)]
theorem flagBundleForget_flagBundleπ (he : Monotone e) (i : Fin m) :
    flagBundleForget E q he ≫ flagBundleπ E (q ∘ e) i = flagBundleπ E q (e i) :=
  flagBundle_hom_ext fun U ↦ by
    rw [flagBundleι_flagBundleForget_assoc, flagBundleι_flagBundleπ, flagSchemeForget_π_assoc,
      flagBundleι_flagBundleπ]
    -- `(q ∘ e) i` is `q (e i)` by unfolding `Function.comp`, which `rw` does not do
    rfl

/-- **The forgetful morphism over an affine open.** For an affine open `U` of `X`, the part of
`flagBundle E q` over the part of `flagBundle E (q ∘ e)` over `U` is the flag scheme of `Γ(E, U)`,
mapping to the flag scheme of `Γ(E, U)` with ranks `q ∘ e` by `flagSchemeForget`. -/
theorem isPullback_flagBundleForget (he : Monotone e) (U : X.affineOpens) :
    IsPullback (flagSchemeForget Γ(X, U.val) Γ(E, U.val) q he).left (flagBundleι E q U)
      (flagBundleι E (q ∘ e) U) (flagBundleForget E q he) := by
  have H := isPullback_flagBundleι E q U
  rw [← Over.w_assoc (flagSchemeForget Γ(X, U.val) Γ(E, U.val) q he),
    ← flagBundleForget_toBase E q he] at H
  exact IsPullback.of_right H (flagBundleι_flagBundleForget E q he U).symm
    (isPullback_flagBundleι E (q ∘ e) U)

section Refinements

variable {E q} {G : X.Modules} [G.IsQuasicoherent] {l : ℕ} {r : Fin l → ℕ}
  {he : Monotone e} {F : X ⟶ flagBundle E (q ∘ e)}
  (s : ∀ U : X.affineOpens, Spec Γ(X, U.val) ⟶ flagBundleChart E (q ∘ e) U)
  (a : ∀ U : X.affineOpens, flagBundleChart G r U ⟶ flagBundleChart E q U)
  (hs : ∀ U, s U ≫ flagBundleι E (q ∘ e) U = U.property.fromSpec ≫ F)

include hs

/-- **Recognizing refinements on affine opens.** Let `F` be a family of retained flags and
`g` a proposed insertion of additional steps from the flag bundle of `G`. Given their local
descriptions `s` and `a`, the square with the forgetful morphism is Cartesian precisely when
the squares on the flag schemes over affine opens are Cartesian. For a single block of
additional steps, `G` can be the successive quotient between the bounding subbundles. -/
theorem isPullback_flagBundleForget_iff {g : flagBundle G r ⟶ flagBundle E q}
    (ha : ∀ U, flagBundleι G r U ≫ g = a U ≫ flagBundleι E q U) :
    IsPullback g (flagBundleToBase G r) (flagBundleForget E q he) F ↔
      ∀ U : X.affineOpens, IsPullback (a U) (flagScheme Γ(X, U.val) Γ(G, U.val) r).hom
        (flagSchemeForget Γ(X, U.val) Γ(E, U.val) q he).left (s U) := by
  rw [isPullback_flagBundleToBase_iff]
  apply forall_congr'
  intro U
  rw [← hs U, ha U]
  have h := (isPullback_flagBundleForget E q he U).flip
  refine ⟨fun H ↦ H.of_right ?_ h, fun H ↦ H.paste_horiz h⟩
  apply (cancel_mono (flagBundleι E (q ∘ e) U)).mp
  simpa only [Category.assoc, h.w] using H.w

/-- **Gluing affine refinements.** Suppose a family `F` of retained flags is given on every
affine open by `s`. The local insertion maps `a` glue uniquely to a morphism exhibiting the
flag bundle of `G` as the pullback along `F` if and only if they commute with restriction to
smaller affine opens and each exhibits the corresponding pullback over the affine base. -/
theorem existsUnique_isPullback_flagBundleForget_iff :
    (∃! g : flagBundle G r ⟶ flagBundle E q,
      (∀ U, flagBundleι G r U ≫ g = a U ≫ flagBundleι E q U) ∧
      IsPullback g (flagBundleToBase G r) (flagBundleForget E q he) F) ↔
    (∀ {U V : X.affineOpens} (h : V.val ≤ U.val),
      flagBundleChartMap G r h ≫ a U = a V ≫ flagBundleChartMap E q h) ∧
    (∀ U : X.affineOpens, IsPullback (a U) (flagScheme Γ(X, U.val) Γ(G, U.val) r).hom
      (flagSchemeForget Γ(X, U.val) Γ(E, U.val) q he).left (s U)) := by
  constructor
  · rintro ⟨g, ⟨ha, H⟩, -⟩
    refine ⟨fun {U V} h ↦ ?_, (isPullback_flagBundleForget_iff s a hs ha).mp H⟩
    apply (cancel_mono (flagBundleι E q U)).mp
    simp only [Category.assoc, ← ha, flagBundleChartMap_flagBundleι_assoc,
      flagBundleChartMap_flagBundleι]
  rintro ⟨h, H⟩
  have hc {U V : X.affineOpens} (k : V.val ≤ U.val) :
      flagBundleChartMap G r k ≫ a U ≫ flagBundleι E q U = a V ≫ flagBundleι E q V := by
    rw [← Category.assoc, h k, Category.assoc, flagBundleChartMap_flagBundleι]
  let g := (flagBundleOpenCover G r).glueMorphismsOfLocallyDirected
    (fun U : X.affineOpens ↦ a U ≫ flagBundleι E q U) fun k ↦ hc (leOfHom k)
  have ha (U) : flagBundleι G r U ≫ g = a U ≫ flagBundleι E q U :=
    flagBundleι_glueMorphismsOfLocallyDirected G r _ hc U
  refine ⟨g, ⟨ha, (isPullback_flagBundleForget_iff s a hs ha).mpr H⟩, ?_⟩
  exact fun _ hg ↦ flagBundle_hom_ext fun U ↦ (hg.1 U).trans (ha U).symm

end Refinements

/-- Forgetting along the identity is the identity. -/
@[simp]
theorem flagBundleForget_id : flagBundleForget E q monotone_id = 𝟙 (flagBundle E q) :=
  flagBundle_hom_ext fun U ↦ by
    rw [flagBundleι_flagBundleForget, flagSchemeForget_id, Over.id_left, Category.id_comp,
      Category.comp_id]
    -- `q ∘ id` is `q` by unfolding `Function.comp` and `id`, which `rw` does not do
    rfl

/-- **Repeated steps can be forgotten.** If `e` is surjective, so that every step is kept and some
may be repeated, the forgetful morphism along `e` is an isomorphism. -/
theorem isIso_flagBundleForget (he : Monotone e) (h : Function.Surjective e) :
    IsIso (flagBundleForget E q he) :=
  (MorphismProperty.isomorphisms.iff _).mp <|
    -- the members of `flagBundleOpenCover` are included by `flagBundleι`, by the definition of
    -- `flagBundleOpenCover`
    (flagBundleOpenCover E (q ∘ e)).of_forall_isPullback (MorphismProperty.isomorphisms _)
      fun U ↦ ⟨_, _, _, (isPullback_flagBundleForget E q he U).flip,
        have := isIso_flagSchemeForget Γ(X, U.val) Γ(E, U.val) q he h
        (MorphismProperty.isomorphisms.iff _).mpr
          ((Over.forget _).map_isIso (flagSchemeForget Γ(X, U.val) Γ(E, U.val) q he))⟩

/-- **Functoriality.** Forgetting steps along `e` and then along `e'` is forgetting steps along
`e ∘ e'`. -/
@[reassoc (attr := simp)]
theorem flagBundleForget_comp {l : ℕ} (he : Monotone e) {e' : Fin l → Fin m} (he' : Monotone e') :
    flagBundleForget E q he ≫ flagBundleForget E (q ∘ e) he' =
      flagBundleForget E q (he.comp he') :=
  flagBundle_hom_ext fun U ↦ by
    rw [flagBundleι_flagBundleForget_assoc, flagBundleι_flagBundleForget,
      flagBundleι_flagBundleForget, ← Over.comp_left_assoc, flagSchemeForget_comp]
    -- `(q ∘ e) ∘ e'` is `q ∘ (e ∘ e')` by unfolding `Function.comp`, which `rw` does not do
    rfl

end AlgebraicGeometry.Scheme.Modules
