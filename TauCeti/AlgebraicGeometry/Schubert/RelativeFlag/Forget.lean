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

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.flagBundleForget E q he`: the morphism
  `flagBundle E q ⟶ flagBundle E (q ∘ e)` keeping the steps indexed by a monotone `e`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.flagBundleι_flagBundleForget`: over an affine open `U`, the
  forgetful morphism is the forgetful morphism of the flag schemes of `Γ(E, U)`.
* `AlgebraicGeometry.Scheme.Modules.isPullback_flagBundleForget`: for an affine open `U`, the part
  of `flagBundle E q` over the part of `flagBundle E (q ∘ e)` over `U` is the flag scheme of
  `Γ(E, U)`.
* `AlgebraicGeometry.Scheme.Modules.flagBundleForget_toBase` and
  `AlgebraicGeometry.Scheme.Modules.flagBundleForget_flagBundleπ`: the forgetful morphisms lie over
  `X`, and the `i`th step of the forgotten flag is the step `e i` of the original flag.
* `AlgebraicGeometry.Scheme.Modules.flagBundleForget_id` and
  `AlgebraicGeometry.Scheme.Modules.flagBundleForget_comp`: forgetful morphisms are functorial.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.9, for
  the morphisms of flag bundles forgetting steps.

## Source

The construction is adapted from `Grassmannians.Refinement.relativeFlagForget` in Richard Eager's
unpublished Lean formalization of Grassmannians.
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

/-- Forgetting along the identity is the identity. -/
@[simp]
theorem flagBundleForget_id : flagBundleForget E q monotone_id = 𝟙 (flagBundle E q) :=
  flagBundle_hom_ext fun U ↦ by
    rw [flagBundleι_flagBundleForget, flagSchemeForget_id, Over.id_left, Category.id_comp,
      Category.comp_id]
    -- `q ∘ id` is `q` by unfolding `Function.comp` and `id`, which `rw` does not do
    rfl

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
