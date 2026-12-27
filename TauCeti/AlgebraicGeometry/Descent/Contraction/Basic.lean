/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit
import TauCeti.AlgebraicGeometry.RelativeSpec.UniversalProperty
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Descent

/-!
# Descent of morphisms along contractions

Let `c : X ⟶ Y` be a morphism of locally ringed spaces, for instance of schemes, which is a
topological quotient map and for which `𝒪_Y → c_* 𝒪_X` is an isomorphism, that is, every
`Γ(Y, U) ⟶ Γ(X, c⁻¹ U)` is an isomorphism. A proper surjective morphism of schemes with
`c_* 𝒪_X = 𝒪_Y`, such as the contraction of rational tails and bridges of a nodal curve, or the
contraction of an exceptional curve on a surface, is of this kind: a closed surjective continuous
map is a quotient map.

This file shows that such a `c` is a categorical quotient for maps which are constant on its
fibres: a morphism `h : X ⟶ Z` to an arbitrary scheme `Z` whose underlying map is constant on the
fibres of `c` factors uniquely through `c`. The construction uses nothing about schemes, so it is
carried out for locally ringed spaces in
`TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Descent`
(`AlgebraicGeometry.LocallyRingedSpace.Hom.descOfIsQuotientMap`), and the scheme versions here are
deduced from it; in particular no separatedness of `Z` is needed. A morphism `X ⟶ Z` over a base
`S` which is constant on every geometric fibre of `c` is constant on its set-theoretic fibres,
since each geometric fibre surjects onto the corresponding fibre, so it descends to a morphism
`Y ⟶ Z` over `S`.

The construction is compatible with any commutative square, in particular with base change: if
`c' : X' ⟶ Y'` has the same two properties and `u ≫ c = c' ≫ v`, then the descent of `u ≫ h`
along `c'` is `v` followed by the descent of `h` along `c`.

For morphisms over `S` to a scheme affine over `S` only the condition `c_* 𝒪_X = 𝒪_Y` is needed: all
of them descend, because they correspond to maps of function algebras.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.descOfIsQuotientMap`: the morphism `Y ⟶ Z` of schemes induced by
  a morphism `X ⟶ Z` which is constant on the fibres of `c`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.comp_descOfIsQuotientMap`: the descended morphism factors `h`.
* `AlgebraicGeometry.Scheme.Hom.eq_descOfIsQuotientMap`: it is the only such factorization.
* `AlgebraicGeometry.Scheme.Hom.existsUnique_comp_eq_of_isQuotientMap`: the universal property.
* `AlgebraicGeometry.Scheme.Hom.existsUnique_comp_eq_of_universallyClosed`: the universal
  property for a universally closed surjective `c`, for instance a proper surjective one.
* `AlgebraicGeometry.Scheme.Hom.existsUnique_comp_eq_of_isAffineHom`: morphisms over `S` to a
  scheme affine over `S` descend uniquely along `c`, with no topological condition on `c`.
* `AlgebraicGeometry.Scheme.Hom.descOfIsQuotientMap_comp_eq`: descent preserves morphisms over a
  base `S`.
* `AlgebraicGeometry.Scheme.Hom.descOfIsQuotientMap_of_commSq`: compatibility with commutative
  squares, and so with base change.

For two contractions identifying the same fibers, the targets are uniquely isomorphic
over the source. See `Scheme.Hom.isoOfIsQuotientMap`, `Scheme.Hom.existsUnique_iso_of_isQuotientMap`
and `Scheme.Hom.existsUnique_iso_of_universallyClosed`.

## References

* The Stacks Project, Tag 0E7B (contractions of nodal curves) and Tag 0E8A (the stabilization of
  a family of nodal curves, where morphisms are descended along such contractions).
-/

public section

open CategoryTheory Opposite Topology TopologicalSpace

namespace AlgebraicGeometry

universe u

namespace Scheme.Hom

variable {X Y Z : Scheme.{u}}

section Desc

variable (c : X ⟶ Y) (hq : IsQuotientMap c) (hc : ∀ U, IsIso (c.app U)) (h : X ⟶ Z)
  (hh : Function.FactorsThrough h c)

/-- **Descent along a contraction.** Let `c : X ⟶ Y` be a topological quotient map for which
`𝒪_Y → c_* 𝒪_X` is an isomorphism. A morphism `h : X ⟶ Z` whose underlying map is constant on the
fibres of `c` induces the morphism `Y ⟶ Z` through which it factors
(`AlgebraicGeometry.Scheme.Hom.comp_descOfIsQuotientMap`). This is the descent of `h` as a
morphism of locally ringed spaces
(`AlgebraicGeometry.LocallyRingedSpace.Hom.descOfIsQuotientMap`). -/
noncomputable def descOfIsQuotientMap : Y ⟶ Z :=
  ⟨c.toLRSHom.descOfIsQuotientMap hq (fun U ↦ hc U.unop) h.toLRSHom hh⟩

/-- The morphism descended along `c` factors the original morphism. -/
@[reassoc (attr := simp)]
theorem comp_descOfIsQuotientMap : c ≫ c.descOfIsQuotientMap hq hc h hh = h :=
  Scheme.Hom.ext' (LocallyRingedSpace.Hom.comp_descOfIsQuotientMap ..)

/-- On points, the morphism descended along `c` sends `c x` to `h x`. -/
@[simp]
theorem descOfIsQuotientMap_apply (x : X) : c.descOfIsQuotientMap hq hc h hh (c x) = h x := by
  rw [← Scheme.Hom.comp_apply, comp_descOfIsQuotientMap]

/-- The morphism descended along `c` is the only morphism through which `h` factors. -/
theorem eq_descOfIsQuotientMap {g : Y ⟶ Z} (hg : c ≫ g = h) :
    g = c.descOfIsQuotientMap hq hc h hh :=
  Scheme.Hom.ext' (LocallyRingedSpace.Hom.eq_descOfIsQuotientMap _ _ _ _ _ congr(($hg).toLRSHom))

/-- Descending a morphism already expressed as a composite through `c` recovers that morphism. -/
@[simp]
theorem descOfIsQuotientMap_comp (g : Y ⟶ Z) (hh' : Function.FactorsThrough (c ≫ g) c) :
    c.descOfIsQuotientMap hq hc (c ≫ g) hh' = g :=
  (eq_descOfIsQuotientMap c hq hc (c ≫ g) hh' rfl).symm

include hq hc hh in
/-- **The universal property of a contraction.** If `c : X ⟶ Y` is a topological quotient map for
which `𝒪_Y → c_* 𝒪_X` is an isomorphism, then every morphism of schemes `h : X ⟶ Z` whose
underlying map is constant on the fibres of `c` factors uniquely through `c`. -/
theorem existsUnique_comp_eq_of_isQuotientMap : ∃! g : Y ⟶ Z, c ≫ g = h :=
  ⟨c.descOfIsQuotientMap hq hc h hh, comp_descOfIsQuotientMap c hq hc h hh,
    fun _ ↦ eq_descOfIsQuotientMap c hq hc h hh⟩

include hc hh in
/-- **The universal property of a contraction**, for a universally closed surjective morphism,
such as a proper surjective one, for which `𝒪_Y → c_* 𝒪_X` is an isomorphism. -/
theorem existsUnique_comp_eq_of_universallyClosed [UniversallyClosed c] [Surjective c] :
    ∃! g : Y ⟶ Z, c ≫ g = h :=
  existsUnique_comp_eq_of_isQuotientMap c
    (c.isClosedMap.isQuotientMap c.continuous c.surjective) hc h hh

/-- Descent along `c` preserves morphisms over a base: if `h` lies over `S` through `Z ⟶ S` and
`c` lies over `S` through `Y ⟶ S`, then so does the descended morphism. -/
@[reassoc]
theorem descOfIsQuotientMap_comp_eq {S : Scheme.{u}} {p : Y ⟶ S} {q : Z ⟶ S}
    (e : h ≫ q = c ≫ p) : c.descOfIsQuotientMap hq hc h hh ≫ q = p :=
  Scheme.Hom.ext' <|
    LocallyRingedSpace.Hom.descOfIsQuotientMap_comp_eq _ _ _ _ _ congr(($e).toLRSHom)

include hh in
/-- Given a commutative square `u ≫ c = c' ≫ v`, if `h` is constant on the fibres of `c`, then
`u ≫ h` is constant on the fibres of `c'`. -/
theorem factorsThrough_comp_of_commSq {X' Y' : Scheme.{u}} {c' : X' ⟶ Y'} {u : X' ⟶ X}
    {v : Y' ⟶ Y} (sq : CommSq u c' c v) : Function.FactorsThrough (u ≫ h) c' :=
  LocallyRingedSpace.Hom.factorsThrough_comp_of_commSq c.toLRSHom h.toLRSHom hh
    ⟨congr(($sq.w).toLRSHom)⟩

/-- **Descent commutes with base change.** Given a commutative square `u ≫ c = c' ≫ v` in which
`c'` is also a topological quotient map that is an isomorphism on sections, for instance the base
change of `c` along `v` when these properties hold universally, the descent of `u ≫ h` along `c'`
is `v` followed by the descent of `h` along `c`. -/
theorem descOfIsQuotientMap_of_commSq {X' Y' : Scheme.{u}} {c' : X' ⟶ Y'} {u : X' ⟶ X}
    {v : Y' ⟶ Y} (sq : CommSq u c' c v) (hq' : IsQuotientMap c') (hc' : ∀ U, IsIso (c'.app U)) :
    c'.descOfIsQuotientMap hq' hc' (u ≫ h) (factorsThrough_comp_of_commSq c h hh sq) =
      v ≫ c.descOfIsQuotientMap hq hc h hh :=
  (eq_descOfIsQuotientMap c' hq' hc' (u ≫ h) _ (by
    rw [← Category.assoc, ← sq.w, Category.assoc, comp_descOfIsQuotientMap])).symm

end Desc

/-- **Morphisms to a scheme affine over the base descend.** Let `f : X ⟶ Y` be a morphism for which
`𝒪_Y → f_* 𝒪_X` is an isomorphism, `p : Y ⟶ S` a morphism and `q : Z ⟶ S` an affine one. Every
morphism `g : X ⟶ Z` over `S` factors uniquely through `f` by a morphism over `S`. -/
theorem existsUnique_comp_eq_of_isAffineHom {S : Scheme.{u}} (f : X ⟶ Y)
    (hf : ∀ U, IsIso (f.app U)) (p : Y ⟶ S) (q : Z ⟶ S) [IsAffineHom q] (g : X ⟶ Z)
    (hg : f ≫ p = g ≫ q) : ∃! h : Y ⟶ Z, h ≫ q = p ∧ f ≫ h = g := by
  -- Pullback of functions along `f` is an isomorphism `α : p_* 𝒪_Y ≅ p_* f_* 𝒪_X` of algebras.
  let α : p.pushforwardStructureAlgebra ⟶ (f ≫ p).pushforwardStructureAlgebra :=
    pushforwardStructureAlgebraMap f rfl
  have : IsIso α := by
    have h₀ : IsIso (C := Y.Modules) _ := f.isIso_unitToPushforwardObjUnit_of_isIso_app hf
    have h : IsIso α.hom.hom := by
      rw [pushforwardStructureAlgebraMap_hom]
      -- Explicit composition reconciles the scheme and unfolded sheaf category instances.
      exact IsIso.comp_isIso'
        ((Scheme.Modules.pushforward p).mapIso (@asIso Y.Modules _ _ _ _ h₀)).isIso_hom
        (IsIso.comp_isIso' ((Scheme.Modules.pushforwardComp f p).app _).isIso_hom
          ((Scheme.Modules.pushforwardCongr rfl).app _).isIso_hom)
    have : IsIso ((Mon.forget S.Modules).map α.hom) := h
    have : IsIso ((CommMon.forget₂Mon S.Modules).map α) :=
      isIso_of_reflects_iso α.hom (Mon.forget S.Modules)
    exact isIso_of_reflects_iso α (CommMon.forget₂Mon S.Modules)
  -- `Z` is the relative spectrum of `A = q_* 𝒪_Z`, so morphisms to `Z` over `S` are algebra maps
  -- out of `A`, and composition with `f` corresponds to composition with `α`.
  let A := q.pushforwardStructureAlgebra
  let e : A.relativeSpec ≅ Z := q.relativeSpecFunctionsIso
  have he : e.hom ≫ q = A.relativeSpecToBase := by
    rw [relativeSpecFunctionsIso_hom, relativeSpecFunctionsToScheme_comp]
  have he' : e.inv ≫ A.relativeSpecToBase = q := by rw [← he, e.inv_hom_id_assoc]
  have key (s : Y ⟶ A.relativeSpec) (hs : s ≫ A.relativeSpecToBase = p) :
      A.relativeSpecHomEquiv (f ≫ p) ⟨f ≫ s, by rw [Category.assoc, hs]⟩ =
        A.relativeSpecHomEquiv p ⟨s, hs⟩ ≫ α := by
    rw [CommMon.relativeSpecHomEquiv_apply, CommMon.relativeSpecHomEquiv_apply]
    exact (congrArg (_ ≫ ·) (pushforwardStructureAlgebraMap_comp f s rfl hs)).trans
      (Category.assoc _ _ _).symm
  let g' : {t : X ⟶ A.relativeSpec // t ≫ A.relativeSpecToBase = f ≫ p} :=
    ⟨g ≫ e.inv, by rw [Category.assoc, he', hg]⟩
  obtain ⟨⟨s, hs⟩, hs'⟩ := (A.relativeSpecHomEquiv p).surjective
    (A.relativeSpecHomEquiv (f ≫ p) g' ≫ inv α)
  have hfs : f ≫ s = g ≫ e.inv := congrArg Subtype.val <|
    (A.relativeSpecHomEquiv (f ≫ p)).injective (a₂ := g')
      ((key s hs).trans (by rw [hs', Category.assoc, IsIso.inv_hom_id, Category.comp_id]))
  refine ⟨s ≫ e.hom, ⟨by rw [Category.assoc, he, hs], by
    rw [reassoc_of% hfs, e.inv_hom_id, Category.comp_id]⟩, fun h ⟨hp, hh⟩ ↦ ?_⟩
  have hp' : (h ≫ e.inv) ≫ A.relativeSpecToBase = p := by rw [Category.assoc, he', hp]
  have hhs : h ≫ e.inv = s := by
    refine congrArg Subtype.val ((A.relativeSpecHomEquiv p).injective (a₁ := ⟨_, hp'⟩)
      (a₂ := ⟨s, hs⟩) ((cancel_mono α).mp ?_))
    rw [← key, ← key]
    exact congrArg _ (Subtype.ext
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.inv) hh).trans hfs.symm)))
  rw [← hhs, Category.assoc, e.inv_hom_id, Category.comp_id]

section Iso

variable {Y₁ Y₂ : Scheme.{u}} (c₁ : X ⟶ Y₁) (c₂ : X ⟶ Y₂)
  (hq₁ : IsQuotientMap c₁) (hq₂ : IsQuotientMap c₂)
  (hc₁ : ∀ U, IsIso (c₁.app U)) (hc₂ : ∀ U, IsIso (c₂.app U))
  (hfib : ∀ x y : X, c₁ x = c₁ y ↔ c₂ x = c₂ y)

/-- **Uniqueness of contractions.** Two topological quotient maps from `X` that induce
isomorphisms on sections and have the same set-theoretic fibres have canonically isomorphic
targets. -/
noncomputable def isoOfIsQuotientMap : Y₁ ≅ Y₂ where
  hom := c₁.descOfIsQuotientMap hq₁ hc₁ c₂ fun _ _ h ↦ (hfib _ _).mp h
  inv := c₂.descOfIsQuotientMap hq₂ hc₂ c₁ fun _ _ h ↦ (hfib _ _).mpr h
  hom_inv_id := by
    apply descOfIsQuotientMap_comp_eq
    rw [comp_descOfIsQuotientMap c₂ hq₂ hc₂ c₁ (fun _ _ h ↦ (hfib _ _).mpr h), Category.comp_id]
  inv_hom_id := by
    apply descOfIsQuotientMap_comp_eq
    rw [comp_descOfIsQuotientMap c₁ hq₁ hc₁ c₂ (fun _ _ h ↦ (hfib _ _).mp h), Category.comp_id]

/-- The canonical isomorphism between two contraction targets identifies the contractions. -/
@[reassoc (attr := simp)]
theorem comp_isoOfIsQuotientMap_hom :
    c₁ ≫ (isoOfIsQuotientMap c₁ c₂ hq₁ hq₂ hc₁ hc₂ hfib).hom = c₂ :=
  comp_descOfIsQuotientMap c₁ hq₁ hc₁ c₂ _

/-- The inverse of the canonical isomorphism between two contraction targets identifies the
contractions in reverse. -/
@[reassoc (attr := simp)]
theorem comp_isoOfIsQuotientMap_inv :
    c₂ ≫ (isoOfIsQuotientMap c₁ c₂ hq₁ hq₂ hc₁ hc₂ hfib).inv = c₁ :=
  comp_descOfIsQuotientMap c₂ hq₂ hc₂ c₁ _

/-- On points, the canonical isomorphism sends `c₁ x` to `c₂ x`. -/
@[simp]
theorem isoOfIsQuotientMap_hom_apply (x : X) :
    (isoOfIsQuotientMap c₁ c₂ hq₁ hq₂ hc₁ hc₂ hfib).hom (c₁ x) = c₂ x :=
  descOfIsQuotientMap_apply c₁ hq₁ hc₁ c₂ _ x

/-- On points, the inverse of the canonical isomorphism sends `c₂ x` to `c₁ x`. -/
@[simp]
theorem isoOfIsQuotientMap_inv_apply (x : X) :
    (isoOfIsQuotientMap c₁ c₂ hq₁ hq₂ hc₁ hc₂ hfib).inv (c₂ x) = c₁ x :=
  descOfIsQuotientMap_apply c₂ hq₂ hc₂ c₁ _ x

/-- Any morphism `Y₁ ⟶ Y₂` identifying `c₁` with `c₂` equals the canonical isomorphism. -/
theorem eq_isoOfIsQuotientMap_hom {g : Y₁ ⟶ Y₂} (hg : c₁ ≫ g = c₂) :
    g = (isoOfIsQuotientMap c₁ c₂ hq₁ hq₂ hc₁ hc₂ hfib).hom :=
  eq_descOfIsQuotientMap c₁ hq₁ hc₁ c₂ _ hg

/-- If `c₁` and `c₂` both lie over a base scheme `S`, the canonical isomorphism lies over `S`. -/
@[reassoc]
theorem isoOfIsQuotientMap_hom_comp_eq {S : Scheme.{u}} {p₁ : Y₁ ⟶ S} {p₂ : Y₂ ⟶ S}
    (e : c₂ ≫ p₂ = c₁ ≫ p₁) :
    (isoOfIsQuotientMap c₁ c₂ hq₁ hq₂ hc₁ hc₂ hfib).hom ≫ p₂ = p₁ :=
  descOfIsQuotientMap_comp_eq c₁ hq₁ hc₁ c₂ _ e

include hq₁ hq₂ hc₁ hc₂ hfib in
/-- **Universal uniqueness of contractions.** Two topological quotient maps from `X` inducing
isomorphisms on sections with the same set-theoretic fibres have targets unique up to unique
isomorphism. -/
theorem existsUnique_iso_of_isQuotientMap : ∃! e : Y₁ ≅ Y₂, c₁ ≫ e.hom = c₂ :=
  ⟨isoOfIsQuotientMap c₁ c₂ hq₁ hq₂ hc₁ hc₂ hfib,
    comp_isoOfIsQuotientMap_hom c₁ c₂ hq₁ hq₂ hc₁ hc₂ hfib,
    fun _ h ↦ Iso.ext (eq_isoOfIsQuotientMap_hom c₁ c₂ hq₁ hq₂ hc₁ hc₂ hfib h)⟩

include hc₁ hc₂ hfib in
/-- **Universal uniqueness of contractions**, for universally closed surjective morphisms such as
proper surjective contractions. -/
theorem existsUnique_iso_of_universallyClosed [UniversallyClosed c₁] [Surjective c₁]
    [UniversallyClosed c₂] [Surjective c₂] : ∃! e : Y₁ ≅ Y₂, c₁ ≫ e.hom = c₂ :=
  existsUnique_iso_of_isQuotientMap c₁ c₂
    (c₁.isClosedMap.isQuotientMap c₁.continuous c₁.surjective)
    (c₂.isClosedMap.isQuotientMap c₂.continuous c₂.surjective) hc₁ hc₂ hfib

end Iso

end Scheme.Hom

end AlgebraicGeometry
