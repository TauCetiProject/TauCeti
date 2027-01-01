/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.Basic
import TauCeti.CategoryTheory.Thin

/-!
# Descent of morphisms of locally ringed spaces along contractions

Let `c : X ⟶ Y` be a morphism of locally ringed spaces which is a topological quotient map and
for which `𝒪_Y → c_* 𝒪_X` is an isomorphism, that is, every `Γ(Y, U) ⟶ Γ(X, c⁻¹ U)` is an
isomorphism. Then `c` is a categorical quotient for maps which are constant on its fibres: a
morphism `h : X ⟶ Z` to an arbitrary locally ringed space `Z` whose underlying map is constant on
the fibres of `c` factors uniquely through `c`.

The underlying continuous map of the descended morphism `g : Y ⟶ Z` is the map induced by the
quotient map `c`. On sections over an open `W ⊆ Z`, it is the composite
`Γ(Z, W) ⟶ Γ(X, h⁻¹ W) ⟶ Γ(X, c⁻¹ g⁻¹ W) ≅ Γ(Y, g⁻¹ W)`, using `c⁻¹ g⁻¹ W ⊆ h⁻¹ W` and the
inverse of `c` on sections. The same construction works when `c` is only injective on sections, if
the sections of `𝒪_Z` pull back along `h` to sections of `𝒪_X` which come from `𝒪_Y`
(`descOfMemRange`); this applies to quotients by groups, where `𝒪_Y` is the sheaf of invariant
sections. The composite `c ≫ g` is then `h` as a morphism of presheafed spaces.
Every point of `Y` is `c x` for some `x`, and the stalk map of `h` at `x` is the stalk map of `g`
at `c x` followed by that of `c` at `x`, so the stalk maps of `g` are local because those of `h`
are. Uniqueness holds because `c` is surjective and injective on sections, hence an epimorphism.

The construction is compatible with any commutative square, in particular with base change: if
`c' : X' ⟶ Y'` has the same two properties and `u ≫ c = c' ≫ v`, then the descent of `u ≫ h`
along `c'` is `v` followed by the descent of `h` along `c`. The scheme versions of these results,
which apply to contractions of curves, are in
`TauCeti.AlgebraicGeometry.Descent.Contraction.Basic`.

## Main definitions

* `AlgebraicGeometry.LocallyRingedSpace.Hom.descOfMemRange`: the morphism `Y ⟶ Z` induced by a
  morphism `X ⟶ Z` which is constant on the fibres of `c` and pulls sections back to sections
  coming from `𝒪_Y`, when `c` is injective on sections.
* `AlgebraicGeometry.LocallyRingedSpace.Hom.descOfIsQuotientMap`: the morphism `Y ⟶ Z` of locally
  ringed spaces induced by a morphism `X ⟶ Z` which is constant on the fibres of `c`.

## Main results

* `AlgebraicGeometry.LocallyRingedSpace.Hom.comp_descOfMemRange`,
  `AlgebraicGeometry.LocallyRingedSpace.Hom.eq_descOfMemRange`,
  `AlgebraicGeometry.LocallyRingedSpace.Hom.existsUnique_comp_eq_of_mem_range`: the universal
  property when `c` is injective on sections, from which the results below are deduced.
* `AlgebraicGeometry.LocallyRingedSpace.Hom.comp_descOfIsQuotientMap`: the descended morphism
  factors `h`.
* `AlgebraicGeometry.LocallyRingedSpace.Hom.eq_descOfIsQuotientMap`: it is the only such
  factorization.
* `AlgebraicGeometry.LocallyRingedSpace.Hom.existsUnique_comp_eq_of_isQuotientMap`: the universal
  property.
* `AlgebraicGeometry.LocallyRingedSpace.Hom.descOfIsQuotientMap_comp_eq`: descent preserves
  morphisms over a base `S`.
* `AlgebraicGeometry.LocallyRingedSpace.Hom.descOfIsQuotientMap_of_commSq`: compatibility with
  commutative squares, and so with base change.

## References

* The Stacks Project, Tag 0E7B (contractions of nodal curves) and Tag 0E8A (the stabilization of
  a family of nodal curves, where morphisms are descended along such contractions).
-/

public section

open CategoryTheory Opposite Topology TopologicalSpace

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.Hom

variable {X Y Z : LocallyRingedSpace.{u}}

section DescOfMemRange

variable (c : X ⟶ Y) (hq : IsQuotientMap c.base)
  (hc : ∀ U : Opens Y, Function.Injective (c.c.app (op U))) (h : X ⟶ Z)
  (hh : Function.FactorsThrough h.base c.base)
  (hr : ∀ (W : Opens Z) (V : Opens Y)
    (e : (Opens.map c.base).obj V ≤ (Opens.map h.base).obj W) (s : Z.presheaf.obj (op W)),
    h.toHom.appLE W _ e s ∈ (c.c.app (op V)).hom.range)

/-- The continuous map `Y → Z` induced by `h` along the quotient map `c`. -/
private noncomputable def descBase : Y.toTopCat ⟶ Z.toTopCat :=
  TopCat.ofHom (hq.lift h.base.hom hh)

private theorem comp_descBase : c.base ≫ descBase c hq h hh = h.base := by
  ext x
  exact congr($(hq.lift_comp h.base.hom hh) x)

private theorem preimage_descBase_le (W : Opens Z) :
    (Opens.map c.base).obj ((Opens.map (descBase c hq h hh)).obj W) ≤ (Opens.map h.base).obj W := by
  intro x hx
  simpa [← comp_descBase c hq h hh] using hx

include hc hr in
private theorem exists_descApp (W : Opens Z) :
    ∃ k : Z.presheaf.obj (op W) ⟶ Y.presheaf.obj (op ((Opens.map (descBase c hq h hh)).obj W)),
      k ≫ c.c.app (op ((Opens.map (descBase c hq h hh)).obj W)) =
        h.toHom.appLE W _ (preimage_descBase_le c hq h hh W) := by
  let φ := (c.c.app (op ((Opens.map (descBase c hq h hh)).obj W))).hom
  let e : _ ≃+* φ.range := RingEquiv.ofBijective φ.rangeRestrict
    ⟨fun _ _ e ↦ hc _ (congrArg Subtype.val e), φ.rangeRestrict_surjective⟩
  let k := (h.toHom.appLE W _ (preimage_descBase_le c hq h hh W)).hom.codRestrict φ.range (hr W _ _)
  refine ⟨CommRingCat.ofHom (e.symm.toRingHom.comp k), ?_⟩
  ext s
  exact congrArg Subtype.val (e.apply_symm_apply (k s))

/-- The descended morphism on sections over `W`: the map `Γ(Z, W) ⟶ Γ(X, c⁻¹ g⁻¹ W)` given by `h`
has values in the image of the injective map `Γ(Y, g⁻¹ W) ⟶ Γ(X, c⁻¹ g⁻¹ W)`. -/
private noncomputable def descApp (W : Opens Z) :
    Z.presheaf.obj (op W) ⟶ Y.presheaf.obj (op ((Opens.map (descBase c hq h hh)).obj W)) :=
  (exists_descApp c hq hc h hh hr W).choose

/-- On sections over `W`, the composite `c ≫ g` is the restriction of `h` from `h⁻¹ W` to
`c⁻¹ g⁻¹ W`. -/
private theorem descApp_comp (W : Opens Z) :
    descApp c hq hc h hh hr W ≫ c.c.app (op ((Opens.map (descBase c hq h hh)).obj W)) =
      h.toHom.appLE W _ (preimage_descBase_le c hq h hh W) :=
  (exists_descApp c hq hc h hh hr W).choose_spec

/-- The descended morphism as a morphism of presheafed spaces. -/
private noncomputable def descPsh : Y.toPresheafedSpace ⟶ Z.toPresheafedSpace where
  base := descBase c hq h hh
  c :=
    { app W := descApp c hq hc h hh hr W.unop
      naturality W W' i := by
        have : Mono (c.c.app (op ((Opens.map (descBase c hq h hh)).obj W'.unop))) :=
          ConcreteCategory.mono_of_injective _ (hc _)
        rw [← cancel_mono (c.c.app (op ((Opens.map (descBase c hq h hh)).obj W'.unop)))]
        have hn := c.c.naturality ((Opens.map (descBase c hq h hh)).map i.unop).op
        dsimp at hn ⊢
        rw [Category.assoc, descApp_comp, Category.assoc, hn, reassoc_of% descApp_comp]
        simp [PresheafedSpace.Hom.map_appLE, PresheafedSpace.Hom.appLE_map] }

/-- On sections over `W`, the composite `c ≫ g` is `descApp` followed by `c`, hence the restriction
of `h` from `h⁻¹ W` to `c⁻¹ g⁻¹ W`. -/
private theorem comp_descPsh_c_app (W : Opens Z) :
    (c.toHom ≫ descPsh c hq hc h hh hr).c.app (op W) =
      h.toHom.appLE W _ (preimage_descBase_le c hq h hh W) := by
  rw [PresheafedSpace.comp_c_app]
  exact descApp_comp c hq hc h hh hr W

private theorem comp_descPsh : c.toHom ≫ descPsh c hq hc h hh hr = h.toHom := by
  refine PresheafedSpace.ext_of_app (comp_descBase c hq h hh) fun W ↦ ?_
  rw [comp_descPsh_c_app]
  exact (PresheafedSpace.Hom.appLE_map ..).trans (PresheafedSpace.Hom.appLE_eq_app ..)

/-- **Descent of a morphism whose sections descend.** Let `c : X ⟶ Y` be a topological quotient map
which is injective on sections. A morphism `h : X ⟶ Z` of locally ringed spaces which is constant
on the fibres of `c`, and along which the sections of `𝒪_Z` pull back to sections of `𝒪_X` coming
from `𝒪_Y`, induces the morphism `Y ⟶ Z` through which it factors
(`AlgebraicGeometry.LocallyRingedSpace.Hom.comp_descOfMemRange`). -/
noncomputable def descOfMemRange : Y ⟶ Z where
  toHom := descPsh c hq hc h hh hr
  prop y := by
    obtain ⟨x, hx⟩ := hq.surjective y
    exact LocallyRingedSpace.isLocalHom_stalkMap_of_comp_eq c (descPsh c hq hc h hh hr) h
      (comp_descPsh c hq hc h hh hr) hx

/-- The morphism descended along `c` factors the original morphism. -/
@[reassoc (attr := simp)]
theorem comp_descOfMemRange : c ≫ c.descOfMemRange hq hc h hh hr = h :=
  LocallyRingedSpace.Hom.ext' (comp_descPsh c hq hc h hh hr)

/-- On points, the morphism descended along `c` sends `c x` to `h x`. -/
@[simp]
theorem descOfMemRange_base_apply (x : X) :
    (c.descOfMemRange hq hc h hh hr).base (c.base x) = h.base x := by
  rw [← ConcreteCategory.comp_apply, ← LocallyRingedSpace.comp_base, comp_descOfMemRange]

/-- The morphism descended along `c` is the only morphism through which `h` factors. -/
theorem eq_descOfMemRange {g : Y ⟶ Z} (hg : c ≫ g = h) : g = c.descOfMemRange hq hc h hh hr := by
  have := epi_of_base_surjective_of_c_app_mono c hq.surjective fun U ↦
    ConcreteCategory.mono_of_injective _ (hc U.unop)
  rw [← cancel_epi c, hg, comp_descOfMemRange]

/-- Descending a morphism already expressed as a composite through `c` recovers that morphism. -/
@[simp]
theorem descOfMemRange_comp (g : Y ⟶ Z) (hh' : Function.FactorsThrough (c ≫ g).base c.base)
    (hr' : ∀ (W : Opens Z) (V : Opens Y)
      (e : (Opens.map c.base).obj V ≤ (Opens.map (c ≫ g).base).obj W) (s : Z.presheaf.obj (op W)),
      (c ≫ g).toHom.appLE W _ e s ∈ (c.c.app (op V)).hom.range) :
    c.descOfMemRange hq hc (c ≫ g) hh' hr' = g :=
  (eq_descOfMemRange c hq hc (c ≫ g) hh' hr' rfl).symm

/-- Descent along `c` preserves morphisms over a base: if `h` lies over `S` through `Z ⟶ S` and
`c` lies over `S` through `Y ⟶ S`, then so does the descended morphism. -/
@[reassoc]
theorem descOfMemRange_comp_eq {S : LocallyRingedSpace.{u}} {p : Y ⟶ S} {q : Z ⟶ S}
    (e : h ≫ q = c ≫ p) : c.descOfMemRange hq hc h hh hr ≫ q = p := by
  have := epi_of_base_surjective_of_c_app_mono c hq.surjective fun U ↦
    ConcreteCategory.mono_of_injective _ (hc U.unop)
  rw [← cancel_epi c, comp_descOfMemRange_assoc, e]

include hq hc hh hr in
/-- If `c : X ⟶ Y` is a topological quotient map which is injective on sections, then a morphism
`h : X ⟶ Z` which is constant on the fibres of `c`, and along which sections of `𝒪_Z` pull back to
sections coming from `𝒪_Y`, factors uniquely through `c`. -/
theorem existsUnique_comp_eq_of_mem_range : ∃! g : Y ⟶ Z, c ≫ g = h :=
  ⟨c.descOfMemRange hq hc h hh hr, comp_descOfMemRange c hq hc h hh hr,
    fun _ ↦ eq_descOfMemRange c hq hc h hh hr⟩

end DescOfMemRange

section Desc

variable (c : X ⟶ Y) (hq : IsQuotientMap c.base) (hc : ∀ U, IsIso (c.c.app U)) (h : X ⟶ Z)
  (hh : Function.FactorsThrough h.base c.base)

/-- **Descent along a contraction.** Let `c : X ⟶ Y` be a topological quotient map for which
`𝒪_Y → c_* 𝒪_X` is an isomorphism. A morphism `h : X ⟶ Z` of locally ringed spaces whose
underlying map is constant on the fibres of `c` induces the morphism `Y ⟶ Z` through which it
factors (`AlgebraicGeometry.LocallyRingedSpace.Hom.comp_descOfIsQuotientMap`). -/
noncomputable def descOfIsQuotientMap : Y ⟶ Z :=
  have hb (U : Opens Y) := (ConcreteCategory.isIso_iff_bijective (c.c.app (op U))).1 (hc _)
  c.descOfMemRange hq (fun U ↦ (hb U).injective) h hh fun _ V _ _ ↦ (hb V).surjective _

/-- The morphism descended along `c` factors the original morphism. -/
@[reassoc (attr := simp)]
theorem comp_descOfIsQuotientMap : c ≫ c.descOfIsQuotientMap hq hc h hh = h :=
  comp_descOfMemRange ..

/-- On points, the morphism descended along `c` sends `c x` to `h x`. -/
@[simp]
theorem descOfIsQuotientMap_base_apply (x : X) :
    (c.descOfIsQuotientMap hq hc h hh).base (c.base x) = h.base x :=
  descOfMemRange_base_apply ..

/-- The morphism descended along `c` is the only morphism through which `h` factors. -/
theorem eq_descOfIsQuotientMap {g : Y ⟶ Z} (hg : c ≫ g = h) :
    g = c.descOfIsQuotientMap hq hc h hh :=
  eq_descOfMemRange _ _ _ _ _ _ hg

/-- Descending a morphism already expressed as a composite through `c` recovers that morphism. -/
@[simp]
theorem descOfIsQuotientMap_comp (g : Y ⟶ Z) (hh' : Function.FactorsThrough (c ≫ g).base c.base) :
    c.descOfIsQuotientMap hq hc (c ≫ g) hh' = g :=
  descOfMemRange_comp ..

include hq hc hh in
/-- **The universal property of a contraction.** If `c : X ⟶ Y` is a topological quotient map for
which `𝒪_Y → c_* 𝒪_X` is an isomorphism, then every morphism of locally ringed spaces
`h : X ⟶ Z` whose underlying map is constant on the fibres of `c` factors uniquely through `c`. -/
theorem existsUnique_comp_eq_of_isQuotientMap : ∃! g : Y ⟶ Z, c ≫ g = h :=
  have hb (U : Opens Y) := (ConcreteCategory.isIso_iff_bijective (c.c.app (op U))).1 (hc _)
  existsUnique_comp_eq_of_mem_range c hq (fun U ↦ (hb U).injective) h hh
    fun _ V _ _ ↦ (hb V).surjective _

/-- Descent along `c` preserves morphisms over a base: if `h` lies over `S` through `Z ⟶ S` and
`c` lies over `S` through `Y ⟶ S`, then so does the descended morphism. -/
@[reassoc]
theorem descOfIsQuotientMap_comp_eq {S : LocallyRingedSpace.{u}} {p : Y ⟶ S} {q : Z ⟶ S}
    (e : h ≫ q = c ≫ p) : c.descOfIsQuotientMap hq hc h hh ≫ q = p :=
  descOfMemRange_comp_eq _ _ _ _ _ _ e

include hh in
/-- Given a commutative square `u ≫ c = c' ≫ v`, if `h` is constant on the fibres of `c`, then
`u ≫ h` is constant on the fibres of `c'`. -/
theorem factorsThrough_comp_of_commSq {X' Y' : LocallyRingedSpace.{u}} {c' : X' ⟶ Y'}
    {u : X' ⟶ X} {v : Y' ⟶ Y} (sq : CommSq u c' c v) :
    Function.FactorsThrough (u ≫ h).base c'.base := fun a b e ↦ by
  simp only [LocallyRingedSpace.comp_base, ConcreteCategory.comp_apply]
  refine hh ?_
  simpa only [← ConcreteCategory.comp_apply, ← LocallyRingedSpace.comp_base, sq.w]
    using congr(v.base $e)

/-- **Descent commutes with base change.** Given a commutative square `u ≫ c = c' ≫ v` in which
`c'` is also a topological quotient map that is an isomorphism on sections, the descent of
`u ≫ h` along `c'` is `v` followed by the descent of `h` along `c`. -/
theorem descOfIsQuotientMap_of_commSq {X' Y' : LocallyRingedSpace.{u}} {c' : X' ⟶ Y'}
    {u : X' ⟶ X} {v : Y' ⟶ Y} (sq : CommSq u c' c v) (hq' : IsQuotientMap c'.base)
    (hc' : ∀ U, IsIso (c'.c.app U)) :
    c'.descOfIsQuotientMap hq' hc' (u ≫ h) (factorsThrough_comp_of_commSq c h hh sq) =
      v ≫ c.descOfIsQuotientMap hq hc h hh :=
  (eq_descOfIsQuotientMap c' hq' hc' (u ≫ h) _ (by
    rw [← Category.assoc, ← sq.w, Category.assoc, comp_descOfIsQuotientMap])).symm

end Desc

end AlgebraicGeometry.LocallyRingedSpace.Hom
