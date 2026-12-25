/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Over.OverClass
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.FunctionField
public import TauCeti.AlgebraicGeometry.Morphisms.Proper.Lift
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre

/-!
# Lifting dominant morphisms along modifications

Let `p : Y' ⟶ Y` be a modification: a proper morphism which is an isomorphism over a dense open of
`Y` with dense preimage, for instance the finite normalization of an integral scheme in its
function field, or a blow-up. A morphism `h : X ⟶ Y'` is dominant as soon as `h ≫ p` is
(`TauCeti.AlgebraicGeometry.IsModification.isDominant_of_isDominant_comp`), and when `X` is
integral two morphisms `h₁ h₂ : X ⟶ Y'` with `h₁ ≫ p = h₂ ≫ p` dominant are equal
(`TauCeti.AlgebraicGeometry.IsModification.hom_ext`): the points of
`X` which they map to the open over which `p` is an isomorphism are dense, and the lift there is
unique.

When moreover every local ring of `X` is a valuation ring, for instance when `X` is a regular
integral scheme of dimension one (a normal curve), every dominant morphism `f : X ⟶ Y` lifts along
`p`: there is a unique `h : X ⟶ Y'` with `h ≫ p = f`
(`TauCeti.AlgebraicGeometry.IsModification.lift`). The generic point of `X` is mapped to the open
over which `p` is an isomorphism, so the lift exists by the general result for proper morphisms
(`AlgebraicGeometry.Scheme.Hom.exists_comp_eq_of_isIntegral`), an application of the valuative
criterion. If `p` is the finite normalization of the target, this is the factorization of a dominant
morphism from a normal curve to a possibly singular curve through the normalization of that curve.

## Main definitions

* `TauCeti.AlgebraicGeometry.IsModification.lift`: the lift `X ⟶ Y'` of a dominant morphism
  `f : X ⟶ Y` along a modification `p : Y' ⟶ Y`, for `X` integral with valuation rings as local
  rings.

## Main results

* `TauCeti.AlgebraicGeometry.IsModification.isDominant_of_isDominant_comp`: a morphism whose
  composite with a modification is dominant is dominant.
* `TauCeti.AlgebraicGeometry.IsModification.hom_ext`: morphisms from an integral scheme which agree
  after a modification, with dominant composite, are equal.
* `TauCeti.AlgebraicGeometry.IsModification.lift_fac` and
  `TauCeti.AlgebraicGeometry.IsModification.eq_lift_iff`: the lift is the unique morphism `h` with
  `h ≫ p = f`.
* `TauCeti.AlgebraicGeometry.IsModification.functionFieldMap_lift`: the lift pulls back rational
  functions by `f^*` composed with the inverse of the isomorphism `p^*` of function fields.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem II.4.7 (the valuative
  criterion) and Exercise II.3.8 (the universal property of the normalization).
* [Stacks Project, Lemma 0BX6](https://stacks.math.columbia.edu/tag/0BX6) (spreading out morphisms
  from local rings).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.IsModification

variable {X Y Y' : Scheme.{u}} (p : Y' ⟶ Y) [IsModification p]

/-- **A morphism dominating through a modification is dominant**: if `p : Y' ⟶ Y` is a modification
and `h ≫ p` is dominant, then so is `h`. -/
theorem isDominant_of_isDominant_comp (h : X ⟶ Y') [IsDominant (h ≫ p)] : IsDominant h := by
  -- `p` is an isomorphism over a dense open `U` of `Y`, whose preimage is dense in `Y'`
  obtain ⟨U, hU, hpre, _⟩ := exists_isIso_morphismRestrict (f := p)
  have : IsDominant ((h ≫ p) ∣_ U) := (isDominant_morphismRestrict_iff (h ≫ p) hU).mpr ‹_›
  have : IsDominant (h ∣_ (p ⁻¹ᵁ U) ≫ p ∣_ U) := by rwa [← morphismRestrict_comp]
  -- over `U`, the restriction of `h` is that of `h ≫ p` followed by the inverse of `p ∣_ U`
  have hres : IsDominant ((h ∣_ (p ⁻¹ᵁ U) ≫ p ∣_ U) ≫ inv (p ∣_ U)) := inferInstance
  rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at hres
  exact (isDominant_morphismRestrict_iff h hpre).mp hres

/-- The lift through a modification of a dominant morphism into its iso locus is dominant. -/
instance isDominant_liftOfRangeSubsetIsoLocus (j : X ⟶ Y) [IsDominant j]
    (hj : Set.range j ⊆ p.isoLocus) : IsDominant (p.liftOfRangeSubsetIsoLocus j hj) :=
  have : IsDominant (p.liftOfRangeSubsetIsoLocus j hj ≫ p) :=
    (p.liftOfRangeSubsetIsoLocus_comp j hj).symm ▸ ‹IsDominant j›
  isDominant_of_isDominant_comp p _

/-- **Morphisms are determined after a modification**: for a modification `p : Y' ⟶ Y`, two
morphisms `h₁ h₂ : X ⟶ Y'` from an integral scheme with `h₁ ≫ p = h₂ ≫ p` dominant are equal. -/
theorem hom_ext [IsIntegral X] {h₁ h₂ : X ⟶ Y'} [IsDominant (h₁ ≫ p)] (e : h₁ ≫ p = h₂ ≫ p) :
    h₁ = h₂ := by
  have : Nonempty Y := ⟨(h₁ ≫ p) (genericPoint X)⟩
  refine p.eq_of_comp_eq_of_dense_preimage_isoLocus e ?_
  simpa only [Scheme.Hom.coe_preimage] using
    (h₁ ≫ p).dense_preimage_of_isDominant (dense_isoLocus p).nonempty

section Lift

variable [IsIntegral X] (hX : ∀ x : X, ValuationRing (X.presheaf.stalk x)) (f : X ⟶ Y)
  [IsDominant f]

/-- **The lift of a dominant morphism along a modification**: for an integral scheme `X` whose
local rings are valuation rings, a modification `p : Y' ⟶ Y` and a dominant morphism
`f : X ⟶ Y`, the unique morphism `h : X ⟶ Y'` with `h ≫ p = f` (`lift_fac`, `eq_lift_iff`). -/
noncomputable def lift : X ⟶ Y' :=
  (p.exists_comp_eq_of_isIntegral hX f (p.map_genericPoint_mem_isoLocus f)).choose

/-- The lift of `f` along `p` lies over `f`. -/
@[reassoc (attr := simp)]
theorem lift_fac : lift p hX f ≫ p = f :=
  (p.exists_comp_eq_of_isIntegral hX f (p.map_genericPoint_mem_isoLocus f)).choose_spec

/-- The lift of a dominant morphism along a modification is dominant. -/
instance isDominant_lift : IsDominant (lift p hX f) :=
  have : IsDominant (lift p hX f ≫ p) := (lift_fac p hX f).symm ▸ ‹IsDominant f›
  isDominant_of_isDominant_comp p _

/-- **The lift along a modification is unique**: a morphism `h : X ⟶ Y'` is the lift of `f` along
`p` exactly when `h ≫ p = f`. -/
theorem eq_lift_iff (h : X ⟶ Y') : h = lift p hX f ↔ h ≫ p = f := by
  refine ⟨fun e ↦ e ▸ lift_fac p hX f, fun e ↦ ?_⟩
  have : IsDominant (h ≫ p) := e.symm ▸ ‹IsDominant f›
  exact hom_ext p (e.trans (lift_fac p hX f).symm)

include hX in
/-- **A dominant morphism lifts uniquely along a modification**: for an integral scheme `X` whose
local rings are valuation rings, a modification `p : Y' ⟶ Y` and a dominant morphism `f : X ⟶ Y`,
there is exactly one `h : X ⟶ Y'` with `h ≫ p = f`. -/
theorem existsUnique_comp_eq : ∃! h : X ⟶ Y', h ≫ p = f :=
  ⟨lift p hX f, lift_fac p hX f, fun h e ↦ (eq_lift_iff p hX f h).mpr e⟩

/-- The lift of `f` along `p` pulls back rational functions by `f^*`, after identifying the
function fields of `Y'` and `Y` through the isomorphism `p^*`. -/
theorem functionFieldMap_lift [IrreducibleSpace Y] [IrreducibleSpace Y'] :
    (lift p hX f).functionFieldMap = inv p.functionFieldMap ≫ f.functionFieldMap := by
  rw [IsIso.eq_inv_comp, ← Scheme.Hom.functionFieldMap_comp]
  congr 1
  exact lift_fac p hX f

/-- The lift along `p` of a morphism over a base `S`, with `p` over `S`, lies over `S`. -/
instance isOver_lift (S : Scheme.{u}) [X.Over S] [Y.Over S] [Y'.Over S] [p.IsOver S]
    [f.IsOver S] : (lift p hX f).IsOver S :=
  homIsOver_of_comp_eq p (lift_fac p hX f)

end Lift

end TauCeti.AlgebraicGeometry.IsModification
