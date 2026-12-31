/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.HomOfAlgHom
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.AntiEquivalence
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Genus
import TauCeti.FieldTheory.FunctionField.Automorphism.FixedField

/-!
# Quotients of regular proper curves by finite groups

Let `X` be a regular proper curve over a field `k`, let `e : k(X) ≃ L` be an identification of its
function field and let `H` be a finite group of `k`-automorphisms of `L`. The quotient of `X` by
the corresponding group of automorphisms is the regular proper curve with function field the fixed
field `L ^ H`. This file constructs it, with the quotient morphism `X ⟶ X / H`, and proves its
universal property: every dominant `k`-morphism from `X` to a regular proper curve whose pullback of
rational functions takes `H`-invariant values factors uniquely through `X / H`. The morphisms of
`RegularProperCurveCat k` are the dominant ones, so constant morphisms are not covered.

The function field is allowed to be a model `L` of `k(X)`, so that the results apply directly to
curves given by their function fields. For `L = k(X)` take `e` to be the identity.

This is the quotient in the category of regular proper curves, and it is again an object of that
category. The quotient of a scheme by a finite group acting on it, glued from spectra of rings of
invariants, is `TauCeti.InvariantQuotient.quotient`; the two are not compared here.

## Main definitions

* `TauCeti.AlgebraicGeometry.RegularProperCurveCat.fixedFieldQuotient`: the curve `X / H`.
* `TauCeti.AlgebraicGeometry.RegularProperCurveCat.fixedFieldQuotientFunctionFieldEquiv`: its
  function field is `L ^ H`.
* `TauCeti.AlgebraicGeometry.RegularProperCurveCat.fixedFieldQuotientMap`: the morphism
  `X ⟶ X / H`.
* `TauCeti.AlgebraicGeometry.RegularProperCurveCat.fixedFieldQuotientDesc`: the morphism
  `X / H ⟶ Z` through which an `H`-invariant morphism `X ⟶ Z` factors.

## Main results

* `TauCeti.AlgebraicGeometry.RegularProperCurveCat.comp_fixedFieldQuotientMap`: the quotient
  morphism is invariant.
* `RegularProperCurveCat.mem_range_functionFieldAlgHom_fixedFieldQuotientMap_iff` in
  `TauCeti.AlgebraicGeometry`: the functions pulled back from `X / H` are the `H`-invariant ones.
* `TauCeti.AlgebraicGeometry.RegularProperCurveCat.fixedFieldQuotientMap_fixedFieldQuotientDesc` and
  `TauCeti.AlgebraicGeometry.RegularProperCurveCat.eq_fixedFieldQuotientDesc`: its universal
  property.
* `TauCeti.AlgebraicGeometry.RegularProperCurveCat.genus_fixedFieldQuotient`: the genus of `X / H`
  is the genus of `L ^ H`, if `k` is the exact constant field of `L ^ H`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section I.6.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.7.
-/

public section

open CategoryTheory Opposite _root_.AlgebraicGeometry IntermediateField

universe u

namespace TauCeti.AlgebraicGeometry.RegularProperCurveCat

variable {k : Type u} [Field k] {X : RegularProperCurveCat k} {L : Type u} [Field L] [Algebra k L]
  (e : X.toScheme.functionField ≃ₐ[k] L) (H : Subgroup (L ≃ₐ[k] L)) [Finite H]

/-- The fixed field of `H`, as an object of `FunctionFieldCat k`. -/
private noncomputable abbrev fixedFieldObj : FunctionFieldCat k :=
  .of (fixedField H) ((Scheme.IsCurveOver.isFunctionField.of_algEquiv e).fixedField H)

/-- **The quotient of a regular proper curve `X` by a finite group `H`** of automorphisms of its
function field `L`: the regular proper curve with function field `L ^ H`. -/
noncomputable def fixedFieldQuotient : RegularProperCurveCat k :=
  (twoChartModelFunctor k).obj (op (fixedFieldObj e H))

/-- The function field of `X / H` is the fixed field of `H`. -/
noncomputable def fixedFieldQuotientFunctionFieldEquiv :
    (fixedFieldQuotient e H).toScheme.functionField ≃ₐ[k] fixedField H :=
  twoChartModel.functionFieldEquiv (transcendental_modelGenerator (fixedFieldObj e H))

/-- **The quotient morphism `X ⟶ X / H`**, inducing the inclusion of the fixed field in `L`. -/
noncomputable def fixedFieldQuotientMap : X ⟶ fixedFieldQuotient e H :=
  homOfAlgHom <| e.symm.toAlgHom.comp <|
    (fixedField H).val.comp (fixedFieldQuotientFunctionFieldEquiv e H).toAlgHom

/-- The quotient morphism pulls functions back by the inclusion of the fixed field. -/
@[simp]
theorem apply_functionFieldMap_fixedFieldQuotientMap
    (a : (fixedFieldQuotient e H).toScheme.functionField) :
    e ((fixedFieldQuotientMap e H).hom.functionFieldMap a) =
      fixedFieldQuotientFunctionFieldEquiv e H a := by
  rw [← Scheme.Hom.functionFieldAlgHom_apply k, fixedFieldQuotientMap,
    functionFieldAlgHom_homOfAlgHom]
  simp

/-- **The quotient morphism is invariant**: it does not change on composing it with an
endomorphism of `X` that pulls functions back by an element of `H`. -/
theorem comp_fixedFieldQuotientMap {f : X ⟶ X} {σ : L ≃ₐ[k] L} (hσ : σ ∈ H)
    (hf : ∀ a, e (f.hom.functionFieldMap a) = σ (e a)) :
    f ≫ fixedFieldQuotientMap e H = fixedFieldQuotientMap e H := by
  refine functionFieldAlgHom_injective <| AlgHom.ext fun a ↦ e.injective ?_
  have h := (mem_fixedField_iff H _).1 (fixedFieldQuotientFunctionFieldEquiv e H a).property σ hσ
  simpa [Scheme.Hom.functionFieldMap_comp, hf] using h

/-- **The functions pulled back from `X / H`** are exactly the functions on `X` whose image in `L`
is fixed by `H`. -/
theorem mem_range_functionFieldAlgHom_fixedFieldQuotientMap_iff (a : X.toScheme.functionField) :
    a ∈ ((fixedFieldQuotientMap e H).hom.functionFieldAlgHom k).range ↔ e a ∈ fixedField H := by
  rw [AlgHom.mem_range]
  constructor
  · rintro ⟨b, rfl⟩
    rw [Scheme.Hom.functionFieldAlgHom_apply, apply_functionFieldMap_fixedFieldQuotientMap]
    exact SetLike.coe_mem _
  · intro ha
    obtain ⟨b, hb⟩ := (fixedFieldQuotientFunctionFieldEquiv e H).surjective ⟨e a, ha⟩
    refine ⟨b, e.injective ?_⟩
    rw [Scheme.Hom.functionFieldAlgHom_apply, apply_functionFieldMap_fixedFieldQuotientMap, hb]

section Desc

variable {Z : RegularProperCurveCat k} (g : X ⟶ Z)
  (hg : ∀ σ ∈ H, ∀ a, σ (e (g.hom.functionFieldMap a)) = e (g.hom.functionFieldMap a))

/-- **The factorization through `X / H`** of a dominant `k`-morphism `g` from `X` to a regular
proper curve that pulls functions back to `H`-invariant functions. -/
noncomputable def fixedFieldQuotientDesc : fixedFieldQuotient e H ⟶ Z :=
  homOfAlgHom <| (fixedFieldQuotientFunctionFieldEquiv e H).symm.toAlgHom.comp <|
    (e.toAlgHom.comp (g.hom.functionFieldAlgHom k)).codRestrict (fixedField H).toSubalgebra
      fun a ↦ (mem_fixedField_iff H _).2 fun σ hσ ↦ by simpa using hg σ hσ a

/-- **The universal property of `X / H`**, existence: an invariant morphism is the composite of the
quotient morphism and `fixedFieldQuotientDesc`. -/
@[reassoc (attr := simp)]
theorem fixedFieldQuotientMap_fixedFieldQuotientDesc :
    fixedFieldQuotientMap e H ≫ fixedFieldQuotientDesc e H g hg = g := by
  refine functionFieldAlgHom_injective <| AlgHom.ext fun a ↦ e.injective ?_
  simp only [fixedFieldQuotientDesc, comp_hom, Scheme.Hom.functionFieldAlgHom_comp,
    functionFieldAlgHom_homOfAlgHom, AlgHom.comp_apply]
  rw [Scheme.Hom.functionFieldAlgHom_apply, apply_functionFieldMap_fixedFieldQuotientMap]
  simpa using AlgHom.coe_codRestrict (e.toAlgHom.comp (g.hom.functionFieldAlgHom k))
    (fixedField H).toSubalgebra _ a

/-- **The universal property of `X / H`**, uniqueness: `fixedFieldQuotientDesc` is the only dominant
`k`-morphism through which an invariant morphism factors. -/
theorem eq_fixedFieldQuotientDesc {h : fixedFieldQuotient e H ⟶ Z}
    (hh : fixedFieldQuotientMap e H ≫ h = g) : h = fixedFieldQuotientDesc e H g hg :=
  (cancel_epi (fixedFieldQuotientMap e H)).1 <|
    hh.trans (fixedFieldQuotientMap_fixedFieldQuotientDesc e H g hg).symm

end Desc

/-- **The genus of `X / H`** is the genus of the fixed field of `H`, if `k` is the exact constant
field of that fixed field, for instance if it is that of `X`. -/
theorem genus_fixedFieldQuotient (hex : IsIntegrallyClosedIn k (fixedField H)) :
    (fixedFieldQuotient e H).toScheme.genus k = genus k (fixedField H) :=
  -- `fixedFieldQuotient` is the two-chart model of the fixed field, by definition.
  twoChartModel.genus_eq_genus (transcendental_modelGenerator (fixedFieldObj e H)) hex

end TauCeti.AlgebraicGeometry.RegularProperCurveCat
