/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import TauCeti.AlgebraicGeometry.Scheme.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-!
# Dominant morphisms and the places of points

Let `f : X ⟶ Y` be a dominant morphism from an integral scheme over a field `k` to an irreducible
scheme, and let `x` be a point of `X` whose local ring is a discrete valuation ring, with place
`X.toPlace x` of the function field `k(X)`. A rational function on `Y` that is regular at `f x`
pulls back to a rational function on `X` that is regular at `x`: it is the germ of a section over
an open neighbourhood `U` of `f x`, and its pullback is the germ of the pulled-back section over
`f⁻¹ U`, which contains `x`. So the pullback of rational functions `f^* : k(Y) → k(X)` carries
the local ring of `Y` at `f x` into the valuation ring of the place of `x`.

When `k(X)` is algebraic over `f^* k(Y)`, this is what identifies the place of `f x` with the
restriction of the place of `x` to `k(Y)`. It also shows that `f x` is not the generic point of
`Y`, since otherwise every rational function on `Y` would pull back into the valuation ring of `x`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.functionFieldMap_germToFunctionField_mem_toPlace_integers`: the
  pullback of the germ of a section over an open neighbourhood of `f x` is regular at `x`.
* `AlgebraicGeometry.Scheme.Hom.functionFieldMap_algebraMap_mem_toPlace_integers`: the pullback of
  a rational function regular at `f x` is regular at `x`.
* `AlgebraicGeometry.Scheme.Hom.ne_genericPoint_of_functionFieldMap_notMem_toPlace_integers`: if
  some rational function pulls back to one with a pole at `x`, then `f x` is not the generic
  point.
* `AlgebraicGeometry.Scheme.Hom.ne_genericPoint_of_isIntegral`: if `k(X)` is integral over `k(Y)`,
  then `f x ≠ genericPoint Y`.
* `AlgebraicGeometry.Scheme.Hom.coheight_image_eq_one` and
  `AlgebraicGeometry.Scheme.Hom.isDiscreteValuationRing_stalk_image`: when `dim Y ≤ 1`, `f x`
  has codimension one and inherits a DVR stalk.
* `AlgebraicGeometry.Scheme.Hom.toPlace_restrict_eq`: if `𝒪_{Y, f x}` is also a discrete valuation
  ring, then `(X.toPlace x).restrict k Y.functionField = Y.toPlace (f x)`.
* `AlgebraicGeometry.Scheme.Hom.stalkToPlaceRestrictIntegersAlgEquiv` and
  `AlgebraicGeometry.Scheme.Hom.coe_stalkToPlaceRestrictIntegersAlgEquiv`: `k`-algebra equivalence
  identifying `𝒪_{Y, f x}` with the valuation ring of the restricted place `(X.toPlace x)|_{k(Y)}`
  inside `k(Y)`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section I.6.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Appendix B.
-/

public section

namespace AlgebraicGeometry.Scheme.Hom

universe u

section Irreducible

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [IsIntegral X] [IrreducibleSpace Y]
  [X.Over (Spec (.of k))]

/-- **The pullback of a section regular near `f x` is regular at `x`**: for a dominant morphism
`f : X ⟶ Y` from an integral scheme to an irreducible one, the pullback of the germ of a section
of `𝒪_Y` over an open `U` containing `f x` lies in the valuation ring of the place of `x`. -/
theorem functionFieldMap_germToFunctionField_mem_toPlace_integers (f : X ⟶ Y) [IsDominant f]
    (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)] {U : Y.Opens} [Nonempty U]
    (hx : f x ∈ U) (s : Γ(Y, U)) :
    f.functionFieldMap (Y.germToFunctionField U s) ∈ (X.toPlace (k := k) x).integers := by
  have hpull := congr($(f.germToFunctionField_functionFieldMap U) s)
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hpull
  rw [hpull, ← X.algebraMap_germ_eq_germToFunctionField (show x ∈ f ⁻¹ᵁ U from hx)]
  exact X.algebraMap_stalk_mem_toPlace_integers x _

/-- **The pullback of a rational function regular at `f x` is regular at `x`**: for a dominant
morphism `f : X ⟶ Y` from an integral scheme to an irreducible one, the pullback of rational
functions carries the local ring of `Y` at `f x` into the valuation ring of the place of `x`. -/
theorem functionFieldMap_algebraMap_mem_toPlace_integers (f : X ⟶ Y) [IsDominant f] (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] (a : Y.presheaf.stalk (f x)) :
    f.functionFieldMap (algebraMap (Y.presheaf.stalk (f x)) Y.functionField a) ∈
      (X.toPlace (k := k) x).integers := by
  obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq Y.presheaf a
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField]
  exact functionFieldMap_germToFunctionField_mem_toPlace_integers f x hU s

/-- **A point where some pulled-back rational function has a pole does not map to the generic
point**: if `f^* z` is not regular at `x` for some rational function `z` on `Y`, then `f x` is not
the generic point of `Y`, at which every rational function is regular. -/
theorem ne_genericPoint_of_functionFieldMap_notMem_toPlace_integers (f : X ⟶ Y) [IsDominant f]
    (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)] {z : Y.functionField}
    (hz : f.functionFieldMap z ∉ (X.toPlace (k := k) x).integers) : f x ≠ genericPoint Y := by
  intro hfx
  -- The function field is the stalk at the generic point, so `z` is the germ there of a section.
  obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq Y.presheaf z
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  exact hz (functionFieldMap_germToFunctionField_mem_toPlace_integers f x (hfx ▸ hU) s)

end Irreducible

section Integral

open TauCeti

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]

/-- **A DVR point maps away from the generic point** under a dominant morphism with integral
function-field extension: if `f x` were the generic point of `Y`, every rational function on `Y`
would pull back into `𝒪_{X,x}`, forcing the restricted valuation ring on `k(Y)` to be all of
`k(Y)`. -/
theorem ne_genericPoint_of_isIntegral (f : X ⟶ Y) [IsDominant f]
    [Algebra Y.functionField X.functionField] [IsScalarTower k Y.functionField X.functionField]
    [Algebra.IsIntegral Y.functionField X.functionField]
    (hmap : ∀ z : Y.functionField,
      algebraMap Y.functionField X.functionField z = f.functionFieldMap z)
    (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    f x ≠ genericPoint Y := by
  obtain ⟨z, -, hz⟩ := IsConcreteLE.exists_of_lt
    (lt_top_iff_ne_top.mpr ((X.toPlace (k := k) x).restrict k Y.functionField).integers_ne_top)
  exact f.ne_genericPoint_of_functionFieldMap_notMem_toPlace_integers x (z := z)
    (by rwa [← hmap, ← Place.mem_integers_restrict_iff k Y.functionField (X.toPlace (k := k) x) z])

/-- **The image of a DVR point in a one-dimensional integral target has codimension one**. -/
theorem coheight_image_eq_one (f : X ⟶ Y) [IsDominant f]
    [Algebra Y.functionField X.functionField] [IsScalarTower k Y.functionField X.functionField]
    [Algebra.IsIntegral Y.functionField X.functionField]
    (hmap : ∀ z : Y.functionField,
      algebraMap Y.functionField X.functionField z = f.functionFieldMap z)
    (hdim : topologicalKrullDim Y ≤ 1)
    (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    Order.coheight (f x) = 1 :=
  (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint hdim).mpr
    (f.ne_genericPoint_of_isIntegral (k := k) hmap x)

/-- **The image of a DVR point has a DVR stalk** when `Y` is one-dimensional and has discrete
valuation ring stalks at all codimension-one points. -/
theorem isDiscreteValuationRing_stalk_image (f : X ⟶ Y) [IsDominant f]
    [Algebra Y.functionField X.functionField] [IsScalarTower k Y.functionField X.functionField]
    [Algebra.IsIntegral Y.functionField X.functionField]
    (hmap : ∀ z : Y.functionField,
      algebraMap Y.functionField X.functionField z = f.functionFieldMap z)
    (hdim : topologicalKrullDim Y ≤ 1)
    [hDVR : ∀ y : TauCeti.AlgebraicGeometry.CodimensionOnePoint Y,
      IsDiscreteValuationRing (Y.presheaf.stalk (y : Y))]
    (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    IsDiscreteValuationRing (Y.presheaf.stalk (f x)) :=
  hDVR ⟨f x, f.coheight_image_eq_one (k := k) hmap hdim x⟩

/-- **Place restriction along a dominant morphism**: if `f : X ⟶ Y` is dominant with integral
function-field extension along `f^*` and the stalks at `x` and `f x` are discrete valuation rings,
then the place of `f x` is the restriction of the place of `x` to `k(Y)`. -/
theorem toPlace_restrict_eq (f : X ⟶ Y) [IsDominant f]
    [Algebra Y.functionField X.functionField] [IsScalarTower k Y.functionField X.functionField]
    [Algebra.IsIntegral Y.functionField X.functionField]
    (hmap : ∀ z : Y.functionField,
      algebraMap Y.functionField X.functionField z = f.functionFieldMap z)
    (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)]
    [IsDiscreteValuationRing (Y.presheaf.stalk (f x))] :
    (X.toPlace (k := k) x).restrict k Y.functionField = Y.toPlace (k := k) (f x) := by
  refine (Place.restrict_eq_iff_integers_le k Y.functionField (X.toPlace (k := k) x)
    (Y.toPlace (k := k) (f x))).mpr fun g hg ↦ ?_
  obtain ⟨a, rfl⟩ := (Y.mem_toPlace_integers_iff_exists_stalk (k := k) (f x) g).mp hg
  rw [hmap]
  exact functionFieldMap_algebraMap_mem_toPlace_integers f x a

/-- **The stalk at `f x` is the valuation ring of the restricted place**: for a dominant morphism
`f : X ⟶ Y` with integral function-field extension along `f^*` and discrete valuation ring stalks
at `x` and `f x`, identifying `𝒪_{Y, f x}` with `(Y.toPlace (f x)).integers` and transporting
along `toPlace_restrict_eq` gives a `k`-algebra isomorphism with
`((X.toPlace x).restrict k Y.functionField).integers`. -/
noncomputable def stalkToPlaceRestrictIntegersAlgEquiv (f : X ⟶ Y) [IsDominant f]
    [Algebra Y.functionField X.functionField] [IsScalarTower k Y.functionField X.functionField]
    [Algebra.IsIntegral Y.functionField X.functionField]
    (hmap : ∀ z : Y.functionField,
      algebraMap Y.functionField X.functionField z = f.functionFieldMap z)
    (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)]
    [IsDiscreteValuationRing (Y.presheaf.stalk (f x))] :
    Y.presheaf.stalk (f x) ≃ₐ[k]
      ((X.toPlace (k := k) x).restrict k Y.functionField).integers :=
  AlgEquiv.ofRingEquiv
    (f := (Y.stalkToPlaceIntegersAlgEquiv (k := k) (f x)).toRingEquiv.trans
      (RingEquiv.subringCongr (congrArg
        (fun q : Place k Y.functionField ↦ q.integers.toSubring)
        (f.toPlace_restrict_eq hmap x).symm)))
    fun c ↦ Subtype.ext (by
      rw [RingEquiv.trans_apply, RingEquiv.coe_subringCongr_apply, AlgEquiv.coe_toRingEquiv,
        Y.coe_stalkToPlaceIntegersAlgEquiv (k := k) (f x),
        ← IsScalarTower.algebraMap_apply k (Y.presheaf.stalk (f x)) Y.functionField,
        Place.coe_algebraMap_constants])

/-- The restricted-place stalk equivalence agrees with the canonical inclusion into `k(Y)`. -/
@[simp]
theorem coe_stalkToPlaceRestrictIntegersAlgEquiv (f : X ⟶ Y) [IsDominant f]
    [Algebra Y.functionField X.functionField] [IsScalarTower k Y.functionField X.functionField]
    [Algebra.IsIntegral Y.functionField X.functionField]
    (hmap : ∀ z : Y.functionField,
      algebraMap Y.functionField X.functionField z = f.functionFieldMap z)
    (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)]
    [IsDiscreteValuationRing (Y.presheaf.stalk (f x))] (a : Y.presheaf.stalk (f x)) :
    ((f.stalkToPlaceRestrictIntegersAlgEquiv (k := k) hmap x a :
      ((X.toPlace (k := k) x).restrict k Y.functionField).integers) : Y.functionField) =
      algebraMap (Y.presheaf.stalk (f x)) Y.functionField a := by
  rw [stalkToPlaceRestrictIntegersAlgEquiv, AlgEquiv.ofRingEquiv_apply, RingEquiv.trans_apply,
    RingEquiv.coe_subringCongr_apply, AlgEquiv.coe_toRingEquiv,
    Y.coe_stalkToPlaceIntegersAlgEquiv (k := k) (f x)]

end Integral

end AlgebraicGeometry.Scheme.Hom
