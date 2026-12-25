/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.ConstantExtension
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Smooth
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GeneratedByY
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Model

/-!
# Elliptic function fields under constant field extension

The projective model of an elliptic curve `W` over a field `k` is smooth, proper and
geometrically integral, with function field `k(W)`. Its genus is one
(`WeierstrassCurve.genus_projModel`), and the genus of `k(W)` is invariant under
every algebraic constant field extension `k' / k`, separable or not
(`TauCeti.AlgebraicGeometry.genus_eq_genus_of_constantCompositum_eq_top_of_algEquiv`):
`k(W) · k'` has genus one. Conversely, a field whose genus drops under some algebraic constant
field extension is not `k`-isomorphic to `k(W)` for any elliptic curve `W` over `k`: it has no
nonsingular Weierstrass model over `k`.

The same invariance shows that a Weierstrass curve `W` over any field `k` is elliptic as soon as
`k(W)` is the function field of a smooth proper geometrically integral curve of genus one: then
`k'(W)` has genus one over an algebraic closure `k'` of `k`, where a singular Weierstrass curve has
a rational singular point and hence a function field of genus zero.

An application to the genus-drop curve `y ^ 2 = x ^ p - t` over `𝔽_p(t)`, which has no
nonsingular Weierstrass model although for `p = 3` it has genus one, is in
`TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ConstantExtension.InseparableGenusDrop`.

## Main results

* `WeierstrassCurve.genus_eq_one_of_constantCompositum_eq_top`: the function field of an elliptic
  curve has genus one after every algebraic constant field extension.
* `WeierstrassCurve.isEmpty_algEquiv_functionField_of_genus_lt`: a field whose genus drops under
  an algebraic constant field extension is not the function field of an elliptic curve.
* `WeierstrassCurve.isElliptic_of_algEquiv_functionField`: a Weierstrass curve whose function field
  is that of a smooth proper geometrically integral curve of genus one is elliptic.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.6 and Proposition 6.1.2.
-/

public section

open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

-- The function field of the projective model carries the `k`-algebra structure defined by its
-- structure morphism, which is the one used by the genus theory of smooth curves.
attribute [local instance high] Scheme.functionFieldBaseAlgebra

variable {k : Type u} [Field k] (W : WeierstrassCurve k)

/-- **A Weierstrass curve birational to a smooth curve of genus one is elliptic**, over any field:
if `k(W)` is `k`-isomorphic to the function field of a smooth proper geometrically integral curve
of genus one over `k`, then the discriminant of `W` is nonzero. Without smoothness this fails over
imperfect fields (`TauCeti.GenusDrop.not_isElliptic_cubic`). -/
theorem isElliptic_of_algEquiv_functionField {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyIntegral (X ↘ Spec (.of k))] (hg : genus k X.functionField = 1)
    (e : W.toAffine.FunctionField ≃ₐ[k] X.functionField) : W.IsElliptic := by
  let i := algebraMap k (AlgebraicClosure k)
  let W' := W.map i
  let F' := W'.toAffine.FunctionField
  let : Algebra W.toAffine.FunctionField F' := (Affine.FunctionField.map W.toAffine i).toAlgebra
  have hmap (z : W.toAffine.FunctionField) :
      algebraMap _ F' z = Affine.FunctionField.map W.toAffine i z := rfl
  have : IsScalarTower k W.toAffine.FunctionField F' := .of_algebraMap_eq fun c ↦ by
    rw [hmap, Affine.FunctionField.map_algebraMap]
    exact IsScalarTower.algebraMap_apply k (AlgebraicClosure k) F' c
  -- The compositum of `k(W)` with the constants contains the coordinates, so it is everything.
  have htop : constantCompositum W.toAffine.FunctionField (AlgebraicClosure k) F' = ⊤ := by
    let K := constantCompositum W.toAffine.FunctionField (AlgebraicClosure k) F'
    let E : IntermediateField (AlgebraicClosure k) F' :=
      { K.toSubfield with algebraMap_mem' := algebraMap_mem_constantCompositum _ _ _ }
    have hx : W'.toAffine.genericX ∈ E :=
      Affine.FunctionField.map_genericX W.toAffine i ▸ K.algebraMap_mem _
    have hy : W'.toAffine.genericY ∈ E :=
      Affine.FunctionField.map_genericY W.toAffine i ▸ K.algebraMap_mem _
    have hE : E = ⊤ := eq_top_iff.mpr <| W'.toAffine.adjoin_genericX_genericY_eq_top.symm.le.trans
      (IntermediateField.adjoin_le_iff.mpr (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)))
    exact eq_top_iff.mpr fun z _ ↦ (hE ▸ IntermediateField.mem_top : z ∈ E)
  have hF' : genus (AlgebraicClosure k) F' = 1 := by
    rw [genus_eq_genus_of_constantCompositum_eq_top_of_algEquiv e htop, ← hg]
    exact (genus_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv e.commutes).symm
  exact (isElliptic_map_iff i).mp <| ((Place.isWeierstrassCoordinates_infinity
    W').isElliptic_iff_genus_eq_one W'.toAffine.isFunctionField Place.degree_infinity).mpr hF'

variable [W.IsElliptic]

/-- The projective model of an elliptic Weierstrass curve has genus one. -/
theorem genus_projModel : W.projModel.genus k = 1 := by
  let e := W.projModelFunctionFieldBaseAlgEquiv
  have h := genus_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv e.commutes
  exact (W.projModel.genus_eq_genus_functionField_of_smooth.trans h.symm).trans
    W.toAffine.genus_functionField

variable {k' : Type u} [Field k'] [Algebra k k'] [Algebra.IsAlgebraic k k'] {F' : Type*} [Field F']
  [Algebra k' F'] [Algebra k F'] [IsScalarTower k k' F']

/-- **The genus of an elliptic function field is invariant under every constant field
extension**: if `F' = k(W) · k'` for an elliptic curve `W` over `k` and an algebraic extension
`k' / k`, separable or not, then `F' / k'` has genus one. -/
theorem genus_eq_one_of_constantCompositum_eq_top [Algebra W.toAffine.FunctionField F']
    [IsScalarTower k W.toAffine.FunctionField F']
    (h : constantCompositum W.toAffine.FunctionField k' F' = ⊤) : genus k' F' = 1 := by
  rw [genus_eq_genus_of_constantCompositum_eq_top_of_algEquiv
    W.projModelFunctionFieldBaseAlgEquiv.symm h]
  exact W.toAffine.genus_functionField

/-- **A field whose genus drops under a constant field extension has no nonsingular Weierstrass
model**: if `F' = F · k'` for an algebraic extension `k' / k` and `g(F' / k') < g(F / k)`, then `F`
is not `k`-isomorphic to the function field of any elliptic curve over `k`. -/
theorem isEmpty_algEquiv_functionField_of_genus_lt {F : Type*} [Field F] [Algebra k F]
    [Algebra F F'] [IsScalarTower k F F'] (h : constantCompositum F k' F' = ⊤)
    (hlt : genus k' F' < genus k F) : IsEmpty (F ≃ₐ[k] W.toAffine.FunctionField) := by
  have := AlgebraicGeometry.isEmpty_algEquiv_functionField_of_genus_lt (X := W.projModel) h hlt
  exact ⟨fun e ↦ this.false (e.trans W.projModelFunctionFieldBaseAlgEquiv.symm)⟩

end WeierstrassCurve
