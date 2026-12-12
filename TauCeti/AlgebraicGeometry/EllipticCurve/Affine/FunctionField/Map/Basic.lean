/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRingMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Basic
-- Proof-only: `CoordinateRing.map` keeps `F`-linearly independent elements `K`-linearly
-- independent.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.ScalarExtension
-- Proof-only: clearing the denominators of finitely many fractions.
import Mathlib.RingTheory.Localization.Integer

/-!
# The function field along a homomorphism of the base field

Mathlib carries a Weierstrass curve along a ring homomorphism `f : R →+* S` (`WeierstrassCurve.map`)
and carries its coordinate ring along with it (`CoordinateRing.map`, injective when `f` is). This
file carries the *function* field: for `f : F →+* K` a homomorphism of fields, `F(W)` embeds into
`K(W.map f)`.

There is nothing to choose. `F(W)` is the fraction field of the domain `F[W]`, and `F[W]` lands
in the field `K(W.map f)` injectively, so the embedding is the unique extension of that
composite across fractions — `IsFractionRing.lift`. What the file records is how the embedding
meets everything else: the two coordinates, the scalars, and composition of base maps.

The scalar compatibility `map_algebraMap` is the load-bearing one. Read as an equality of ring
homomorphisms out of `F` it says the square

```text
    F  ──────────────▸  K
    │                   │
    ▾                   ▾
  F(W)  ────────────▸  K(W.map f)
```

commutes, and `map_map_algebraMap` is that square applied to the coefficients of a second curve:
a curve `W₂` over `F` base-changed to `F(W₁)` and then carried along the embedding is the same
curve as `W₂.map f` base-changed to `K(W₁.map f)`. That equality is what lets a point of `W₂`
over `F(W₁)` — equivalently, by the universal property in `Isogeny/Basic.lean`, a coordinate
pullback — be pushed to a point of `W₂.map f` over `K(W₁.map f)`.

The homomorphism of base fields is an arbitrary `f : F →+* K`, not an `algebraMap`. Base change
along a field extension is the case `f = algebraMap F K`, while an automorphism `f = σ` gives the
semilinear transport of `F(W)` to the function field of the conjugate curve `W.map σ`. The latter
is the raw material for a Galois action but is not itself one: the target is `K(W.map σ)`, not
`K(W)`, so an action would additionally need the identification `W.map σ = W` for a curve defined
over the fixed field together with its coherence laws, and none of that is built into the
statements here. A single map covers both readings, and neither is built in.

## Main definitions

* `WeierstrassCurve.Affine.FunctionField.map`: the embedding `F(W) → K(W.map f)`.

## Main results

* `WeierstrassCurve.Affine.FunctionField.map_algebraMap_coordinateRing`: it restricts to
  `CoordinateRing.map` on the coordinate ring, which is what pins it down.
* `WeierstrassCurve.Affine.FunctionField.map_algebraMap` and
  `WeierstrassCurve.Affine.FunctionField.map_comp_algebraMap`: it is compatible with the scalars,
  in element and in composed form.
* `WeierstrassCurve.Affine.FunctionField.map_genericX` and
  `WeierstrassCurve.Affine.FunctionField.map_genericY`: it sends the generic point of `W` to the
  generic point of `W.map f`; `WeierstrassCurve.Affine.FunctionField.map_algebraMap_X` is the
  first coordinate read through the polynomial variable.
* `WeierstrassCurve.Affine.FunctionField.map_id`,
  `WeierstrassCurve.Affine.FunctionField.map_map`, and its homomorphism-level companion
  `map_comp_map`: functoriality in `f`.
* `WeierstrassCurve.Affine.FunctionField.map_map_algebraMap`: the commuting square above, at the
  level of a second curve base-changed to the function field.
* `WeierstrassCurve.Affine.FunctionField.linearIndependent_map`: `F(W)` and `K` are linearly
  disjoint over `F` inside `K(W.map f)`, that is, `F`-linearly independent functions stay
  `K`-linearly independent. This is what makes base change preserve degrees of isogenies.

This is the function-field part of base change for Weierstrass curves, alongside their equations,
coordinate rings, points and isogenies; the isogeny part is `Isogeny/BaseChange/Basic.lean`, the
main consumer of everything here.
-/

public section

open Polynomial

open scoped Polynomial.Bivariate
open scoped RatFunc nonZeroDivisors

namespace WeierstrassCurve.Affine

variable {F K L : Type*} [Field F] [Field K] [Field L]

namespace FunctionField

variable (W : WeierstrassCurve.Affine F) (f : F →+* K)

/-- The coordinate ring of `W` sits inside the function field of `W.map f`, injectively: the
composite of Mathlib's `CoordinateRing.map` with the embedding of a domain in its fraction field.
This is the map `FunctionField.map` extends. -/
private theorem algebraMap_comp_map_injective : Function.Injective
    ((algebraMap (W.map f).CoordinateRing (W.map f).FunctionField).comp
      (CoordinateRing.map W f)) :=
  (FaithfulSMul.algebraMap_injective _ _).comp (CoordinateRing.map_injective f.injective)

/-- **The function field carried along a homomorphism of the base field.** `F(W)` is the fraction
field of `F[W]`, which lands injectively in the field `K(W.map f)`, so there is exactly one
extension of that map across fractions. -/
noncomputable def map : W.FunctionField →+* (W.map f).FunctionField :=
  IsFractionRing.lift (algebraMap_comp_map_injective W f)

/-- **`FunctionField.map` restricts to `CoordinateRing.map`**, which is the property that
determines it. -/
@[simp]
theorem map_algebraMap_coordinateRing (z : W.CoordinateRing) :
    map W f (algebraMap W.CoordinateRing W.FunctionField z) =
      algebraMap (W.map f).CoordinateRing (W.map f).FunctionField (CoordinateRing.map W f z) :=
  IsFractionRing.lift_algebraMap (algebraMap_comp_map_injective W f) z

/-- **`FunctionField.map` is compatible with the scalars**: a constant of `F` goes to the
corresponding constant of `K`. -/
@[simp]
theorem map_algebraMap (a : F) :
    map W f (algebraMap F W.FunctionField a) =
      algebraMap K (W.map f).FunctionField (f a) := by
  rw [IsScalarTower.algebraMap_apply F W.CoordinateRing W.FunctionField,
    map_algebraMap_coordinateRing, CoordinateRing.map_algebraMap,
    ← IsScalarTower.algebraMap_apply]

/-- **`FunctionField.map` is compatible with the scalars**, in composed form: the square with
`f` along the top and the two constant embeddings down the sides commutes. -/
theorem map_comp_algebraMap :
    (map W f).comp (algebraMap F W.FunctionField) =
      (algebraMap K (W.map f).FunctionField).comp f :=
  RingHom.ext <| map_algebraMap W f

/-- `FunctionField.map` sends the generic `x`-coordinate to the generic `x`-coordinate. -/
@[simp]
theorem map_genericX : map W f W.genericX = (W.map f).genericX := by
  rw [genericX_def, genericX_def, map_algebraMap_coordinateRing]
  exact congr_arg _ (CoordinateRing.map_of_X W f)

/-- `FunctionField.map` sends the generic `y`-coordinate to the generic `y`-coordinate. -/
@[simp]
theorem map_genericY : map W f W.genericY = (W.map f).genericY := by
  rw [genericY_def, genericY_def, map_algebraMap_coordinateRing]
  exact congr_arg _ (CoordinateRing.map_root W f)

/-- `FunctionField.map` sends `x`, as the image of the polynomial variable, to `x`. -/
@[simp]
theorem map_algebraMap_X :
    map W f (algebraMap F[X] W.FunctionField X) = algebraMap K[X] (W.map f).FunctionField X := by
  rw [← genericX_eq_algebraMap, map_genericX, genericX_eq_algebraMap]

/-- Changing the coefficient field of a Weierstrass function field commutes with the embedding
of its rational-function subfield. -/
@[simp]
theorem map_algebraMap_ratFunc (z : RatFunc F) :
    map W f (algebraMap (RatFunc F) W.FunctionField z) =
      algebraMap (RatFunc K) (W.map f).FunctionField
        (RatFunc.mapRingHom (Polynomial.mapRingHom f)
          (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
            (Polynomial.map_injective _ f.injective)) z) := by
  have hpoly (p : F[X]) : map W f (algebraMap F[X] W.FunctionField p) =
      algebraMap K[X] (W.map f).FunctionField (p.map f) := by
    have hcoord := CoordinateRing.map_smul f p (1 : W.CoordinateRing)
    simp only [Algebra.smul_def, mul_one, map_one] at hcoord
    rw [IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField,
      map_algebraMap_coordinateRing,
      IsScalarTower.algebraMap_apply K[X] (W.map f).CoordinateRing (W.map f).FunctionField]
    exact congrArg (algebraMap (W.map f).CoordinateRing (W.map f).FunctionField) hcoord
  induction z using RatFunc.induction_on with
  | f p q _ =>
    rw [RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]
    simp only [map_div₀, ← IsScalarTower.algebraMap_apply, hpoly, Polynomial.coe_mapRingHom]

/-- **`FunctionField.map` along the identity is the identity.** -/
@[simp]
theorem map_id : map W (RingHom.id F) = RingHom.id W.FunctionField :=
  IsFractionRing.ringHom_ext (A := W.CoordinateRing) fun z ↦ by
    rw [map_algebraMap_coordinateRing, CoordinateRing.map_id]
    rfl

/-- **`FunctionField.map` is functorial.** As for `CoordinateRing.map_comp_map`, the curve equality
`(W.map f).map g = W.map (g.comp f)` holds definitionally, so no transport appears. -/
theorem map_comp_map (g : K →+* L) :
    (map (W.map f) g).comp (map W f) = map W (g.comp f) :=
  IsFractionRing.ringHom_ext (A := W.CoordinateRing) fun z ↦ by
    rw [RingHom.comp_apply, map_algebraMap_coordinateRing, map_algebraMap_coordinateRing]
    rw [← RingHom.comp_apply (CoordinateRing.map (W.map f) g), CoordinateRing.map_comp_map]
    exact (map_algebraMap_coordinateRing W (g.comp f) z).symm

/-- **Pointwise functoriality of `FunctionField.map`.** -/
@[simp]
theorem map_map (g : K →+* L) (z : W.FunctionField) :
    map (W.map f) g (map W f z) = map W (g.comp f) z :=
  RingHom.congr_fun (map_comp_map W f g) z

/-- **`F(W)` and `K` are linearly disjoint over `F` in `K(W.map f)`**: `FunctionField.map` sends
`F`-linearly independent functions to `K`-linearly independent functions. -/
theorem linearIndependent_map {ι : Type*} {v : ι → W.FunctionField}
    (hv : LinearIndependent F v) : LinearIndependent K (map W f ∘ v) := by
  -- Clearing denominators reduces this to the coordinate ring, where it is
  -- `CoordinateRing.linearIndependent_map`.
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  -- clear the denominators of the finitely many `v i` with `i ∈ s`: `d • v i = a i`
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples W.CoordinateRing⁰ s v
  choose a ha using hd
  have hd0 : algebraMap W.CoordinateRing W.FunctionField d ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.property
  -- the numerators `a i` are linearly independent over `F`
  have hav : LinearIndependent F fun j : s ↦ a j j.property := by
    refine LinearIndependent.of_comp
      (IsScalarTower.toAlgHom F W.CoordinateRing W.FunctionField).toLinearMap ?_
    have : (fun j : s ↦ algebraMap W.CoordinateRing W.FunctionField (a j j.property)) =
        fun j : s ↦ algebraMap W.CoordinateRing W.FunctionField d * v j := by
      ext j
      rw [ha j j.property, Algebra.smul_def]
    simp only [Function.comp_def, AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom', this]
    exact (hv.comp _ Subtype.val_injective).map' (LinearMap.mulLeft F _)
      (LinearMap.ker_eq_bot.2 (mul_right_injective₀ hd0))
  -- the relation, multiplied by the image of `d`, is a relation among the images of the `a i`
  have hrel : ∑ j : s, g j • CoordinateRing.map W f (a j j.property) = 0 := by
    apply FaithfulSMul.algebraMap_injective (W.map f).CoordinateRing (W.map f).FunctionField
    have := congrArg (map W f (algebraMap W.CoordinateRing W.FunctionField d) * ·) hg
    simp only [mul_zero, Finset.mul_sum] at this
    rw [map_zero, map_sum, ← this, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, map_mul, ← map_algebraMap_coordinateRing, ha j j.property,
        Algebra.smul_def,
      map_mul, Function.comp_apply, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
    ring
  have hf : f.Flat := by
    algebraize [f]
    exact inferInstanceAs (Module.Flat F K)
  exact Fintype.linearIndependent_iff.1 (CoordinateRing.linearIndependent_map W f hf hav) _ hrel
    ⟨i, hi⟩

variable (W₂ : WeierstrassCurve.Affine F)

/-- **The commuting square, carried on the coefficients of a second curve.** A curve `W₂` over `F`
base-changed to the function field of `W`, then carried along `FunctionField.map W f`, is
`W₂.map f` base-changed to the function field of `W.map f`.

This is what makes a point of `W₂` over `F(W)` — equivalently a coordinate pullback — push
forward along `f`. -/
theorem map_map_algebraMap :
    (W₂.map (algebraMap F W.FunctionField)).map (map W f) =
      (W₂.map f).map (algebraMap K (W.map f).FunctionField) :=
  congrArg (fun g : F →+* (W.map f).FunctionField ↦ W₂.map g) (map_comp_algebraMap W f)

end FunctionField

end WeierstrassCurve.Affine

open scoped WeierstrassCurve in
/-- Map the function field of a base-changed curve along an algebra homomorphism of the
coefficient fields. The target curve is identified by `WeierstrassCurve.Affine.map_baseChange`. -/
noncomputable def WeierstrassCurve.functionFieldMapBaseChange {k K L : Type*}
    [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    (W : WeierstrassCurve k) (f : K →ₐ[k] L) :
    (W⁄K).toAffine.FunctionField →+* (W⁄L).toAffine.FunctionField :=
  Eq.ndrec (motive := fun V : WeierstrassCurve.Affine L ↦
      (W⁄K).toAffine.FunctionField →+* V.FunctionField)
    (WeierstrassCurve.Affine.FunctionField.map (W⁄K).toAffine f.toRingHom)
    (WeierstrassCurve.Affine.map_baseChange W.toAffine f)

open scoped WeierstrassCurve in
/-- The map along a coefficient algebra homomorphism acts on constants and the two generic
coordinates and rational functions by the corresponding rules for `Affine.FunctionField.map`. -/
private theorem WeierstrassCurve.functionFieldMapBaseChange_spec {k K L : Type*}
    [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    (W : WeierstrassCurve k) (f : K →ₐ[k] L) (V : WeierstrassCurve.Affine L)
    (h : (W⁄K).toAffine.map f.toRingHom = V) :
    (fun (m : (W⁄K).toAffine.FunctionField →+* V.FunctionField) ↦
      (∀ a, m (algebraMap K (W⁄K).toAffine.FunctionField a) = algebraMap L V.FunctionField (f a)) ∧
      m (W⁄K).toAffine.genericX = V.genericX ∧
      m (W⁄K).toAffine.genericY = V.genericY ∧
      (∀ z : RatFunc K,
        m (algebraMap (RatFunc K) (W⁄K).toAffine.FunctionField z) =
          algebraMap (RatFunc L) V.FunctionField
            (RatFunc.mapRingHom (Polynomial.mapRingHom f.toRingHom)
              (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
                (Polynomial.map_injective _ f.injective)) z)))
      (h ▸ Affine.FunctionField.map (W⁄K).toAffine f.toRingHom) := by
  subst V
  exact ⟨Affine.FunctionField.map_algebraMap _ _, Affine.FunctionField.map_genericX _ _,
    Affine.FunctionField.map_genericY _ _, Affine.FunctionField.map_algebraMap_ratFunc _ _⟩

open scoped WeierstrassCurve in
/-- The function-field map along a coefficient algebra homomorphism applies that homomorphism
to constants. -/
@[simp]
theorem WeierstrassCurve.functionFieldMapBaseChange_algebraMap {k K L : Type*}
    [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    (W : WeierstrassCurve k) (f : K →ₐ[k] L) (a : K) :
    W.functionFieldMapBaseChange f (algebraMap K (W⁄K).toAffine.FunctionField a) =
      algebraMap L (W⁄L).toAffine.FunctionField (f a) :=
  (W.functionFieldMapBaseChange_spec f _ (Affine.map_baseChange W.toAffine f)).1 a

open scoped WeierstrassCurve in
/-- The function-field map along a coefficient algebra homomorphism preserves the generic
`x`-coordinate. -/
@[simp]
theorem WeierstrassCurve.functionFieldMapBaseChange_genericX {k K L : Type*}
    [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    (W : WeierstrassCurve k) (f : K →ₐ[k] L) :
    W.functionFieldMapBaseChange f (W⁄K).toAffine.genericX = (W⁄L).toAffine.genericX :=
  (W.functionFieldMapBaseChange_spec f _ (Affine.map_baseChange W.toAffine f)).2.1

open scoped WeierstrassCurve in
/-- The function-field map along a coefficient algebra homomorphism preserves the generic
`y`-coordinate. -/
@[simp]
theorem WeierstrassCurve.functionFieldMapBaseChange_genericY {k K L : Type*}
    [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    (W : WeierstrassCurve k) (f : K →ₐ[k] L) :
    W.functionFieldMapBaseChange f (W⁄K).toAffine.genericY = (W⁄L).toAffine.genericY :=
  (W.functionFieldMapBaseChange_spec f _ (Affine.map_baseChange W.toAffine f)).2.2.1

open scoped WeierstrassCurve in
/-- Changing coefficients on a base-changed Weierstrass function field restricts to the same
coefficient map on its rational-function subfield. -/
@[simp]
theorem WeierstrassCurve.functionFieldMapBaseChange_algebraMap_ratFunc {k K L : Type*}
    [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    (W : WeierstrassCurve k) (f : K →ₐ[k] L) (z : RatFunc K) :
    W.functionFieldMapBaseChange f (algebraMap (RatFunc K) (W⁄K).toAffine.FunctionField z) =
      algebraMap (RatFunc L) (W⁄L).toAffine.FunctionField
        (RatFunc.mapRingHom (Polynomial.mapRingHom f.toRingHom)
          (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
            (Polynomial.map_injective _ f.injective)) z) :=
  (W.functionFieldMapBaseChange_spec f _ (Affine.map_baseChange W.toAffine f)).2.2.2 z

open scoped WeierstrassCurve in
/-- The identity on the coefficients induces the identity on the function field. -/
@[simp]
theorem WeierstrassCurve.functionFieldMapBaseChange_id {k K : Type*}
    [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k) :
    W.functionFieldMapBaseChange (AlgHom.id k K) = RingHom.id (W⁄K).toAffine.FunctionField := by
  apply Affine.FunctionField.ringHom_ext
  · intro a
    simp only [functionFieldMapBaseChange_algebraMap, AlgHom.id_apply, RingHom.id_apply]
  · simp only [functionFieldMapBaseChange_genericX, RingHom.id_apply]
  · simp only [functionFieldMapBaseChange_genericY, RingHom.id_apply]

open scoped WeierstrassCurve in
/-- The function-field maps induced by coefficient maps respect composition. -/
theorem WeierstrassCurve.functionFieldMapBaseChange_comp {k K L M : Type*}
    [Field k] [Field K] [Field L] [Field M] [Algebra k K] [Algebra k L] [Algebra k M]
    (W : WeierstrassCurve k) (f : K →ₐ[k] L) (g : L →ₐ[k] M) :
    (W.functionFieldMapBaseChange g).comp (W.functionFieldMapBaseChange f) =
      W.functionFieldMapBaseChange (g.comp f) := by
  apply Affine.FunctionField.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, functionFieldMapBaseChange_algebraMap, AlgHom.comp_apply]
  · simp only [RingHom.comp_apply, functionFieldMapBaseChange_genericX]
  · simp only [RingHom.comp_apply, functionFieldMapBaseChange_genericY]

open scoped WeierstrassCurve in
/-- Successive coefficient maps on a function equal the map induced by their composite. -/
@[simp]
theorem WeierstrassCurve.functionFieldMapBaseChange_mapBaseChange {k K L M : Type*}
    [Field k] [Field K] [Field L] [Field M] [Algebra k K] [Algebra k L] [Algebra k M]
    (W : WeierstrassCurve k) (f : K →ₐ[k] L) (g : L →ₐ[k] M)
    (z : (W⁄K).toAffine.FunctionField) :
    W.functionFieldMapBaseChange g (W.functionFieldMapBaseChange f z) =
      W.functionFieldMapBaseChange (g.comp f) z :=
  RingHom.congr_fun (W.functionFieldMapBaseChange_comp f g) z

end
