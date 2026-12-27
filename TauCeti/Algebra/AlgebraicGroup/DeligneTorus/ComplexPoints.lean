/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Kernel
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
import Mathlib.Algebra.Algebra.Hom.Rat
import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.RealPoints
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Density of the complex points of the Deligne torus

The complex points of the Deligne torus `S` are Zariski dense: a function on `S` vanishing at every
complex point vanishes in particular on the real points. Their density gives the result by
injectivity of scalar extension. For any ring `k` mapping to `ℝ`, the values of the coordinate
functions over `k` at complex points determine a homomorphism from `S` to the base change of
an affine group over `k`.

## Main results

* `TauCeti.DeligneTorus.eq_zero_of_forall_complexPoint_eq_zero`,
  `TauCeti.DeligneTorus.ext_complexPoint`: elements of `O(S)` are determined by their values at the
  complex points.
* `TauCeti.DeligneTorus.hom_ext_complexPoint`,
  `TauCeti.DeligneTorus.hom_ext_complexPoint_of_genericMatrix`: so are homomorphisms `S → G_ℝ`,
  and for `G = GL_d` it suffices to compare matrices.
-/

public section

open CategoryTheory WithConv TauCeti.GeneralLinear
open scoped TensorProduct

namespace TauCeti

namespace DeligneTorus

/-- **The complex points of the Deligne torus are dense**: an element of `O(S)` vanishing at every
complex point is zero. -/
theorem eq_zero_of_forall_complexPoint_eq_zero {x : S}
    (h : ∀ g : WithConv (S →ₐ[ℝ] ℂ), g.ofConv x = 0) : x = 0 := by
  apply Algebra.TensorProduct.includeRight_injective (algebraMap ℝ ℂ).injective
  rw [map_zero]
  exact eq_zero_of_forall_realPoint_eq_zero _ fun f ↦ by
    simpa using h (AlgHom.mapValue (Algebra.ofId ℝ ℂ) f)

/-- Two elements of `O(S)` with the same value at every complex point are equal. -/
theorem ext_complexPoint {x y : S} (h : ∀ g : WithConv (S →ₐ[ℝ] ℂ), g.ofConv x = g.ofConv y) :
    x = y :=
  sub_eq_zero.mp (eq_zero_of_forall_complexPoint_eq_zero fun g ↦ by rw [map_sub, h, sub_self])

/-- For an affine group `G` over any ring `k` mapping to `ℝ`, two homomorphisms `S → G_ℝ` agree
if every coordinate function defined over `k` has the same value along both at all complex
points of `S`. In particular, `k` can be a number field with a chosen real embedding. -/
theorem hom_ext_complexPoint {k : Type*} [CommRing k] [Algebra k ℝ]
    {H : _root_.CommHopfAlgCat.{0} k}
    {h h' : CommHopfAlgCat.baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S}
    (hh : ∀ (g : WithConv (S →ₐ[ℝ] ℂ)) (x : H),
      g.ofConv (h.hom ((1 : ℝ) ⊗ₜ[k] x)) = g.ofConv (h'.hom ((1 : ℝ) ⊗ₜ[k] x))) :
    h = h' := by
  refine _root_.CommHopfAlgCat.hom_ext (BialgHom.coe_linearMap_injective ?_)
  exact LinearMap.ext_one_tmul fun x ↦ ext_complexPoint fun g ↦ hh g x

/-- Two homomorphisms `S → GL_{d,ℝ}` are equal when they have the same matrix at every complex point
of `S`. -/
theorem hom_ext_complexPoint_of_genericMatrix {d : ℕ}
    {h h' : CommHopfAlgCat.baseChange (K := ℝ) (coordinateHopfAlgebra ℚ d) ⟶
      _root_.CommHopfAlgCat.of ℝ S}
    (hh : ∀ (g : WithConv (S →ₐ[ℝ] ℂ)) (i j : Fin d),
      g.ofConv (rationalCoordinateMap h (genericMatrix ℚ d i j)) =
        g.ofConv (rationalCoordinateMap h' (genericMatrix ℚ d i j))) :
    h = h' := by
  refine hom_ext_complexPoint fun g x ↦ ?_
  have key : ((g.ofConv : S →+* ℂ).comp (rationalCoordinateMap h)).toRatAlgHom =
      ((g.ofConv : S →+* ℂ).comp (rationalCoordinateMap h')).toRatAlgHom :=
    coordinateHopfAlgebra_algHom_ext_of_map_genericMatrix ℚ d
      (Matrix.ext fun i j ↦ hh g i j)
  rw [← rationalCoordinateMap_apply, ← rationalCoordinateMap_apply]
  exact DFunLike.congr_fun key x

end DeligneTorus

end TauCeti
