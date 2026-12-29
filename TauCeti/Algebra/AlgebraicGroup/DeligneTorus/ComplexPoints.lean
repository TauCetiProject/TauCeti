/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Kernel
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
import Mathlib.Algebra.Algebra.Hom.Rat
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Coordinate

/-!
# Density of the real and complex points of the Deligne torus

The real points of the Deligne torus `S` are Zariski dense: a function on `S` vanishing at every
real point is zero. This is the case `ℂ / ℝ` of the density of the rational points of a Weil
restriction of `𝔾ₘ` over an infinite field. So a homomorphism from `S` to a real affine group is
determined by its effect on real points. In particular the complex points of `S` are Zariski dense,
and a homomorphism from `S` to the real form of an affine group over `ℚ` is determined by the values
of the rational coordinate functions at the complex points of `S`.

## Main results

* `TauCeti.DeligneTorus.eq_zero_of_forall_realPoint_eq_zero`,
  `TauCeti.DeligneTorus.ext_realPoint`: elements of `O(S)` are determined by their values at the
  real points.
* `TauCeti.DeligneTorus.hom_ext_realPoint`: so are homomorphisms from `S` to a real affine group.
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

/-- Two elements of `O(S)` with the same value at every real point are equal. -/
theorem ext_realPoint {x y : S} (h : ∀ g : WithConv (S →ₐ[ℝ] ℝ), g.ofConv x = g.ofConv y) :
    x = y :=
  Algebra.WeilRestriction.eq_of_forall_algHom_apply_eq fun g ↦ h (toConv g)

/-- **The real points of the Deligne torus are dense**: an element of `O(S)` vanishing at every
real point is zero. -/
theorem eq_zero_of_forall_realPoint_eq_zero {x : S}
    (h : ∀ g : WithConv (S →ₐ[ℝ] ℝ), g.ofConv x = 0) : x = 0 :=
  ext_realPoint fun g ↦ by rw [h, map_zero]

/-- **A homomorphism from the Deligne torus to a real affine group is determined by its effect on
real points.** -/
theorem hom_ext_realPoint {H : _root_.CommHopfAlgCat.{0} ℝ}
    {h h' : H ⟶ _root_.CommHopfAlgCat.of ℝ S}
    (hh : ∀ s : WithConv (S →ₐ[ℝ] ℝ), BialgHom.mapDomain h.hom s = BialgHom.mapDomain h'.hom s) :
    h = h' :=
  _root_.CommHopfAlgCat.hom_ext <| BialgHom.ext fun x ↦ ext_realPoint fun s ↦ by
    simpa using congrArg (fun p ↦ p.ofConv x) (hh s)

/-- **The complex points of the Deligne torus are dense**: an element of `O(S)` vanishing at every
complex point is zero. -/
theorem eq_zero_of_forall_complexPoint_eq_zero {x : S}
    (h : ∀ g : WithConv (S →ₐ[ℝ] ℂ), g.ofConv x = 0) : x = 0 :=
  eq_zero_of_forall_realPoint_eq_zero fun g ↦ Complex.ofReal_eq_zero.1 <| by
    simpa using h (AlgHom.mapValue (H := S) (Algebra.ofId ℝ ℂ) g)

/-- Two elements of `O(S)` with the same value at every complex point are equal. -/
theorem ext_complexPoint {x y : S} (h : ∀ g : WithConv (S →ₐ[ℝ] ℂ), g.ofConv x = g.ofConv y) :
    x = y :=
  sub_eq_zero.mp (eq_zero_of_forall_complexPoint_eq_zero fun g ↦ by rw [map_sub, h, sub_self])

/-- Two homomorphisms `S → G_ℝ`, for an affine group `G` over `ℚ`, are equal when every rational
coordinate function on `G` has the same value along both at every complex point of `S`. -/
theorem hom_ext_complexPoint {H : _root_.CommHopfAlgCat.{0} ℚ}
    {h h' : CommHopfAlgCat.baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S}
    (hh : ∀ (g : WithConv (S →ₐ[ℝ] ℂ)) (x : H),
      g.ofConv (h.hom ((1 : ℝ) ⊗ₜ[ℚ] x)) = g.ofConv (h'.hom ((1 : ℝ) ⊗ₜ[ℚ] x))) :
    h = h' := by
  refine _root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun y ↦ ?_)
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' => rw [map_add, map_add, hy, hy']
  | tmul r x =>
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul,
      ext_complexPoint fun g ↦ hh g x]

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
