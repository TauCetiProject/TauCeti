/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Kernel
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
import Mathlib.Algebra.Algebra.Hom.Rat
import TauCeti.Algebra.MonoidAlgebra.CharEval.Pairing

/-!
# Density of the real and complex points of the Deligne torus

The real points of the Deligne torus `S` are Zariski dense: a function on `S` vanishing at every
real point is zero, because the restrictions `z ↦ z ^ p * conj z ^ q` to `S(ℝ) = ℂˣ` of the
characters of `S(ℂ)` are linearly independent. So a homomorphism from `S` to a real affine group is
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

/-- **The real points of the Deligne torus are dense**: an element of `O(S)` vanishing at every
real point is zero. -/
theorem eq_zero_of_forall_realPoint_eq_zero {x : S}
    (h : ∀ g : WithConv (S →ₐ[ℝ] ℝ), g.ofConv x = 0) : x = 0 := by
  -- The characters of `S(ℂ)` are pairwise distinct on `S(ℝ)`, and they evaluate
  -- `O(S_ℂ) = ℂ[ℤ × ℤ]`.
  let P : Multiplicative (ℤ × ℤ) →* WithConv (S →ₐ[ℝ] ℝ) →* ℂ :=
    (MonoidHom.compHom (Units.coeHom ℂ)).comp
      ((MonoidHom.compHom' (AlgHom.mapValue (H := S) (Algebra.ofId ℝ ℂ))).comp (characterGroup ℂ))
  have hP : Function.Injective P := fun pq pq' heq ↦
    characterGroup_comp_mapValue_injective
      (MonoidHom.ext fun g ↦ Units.ext (DFunLike.congr_fun heq g))
  have hlift (g : WithConv (S →ₐ[ℝ] ℝ)) : MonoidAlgebra.lift ℂ ℂ _ (P.flip g) =
      (AlgHom.liftEquiv ℝ ℂ S ℂ ((Algebra.ofId ℝ ℂ).comp g.ofConv)).comp
        splittingBialgEquiv.symm :=
    MonoidAlgebra.algHom_ext (fun pq ↦ by
      simpa [P, -splittingBialgEquiv_symm_single] using
        (liftEquiv_splittingBialgEquiv_symm_single
          (AlgHom.mapValue (H := S) (Algebra.ofId ℝ ℂ) g) pq).symm) (by ext)
  refine splittingPoint_injective ?_
  rw [map_zero, ← splittingBialgEquiv_one_tmul]
  refine MonoidAlgebra.eq_of_forall_lift_mul_flip_eq (r := 1) (fun _ ↦ one_ne_zero) hP.injOn
    fun g ↦ ?_
  rw [one_mul, hlift, map_zero]
  simp [-splittingBialgEquiv_one_tmul, h g]

/-- Two elements of `O(S)` with the same value at every real point are equal. -/
theorem ext_realPoint {x y : S} (h : ∀ g : WithConv (S →ₐ[ℝ] ℝ), g.ofConv x = g.ofConv y) :
    x = y :=
  sub_eq_zero.mp (eq_zero_of_forall_realPoint_eq_zero fun g ↦ by rw [map_sub, h, sub_self])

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
