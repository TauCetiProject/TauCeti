/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import TauCeti.Geometry.Hodge.Conjugation.Star
public import TauCeti.Geometry.Hodge.DolbeaultComplex.Deligne.TypeZero

/-!
# The real Deligne cohomology of a point

The differential forms on a point are the complex numbers, in type `(0, 0)`, with complex
conjugation. Write `ℝ(p) = (2πi)ᵖ ℝ`. The real Deligne cohomology of the point is

* `H⁰(pt, p) = ℝ(p)` for `p ≤ 0`, in particular `H⁰(pt, 0) = ℝ`;
* `H¹(pt, p) = ℂ / ℝ(p)` for `0 < p`, in particular `H¹(pt, 1) = ℂ / iℝ ≃ ℝ` by the real part;

and zero in all other twists and degrees. Each of the nonzero groups is a real line.

A nonzero complex number `u` has a class in `H¹(pt, 1)`, represented by `log |u|`. It is the class
in `ℂ / ℝ(1)` of any logarithm of `u`: the logarithms of `u` differ by elements of `2πiℤ ⊆ ℝ(1)`,
and the real part of each of them is `log |u|`. For instance `u = 2` has the value `log 2`, and
`u = i` has the value `0`.

Every real Dolbeault algebra with an identity receives a multiplicative morphism from that of the
point, the inclusion of the constants.

## Main definitions

* `TauCeti.Hodge.pointDolbeaultAlgebra`: the real Dolbeault algebra of a point.
* `TauCeti.Hodge.DolbeaultAlgebra.unitHom`: the morphism `ℂ → A` of Dolbeault complexes to a real
  Dolbeault algebra `A` with an identity.
* `TauCeti.Hodge.realEquivPointDeligneCohomologyZero`: the isomorphism `ℝ ≃ H⁰(pt, 0)`.
* `TauCeti.Hodge.pointDeligneCohomologyOneEquivReal`: the isomorphism `H¹(pt, 1) ≃ ℝ` given by the
  real part on `ℂ / ℝ(1)`.
* `TauCeti.Hodge.pointUnitClass`: the homomorphism `ℂˣ → H¹(pt, 1)`, `u ↦ [log |u|]`.

## Main results

* `TauCeti.Hodge.finrank_deligneCohomology_pointDolbeaultAlgebra`: the dimension of `Hⁿ(pt, p)`.
* `TauCeti.Hodge.pointUnitClass_exp`: the class of `exp z` is the class of `z` in `ℂ / ℝ(1)`.
* `TauCeti.Hodge.pointDeligneCohomologyOneEquivReal_pointUnitClass`: the class of `u` has the value
  `log |u|`.
* `TauCeti.Hodge.deligneCohomologyMul_pointUnitClass`: the product of the classes of two units is
  zero.

## References

* J. I. Burgos Gil, J. Kramer, U. Kühn, *Cohomological arithmetic Chow rings*, J. Inst. Math.
  Jussieu 6 (2007), §5.
-/

public section

namespace TauCeti.Hodge

open DolbeaultComplex InternalGrading

/-- The real Dolbeault algebra of a point: the complex numbers in type `(0, 0)`, with complex
conjugation. -/
noncomputable def pointDolbeaultAlgebra :
    DolbeaultAlgebra (concentrated ℂ ℂ (0 : ℤ × ℤ)).piece :=
  .ofConjugation (.ofStar ℂ) fun x y ↦ by simp

/-- The real Dolbeault complex underlying the Dolbeault algebra of a point. In particular the
operators `∂` and `∂bar` vanish. -/
@[simp]
theorem pointDolbeaultAlgebra_toDolbeaultComplex :
    pointDolbeaultAlgebra.toDolbeaultComplex = .ofConjugation (.ofStar ℂ) := by
  simp [pointDolbeaultAlgebra]

/-- The conjugation of the Dolbeault algebra of a point is complex conjugation. -/
theorem pointDolbeaultAlgebra_conj : pointDolbeaultAlgebra.conj = .ofStar ℂ := by
  simp

/-! ### The constants in a Dolbeault algebra -/

namespace DolbeaultAlgebra

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℤ × ℤ → Submodule ℂ A}
  [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] (X : DolbeaultAlgebra 𝒜)

/-- The inclusion `z ↦ z • 1` of the constants in a real Dolbeault algebra with an identity, as a
morphism of Dolbeault complexes from the Dolbeault algebra of a point. -/
noncomputable def unitHom :
    DolbeaultComplex.Hom pointDolbeaultAlgebra.toDolbeaultComplex X.toDolbeaultComplex where
  toLinearMap := Algebra.linearMap ℂ A
  map_mem' {i z} hz := by
    obtain rfl | rfl := (mem_concentrated_piece ℂ ℂ).1 hz
    · rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (X.mem_zero_zero_of_mul_eq one_mul)
    · simp
  map_conj' z := by
    simp [Algebra.algebraMap_eq_smul_one, LinearEquiv.map_smulₛₗ,
      X.conj_eq_of_mul_eq (X.mem_zero_zero_of_mul_eq one_mul) one_mul]
  map_del' z := by
    simp [Algebra.algebraMap_eq_smul_one,
      X.del_eq_zero_of_mul_eq (X.mem_zero_zero_of_mul_eq one_mul) one_mul]
  map_delBar' z := by
    simp [Algebra.algebraMap_eq_smul_one,
      X.delBar_eq_zero_of_mul_eq (X.mem_zero_zero_of_mul_eq one_mul) one_mul]

/-- The inclusion of the constants sends `z` to `z` as an element of the algebra. -/
@[simp]
theorem unitHom_apply (z : ℂ) : X.unitHom z = algebraMap ℂ A z :=
  (rfl)

/-- The inclusion of the constants is multiplicative. It therefore induces ring homomorphisms on
Deligne cohomology, by `TauCeti.Hodge.DolbeaultComplex.Hom.deligneCohomologyNonUnitalRingHom`. -/
theorem unitHom_mul (z w : ℂ) : X.unitHom (z * w) = X.unitHom z * X.unitHom w := by
  simp

/-- The inclusion of the constants preserves the identity. -/
theorem unitHom_one : X.unitHom 1 = 1 := by
  simp

end DolbeaultAlgebra

/-! ### The groups -/

/-- The dimension of the Deligne cohomology `Hⁿ(pt, p)` of a point: it is `1` in degree `0` for
`p ≤ 0` and in degree `1` for `0 < p`, and `0` otherwise. -/
theorem finrank_deligneCohomology_pointDolbeaultAlgebra (p n : ℤ) :
    Module.finrank ℝ (pointDolbeaultAlgebra.deligneCohomology p n) =
      if n = 0 ∧ p ≤ 0 ∨ n = 1 ∧ 0 < p then 1 else 0 := by
  have h := fun (i : ℤ × ℤ) ↦ concentrated_piece_of_ne ℂ ℂ (i₀ := 0) (i := i)
  have hfin (q : ℤ) : Module.finrank ℝ (pointDolbeaultAlgebra.conj.twist q) = 1 := by
    rw [pointDolbeaultAlgebra_conj, Conjugation.finrank_twist_ofStar_complex]
  split_ifs with hpn
  · rcases hpn with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
    · rw [← (twistEquivDeligneCohomologyZeroOfConcentrated _ h hp).finrank_eq, hfin]
    · rw [← (quotientTwistEquivDeligneCohomologyOneOfConcentrated _ h hp).finrank_eq,
        (pointDolbeaultAlgebra.conj.quotientTwistEquiv p).finrank_eq, hfin]
  · have := ModuleCat.isZero_iff_subsingleton.1
      (pointDolbeaultAlgebra.isZero_deligneCohomology_of_concentrated h (p := p) (n := n)
        (by omega) (by omega))
    exact Module.finrank_zero_of_subsingleton

/-- **The Deligne cohomology `H⁰(pt, 0)` of a point is `ℝ`.** -/
noncomputable def realEquivPointDeligneCohomologyZero :
    ℝ ≃ₗ[ℝ] pointDolbeaultAlgebra.deligneCohomology 0 0 :=
  (Complex.selfAdjointEquiv.symm.trans (Conjugation.twistOfStarZeroEquiv ℂ).symm).trans <|
    (LinearEquiv.ofEq _ _ (by rw [pointDolbeaultAlgebra_conj])).trans
      (pointDolbeaultAlgebra.twistEquivDeligneCohomologyZeroOfConcentrated
        (fun _ ↦ concentrated_piece_of_ne ℂ ℂ) le_rfl)

/-- The isomorphism `ℝ ≃ H⁰(pt, 0)` sends `r` to the class of `r` as a vector of `ℝ(0)`. -/
@[simp]
theorem realEquivPointDeligneCohomologyZero_apply (r : ℝ) :
    realEquivPointDeligneCohomologyZero r =
      pointDolbeaultAlgebra.twistEquivDeligneCohomologyZeroOfConcentrated
        (fun _ ↦ concentrated_piece_of_ne ℂ ℂ) le_rfl ⟨r, by simp⟩ := by
  rw [realEquivPointDeligneCohomologyZero, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  exact congrArg _ (Subtype.ext (by simp))

/-- **The Deligne cohomology `H¹(pt, 1)` of a point is `ℝ`**, through the real part on
`ℂ / ℝ(1) = ℂ / iℝ`. -/
noncomputable def pointDeligneCohomologyOneEquivReal :
    pointDolbeaultAlgebra.deligneCohomology 1 1 ≃ₗ[ℝ] ℝ :=
  (pointDolbeaultAlgebra.quotientTwistEquivDeligneCohomologyOneOfConcentrated
      (fun _ ↦ concentrated_piece_of_ne ℂ ℂ) one_pos).symm.trans <|
    (pointDolbeaultAlgebra.conj.quotientTwistEquiv 1).trans <|
      (LinearEquiv.ofEq _ _ (by rw [pointDolbeaultAlgebra_conj, sub_self])).trans <|
        (Conjugation.twistOfStarZeroEquiv ℂ).trans Complex.selfAdjointEquiv

/-- The isomorphism `H¹(pt, 1) ≃ ℝ` sends the class of `z` in `ℂ / ℝ(1)` to the real part of
`z`. -/
@[simp]
theorem pointDeligneCohomologyOneEquivReal_mk (z : ℂ) :
    pointDeligneCohomologyOneEquivReal
        (pointDolbeaultAlgebra.quotientTwistEquivDeligneCohomologyOneOfConcentrated
          (fun _ ↦ concentrated_piece_of_ne ℂ ℂ) one_pos (Submodule.Quotient.mk z)) = z.re := by
  simp only [pointDeligneCohomologyOneEquivReal, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, Complex.selfAdjointEquiv_apply,
    Conjugation.coe_twistOfStarZeroEquiv, LinearEquiv.coe_ofEq_apply,
    Conjugation.coe_quotientTwistEquiv_mk, sub_self]
  rw [pointDolbeaultAlgebra_conj, Conjugation.twistProj_ofStar_of_even .zero, Complex.coe_realPart,
    Complex.ofReal_re]

/-- The inverse isomorphism `ℝ ≃ H¹(pt, 1)` sends `r` to the class of `r` in `ℂ / ℝ(1)`. -/
@[simp]
theorem pointDeligneCohomologyOneEquivReal_symm_apply (r : ℝ) :
    pointDeligneCohomologyOneEquivReal.symm r =
      pointDolbeaultAlgebra.quotientTwistEquivDeligneCohomologyOneOfConcentrated
        (fun _ ↦ concentrated_piece_of_ne ℂ ℂ) one_pos (Submodule.Quotient.mk (r : ℂ)) :=
  pointDeligneCohomologyOneEquivReal.injective (by simp)

/-! ### The class of a unit -/

/-- The class in `H¹(pt, 1)` of a nonzero complex number `u`, represented by `log |u|`, as a
homomorphism from the multiplicative group of `ℂ`. -/
noncomputable def pointUnitClass :
    Additive ℂˣ →+ pointDolbeaultAlgebra.deligneCohomology 1 1 :=
  pointDeligneCohomologyOneEquivReal.symm.toLinearMap.toAddMonoidHom.comp <|
    AddMonoidHom.mk' (fun u ↦ Real.log ‖(u.toMul : ℂ)‖) fun u v ↦ by
      rw [toMul_add, Units.val_mul, norm_mul,
        Real.log_mul (norm_ne_zero_iff.2 u.toMul.ne_zero) (norm_ne_zero_iff.2 v.toMul.ne_zero)]

/-- **The value of the class of a unit**: under `H¹(pt, 1) ≃ ℝ` the class of `u` has the value
`log |u|`. -/
@[simp]
theorem pointDeligneCohomologyOneEquivReal_pointUnitClass (u : ℂˣ) :
    pointDeligneCohomologyOneEquivReal (pointUnitClass (.ofMul u)) = Real.log ‖(u : ℂ)‖ :=
  pointDeligneCohomologyOneEquivReal.apply_symm_apply _

/-- The class of `u` is represented in `D¹(pt, 1)` by the real number `log |u|`. -/
theorem pointUnitClass_ofMul (u : ℂˣ) :
    pointUnitClass (.ofMul u) =
      pointDolbeaultAlgebra.quotientTwistEquivDeligneCohomologyOneOfConcentrated
        (fun _ ↦ concentrated_piece_of_ne ℂ ℂ) one_pos
        (Submodule.Quotient.mk (Real.log ‖(u : ℂ)‖ : ℂ)) := by
  rw [← pointDeligneCohomologyOneEquivReal_symm_apply, LinearEquiv.eq_symm_apply,
    pointDeligneCohomologyOneEquivReal_pointUnitClass]

/-- **The exponential class**: if `u = exp z`, the class of `u` in `H¹(pt, 1) = ℂ / ℝ(1)` is the
class of its logarithm `z`. -/
theorem pointUnitClass_exp (z : ℂ) :
    pointUnitClass (.ofMul (Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z))) =
      pointDolbeaultAlgebra.quotientTwistEquivDeligneCohomologyOneOfConcentrated
        (fun _ ↦ concentrated_piece_of_ne ℂ ℂ) one_pos (Submodule.Quotient.mk z) :=
  pointDeligneCohomologyOneEquivReal.injective (by simp [Complex.norm_exp])

/-- The class of `u` in `H¹(pt, 1)` vanishes exactly when `u` has absolute value `1`. -/
theorem pointUnitClass_eq_zero_iff (u : ℂˣ) :
    pointUnitClass (.ofMul u) = 0 ↔ ‖(u : ℂ)‖ = 1 := by
  rw [← pointDeligneCohomologyOneEquivReal.map_eq_zero_iff,
    pointDeligneCohomologyOneEquivReal_pointUnitClass]
  refine ⟨Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 u.ne_zero), fun h ↦ by simp [h]⟩

/-- The product in `H²(pt, 2)` of the classes of two units vanishes: for instance, so does the
product of the classes of `2` and `3`. -/
theorem deligneCohomologyMul_pointUnitClass (a b : Additive ℂˣ) :
    pointDolbeaultAlgebra.deligneCohomologyMul 1 1 1 1 (pointUnitClass a) (pointUnitClass b) = 0 :=
  DolbeaultAlgebra.deligneCohomologyMul_one_one_of_concentrated
    (fun _ ↦ concentrated_piece_of_ne ℂ ℂ) 1 1 _ _

end TauCeti.Hodge
