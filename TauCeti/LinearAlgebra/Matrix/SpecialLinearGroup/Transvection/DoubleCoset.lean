/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo

/-!
# Lower transvections in the double coset of `diag(ϖ, ϖ⁻¹)`

Let `f : O → R` be a homomorphism of commutative rings and let `ϖ ∈ O` have a unit `u` of `R` as
its image. Write `P` for the image of `SL₂(O)` in `SL₂(R)` and `t = diag(u, u⁻¹)`. This file
decides when the lower transvection `!![1, 0; u⁻¹ f(a), 1]`, for `a ∈ O`, lies in the double
coset `P t P`: if `f` is injective, this happens exactly when `ϖ` and `a` are coprime in `O`.

The example to keep in mind is `O = S⟦X⟧`, `R = S⸨X⸩` and `ϖ = X` for a commutative ring `S`.
For `a ∈ S`, the elements `X` and `a` are coprime in `S⟦X⟧` exactly when `a` is a unit of `S`,
so the lower transvection `!![1, 0; X⁻¹ a, 1]` lies in the double coset of `diag(X, X⁻¹)` for
`SL₂(S⟦X⟧)` exactly when `a` is a unit. This is the relative position of the points of the
rank-one Schubert curve `a ↦ !![1, 0; X⁻¹ a, 1]` in the loop Grassmannian of `SL₂`.

If `x ϖ + y a = 1`, then
`!![1, 0; u⁻¹ f(a), 1] = !![-1, -ϖ y; 0, -1] · t · !![-x, y; -a, -ϖ]`, with both outer factors in
`SL₂(O)`. Conversely, multiplying `t = p g q` by `u` exhibits the entry `1 = u u⁻¹` of `u t` as an
`O`-linear combination of the entries of `u g = !![ϖ, 0; a, ϖ]`.

## Main results

* `Matrix.SpecialLinearGroup.transvection_mem_doubleCoset_diag2nUnit`: if `ϖ` and `a` are coprime,
  the lower transvection lies in the double coset, for any `f`.
* `Matrix.SpecialLinearGroup.transvection_mem_doubleCoset_diag2nUnit_iff`: for injective `f` the
  converse holds.

## References

* M. Kisin and R. Zhou, *Independence of `ℓ` for Frobenius conjugacy classes attached to abelian
  varieties*, proof of Proposition 5.2.3, Case 1.
-/

public section

open DoubleCoset

namespace Matrix.SpecialLinearGroup

variable {O R : Type*} [CommRing O] [CommRing R] (f : O →+* R) {ϖ : O} {u : Rˣ} {a : O}

/-- Let `ϖ ∈ O` have a unit `u` of `R` as its image. If `ϖ` and `a` are coprime in `O`, then the
lower transvection `!![1, 0; u⁻¹ f(a), 1]` lies in the double coset of `diag(u, u⁻¹)` for the
image of `SL₂(O)`. -/
theorem transvection_mem_doubleCoset_diag2nUnit (hu : (u : R) = f ϖ) (h : IsCoprime ϖ a) :
    transvection (one_ne_zero' (Fin 2)) (↑u⁻¹ * f a) ∈
      doubleCoset (diag2nUnit (zero_ne_one' (Fin 2)) u) (map (n := Fin 2) f).range
        (map (n := Fin 2) f).range := by
  obtain ⟨x, y, hxy⟩ := h
  have hu' : (u : R) * ↑u⁻¹ = 1 := u.mul_inv
  have hxy' : f x * u + f y * f a = 1 := by simpa [hu] using congrArg f hxy
  refine mem_doubleCoset.mpr ⟨map f (.mk !![-1, -(ϖ * y); 0, -1] (by simp)), ⟨_, rfl⟩,
    map f (.mk !![-x, y; -a, -ϖ] (by simp [det_fin_two_of]; linear_combination hxy)), ⟨_, rfl⟩, ?_⟩
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, map_apply_coe, ← hu]
  grind

/-- Let `ϖ ∈ O` have a unit `u` of `R` as its image under an injective homomorphism `f`. If the
lower transvection `!![1, 0; u⁻¹ f(a), 1]` lies in the double coset of `diag(u, u⁻¹)` for the
image of `SL₂(O)`, then `ϖ` and `a` are coprime in `O`. -/
theorem isCoprime_of_transvection_mem_doubleCoset_diag2nUnit (hf : Function.Injective f)
    (hu : (u : R) = f ϖ)
    (h : transvection (one_ne_zero' (Fin 2)) (↑u⁻¹ * f a) ∈
      doubleCoset (diag2nUnit (zero_ne_one' (Fin 2)) u) (map (n := Fin 2) f).range
        (map (n := Fin 2) f).range) :
    IsCoprime ϖ a := by
  obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, h⟩ := mem_doubleCoset.mp h
  -- `u⁻¹`, the `(1, 1)` entry of `diag(u, u⁻¹) = p⁻¹ g q⁻¹`, is computed from the entries of `g`.
  have ht : diag2nUnit (zero_ne_one' (Fin 2)) u =
      map f p⁻¹ * transvection (one_ne_zero' (Fin 2)) (↑u⁻¹ * f a) * map f q⁻¹ := by
    rw [h, map_inv, map_inv]
    group
  generalize p⁻¹ = p at ht
  generalize q⁻¹ = q at ht
  have h11 := congrArg (fun g : SpecialLinearGroup (Fin 2) R ↦ (u : R) * g 1 1) ht
  simp only [diag2nUnit_coe, diagonal_apply_eq, one_ne_zero, ↓reduceIte, Units.mul_inv, coe_mul,
    map_apply_coe, coe_transvection_one_zero, Matrix.mul_apply, map_apply, of_apply, cons_val',
    cons_val_fin_one, Fin.sum_univ_two, cons_val_zero, cons_val_one, mul_one, mul_zero,
    zero_add] at h11
  refine ⟨p 1 0 * q 0 1 + p 1 1 * q 1 1, p 1 1 * q 0 1, hf ?_⟩
  simp only [map_add, map_mul, map_one, ← hu]
  linear_combination -h11 - f (p 1 1) * f (q 0 1) * f a * u.mul_inv

/-- **Lower transvections in the double coset of `diag(ϖ, ϖ⁻¹)`.** Let `f : O → R` be an injective
homomorphism of commutative rings, and let `ϖ ∈ O` have a unit `u` of `R` as its image. The lower
transvection `!![1, 0; u⁻¹ f(a), 1]` lies in the double coset of `diag(u, u⁻¹)` for the image of
`SL₂(O)` exactly when `ϖ` and `a` are coprime in `O`. -/
theorem transvection_mem_doubleCoset_diag2nUnit_iff (hf : Function.Injective f)
    (hu : (u : R) = f ϖ) :
    transvection (one_ne_zero' (Fin 2)) (↑u⁻¹ * f a) ∈
      doubleCoset (diag2nUnit (zero_ne_one' (Fin 2)) u) (map (n := Fin 2) f).range
        (map (n := Fin 2) f).range ↔ IsCoprime ϖ a :=
  ⟨isCoprime_of_transvection_mem_doubleCoset_diag2nUnit f hf hu,
    transvection_mem_doubleCoset_diag2nUnit f hu⟩

end Matrix.SpecialLinearGroup
