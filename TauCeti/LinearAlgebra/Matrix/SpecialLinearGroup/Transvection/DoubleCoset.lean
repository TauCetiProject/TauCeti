/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
public import TauCeti.RingTheory.LaurentSeries.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
import TauCeti.RingTheory.PowerSeries.Dvd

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
* `Matrix.SpecialLinearGroup.transvection_hahnSeriesSingle_mem_doubleCoset_diag2nUnit_unitX_iff`:
  the case `O = S⟦X⟧`, `ϖ = X`: the lower transvection `!![1, 0; X⁻¹ a, 1]` with `a ∈ S` lies in
  the double coset of `diag(X, X⁻¹)` exactly when `a` is a unit.

## References

* M. Kisin and R. Zhou, *Independence of `ℓ` for Frobenius conjugacy classes attached to abelian
  varieties*, proof of Proposition 5.2.3, Case 1.
-/

public section

open DoubleCoset LaurentSeries
open TauCeti.LaurentSeries (unitX)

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
  have hxy' : f x * u + f y * f a = 1 := by simpa [hu] using congrArg f hxy
  refine mem_doubleCoset.mpr ⟨map f (.mk !![-1, -(ϖ * y); 0, -1] (by simp)), ⟨_, rfl⟩,
    map f (.mk !![-x, y; -a, -ϖ] (by simp [det_fin_two_of]; linear_combination hxy)), ⟨_, rfl⟩, ?_⟩
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, map_apply_coe, ← hu]
  -- Only the `(0, 0)` entry `1 = u f(x) + u f(y) u⁻¹ f(a)` is left: it is `f(x ϖ + y a) = 1`.
  linear_combination -hxy' - f y * f a * u.mul_inv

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
  have h11 : (1 : R) =
      u * ((f (p 1 0) + f (p 1 1) * (↑u⁻¹ * f a)) * f (q 0 1) + f (p 1 1) * f (q 1 1)) := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, map_apply_coe, coe_transvection_one_zero] using
      congrArg (fun g : SpecialLinearGroup (Fin 2) R ↦ (u : R) * g 1 1) ht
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

/-- **The lower root element `!![1, 0; X⁻¹ a, 1]` lies in the double coset of `diag(X, X⁻¹)` for
`SL₂(S⟦X⟧)` exactly when `a` is a unit**, for every commutative ring `S`. -/
theorem transvection_hahnSeriesSingle_mem_doubleCoset_diag2nUnit_unitX_iff {S : Type*} [CommRing S]
    {a : S} :
    transvection (one_ne_zero' (Fin 2)) (HahnSeries.single (-1) a : S⸨X⸩) ∈
      doubleCoset (diag2nUnit (zero_ne_one' (Fin 2)) unitX)
        (map (n := Fin 2) (HahnSeries.ofPowerSeries ℤ S)).range
        (map (n := Fin 2) (HahnSeries.ofPowerSeries ℤ S)).range ↔ IsUnit a := by
  have ha : (HahnSeries.single (-1) a : S⸨X⸩) =
      ↑(unitX⁻¹ : S⸨X⸩ˣ) * HahnSeries.ofPowerSeries ℤ S (PowerSeries.C a) := by
    rw [TauCeti.LaurentSeries.val_inv_unitX, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply,
      HahnSeries.single_mul_single]
    simp
  rw [ha, transvection_mem_doubleCoset_diag2nUnit_iff _ HahnSeries.ofPowerSeries_injective
    (ϖ := PowerSeries.X) (by rw [TauCeti.LaurentSeries.val_unitX, HahnSeries.ofPowerSeries_X])]
  simp

end Matrix.SpecialLinearGroup
