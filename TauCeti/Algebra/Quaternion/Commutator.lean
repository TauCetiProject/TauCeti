/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Commutator.Basic
public import TauCeti.Algebra.Quaternion.NormForm
import TauCeti.Algebra.Quaternion.CentralSimple
import TauCeti.Algebra.Quaternion.SpecialLinear
import TauCeti.Algebra.Quaternion.SplittingCriterion
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Commutator

/-!
# Quaternions of reduced norm one are products of commutators

Let `D` be a quaternion algebra over a field `K`. The reduced norm `Dˣ → Kˣ` is a homomorphism to a
commutative group, so it kills commutators. This file proves the converse: a unit of reduced norm
one is a product of commutators. Hence every homomorphism from `Dˣ` to a commutative group is
determined by, and factors through, the reduced norm; in particular every one-dimensional
representation of `Dˣ` is `χ ∘ Nrd` for a character `χ` of the group of reduced norms.

If `D` is a division algebra, a unit `x` of reduced norm one is a single commutator. By Hilbert's
Theorem 90 for the quadratic algebra `K[x]` it is `(star y)⁻¹ * y` for some `y`, and `star y` is
conjugate to `y`. If `D` is split, the statement is that `SL₂(K)` is the commutator subgroup of
`GL₂(K)`, which holds for every field with more than two elements.

## Main results

* `TauCeti.QuaternionAlgebra.mem_commutatorSet_of_normForm_eq_one`: in a quaternion algebra without
  zero divisors, every unit of reduced norm one is a commutator.
* `TauCeti.QuaternionAlgebra.ker_units_map_normFormMonoidHom`: the units of reduced norm one of
  `ℍ[K,a,b]` form the commutator subgroup, for `2`, `a` and `b` invertible in the field `K`.
* `TauCeti.QuaternionAlgebra.isAbelianization_units_map_normFormMonoidHom`: if every element of
  `Kˣ` is a reduced norm, then the reduced norm exhibits `Kˣ` as the abelianization of `ℍ[K,a,b]ˣ`.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge University
  Press (2006), §2.8.
* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §4.
-/

public section

open scoped Quaternion commutatorElement

namespace TauCeti.QuaternionAlgebra

open _root_.QuaternionAlgebra

section Division

variable {K : Type*} [CommRing K] {c₁ c₂ c₃ : K}

/-- **Hilbert's Theorem 90** for a quaternion `x` of reduced norm one: there is a nonzero `y` with
`star y * x = y`. For `x = -1` take `y = i - star i`, and `y = 1 + x` otherwise. -/
private theorem exists_star_mul_eq {x : ℍ[K,c₁,c₂,c₃]} (hx : normForm c₁ c₂ c₃ x = 1)
    (hx1 : x ≠ 1) : ∃ y, y ≠ 0 ∧ star y * x = y := by
  by_cases h : 1 + x = 0
  · obtain rfl : x = -1 := (neg_eq_of_add_eq_zero_right h).symm
    refine ⟨⟨-c₂, 2, 0, 0⟩, fun h0 ↦ hx1 ?_, ?_⟩
    · have h2 : (2 : K) = 0 := congrArg imI h0
      ext <;> simp
      linear_combination -h2
    · ext <;> simp
      ring
  · refine ⟨1 + x, h, ?_⟩
    rw [star_add, star_one, add_mul, star_mul_self, hx]
    simp [add_comm]

/-- **Norm-one quaternions are commutators.** In a quaternion algebra in which every nonzero element
is invertible, a unit of reduced norm one is a commutator. -/
theorem mem_commutatorSet_of_normForm_eq_one (hD : ∀ x : ℍ[K,c₁,c₂,c₃], x ≠ 0 → IsUnit x)
    {x : ℍ[K,c₁,c₂,c₃]ˣ} (hx : normForm c₁ c₂ c₃ (x : ℍ[K,c₁,c₂,c₃]) = 1) :
    x ∈ commutatorSet ℍ[K,c₁,c₂,c₃]ˣ := by
  have : NoZeroDivisors ℍ[K,c₁,c₂,c₃] := ⟨fun {y z} hyz ↦ or_iff_not_imp_left.mpr fun hy ↦
    (hD y hy).mul_right_eq_zero.mp hyz⟩
  rcases eq_or_ne x 1 with rfl | hx1
  · exact one_mem_commutatorSet _
  obtain ⟨y, hy, hyx⟩ := exists_star_mul_eq hx (by simpa using hx1)
  -- `star y` is not central, since otherwise it would be `y` and `x` would be `1`.
  have hc : star y ∉ Subring.center ℍ[K,c₁,c₂,c₃] := fun hc ↦ hx1 <| Units.ext <| by
    rw [← star_eq_self_of_mem_center hc, star_star] at hyx
    exact mul_left_cancel₀ hy (hyx.trans (mul_one y).symm)
  obtain ⟨z, hz⟩ : ∃ z, star y * z - z * star y ≠ 0 := by
    by_contra! h
    exact hc (Subring.mem_center_iff.mpr fun z ↦ (sub_eq_zero.mp (h z)).symm)
  lift y to ℍ[K,c₁,c₂,c₃]ˣ using hD y hy
  -- The commutator `w` of `star y` with `z` conjugates `y` to `star y`.
  obtain ⟨w, hw⟩ := hD _ hz
  have key : (w : ℍ[K,c₁,c₂,c₃]) * y = star (y : ℍ[K,c₁,c₂,c₃]) * w := by
    rw [hw]
    ext <;> simp <;> ring
  refine ⟨w, y⁻¹, Units.ext <| mul_left_cancel₀ (star_ne_zero.mpr hy) (.trans ?_ hyx.symm)⟩
  simp [commutatorElement_def, ← mul_assoc, ← key]

end Division

section Field

variable {K : Type*} [Field K] [Invertible (2 : K)] (a b : Kˣ)

/-- **The units of reduced norm one form the commutator subgroup** of `ℍ[K,a,b]ˣ`, whether the
quaternion algebra is split or not. -/
theorem ker_units_map_normFormMonoidHom :
    (Units.map (normFormMonoidHom (a : K) 0 (b : K))).ker = commutator ℍ[K,(a : K),(b : K)]ˣ := by
  refine le_antisymm (fun x hx ↦ ?_) (Group.Abelianization.commutator_le_ker _)
  have hx1 : normForm (a : K) 0 (b : K) (x : ℍ[K,(a : K),(b : K)]) = 1 := by
    simpa [Units.ext_iff] using hx
  rcases forall_isUnit_or_nonempty_algEquiv_matrix a b with hD | ⟨⟨e⟩⟩
  · exact commutator_eq_closure ℍ[K,(a : K),(b : K)]ˣ ▸
      Subgroup.subset_closure (mem_commutatorSet_of_normForm_eq_one hD hx1)
  · have h2 : (-1 : K) ≠ 1 := fun h ↦ Invertible.ne_zero (2 : K) (by linear_combination -h)
    -- Transport the statement for `GL₂(K)` along the inverse of the splitting `e`.
    have hx2 : Units.map (e : ℍ[K,(a : K),(b : K)] →* Matrix (Fin 2) (Fin 2) K) x ∈
        commutator (Matrix.GeneralLinearGroup (Fin 2) K) := by
      rw [Matrix.GeneralLinearGroup.commutator_eq_ker_det (neg_ne_zero.mpr one_ne_zero) h2,
        MonoidHom.mem_ker, Units.ext_iff]
      exact (det_apply_eq_normForm_of_algEquiv_matrix e x).trans hx1
    have hx3 := Subgroup.mem_map_of_mem
      (Units.map (e.symm : Matrix (Fin 2) (Fin 2) K →* ℍ[K,(a : K),(b : K)])) hx2
    rw [map_commutator_eq] at hx3
    have hex : Units.map (e.symm : Matrix (Fin 2) (Fin 2) K →* ℍ[K,(a : K),(b : K)])
        (Units.map (e : ℍ[K,(a : K),(b : K)] →* Matrix (Fin 2) (Fin 2) K) x) = x :=
      Units.ext (e.symm_apply_apply (x : ℍ[K,(a : K),(b : K)]))
    exact Subgroup.commutator_mono le_top le_top (hex ▸ hx3)

/-- If every element of `Kˣ` is a reduced norm, then **the reduced norm exhibits `Kˣ` as the
abelianization of `ℍ[K,a,b]ˣ`**: every homomorphism from `ℍ[K,a,b]ˣ` to a commutative group is
`χ ∘ Nrd` for a unique homomorphism `χ` on `Kˣ` (`Group.IsAbelianization.lift`). -/
theorem isAbelianization_units_map_normFormMonoidHom
    (h : (Units.map (normFormMonoidHom (a : K) 0 (b : K))).range = ⊤) :
    Group.IsAbelianization (Units.map (normFormMonoidHom (a : K) 0 (b : K))) :=
  ⟨MonoidHom.range_eq_top.mp h, ker_units_map_normFormMonoidHom a b⟩

end Field

end TauCeti.QuaternionAlgebra
