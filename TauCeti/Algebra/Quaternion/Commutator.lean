/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.RingTheory.SimpleRing.Defs
public import TauCeti.Algebra.Quaternion.NormForm
import TauCeti.Algebra.CentralSimple.Wedderburn
import TauCeti.Algebra.Quaternion.CentralSimple
import TauCeti.Algebra.Quaternion.SpecialLinear
import TauCeti.Algebra.Quaternion.SplittingCriterion
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Commutator
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.EuclideanDomain
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unipotent.FinTwo

/-!
# Quaternions of reduced norm one are products of commutators

Let `K` be a field in which `2` is invertible, let `a, b ∈ Kˣ` and let `D = ℍ[K,a,b]`. The reduced
norm `Dˣ → Kˣ` is a homomorphism to a commutative group, so it kills commutators. This file proves
the converse: a unit of reduced norm one is a product of commutators. Hence every homomorphism from
`Dˣ` to a commutative group is determined by, and factors through, the reduced norm; in particular
every one-dimensional representation of `Dˣ` is `χ ∘ Nrd` for a character `χ` of the group of
reduced norms.

If `D` is a division algebra, a unit `x` of reduced norm one is a single commutator, and this needs
no condition on the characteristic. By Hilbert's Theorem 90 for the quadratic algebra `K[x]` it is
`(star y)⁻¹ * y` for some `y`, and `star y` is conjugate to `y`. If `D` is split, the statement is
that `SL₂(K)` is the commutator subgroup of `GL₂(K)`, which holds for every field with more than two
elements.

## Main results

* `TauCeti.QuaternionAlgebra.mem_commutatorSet_of_normForm_eq_one`: in a quaternion algebra in
  which every nonzero element is invertible (for example a division algebra), every unit of reduced
  norm one is a commutator.
* `TauCeti.QuaternionAlgebra.ker_units_map_normFormMonoidHom`: the units of reduced norm one of
  `ℍ[K,a,b]` form the commutator subgroup, for `2`, `a` and `b` invertible in the field `K`.
* `TauCeti.QuaternionAlgebra.isAbelianization_units_map_normFormMonoidHom`: if every element of
  `Kˣ` is a reduced norm, then the reduced norm exhibits `Kˣ` as the abelianization of `ℍ[K,a,b]ˣ`.
* `TauCeti.QuaternionAlgebra.ker_units_map_normFormMonoidHom_le_of_one_add_mem`: a normal subgroup
  of the unit group of a simple quaternion algebra that contains `1 + n` for some `n ≠ 0` with
  `n² = 0` contains the units of reduced norm one.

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

/-- **Norm-one quaternions are commutators.** In a quaternion algebra in which every nonzero element
is invertible, a unit of reduced norm one is a commutator. -/
theorem mem_commutatorSet_of_normForm_eq_one (hD : ∀ x : ℍ[K,c₁,c₂,c₃], x ≠ 0 → IsUnit x)
    {x : ℍ[K,c₁,c₂,c₃]ˣ} (hx : normForm c₁ c₂ c₃ (x : ℍ[K,c₁,c₂,c₃]) = 1) :
    x ∈ commutatorSet ℍ[K,c₁,c₂,c₃]ˣ := by
  have : NoZeroDivisors ℍ[K,c₁,c₂,c₃] := ⟨fun {y z} hyz ↦ or_iff_not_imp_left.mpr fun hy ↦
    (hD y hy).mul_right_eq_zero.mp hyz⟩
  rcases eq_or_ne x 1 with rfl | hx1
  · exact one_mem_commutatorSet _
  have : Nontrivial K := not_subsingleton_iff_nontrivial.mp fun _ ↦ hx1 (Subsingleton.elim _ _)
  obtain ⟨y, hy, hyx⟩ := exists_star_mul_eq hx
  -- The `j`-square `c₃` is a unit, since `j` is.
  have hc₃ : IsLeftRegular c₃ := by
    have hj : IsUnit (⟨0, 0, 1, 0⟩ : ℍ[K,c₁,c₂,c₃]) := hD _ fun h ↦ by simpa using congrArg imJ h
    rw [isUnit_iff_normForm_isUnit, normForm_apply_coordinates] at hj
    exact (IsUnit.neg_iff c₃).mp (by simpa using hj) |>.isRegular.left
  -- `star y` is not central, since otherwise it would be `y` and `x` would be `1`.
  have hc : star y ∉ Subalgebra.center K ℍ[K,c₁,c₂,c₃] := fun hc ↦ hx1 <| Units.ext <| by
    rw [← star_eq_self_of_mem_center hc₃ hc, star_star] at hyx
    exact mul_left_cancel₀ hy (hyx.trans (mul_one y).symm)
  obtain ⟨z, hz⟩ : ∃ z, star y * z - z * star y ≠ 0 := by
    by_contra! h
    exact hc (Subalgebra.mem_center_iff.mpr fun z ↦ (sub_eq_zero.mp (h z)).symm)
  lift y to ℍ[K,c₁,c₂,c₃]ˣ using hD y hy
  -- The commutator `w` of `star y` with `z` conjugates `y` to `star y`.
  obtain ⟨w, hw⟩ := hD _ hz
  have key : (w : ℍ[K,c₁,c₂,c₃]) * y = star (y : ℍ[K,c₁,c₂,c₃]) * w := by
    rw [hw]
    ext <;> simp <;> ring
  refine ⟨w, y⁻¹, Units.ext <| mul_left_cancel₀ (star_ne_zero.mpr hy) (.trans ?_ hyx.symm)⟩
  simp [commutatorElement_def, ← mul_assoc, ← key]

end Division

section Split

/-- A normal subgroup of the unit group of a simple quaternion algebra that contains `1 + n` for a
nonzero element `n` of square zero contains every unit of reduced norm one. -/
theorem ker_units_map_normFormMonoidHom_le_of_one_add_mem {K : Type*} [Field K] {c₁ c₂ c₃ : K}
    [IsSimpleRing ℍ[K,c₁,c₂,c₃]] {N : Subgroup ℍ[K,c₁,c₂,c₃]ˣ} [N.Normal]
    {n : ℍ[K,c₁,c₂,c₃]} (hn₀ : n ≠ 0) (hn : n * n = 0)
    {u : ℍ[K,c₁,c₂,c₃]ˣ} (hu : u ∈ N) (hun : u.val = 1 + n) :
    (Units.map (normFormMonoidHom c₁ c₂ c₃)).ker ≤ N := by
  rcases IsSimpleRing.isDomain_or_nonempty_algEquiv_matrix (K := K) (A := ℍ[K,c₁,c₂,c₃])
    Nat.prime_two (finrank_eq_four c₁ c₂ c₃) with hD | ⟨⟨e⟩⟩
  · exact absurd (mul_self_eq_zero.1 hn) hn₀
  let E : ℍ[K,c₁,c₂,c₃]ˣ ≃* Matrix.GeneralLinearGroup (Fin 2) K := Units.mapEquiv e.toMulEquiv
  have hEu : (E u).val - 1 = e n := by simp [E, hun]
  have hEu₁ : E u ≠ 1 := fun h ↦ hn₀ <| e.injective <| by simp [← hEu, h]
  have hEu₂ : IsNilpotent ((E u).val - 1) := ⟨2, by rw [hEu, pow_two, ← map_mul, hn, map_zero]⟩
  -- every elementary matrix is conjugate to the image of `u`, and these generate `SL₂(K)`
  have h : (Matrix.GeneralLinearGroup.det : _ →* Kˣ).ker ≤ N.comap E.symm.toMonoidHom := by
    rw [← elementarySubgroup_eq_ker_det_of_euclideanDomain, elementarySubgroup_le_iff]
    intro i j hij a
    rcases eq_or_ne (transvectionUnit hij a) 1 with ha | ha
    · rw [ha]
      exact one_mem _
    have ha2 : IsNilpotent ((transvectionUnit hij a).val - 1) :=
      ⟨2, by rw [coe_transvectionUnit_eq_one_add_single, add_sub_cancel_left, pow_two,
        Matrix.single_mul_single_of_ne _ _ _ _ hij.symm]⟩
    obtain ⟨g, hg⟩ := isConj_iff.1 <|
      (Matrix.GeneralLinearGroup.isConj_upperRightHom_one_of_isNilpotent_sub_one hEu₂ hEu₁).trans
        (Matrix.GeneralLinearGroup.isConj_upperRightHom_one_of_isNilpotent_sub_one ha2 ha).symm
    rw [Subgroup.mem_comap, ← hg]
    simpa using ‹N.Normal›.conj_mem u hu (E.symm g)
  intro x hx
  have hx2 : E x ∈ (Matrix.GeneralLinearGroup.det : _ →* Kˣ).ker := by
    rw [MonoidHom.mem_ker, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one,
      Units.coe_mapEquiv]
    exact (det_apply_eq_normForm_of_algEquiv_matrix e x).trans
      ((mem_ker_units_map_normFormMonoidHom_iff _ _ _).1 hx)
  simpa using h hx2

end Split

section Field

variable {K : Type*} [Field K] [Invertible (2 : K)] (a b : Kˣ)

/-- **The units of reduced norm one form the commutator subgroup** of `ℍ[K,a,b]ˣ`, whether the
quaternion algebra is split or not. -/
theorem ker_units_map_normFormMonoidHom :
    (Units.map (normFormMonoidHom (a : K) 0 (b : K))).ker = commutator ℍ[K,(a : K),(b : K)]ˣ := by
  refine le_antisymm (fun x hx ↦ ?_) (Group.Abelianization.commutator_le_ker _)
  have hx1 := (mem_ker_units_map_normFormMonoidHom_iff _ _ _).mp hx
  rcases forall_isUnit_or_nonempty_algEquiv_matrix a b with hD | ⟨⟨e⟩⟩
  · exact commutator_eq_closure ℍ[K,(a : K),(b : K)]ˣ ▸
      Subgroup.subset_closure (mem_commutatorSet_of_normForm_eq_one hD hx1)
  · have h2 : (-1 : K) ≠ 1 := fun h ↦ Invertible.ne_zero (2 : K) (by linear_combination -h)
    -- Transport the statement for `GL₂(K)` along the splitting `e`.
    let E : ℍ[K,(a : K),(b : K)]ˣ ≃* Matrix.GeneralLinearGroup (Fin 2) K :=
      Units.mapEquiv e.toMulEquiv
    have hx2 : E x ∈ commutator (Matrix.GeneralLinearGroup (Fin 2) K) := by
      rw [Matrix.GeneralLinearGroup.commutator_eq_ker_det (neg_ne_zero.mpr one_ne_zero) h2,
        MonoidHom.mem_ker, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one,
        Units.coe_mapEquiv]
      exact (det_apply_eq_normForm_of_algEquiv_matrix e x).trans hx1
    rwa [← map_commutator_of_surjective (f := E.toMonoidHom) E.surjective, Subgroup.mem_map_equiv,
      E.symm_apply_apply] at hx2

/-- If every element of `Kˣ` is a reduced norm, then **the reduced norm exhibits `Kˣ` as the
abelianization of `ℍ[K,a,b]ˣ`**: every homomorphism from `ℍ[K,a,b]ˣ` to a commutative group is
`χ ∘ Nrd` for a unique homomorphism `χ` on `Kˣ` (`Group.IsAbelianization.lift`). -/
theorem isAbelianization_units_map_normFormMonoidHom
    (h : (Units.map (normFormMonoidHom (a : K) 0 (b : K))).range = ⊤) :
    Group.IsAbelianization (Units.map (normFormMonoidHom (a : K) 0 (b : K))) :=
  ⟨MonoidHom.range_eq_top.mp h, ker_units_map_normFormMonoidHom a b⟩

end Field

end TauCeti.QuaternionAlgebra
