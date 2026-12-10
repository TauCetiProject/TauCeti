/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CayleyDickson.Derivation
public import TauCeti.Algebra.CayleyDickson.SchaferDerivation
import Mathlib.Tactic.LinearCombination

/-!
# The derivation algebra of the double of the quaternions has dimension at most `14`

## Main results

* `TauCeti.CayleyDickson.finrank_derivationLieAlgebra_le`:
  `finrank(Der(CayleyDickson ℍ[K])) ≤ 14`.
-/

public section

open scoped Quaternion
open Module

namespace TauCeti

namespace CayleyDickson

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R]

/-! ### Imaginary basis -/

private def e₁ : CayleyDickson ℍ[R] := ⟨⟨0, 1, 0, 0⟩, 0⟩
private def e₂ : CayleyDickson ℍ[R] := ⟨⟨0, 0, 1, 0⟩, 0⟩
private def e₃ : CayleyDickson ℍ[R] := ⟨⟨0, 0, 0, 1⟩, 0⟩
private def e₄ : CayleyDickson ℍ[R] := ⟨0, ⟨1, 0, 0, 0⟩⟩
private def e₅ : CayleyDickson ℍ[R] := ⟨0, ⟨0, 1, 0, 0⟩⟩
private def e₆ : CayleyDickson ℍ[R] := ⟨0, ⟨0, 0, 1, 0⟩⟩
private def e₇ : CayleyDickson ℍ[R] := ⟨0, ⟨0, 0, 0, 1⟩⟩

local macro "basis_simp" : tactic =>
  `(tactic| (simp only [e₁, e₂, e₃, e₄, e₅, e₆, e₇,
      mul_fst, mul_snd, add_fst, add_snd, sub_fst, sub_snd, neg_fst, neg_snd,
      smul_fst, smul_snd, zero_fst, zero_snd, one_fst, one_snd,
      star_fst, star_snd,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
      Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
      Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero,
      Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul]; try ring))

/-- Prove CayleyDickson equalities by reducing to 8 quaternion components. -/
local macro "cd_ext" : tactic =>
  `(tactic| exact CayleyDickson.ext
    (QuaternionAlgebra.ext (by basis_simp) (by basis_simp) (by basis_simp) (by basis_simp))
    (QuaternionAlgebra.ext (by basis_simp) (by basis_simp) (by basis_simp) (by basis_simp)))

/-! ### Multiplication table -/

-- Cascade products (used by the upper bound proof)
private theorem e₁_mul_e₂ : (e₁ : CayleyDickson ℍ[R]) * e₂ = e₃ := by cd_ext
private theorem e₁_mul_e₄ : (e₁ : CayleyDickson ℍ[R]) * e₄ = e₅ := by cd_ext
private theorem e₂_mul_e₄ : (e₂ : CayleyDickson ℍ[R]) * e₄ = e₆ := by cd_ext
private theorem e₃_mul_e₄ : (e₃ : CayleyDickson ℍ[R]) * e₄ = e₇ := by cd_ext

-- Squares: eᵢ² = −1
private theorem e₁_sq : (e₁ : CayleyDickson ℍ[R]) * e₁ = -1 := by cd_ext
private theorem e₂_sq : (e₂ : CayleyDickson ℍ[R]) * e₂ = -1 := by cd_ext
private theorem e₃_sq : (e₃ : CayleyDickson ℍ[R]) * e₃ = -1 := by cd_ext
private theorem e₄_sq : (e₄ : CayleyDickson ℍ[R]) * e₄ = -1 := by cd_ext
private theorem e₅_sq : (e₅ : CayleyDickson ℍ[R]) * e₅ = -1 := by cd_ext
private theorem e₆_sq : (e₆ : CayleyDickson ℍ[R]) * e₆ = -1 := by cd_ext
private theorem e₇_sq : (e₇ : CayleyDickson ℍ[R]) * e₇ = -1 := by cd_ext

-- Remaining upper-triangle products (Fano-oriented)
private theorem e₁_mul_e₃ : (e₁ : CayleyDickson ℍ[R]) * e₃ = -e₂ := by cd_ext
private theorem e₁_mul_e₅ : (e₁ : CayleyDickson ℍ[R]) * e₅ = -e₄ := by cd_ext
private theorem e₁_mul_e₆ : (e₁ : CayleyDickson ℍ[R]) * e₆ = -e₇ := by cd_ext
private theorem e₁_mul_e₇ : (e₁ : CayleyDickson ℍ[R]) * e₇ = e₆ := by cd_ext
private theorem e₂_mul_e₃ : (e₂ : CayleyDickson ℍ[R]) * e₃ = e₁ := by cd_ext
private theorem e₂_mul_e₅ : (e₂ : CayleyDickson ℍ[R]) * e₅ = e₇ := by cd_ext
private theorem e₂_mul_e₆ : (e₂ : CayleyDickson ℍ[R]) * e₆ = -e₄ := by cd_ext
private theorem e₂_mul_e₇ : (e₂ : CayleyDickson ℍ[R]) * e₇ = -e₅ := by cd_ext
private theorem e₃_mul_e₅ : (e₃ : CayleyDickson ℍ[R]) * e₅ = -e₆ := by cd_ext
private theorem e₃_mul_e₆ : (e₃ : CayleyDickson ℍ[R]) * e₆ = e₅ := by cd_ext
private theorem e₃_mul_e₇ : (e₃ : CayleyDickson ℍ[R]) * e₇ = -e₄ := by cd_ext
private theorem e₄_mul_e₅ : (e₄ : CayleyDickson ℍ[R]) * e₅ = e₁ := by cd_ext
private theorem e₄_mul_e₆ : (e₄ : CayleyDickson ℍ[R]) * e₆ = e₂ := by cd_ext
private theorem e₄_mul_e₇ : (e₄ : CayleyDickson ℍ[R]) * e₇ = e₃ := by cd_ext
private theorem e₅_mul_e₆ : (e₅ : CayleyDickson ℍ[R]) * e₆ = -e₃ := by cd_ext
private theorem e₅_mul_e₇ : (e₅ : CayleyDickson ℍ[R]) * e₇ = e₂ := by cd_ext
private theorem e₆_mul_e₇ : (e₆ : CayleyDickson ℍ[R]) * e₇ = -e₁ := by cd_ext

-- Lower-triangle products (skew order)
private theorem e₂_mul_e₁ : (e₂ : CayleyDickson ℍ[R]) * e₁ = -e₃ := by cd_ext
private theorem e₃_mul_e₁ : (e₃ : CayleyDickson ℍ[R]) * e₁ = e₂ := by cd_ext
private theorem e₃_mul_e₂ : (e₃ : CayleyDickson ℍ[R]) * e₂ = -e₁ := by cd_ext
private theorem e₄_mul_e₁ : (e₄ : CayleyDickson ℍ[R]) * e₁ = -e₅ := by cd_ext
private theorem e₄_mul_e₂ : (e₄ : CayleyDickson ℍ[R]) * e₂ = -e₆ := by cd_ext
private theorem e₄_mul_e₃ : (e₄ : CayleyDickson ℍ[R]) * e₃ = -e₇ := by cd_ext
private theorem e₅_mul_e₁ : (e₅ : CayleyDickson ℍ[R]) * e₁ = e₄ := by cd_ext
private theorem e₅_mul_e₂ : (e₅ : CayleyDickson ℍ[R]) * e₂ = -e₇ := by cd_ext
private theorem e₅_mul_e₃ : (e₅ : CayleyDickson ℍ[R]) * e₃ = e₆ := by cd_ext
private theorem e₅_mul_e₄ : (e₅ : CayleyDickson ℍ[R]) * e₄ = -e₁ := by cd_ext
private theorem e₆_mul_e₁ : (e₆ : CayleyDickson ℍ[R]) * e₁ = e₇ := by cd_ext
private theorem e₆_mul_e₂ : (e₆ : CayleyDickson ℍ[R]) * e₂ = e₄ := by cd_ext
private theorem e₆_mul_e₃ : (e₆ : CayleyDickson ℍ[R]) * e₃ = -e₅ := by cd_ext
private theorem e₆_mul_e₄ : (e₆ : CayleyDickson ℍ[R]) * e₄ = -e₂ := by cd_ext
private theorem e₆_mul_e₅ : (e₆ : CayleyDickson ℍ[R]) * e₅ = e₃ := by cd_ext
private theorem e₇_mul_e₁ : (e₇ : CayleyDickson ℍ[R]) * e₁ = -e₆ := by cd_ext
private theorem e₇_mul_e₂ : (e₇ : CayleyDickson ℍ[R]) * e₂ = e₅ := by cd_ext
private theorem e₇_mul_e₃ : (e₇ : CayleyDickson ℍ[R]) * e₃ = e₄ := by cd_ext
private theorem e₇_mul_e₄ : (e₇ : CayleyDickson ℍ[R]) * e₄ = -e₃ := by cd_ext
private theorem e₇_mul_e₅ : (e₇ : CayleyDickson ℍ[R]) * e₅ = -e₂ := by cd_ext
private theorem e₇_mul_e₆ : (e₇ : CayleyDickson ℍ[R]) * e₆ = e₁ := by cd_ext

-- Star of imaginary basis elements
private theorem star_e₁ : star (e₁ : CayleyDickson ℍ[R]) = -e₁ := by cd_ext
private theorem star_e₂ : star (e₂ : CayleyDickson ℍ[R]) = -e₂ := by cd_ext
private theorem star_e₃ : star (e₃ : CayleyDickson ℍ[R]) = -e₃ := by cd_ext
private theorem star_e₄ : star (e₄ : CayleyDickson ℍ[R]) = -e₄ := by cd_ext
private theorem star_e₅ : star (e₅ : CayleyDickson ℍ[R]) = -e₅ := by cd_ext
private theorem star_e₆ : star (e₆ : CayleyDickson ℍ[R]) = -e₆ := by cd_ext
private theorem star_e₇ : star (e₇ : CayleyDickson ℍ[R]) = -e₇ := by cd_ext

/-! ### Basis decomposition -/

private theorem eq_sum_smul_basis (x : CayleyDickson ℍ[R]) :
    x = x.fst.re • (1 : CayleyDickson ℍ[R]) + x.fst.imI • e₁ + x.fst.imJ • e₂ +
        x.fst.imK • e₃ + x.snd.re • e₄ + x.snd.imI • e₅ + x.snd.imJ • e₆ +
        x.snd.imK • e₇ :=
  CayleyDickson.ext
    (QuaternionAlgebra.ext (by basis_simp) (by basis_simp) (by basis_simp) (by basis_simp))
    (QuaternionAlgebra.ext (by basis_simp) (by basis_simp) (by basis_simp) (by basis_simp))

/-! ### The cascade argument -/

/-- **A derivation killing the three generators `e₁ = ⟨i, 0⟩`, `e₂ = ⟨j, 0⟩`, `e₄ = ⟨0, 1⟩`
is zero.** The multiplication table `e₁ e₂ = e₃`, `e₁ e₄ = e₅`, `e₂ e₄ = e₆`, `e₃ e₄ = e₇` and
the Leibniz rule cascade to kill the full imaginary basis, hence every element. -/
private theorem derivation_eq_zero_of_apply_e₁_e₂_e₄
    (D : derivationLieAlgebra R (CayleyDickson ℍ[R]))
    (h₁ : D.val e₁ = 0)
    (h₂ : D.val e₂ = 0)
    (h₄ : D.val e₄ = 0) :
    D = 0 := by
  have h₃ : D.val e₃ = 0 := by
    have := derivationLieAlgebra.leibniz D e₁ e₂
    rwa [e₁_mul_e₂, h₁, h₂, zero_mul, mul_zero, add_zero] at this
  have h₅ : D.val e₅ = 0 := by
    have := derivationLieAlgebra.leibniz D e₁ e₄
    rwa [e₁_mul_e₄, h₁, h₄, zero_mul, mul_zero, add_zero] at this
  have h₆ : D.val e₆ = 0 := by
    have := derivationLieAlgebra.leibniz D e₂ e₄
    rwa [e₂_mul_e₄, h₂, h₄, zero_mul, mul_zero, add_zero] at this
  have h₇ : D.val e₇ = 0 := by
    have := derivationLieAlgebra.leibniz D e₃ e₄
    rwa [e₃_mul_e₄, h₃, h₄, zero_mul, mul_zero, add_zero] at this
  refine derivationLieAlgebra.ext fun x => ?_
  change D.val x = 0
  conv_lhs => rw [eq_sum_smul_basis x]
  simp only [map_add, _root_.map_smul, derivationLieAlgebra.apply_one_eq_zero,
    h₁, h₂, h₃, h₄, h₅, h₆, h₇, smul_zero, add_zero]

/-! ### The imaginaryForm extracts coordinates -/

private theorem imaginaryForm_e₁ (x : CayleyDickson ℍ[R]) :
    imaginaryForm x e₁ = x.fst.imI := by
  simp only [imaginaryForm_apply, e₁]; basis_simp
private theorem imaginaryForm_e₂ (x : CayleyDickson ℍ[R]) :
    imaginaryForm x e₂ = x.fst.imJ := by
  simp only [imaginaryForm_apply, e₂]; basis_simp
private theorem imaginaryForm_e₃ (x : CayleyDickson ℍ[R]) :
    imaginaryForm x e₃ = x.fst.imK := by
  simp only [imaginaryForm_apply, e₃]; basis_simp
private theorem imaginaryForm_e₄ (x : CayleyDickson ℍ[R]) :
    imaginaryForm x e₄ = x.snd.re := by
  simp only [imaginaryForm_apply, e₄]; basis_simp
private theorem imaginaryForm_e₅ (x : CayleyDickson ℍ[R]) :
    imaginaryForm x e₅ = x.snd.imI := by
  simp only [imaginaryForm_apply, e₅]; basis_simp
private theorem imaginaryForm_e₆ (x : CayleyDickson ℍ[R]) :
    imaginaryForm x e₆ = x.snd.imJ := by
  simp only [imaginaryForm_apply, e₆]; basis_simp
private theorem imaginaryForm_e₇ (x : CayleyDickson ℍ[R]) :
    imaginaryForm x e₇ = x.snd.imK := by
  simp only [imaginaryForm_apply, e₇]; basis_simp

private theorem eq_zero_of_imaginary_of_imaginaryForm_eq_zero [Invertible (2 : R)]
    {x : CayleyDickson ℍ[R]} (hm : x ∈ imaginary R)
    (h₁ : imaginaryForm x e₁ = 0) (h₂ : imaginaryForm x e₂ = 0)
    (h₃ : imaginaryForm x e₃ = 0) (h₄ : imaginaryForm x e₄ = 0)
    (h₅ : imaginaryForm x e₅ = 0) (h₆ : imaginaryForm x e₆ = 0)
    (h₇ : imaginaryForm x e₇ = 0) : x = 0 := by
  rw [imaginaryForm_e₁] at h₁; rw [imaginaryForm_e₂] at h₂; rw [imaginaryForm_e₃] at h₃
  rw [imaginaryForm_e₄] at h₄; rw [imaginaryForm_e₅] at h₅; rw [imaginaryForm_e₆] at h₆
  rw [imaginaryForm_e₇] at h₇
  exact CayleyDickson.ext
    (QuaternionAlgebra.ext (mem_imaginary_iff_re.mp hm) h₁ h₂ h₃)
    (QuaternionAlgebra.ext h₄ h₅ h₆ h₇)

/-! ### Imaginary membership of basis elements -/

private theorem e₁_mem_imaginary : (e₁ : CayleyDickson ℍ[R]) ∈ imaginary R := by
  rw [mem_imaginary, trace_apply]; simp [e₁]
private theorem e₂_mem_imaginary : (e₂ : CayleyDickson ℍ[R]) ∈ imaginary R := by
  rw [mem_imaginary, trace_apply]; simp [e₂]
private theorem e₃_mem_imaginary : (e₃ : CayleyDickson ℍ[R]) ∈ imaginary R := by
  rw [mem_imaginary, trace_apply]; simp [e₃]
private theorem e₄_mem_imaginary : (e₄ : CayleyDickson ℍ[R]) ∈ imaginary R := by
  rw [mem_imaginary, trace_apply]; simp [e₄]

/-! ### Skewness of the imaginaryForm under derivations -/

section Skewness

variable [Invertible (2 : R)]

private theorem imaginaryForm_derivation_skew
    (D : derivationLieAlgebra R (CayleyDickson ℍ[R]))
    {x y : CayleyDickson ℍ[R]} (_hx : x ∈ imaginary R) (hy : y ∈ imaginary R) :
    imaginaryForm (D.val x) y = -imaginaryForm (D.val y) x := by
  have hskew := trace_derivation_apply_mul_star_eq_neg D x y
  rw [mem_imaginary_iff_star_eq_neg.mp hy,
    mem_imaginary_iff_star_eq_neg.mp (derivation_apply_mem_imaginary D y)] at hskew
  simp only [mul_neg, map_neg, neg_neg] at hskew
  -- hskew : -trace (↑D x * y) = trace (x * ↑D y), so trace(↑D x * y) = -trace(x * ↑D y)
  have hskew' : trace (D.val x * y) = -trace (x * D.val y) := neg_eq_iff_eq_neg.mp hskew
  suffices h : imaginaryForm (D.val x) y + imaginaryForm (D.val y) x = 0 from
    eq_neg_of_add_eq_zero_left h
  have t1 : trace (D.val x * y) = -(2 : R) * imaginaryForm (D.val x) y := by
    rw [trace_apply, imaginaryForm_apply]; ring
  have t2 : trace (x * D.val y) = -(2 : R) * imaginaryForm x (D.val y) := by
    rw [trace_apply, imaginaryForm_apply]; ring
  have hsum : trace (D.val x * y) + trace (x * D.val y) = 0 :=
    add_eq_zero_iff_eq_neg.mpr hskew'
  rw [t1, t2, imaginaryForm_comm x] at hsum
  have h2 : -(2 : R) * (imaginaryForm (D.val x) y + imaginaryForm (D.val y) x) = 0 := by
    linear_combination hsum
  have h3 : (2 : R) * (imaginaryForm (D.val x) y + imaginaryForm (D.val y) x) = 0 := by
    rwa [neg_mul, neg_eq_zero] at h2
  exact (isUnit_of_invertible (2 : R)).mul_right_eq_zero.mp h3

private theorem imaginaryForm_derivation_self_eq_zero
    (D : derivationLieAlgebra R (CayleyDickson ℍ[R]))
    {x : CayleyDickson ℍ[R]} (hx : x ∈ imaginary R) :
    imaginaryForm (D.val x) x = 0 := by
  have h := imaginaryForm_derivation_skew D hx hx
  have h2 : (2 : R) * imaginaryForm (D.val x) x = 0 := by linear_combination h
  exact (isUnit_of_invertible (2 : R)).mul_right_eq_zero.mp h2

private theorem imaginaryForm_derivation_eq_zero_of_apply_eq_zero
    (D : derivationLieAlgebra R (CayleyDickson ℍ[R]))
    {x y : CayleyDickson ℍ[R]} (hx : x ∈ imaginary R) (hy : y ∈ imaginary R)
    (hDy : D.val y = 0) :
    imaginaryForm (D.val x) y = 0 := by
  rw [imaginaryForm_derivation_skew D hx hy, hDy]; simp

end Skewness

/-! ### Evaluation map and upper bound -/

section EvalMap

/-- Evaluation of `Module.End` at a fixed point, as a linear map. -/
private def evalEndAt (b : CayleyDickson ℍ[R]) :
    Module.End R (CayleyDickson ℍ[R]) →ₗ[R] CayleyDickson ℍ[R] where
  toFun f := f b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The inclusion of the derivation Lie subalgebra into `Module.End`, as a linear map. -/
private def inclDer : ↥(derivationLieAlgebra R (CayleyDickson ℍ[R])) →ₗ[R]
    Module.End R (CayleyDickson ℍ[R]) where
  toFun D := D.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A single evaluation functional `D ↦ imaginaryForm (D b) c`, built as a composition of
three linear maps so that linearity is automatic. -/
private def evalFunctional (b c : CayleyDickson ℍ[R]) :
    ↥(derivationLieAlgebra R (CayleyDickson ℍ[R])) →ₗ[R] R :=
  ((imaginaryForm (R := R)).flip c |>.comp (evalEndAt b)) |>.comp inclDer

@[simp]
private theorem evalFunctional_apply (b c : CayleyDickson ℍ[R])
    (D : ↥(derivationLieAlgebra R (CayleyDickson ℍ[R]))) :
    evalFunctional b c D = imaginaryForm (D.val b) c := rfl

variable [Invertible (2 : R)]

/-- **The evaluation map** `Ψ : Der → R¹⁴`, extracting 14 coordinates of the images of
the three generators `e₁, e₂, e₄` under a derivation via the imaginary form. -/
private noncomputable def evalMap :
    ↥(derivationLieAlgebra R (CayleyDickson ℍ[R])) →ₗ[R] Fin 14 → R :=
  LinearMap.pi fun i => match i with
    | ⟨0, _⟩  => evalFunctional e₁ e₂
    | ⟨1, _⟩  => evalFunctional e₁ e₃
    | ⟨2, _⟩  => evalFunctional e₁ e₄
    | ⟨3, _⟩  => evalFunctional e₁ e₅
    | ⟨4, _⟩  => evalFunctional e₁ e₆
    | ⟨5, _⟩  => evalFunctional e₁ e₇
    | ⟨6, _⟩  => evalFunctional e₂ e₃
    | ⟨7, _⟩  => evalFunctional e₂ e₄
    | ⟨8, _⟩  => evalFunctional e₂ e₅
    | ⟨9, _⟩  => evalFunctional e₂ e₆
    | ⟨10, _⟩ => evalFunctional e₂ e₇
    | ⟨11, _⟩ => evalFunctional e₄ e₅
    | ⟨12, _⟩ => evalFunctional e₄ e₆
    | ⟨13, _⟩ => evalFunctional e₄ e₇

private theorem evalMap_injective : Function.Injective (evalMap (R := R)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro D hD
  have heval : ∀ i : Fin 14, evalMap D i = 0 := fun i => congrFun hD i
  -- Each heval ⟨k, _⟩ gives imaginaryForm (D.val bₖ) cₖ = 0
  have hDe₁ : D.val e₁ = 0 := by
    apply eq_zero_of_imaginary_of_imaginaryForm_eq_zero
      (derivation_apply_mem_imaginary D e₁)
    · exact imaginaryForm_derivation_self_eq_zero D e₁_mem_imaginary
    · exact heval ⟨0, by omega⟩
    · exact heval ⟨1, by omega⟩
    · exact heval ⟨2, by omega⟩
    · exact heval ⟨3, by omega⟩
    · exact heval ⟨4, by omega⟩
    · exact heval ⟨5, by omega⟩
  have hDe₂ : D.val e₂ = 0 := by
    apply eq_zero_of_imaginary_of_imaginaryForm_eq_zero
      (derivation_apply_mem_imaginary D e₂)
    · exact imaginaryForm_derivation_eq_zero_of_apply_eq_zero D
        e₂_mem_imaginary e₁_mem_imaginary hDe₁
    · exact imaginaryForm_derivation_self_eq_zero D e₂_mem_imaginary
    · exact heval ⟨6, by omega⟩
    · exact heval ⟨7, by omega⟩
    · exact heval ⟨8, by omega⟩
    · exact heval ⟨9, by omega⟩
    · exact heval ⟨10, by omega⟩
  have hDe₄ : D.val e₄ = 0 := by
    have hDe₃ : D.val e₃ = 0 := by
      have := derivationLieAlgebra.leibniz D e₁ e₂
      rwa [e₁_mul_e₂, hDe₁, hDe₂, zero_mul, mul_zero, add_zero] at this
    apply eq_zero_of_imaginary_of_imaginaryForm_eq_zero
      (derivation_apply_mem_imaginary D e₄)
    · exact imaginaryForm_derivation_eq_zero_of_apply_eq_zero D
        e₄_mem_imaginary e₁_mem_imaginary hDe₁
    · exact imaginaryForm_derivation_eq_zero_of_apply_eq_zero D
        e₄_mem_imaginary e₂_mem_imaginary hDe₂
    · exact imaginaryForm_derivation_eq_zero_of_apply_eq_zero D
        e₄_mem_imaginary e₃_mem_imaginary hDe₃
    · exact imaginaryForm_derivation_self_eq_zero D e₄_mem_imaginary
    · exact heval ⟨11, by omega⟩
    · exact heval ⟨12, by omega⟩
    · exact heval ⟨13, by omega⟩
  exact derivation_eq_zero_of_apply_e₁_e₂_e₄ D hDe₁ hDe₂ hDe₄

end EvalMap

/-! ### Dimension upper bound -/

/-- **`Der(CayleyDickson ℍ[K])` has dimension at most `14`**: the evaluation map is a linear
injection into `K¹⁴`. -/
theorem finrank_derivationLieAlgebra_le (K : Type*) [Field K] [Invertible (2 : K)] :
    finrank K (derivationLieAlgebra K (CayleyDickson ℍ[K])) ≤ 14 := by
  calc finrank K (↥(derivationLieAlgebra K (CayleyDickson ℍ[K])))
      ≤ finrank K (Fin 14 → K) :=
        evalMap.finrank_le_finrank_of_injective evalMap_injective
    _ = 14 := by simp [finrank_fintype_fun_eq_card]

/-! ### Lower bound via Schafer derivations -/

section LowerBound

variable {K : Type*} [Field K] [Invertible (2 : K)] [Invertible (3 : K)]

/-- The 14 specific Schafer derivations spanning the derivation algebra: `D_{eᵢ,eⱼ}` for
the pairs `(1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,3), (2,4), (2,5), (2,6), (2,7),
(4,5), (4,6), (4,7)`. -/
private def schaferFamily :
    Fin 14 → ↥(derivationLieAlgebra K (CayleyDickson ℍ[K])) :=
  fun i => match i with
  | ⟨0, _⟩  => schaferDerivation e₁ e₂
  | ⟨1, _⟩  => schaferDerivation e₁ e₃
  | ⟨2, _⟩  => schaferDerivation e₁ e₄
  | ⟨3, _⟩  => schaferDerivation e₁ e₅
  | ⟨4, _⟩  => schaferDerivation e₁ e₆
  | ⟨5, _⟩  => schaferDerivation e₁ e₇
  | ⟨6, _⟩  => schaferDerivation e₂ e₃
  | ⟨7, _⟩  => schaferDerivation e₂ e₄
  | ⟨8, _⟩  => schaferDerivation e₂ e₅
  | ⟨9, _⟩  => schaferDerivation e₂ e₆
  | ⟨10, _⟩ => schaferDerivation e₂ e₇
  | ⟨11, _⟩ => schaferDerivation e₄ e₅
  | ⟨12, _⟩ => schaferDerivation e₄ e₆
  | ⟨13, _⟩ => schaferDerivation e₄ e₇

/-- A tactic that evaluates `evalMap (schaferDerivation eₐ eᵦ)` at a given coordinate.
Pass 1 uses the multiplication table to reduce CayleyDickson products to basis elements.
Pass 2 (`basis_simp`) extracts quaternion components and closes with `ring`. -/
local macro "evalMap_tac" : tactic =>
  `(tactic| (simp only [schaferFamily, evalMap, LinearMap.pi_apply, evalFunctional_apply,
      coe_schaferDerivation, schaferEnd_apply, associator_apply,
      imaginaryForm_e₁, imaginaryForm_e₂, imaginaryForm_e₃, imaginaryForm_e₄,
      imaginaryForm_e₅, imaginaryForm_e₆, imaginaryForm_e₇,
      -- Multiplication table (reduces eᵢ*eⱼ → ±eₖ in one step)
      e₁_sq, e₂_sq, e₃_sq, e₄_sq, e₅_sq, e₆_sq, e₇_sq,
      e₁_mul_e₂, e₁_mul_e₃, e₁_mul_e₄, e₁_mul_e₅, e₁_mul_e₆, e₁_mul_e₇,
      e₂_mul_e₁, e₂_mul_e₃, e₂_mul_e₄, e₂_mul_e₅, e₂_mul_e₆, e₂_mul_e₇,
      e₃_mul_e₁, e₃_mul_e₂, e₃_mul_e₄, e₃_mul_e₅, e₃_mul_e₆, e₃_mul_e₇,
      e₄_mul_e₁, e₄_mul_e₂, e₄_mul_e₃, e₄_mul_e₅, e₄_mul_e₆, e₄_mul_e₇,
      e₅_mul_e₁, e₅_mul_e₂, e₅_mul_e₃, e₅_mul_e₄, e₅_mul_e₆, e₅_mul_e₇,
      e₆_mul_e₁, e₆_mul_e₂, e₆_mul_e₃, e₆_mul_e₄, e₆_mul_e₅, e₆_mul_e₇,
      e₇_mul_e₁, e₇_mul_e₂, e₇_mul_e₃, e₇_mul_e₄, e₇_mul_e₅, e₇_mul_e₆,
      -- Star
      star_e₁, star_e₂, star_e₃, star_e₄, star_e₅, star_e₆, star_e₇,
      -- Ring distribution (needed to expose products for the mult table)
      add_mul, mul_add, sub_mul, mul_sub,
      neg_mul, mul_neg, neg_neg, sub_self,
      add_zero, zero_add, mul_one, one_mul, mul_zero, zero_mul]; basis_simp))

/-! #### Block partner map -/

/-- The block partner permutation: pairs rows into 7 disjoint 2×2 blocks. -/
private def partner : Fin 14 → Fin 14 :=
  fun i => match i with
  | ⟨0, _⟩  => ⟨13, by omega⟩  | ⟨1, _⟩  => ⟨12, by omega⟩
  | ⟨2, _⟩  => ⟨10, by omega⟩  | ⟨3, _⟩  => ⟨9, by omega⟩
  | ⟨4, _⟩  => ⟨8, by omega⟩   | ⟨5, _⟩  => ⟨7, by omega⟩
  | ⟨6, _⟩  => ⟨11, by omega⟩  | ⟨7, _⟩  => ⟨5, by omega⟩
  | ⟨8, _⟩  => ⟨4, by omega⟩   | ⟨9, _⟩  => ⟨3, by omega⟩
  | ⟨10, _⟩ => ⟨2, by omega⟩   | ⟨11, _⟩ => ⟨6, by omega⟩
  | ⟨12, _⟩ => ⟨1, by omega⟩   | ⟨13, _⟩ => ⟨0, by omega⟩

private theorem partner_ne_self (i : Fin 14) : partner i ≠ i := by
  fin_cases i <;> simp [partner]

private theorem partner_invol (i : Fin 14) : partner (partner i) = i := by
  fin_cases i <;> simp [partner]

/-! #### EvalMap matrix entries -/

omit [Invertible (2 : K)] [Invertible (3 : K)] in
private theorem evalMap_diag (i : Fin 14) :
    evalMap (schaferFamily (K := K) i) i = 4 := by
  fin_cases i <;> evalMap_tac

omit [Invertible (2 : K)] [Invertible (3 : K)] in
/-- Columns outside the 2×2 block are zero. -/
private theorem evalMap_off_block (i j : Fin 14) (hji : j ≠ i) (hjp : j ≠ partner i) :
    evalMap (schaferFamily (K := K) j) i = 0 := by
  fin_cases i <;> fin_cases j <;>
    first | (simp only [partner] at hjp; exact absurd rfl hjp)
          | exact absurd rfl hji
          | evalMap_tac

omit [Invertible (2 : K)] [Invertible (3 : K)] in
/-- The product of the two off-diagonal entries in each 2×2 block equals `4`. -/
private theorem evalMap_cross_product (j : Fin 14) :
    evalMap (schaferFamily (K := K) (partner j)) j *
    evalMap (schaferFamily (K := K) j) (partner j) = 4 := by
  fin_cases j <;> simp only [partner] <;> evalMap_tac

/-! #### Finset sum helper -/

omit [Invertible (2 : K)] [Invertible (3 : K)] in
/-- If a function on `Fin 14` vanishes outside a two-element set `{a, b}`, then
`∑ k, f k = f a + f b`. -/
private theorem sum_eq_of_support_pair (f : Fin 14 → K) (a b : Fin 14) (hab : a ≠ b)
    (h : ∀ k, k ≠ a → k ≠ b → f k = 0) :
    ∑ k : Fin 14, f k = f a + f b := by
  rw [← Finset.sum_pair hab]
  exact (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk; push Not at hk
    exact h k hk.1 hk.2).symm

/-! #### Linear independence -/

/-- The 14 Schafer derivations are linearly independent. The proof uses the 2×2 block structure
of the evalMap matrix: each column has exactly two nonzero entries (`4` on the diagonal and
`±2` at the partner). The 2×2 block determinant `4·4 − (±2)·(±2) = 12` is invertible when
`char K ∉ {2, 3}`, so a nontrivial combination cannot vanish. -/
private theorem linearIndependent_schaferFamily :
    LinearIndependent K (schaferFamily (K := K)) := by
  apply LinearIndependent.of_comp evalMap
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  set ε := evalMap (schaferFamily (K := K) (partner j)) j
  set ε' := evalMap (schaferFamily (K := K) j) (partner j)
  -- Extract sum equations at coordinate j and partner(j)
  have sum_at : ∀ c : Fin 14, ∑ i : Fin 14, g i * evalMap (schaferFamily i) c = 0 := by
    intro c; have := congr_fun hg c
    simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply] at this; exact this
  have eq_j : g j * 4 + g (partner j) * ε = 0 := by
    have h := sum_at j
    rw [sum_eq_of_support_pair _ j (partner j) (partner_ne_self j).symm
      (fun k hk hkp => by rw [evalMap_off_block j k hk hkp]; ring),
      evalMap_diag] at h; exact h
  have eq_p : g j * ε' + g (partner j) * 4 = 0 := by
    have h := sum_at (partner j)
    have off : ∀ (k : Fin 14), k ≠ partner j → k ≠ j →
        g k * evalMap (schaferFamily k) (partner j) = 0 := by
      intro k hk hkp
      rw [← partner_invol j] at hkp
      rw [evalMap_off_block (partner j) k hk hkp]; ring
    rw [sum_eq_of_support_pair _ (partner j) j (partner_ne_self j) off,
      evalMap_diag] at h
    linear_combination h
  -- Combine: 4 · eq_j − ε · eq_p eliminates g(partner j), leaving (16 − ε·ε') · g j = 0
  have h16 : (16 - ε * ε') * g j = 0 := by linear_combination 4 * eq_j - ε * eq_p
  rw [evalMap_cross_product, show (16 : K) - 4 = 12 from by ring] at h16
  have h12 : IsUnit (12 : K) := by
    rw [show (12 : K) = 2 * 2 * 3 from by ring]
    exact (isUnit_of_invertible (2 : K)).mul (isUnit_of_invertible (2 : K)) |>.mul
      (isUnit_of_invertible (3 : K))
  exact h12.mul_right_eq_zero.mp h16

end LowerBound

/-! ### Dimension equality -/

/-- **`Der(CayleyDickson ℍ[K])` has dimension exactly `14`**, combining the upper bound from the
injective evaluation map with the lower bound from 14 independent Schafer derivations. -/
theorem finrank_derivationLieAlgebra (K : Type*) [Field K]
    [Invertible (2 : K)] [Invertible (3 : K)] :
    finrank K (derivationLieAlgebra K (CayleyDickson ℍ[K])) = 14 :=
  le_antisymm (finrank_derivationLieAlgebra_le K)
    ((linearIndependent_schaferFamily (K := K)).fintype_card_le_finrank.trans_eq
      (by simp) |>.ge)

end CayleyDickson

end TauCeti
