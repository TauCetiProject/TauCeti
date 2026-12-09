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
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul]; ring))

/-! ### Multiplication table -/

private theorem e₁_mul_e₂ : (e₁ : CayleyDickson ℍ[R]) * e₂ = e₃ :=
  CayleyDickson.ext
    (QuaternionAlgebra.ext (by basis_simp) (by basis_simp) (by basis_simp) (by basis_simp))
    (QuaternionAlgebra.ext (by basis_simp) (by basis_simp) (by basis_simp) (by basis_simp))

private theorem e₁_mul_e₄ : (e₁ : CayleyDickson ℍ[R]) * e₄ = e₅ :=
  CayleyDickson.ext
    (QuaternionAlgebra.ext (by basis_simp) (by basis_simp) (by basis_simp) (by basis_simp))
    (QuaternionAlgebra.ext (by basis_simp) (by basis_simp) (by basis_simp) (by basis_simp))

private theorem e₂_mul_e₄ : (e₂ : CayleyDickson ℍ[R]) * e₄ = e₆ :=
  CayleyDickson.ext
    (QuaternionAlgebra.ext (by basis_simp) (by basis_simp) (by basis_simp) (by basis_simp))
    (QuaternionAlgebra.ext (by basis_simp) (by basis_simp) (by basis_simp) (by basis_simp))

private theorem e₃_mul_e₄ : (e₃ : CayleyDickson ℍ[R]) * e₄ = e₇ :=
  CayleyDickson.ext
    (QuaternionAlgebra.ext (by basis_simp) (by basis_simp) (by basis_simp) (by basis_simp))
    (QuaternionAlgebra.ext (by basis_simp) (by basis_simp) (by basis_simp) (by basis_simp))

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
  have hskew := trace_mul_star_derivation_left_eq_neg D x y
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

end CayleyDickson

end TauCeti
