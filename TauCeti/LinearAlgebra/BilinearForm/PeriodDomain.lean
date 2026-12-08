/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Complexification
public import TauCeti.LinearAlgebra.Projectivization.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The period domain of a real bilinear form

Let `B` be a real bilinear form on `W`, with complex-bilinear extension `B_ℂ` and sesquilinear
extension `h (x, y) = B_ℂ (conj x, y)` to the complexification `ℂ ⊗[ℝ] W`. Its **period domain** is
the set of lines

`Ω_B = { [z] ∈ ℙ(ℂ ⊗[ℝ] W) : B_ℂ (z, z) = 0, h (z, z) > 0 }`

(`LinearMap.BilinForm.periodDomain`), where `h (z, z) > 0` is read in the order of `ℂ`, so it also
says that `h (z, z)` is real; when `B` is symmetric, `h (z, z) = B_ℂ (z, conj z)`. Both conditions
are invariant under rescaling `z` by a nonzero complex number
(`LinearMap.BilinForm.mk_mem_periodDomain_iff`), so they describe a set of points of the
projectivization. For symmetric `B`, writing `z = x + i y` with `x`, `y` real, they say that `x`
and `y` are orthogonal of the same positive square
(`LinearMap.BilinForm.mk_one_tmul_add_I_tmul_mem_periodDomain_iff`).
Thus a period spans an oriented positive definite real plane.

For the cup product lattice `Λ` of a K3 surface, of signature `(3, 19)`, `Ω_Λ` is the domain where
the periods of marked K3 surfaces live: the line of the holomorphic two-form `σ` satisfies
`σ ∧ σ = 0` and `σ ∧ conj σ > 0`. For a form of signature `(2, n)` it is a type IV domain.

A vector `δ` of `W` defines the **period hyperplane** `H_δ` of periods orthogonal to it
(`LinearMap.BilinForm.periodHyperplane`), the locus where `δ` becomes a class of type `(1, 1)`. It
only depends on the line of `δ` (`LinearMap.BilinForm.periodHyperplane_smul`). An isometric
equivalence `e` of forms carries periods to periods and `H_δ` to `H_{e δ}`
(`LinearMap.BilinForm.mapProjectivization_baseChange_mem_periodHyperplane_iff`).

## Main definitions

* `LinearMap.BilinForm.periodDomain`: the period domain `Ω_B`.
* `LinearMap.BilinForm.periodHyperplane`: the periods orthogonal to a vector `δ`.

## Main results

* `LinearMap.BilinForm.mk_mem_periodDomain_iff`: membership tested on any nonzero representative.
* `LinearMap.BilinForm.mem_periodDomain_iff_realPart_imaginaryPart` and
  `LinearMap.BilinForm.mk_one_tmul_add_I_tmul_mem_periodDomain_iff`: the real description
  `B (x, x) = B (y, y) > 0`, `B (x, y) = 0` for symmetric `B`.
* `LinearMap.BilinForm.mapProjectivization_baseChange_mem_periodDomain_iff`: isometries act on
  period domains.
* `LinearMap.BilinForm.mk_mem_periodHyperplane_iff` and
  `LinearMap.BilinForm.mk_one_tmul_add_I_tmul_mem_periodHyperplane_iff`: membership in `H_δ`.
* `LinearMap.BilinForm.periodHyperplane_smul`, `LinearMap.BilinForm.periodHyperplane_neg`: `H_δ`
  only depends on the line of `δ`.
* `LinearMap.BilinForm.mapProjectivization_baseChange_mem_periodHyperplane_iff`: isometries carry
  `H_δ` to `H_{e δ}`.

## References

* D. Huybrechts, *Lectures on K3 surfaces*, Cambridge University Press (2016), Chapter 6, §1.
* V. Gritsenko and K. Hulek, *Moduli of polarized Enriques surfaces*, §2.
-/

public section

open scoped TensorProduct LinearAlgebra.Projectivization ComplexOrder
open TauCeti
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {W W' : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W']
variable (B : BilinForm ℝ W) {B' : BilinForm ℝ W'}

/-! ### The period domain -/

/-- **The period domain** of a real bilinear form `B`: the lines `[z]` of the complexification on
which the complex-bilinear extension vanishes, `B_ℂ (z, z) = 0`, and the sesquilinear extension is
positive, `h (z, z) > 0` in the order of `ℂ`. For the cup product lattice of a K3 surface these are
the possible lines of a holomorphic two-form. -/
noncomputable def periodDomain : Set (ℙ ℂ (ℂ ⊗[ℝ] W)) :=
  {p | B.baseChange ℂ p.rep p.rep = 0 ∧ 0 < B.sesqComplexification p.rep p.rep}

/-- Membership in the period domain, read on the chosen representative. -/
theorem mem_periodDomain_iff (p : ℙ ℂ (ℂ ⊗[ℝ] W)) :
    p ∈ B.periodDomain ↔
      B.baseChange ℂ p.rep p.rep = 0 ∧ 0 < B.sesqComplexification p.rep p.rep :=
  Iff.rfl

/-- **Membership in the period domain** may be tested on any nonzero representative. -/
@[simp]
theorem mk_mem_periodDomain_iff {z : ℂ ⊗[ℝ] W} (hz : z ≠ 0) :
    Projectivization.mk ℂ z hz ∈ B.periodDomain ↔
      B.baseChange ℂ z z = 0 ∧ 0 < B.sesqComplexification z z := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ z hz
  -- Rescaling `z` by `a` multiplies `B_ℂ (z, z)` by `a ^ 2` and `h (z, z)` by `|a| ^ 2 > 0`.
  have hbil : B.baseChange ℂ ((a : ℂ) • z) ((a : ℂ) • z) = a * a * B.baseChange ℂ z z := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hsesq : B.sesqComplexification ((a : ℂ) • z) ((a : ℂ) • z) =
      (Complex.normSq a : ℂ) * B.sesqComplexification z z := by
    simp only [LinearMap.map_smulₛₗ₂, map_smul, smul_eq_mul, Complex.normSq_eq_conj_mul_self]
    ring
  have hnorm : 0 < Complex.normSq a := Complex.normSq_pos.2 a.ne_zero
  rw [mem_periodDomain_iff, ← ha, Units.smul_def, hbil, hsesq, mul_eq_zero,
    or_iff_right (mul_ne_zero a.ne_zero a.ne_zero)]
  simp only [Complex.lt_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.mul_im, add_zero, Complex.zero_re, Complex.zero_im,
    mul_pos_iff_of_pos_left hnorm, eq_comm (a := (0 : ℝ)), mul_eq_zero, hnorm.ne', false_or]

variable {B}

/-- **The real description of the period domain**: for symmetric `B`, the line of `x + i y` with
`x`, `y` real is a period exactly when `x` and `y` are orthogonal of the same positive square. -/
theorem mk_one_tmul_add_I_tmul_mem_periodDomain_iff (hB : B.IsSymm) {x y : W}
    (hz : (1 : ℂ) ⊗ₜ x + Complex.I ⊗ₜ y ≠ 0) :
    Projectivization.mk ℂ ((1 : ℂ) ⊗ₜ x + Complex.I ⊗ₜ y) hz ∈ B.periodDomain ↔
      B x x = B y y ∧ B x y = 0 ∧ 0 < B x x := by
  rw [mk_mem_periodDomain_iff, baseChange_one_tmul_add_I_tmul_self hB,
    sesqComplexification_one_tmul_add_I_tmul_self hB, Complex.zero_lt_real,
    Complex.ext_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re, Complex.add_im,
    Complex.mul_im, zero_add, Complex.zero_im, sub_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero,
    false_or]
  constructor
  · rintro ⟨⟨hxy, h0⟩, hpos⟩
    exact ⟨hxy, h0, by linarith⟩
  · rintro ⟨hxy, h0, hpos⟩
    exact ⟨⟨hxy, h0⟩, by linarith⟩

/-- **The real description of the period domain**, on the real and imaginary parts of the chosen
representative. -/
theorem mem_periodDomain_iff_realPart_imaginaryPart (hB : B.IsSymm) (p : ℙ ℂ (ℂ ⊗[ℝ] W)) :
    p ∈ B.periodDomain ↔
      B (realPart W p.rep) (realPart W p.rep) = B (imaginaryPart W p.rep) (imaginaryPart W p.rep) ∧
        B (realPart W p.rep) (imaginaryPart W p.rep) = 0 ∧
          0 < B (realPart W p.rep) (realPart W p.rep) := by
  have hz : (1 : ℂ) ⊗ₜ[ℝ] realPart W p.rep + Complex.I ⊗ₜ[ℝ] imaginaryPart W p.rep ≠ 0 := by
    rw [one_tmul_realPart_add_I_tmul_imaginaryPart]
    exact p.rep_ne_zero
  rw [← mk_one_tmul_add_I_tmul_mem_periodDomain_iff hB hz, mk_mem_periodDomain_iff,
    mem_periodDomain_iff, one_tmul_realPart_add_I_tmul_imaginaryPart]

/-- An isometric equivalence, read as a linear map, preserves the form. -/
private theorem isometryEquiv_map_app (e : B.IsometryEquiv B') (v w : W) :
    B' ((e : W →ₗ[ℝ] W') v) ((e : W →ₗ[ℝ] W') w) = B v w :=
  e.map_app w v

/-- The complexification of an isometric equivalence acts as the base change of its linear map. -/
private theorem baseChange_isometryEquiv_apply (e : B.IsometryEquiv B') (z : ℂ ⊗[ℝ] W) :
    (e : W ≃ₗ[ℝ] W').baseChange ℝ ℂ W W' z = (e : W →ₗ[ℝ] W').baseChange ℂ z :=
  LinearMap.congr_fun (LinearEquiv.coe_baseChange ℝ ℂ W W' (e : W ≃ₗ[ℝ] W')) z

/-- **Isometries act on period domains**: an isometric equivalence `e` from `B` to `B'` carries
the period domain of `B` onto that of `B'`, through its complexification. -/
@[simp]
theorem mapProjectivization_baseChange_mem_periodDomain_iff (e : B.IsometryEquiv B')
    (p : ℙ ℂ (ℂ ⊗[ℝ] W)) :
    ((e : W ≃ₗ[ℝ] W').baseChange ℝ ℂ W W').mapProjectivization p ∈ B'.periodDomain ↔
      p ∈ B.periodDomain := by
  induction p using Projectivization.ind with
  | h z hz =>
    rw [LinearEquiv.mapProjectivization_mk, mk_mem_periodDomain_iff, mk_mem_periodDomain_iff,
      baseChange_isometryEquiv_apply, baseChange_baseChange_baseChange (isometryEquiv_map_app e),
      sesqComplexification_baseChange_baseChange (B := B) (isometryEquiv_map_app e)]

/-! ### Period hyperplanes -/

variable (B) in
/-- **The period hyperplane** of a vector `δ`: the periods `[z]` orthogonal to `δ`,
`B_ℂ (z, δ) = 0`. These are the periods for which `δ` is a class of type `(1, 1)`. -/
noncomputable def periodHyperplane (δ : W) : Set (ℙ ℂ (ℂ ⊗[ℝ] W)) :=
  {p | p ∈ B.periodDomain ∧ B.baseChange ℂ p.rep ((1 : ℂ) ⊗ₜ δ) = 0}

variable (B) in
/-- Membership in a period hyperplane, read on the chosen representative. -/
theorem mem_periodHyperplane_iff (p : ℙ ℂ (ℂ ⊗[ℝ] W)) (δ : W) :
    p ∈ B.periodHyperplane δ ↔
      p ∈ B.periodDomain ∧ B.baseChange ℂ p.rep ((1 : ℂ) ⊗ₜ δ) = 0 :=
  Iff.rfl

variable (B) in
/-- **Membership in a period hyperplane** may be tested on any nonzero representative. -/
@[simp]
theorem mk_mem_periodHyperplane_iff {z : ℂ ⊗[ℝ] W} (hz : z ≠ 0) (δ : W) :
    Projectivization.mk ℂ z hz ∈ B.periodHyperplane δ ↔
      Projectivization.mk ℂ z hz ∈ B.periodDomain ∧ B.baseChange ℂ z ((1 : ℂ) ⊗ₜ δ) = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ z hz
  rw [mem_periodHyperplane_iff, ← ha, Units.smul_def, map_smul, LinearMap.smul_apply,
    smul_eq_mul, mul_eq_zero, or_iff_right a.ne_zero]

variable (B) in
/-- A period hyperplane lies in the period domain. -/
theorem periodHyperplane_subset_periodDomain (δ : W) : B.periodHyperplane δ ⊆ B.periodDomain :=
  fun _ hp ↦ hp.1

variable (B) in
/-- Every period is orthogonal to `0`. -/
@[simp]
theorem periodHyperplane_zero : B.periodHyperplane 0 = B.periodDomain := by
  ext p
  simp [mem_periodHyperplane_iff]

variable (B) in
/-- **A period hyperplane only depends on the line of its vector**: `H_{c δ} = H_δ` for every
nonzero real `c`. -/
theorem periodHyperplane_smul {c : ℝ} (hc : c ≠ 0) (δ : W) :
    B.periodHyperplane (c • δ) = B.periodHyperplane δ := by
  ext p
  rw [mem_periodHyperplane_iff, mem_periodHyperplane_iff, TensorProduct.tmul_smul,
    LinearMap.map_smul_of_tower, smul_eq_zero, or_iff_right hc]

variable (B) in
/-- `H_{-δ} = H_δ`. -/
@[simp]
theorem periodHyperplane_neg (δ : W) : B.periodHyperplane (-δ) = B.periodHyperplane δ := by
  rw [← neg_one_smul ℝ δ, periodHyperplane_smul B (neg_ne_zero.2 one_ne_zero)]

/-- **The real description of a period hyperplane**: for symmetric `B`, the period `[x + i y]` is
orthogonal to `δ` exactly when `x` and `y` both are. -/
theorem mk_one_tmul_add_I_tmul_mem_periodHyperplane_iff (hB : B.IsSymm) {x y : W}
    (hz : (1 : ℂ) ⊗ₜ x + Complex.I ⊗ₜ y ≠ 0) (δ : W) :
    Projectivization.mk ℂ ((1 : ℂ) ⊗ₜ x + Complex.I ⊗ₜ y) hz ∈ B.periodHyperplane δ ↔
      (B x x = B y y ∧ B x y = 0 ∧ 0 < B x x) ∧ B x δ = 0 ∧ B y δ = 0 := by
  rw [mk_mem_periodHyperplane_iff, mk_one_tmul_add_I_tmul_mem_periodDomain_iff hB]
  simp only [map_add, LinearMap.add_apply, baseChange_tmul, Complex.real_smul, mul_one,
    Complex.ext_iff, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, Complex.zero_re, Complex.add_im,
    Complex.mul_im, zero_add, Complex.zero_im, add_zero]

/-- **Isometries carry period hyperplanes to period hyperplanes**: an isometric equivalence `e`
from `B` to `B'` carries `H_δ` onto `H_{e δ}`. -/
@[simp]
theorem mapProjectivization_baseChange_mem_periodHyperplane_iff (e : B.IsometryEquiv B')
    (p : ℙ ℂ (ℂ ⊗[ℝ] W)) (δ : W) :
    ((e : W ≃ₗ[ℝ] W').baseChange ℝ ℂ W W').mapProjectivization p ∈ B'.periodHyperplane (e δ) ↔
      p ∈ B.periodHyperplane δ := by
  induction p using Projectivization.ind with
  | h z hz =>
    rw [LinearEquiv.mapProjectivization_mk, mk_mem_periodHyperplane_iff,
      mk_mem_periodHyperplane_iff, ← LinearEquiv.mapProjectivization_mk _ z hz,
      mapProjectivization_baseChange_mem_periodDomain_iff e]
    congr! 1
    have h1 : (1 : ℂ) ⊗ₜ[ℝ] e δ = (e : W →ₗ[ℝ] W').baseChange ℂ ((1 : ℂ) ⊗ₜ δ) := by
      rw [LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap, IsometryEquiv.coe_toLinearEquiv]
    rw [h1, baseChange_isometryEquiv_apply,
      baseChange_baseChange_baseChange (isometryEquiv_map_app e)]

end LinearMap.BilinForm
