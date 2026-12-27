/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Monster.ShortElements.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.AntipodalPairs.Operator
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.InnerProduct

/-!
# The operators `λ_r ⊗ λ_r` of the short elements of Conway's group `Q_x`

A short element `r` of Conway's group `Q_x` lies above the class modulo `2Λ` of a minimal vector
`λ_r` of the Leech lattice `Λ`. The vector `λ_r` is determined up to sign, so the endomorphism
`λ_r ⊗ λ_r : x ↦ B(λ_r, x) λ_r` of the rational space of the Leech lattice, for the form `B` of
the lattice, is determined by `r`. It is self-adjoint for `B`, so it is a vector of the summand
`300_x` of the Griess algebra, the symmetric square of the rational space of the Leech lattice
realized as the space of the self-adjoint endomorphisms. Conway's formulas for the Griess algebra
are written with these operators.

This file defines the operator `TauCeti.BinaryGolay.shortOperator` of an element of `Q_x`, which
is zero when the element is not short, and computes its square and the traces of its products.
Minimal vectors `λ_r` and `λ_s` above two short elements `r` and `s` have inner product `±1`
when `r` and `s` do not commute and `±2` when `r s` is short, and they are orthogonal when `r`
and `s` commute, `r s` is not short and `s` is neither `r` nor `x_{-1} r`. This gives the trace
`B(λ_r, λ_s) ^ 2` of the product of the two operators in each case.

## Main definitions

* `TauCeti.BinaryGolay.shortOperator`: the operator `λ_r ⊗ λ_r` of an element `r` of `Q_x`.

## Main results

* `TauCeti.BinaryGolay.shortOperator_eq_zero_iff`: the operator of `r` is zero exactly when `r`
  is not short.
* `TauCeti.BinaryGolay.shortOperator_ofLoop_neg_one_mul`: the elements `r` and `x_{-1} r` have the
  same operator.
* `TauCeti.BinaryGolay.shortOperator_mul_mul_inv`: conjugate elements have the same operator.
* `TauCeti.BinaryGolay.shortOperator_mul_self`, `TauCeti.BinaryGolay.trace_shortOperator`: the
  square of the operator is four times the operator, and the operator of a short element has
  trace `4`.
* `TauCeti.BinaryGolay.trace_mul_shortOperator`: the trace of the product of an endomorphism `A`
  with the operator `λ_r ⊗ λ_r` is `B(λ_r, A λ_r)`.
* `TauCeti.BinaryGolay.shortOperator_mul_mul_shortOperator`: the product `P A P` with the
  operator `P = λ_r ⊗ λ_r` on both sides is `tr(A P) P`.
* `TauCeti.BinaryGolay.trace_shortOperator_mul_shortOperator_of_mul_mem_shortElements`,
  `TauCeti.BinaryGolay.trace_shortOperator_mul_shortOperator_of_not_commute`,
  `TauCeti.BinaryGolay.trace_shortOperator_mul_shortOperator_eq_zero_of_commute_of_mul_notMem`:
  the trace `B(λ_r, λ_s) ^ 2` of the product of the operators of two short elements `r` and `s`
  is `4` when `r s` is short, `1` when `r` and `s` do not commute, and `0` when they commute,
  `r s` is not short and `r` is neither `s` nor `x_{-1} s`.

## References

* J. H. Conway, *A simple construction for the Fischer–Griess monster group*, Invent. Math.
  **79** (1985), 513–540, §12.
* G. Höhn and M. Seysen, *The order of the Monster finite simple group*, arXiv:2508.01037,
  §2.1.
-/

public section

noncomputable section

namespace TauCeti.BinaryGolay

open BinaryCode CodeLoop Sporadic

variable {θ : LoopFactorSet code}

variable (θ) in
/-- **The operator `λ_r ⊗ λ_r` of an element `r` of Conway's group `Q_x`**, a vector of the
summand `300_x` of the Griess algebra: for a short element `r` it is the self-adjoint
endomorphism `x ↦ B(v, x) v` of the rational space of the Leech lattice, for `B` the form of the
lattice and `v` a minimal vector whose class modulo `2Λ` is the image of `r`. The two such
vectors `v` and `-v` give the same operator. The operator of an element that is not short is
zero. -/
def shortOperator (x : DiagonalExtension θ) : leechLattice.form.selfAdjointSubmodule :=
  ⟨leechLattice.normClassOperator 4 (leechModTwoHom θ x).toAdd,
    leechLattice.isSelfAdjoint_normClassOperator 4 _⟩

/-- The operator of an element of `Q_x` is the operator of its class in the Leech lattice
modulo two. -/
theorem coe_shortOperator (x : DiagonalExtension θ) :
    (shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) =
      leechLattice.normClassOperator 4 (leechModTwoHom θ x).toAdd :=
  (rfl)

/-- The operator of an element of `Q_x` that is not short is zero. -/
theorem shortOperator_of_notMem {x : DiagonalExtension θ} (hx : x ∉ shortElements θ) :
    shortOperator θ x = 0 :=
  Subtype.ext (IntegralLattice.normClassOperator_of_notMem (mem_shortElements_iff.not.mp hx))

/-- The operator of an element of `Q_x` is zero exactly when the element is not short. -/
@[simp]
theorem shortOperator_eq_zero_iff {x : DiagonalExtension θ} :
    shortOperator θ x = 0 ↔ x ∉ shortElements θ := by
  rw [← Submodule.coe_eq_zero, coe_shortOperator,
    IntegralLattice.normClassOperator_eq_zero_iff (by norm_num), mem_shortElements_iff]

/-- The operators of `r` and of `x_{-1} * r` are equal: the two elements have the same image in
the Leech lattice modulo two. -/
@[simp]
theorem shortOperator_ofLoop_neg_one_mul (x : DiagonalExtension θ) :
    shortOperator θ (DiagonalExtension.ofLoop (-1) * x) = shortOperator θ x :=
  Subtype.ext <| by
    rw [coe_shortOperator, coe_shortOperator, (leechModTwoHom_eq_iff θ).mpr (Or.inr rfl)]

/-- Conjugate elements of `Q_x` have the same operator. -/
@[simp]
theorem shortOperator_mul_mul_inv (y x : DiagonalExtension θ) :
    shortOperator θ (y * x * y⁻¹) = shortOperator θ x :=
  Subtype.ext <| by
    simp only [coe_shortOperator, map_mul, map_inv, mul_inv_cancel_comm]

/-- The elements `y⁻¹ * x * y` and `x` of `Q_x` have the same operator. -/
@[simp]
theorem shortOperator_inv_mul_mul (y x : DiagonalExtension θ) :
    shortOperator θ (y⁻¹ * x * y) = shortOperator θ x := by
  simpa using shortOperator_mul_mul_inv y⁻¹ x

/-- The square of the operator `λ_r ⊗ λ_r` is four times the operator: a minimal vector of the
Leech lattice has norm `4`. -/
theorem shortOperator_mul_self (x : DiagonalExtension θ) :
    (shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) * shortOperator θ x =
      (4 : ℚ) • (shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) :=
  leechLattice.normClassOperator_mul_self 4 _

/-- The operator `λ_r ⊗ λ_r` of a short element has trace `4`. -/
theorem trace_shortOperator {x : DiagonalExtension θ} (hx : x ∈ shortElements θ) :
    LinearMap.trace ℚ (Fin 24 → ℚ) (shortOperator θ x) = 4 :=
  IntegralLattice.trace_normClassOperator (mem_shortElements_iff.mp hx)

/-- The trace of the square of the operator `λ_r ⊗ λ_r` of a short element is `16`. -/
theorem trace_shortOperator_mul_self {x : DiagonalExtension θ} (hx : x ∈ shortElements θ) :
    LinearMap.trace ℚ (Fin 24 → ℚ)
      ((shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) * shortOperator θ x) = 16 := by
  rw [shortOperator_mul_self, map_smul, trace_shortOperator hx]
  norm_num

/-- The product `P A P` of an endomorphism `A` with the operator `P = λ_r ⊗ λ_r` on both sides
is `tr(A P) P`. -/
theorem shortOperator_mul_mul_shortOperator (x : DiagonalExtension θ)
    (A : Module.End ℚ (Fin 24 → ℚ)) :
    (shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) * A * shortOperator θ x =
      LinearMap.trace ℚ (Fin 24 → ℚ) (A * shortOperator θ x) •
        (shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) :=
  leechLattice.normClassOperator_mul_mul_normClassOperator 4 _ A

/-- The operator of an element `r` of `Q_x` is `x ↦ B(v, x) v` for every minimal vector `v` of
the Leech lattice whose class modulo `2Λ` is the image of `r`. -/
theorem coe_shortOperator_eq_smulRight {x : DiagonalExtension θ} {v : leechLattice}
    (hv : v ∈ leechLattice.vectorsOfNorm 4)
    (h : (leechModTwoHom θ x).toAdd = Submodule.Quotient.mk v) :
    (shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) =
      (leechLattice.form (v : Fin 24 → ℚ)).smulRight (v : Fin 24 → ℚ) := by
  rw [coe_shortOperator, h,
    IntegralLattice.normClassOperator_mk four_lt_two_mul_norm_leechLattice hv]

/-- The trace of the product of an endomorphism `A` with the operator `λ_r ⊗ λ_r` is
`B(v, A v)`, for a minimal vector `v` of the Leech lattice whose class modulo `2Λ` is the image
of `r`. -/
theorem trace_mul_shortOperator {x : DiagonalExtension θ} {v : leechLattice}
    (hv : v ∈ leechLattice.vectorsOfNorm 4)
    (h : (leechModTwoHom θ x).toAdd = Submodule.Quotient.mk v)
    (A : Module.End ℚ (Fin 24 → ℚ)) :
    LinearMap.trace ℚ (Fin 24 → ℚ) (A * shortOperator θ x) =
      leechLattice.form (v : Fin 24 → ℚ) (A v) := by
  rw [coe_shortOperator, h,
    IntegralLattice.trace_mul_normClassOperator_mk four_lt_two_mul_norm_leechLattice hv]

/-! ### The traces of the products of two operators -/

/-- The trace of the product of the operators of two elements of `Q_x` is `B(u, w) ^ 2`, for
minimal vectors `u` and `w` of the Leech lattice whose classes modulo `2Λ` are the images of the
two elements. -/
theorem trace_shortOperator_mul_shortOperator {x y : DiagonalExtension θ} {u w : leechLattice}
    (hu : u ∈ leechLattice.vectorsOfNorm 4)
    (hx : (leechModTwoHom θ x).toAdd = Submodule.Quotient.mk u)
    (hw : w ∈ leechLattice.vectorsOfNorm 4)
    (hy : (leechModTwoHom θ y).toAdd = Submodule.Quotient.mk w) :
    LinearMap.trace ℚ (Fin 24 → ℚ)
        ((shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) * shortOperator θ y) =
      leechLattice.form (u : Fin 24 → ℚ) w ^ 2 := by
  rw [coe_shortOperator, coe_shortOperator, hx, hy,
    IntegralLattice.trace_normClassOperator_mk_mul_normClassOperator_mk
      four_lt_two_mul_norm_leechLattice hu hw]

/-- The inner product `k` of minimal vectors of the Leech lattice above two short elements `x`
and `y` of `Q_x`: the trace of the product of the operators of `x` and `y` is `k ^ 2`; the
elements commute exactly when `k` is even; `k` lies between `-2` and `2` unless `y` is `x` or
`x_{-1} x`; the product `x y` is short when `k` is `2` or `-2`, and is not short when `k = 0`. -/
private theorem exists_int_trace_shortOperator_mul_shortOperator_eq_sq {x y : DiagonalExtension θ}
    (hx : x ∈ shortElements θ) (hy : y ∈ shortElements θ) :
    ∃ k : ℤ, LinearMap.trace ℚ (Fin 24 → ℚ)
        ((shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) * shortOperator θ y) = (k : ℚ) ^ 2 ∧
      (Commute x y ↔ Even k) ∧
      ((-2 ≤ k ∧ k ≤ 2) ∨ x = y ∨ x = DiagonalExtension.ofLoop (-1) * y) ∧
      (k = 2 ∨ k = -2 → x * y ∈ shortElements θ) ∧ (k = 0 → x * y ∉ shortElements θ) := by
  obtain ⟨u, hu, hxu⟩ := leechLattice.mem_normClassesModTwo.mp (mem_shortElements_iff.mp hx)
  obtain ⟨w, hw, hyw⟩ := leechLattice.mem_normClassesModTwo.mp (mem_shortElements_iff.mp hy)
  have hk : (leechLattice.integralForm u w : ℚ) = leechLattice.form (u : Fin 24 → ℚ) w :=
    leechLattice.integralForm_cast u w
  -- The norms of the sum and of the difference of the two minimal vectors.
  have hadd := leechLattice_norm_add_of_mem_vectorsOfNorm_four hu hw
  have hsub := leechLattice_norm_sub_of_mem_vectorsOfNorm_four hu hw
  -- The image of the product is the class of the sum, which is also the class of the difference.
  have hmul : (leechModTwoHom θ (x * y)).toAdd = Submodule.Quotient.mk (u + w) := by
    rw [map_mul, toAdd_mul, ← hxu, ← hyw, Submodule.Quotient.mk_add]
  have hmul' : (leechModTwoHom θ (x * y)).toAdd = Submodule.Quotient.mk (u - w) := by
    rw [hmul, sub_eq_add_neg, Submodule.Quotient.mk_add, Submodule.Quotient.mk_add]
    simp
  refine ⟨leechLattice.integralForm u w, ?_, ?_, ?_, ?_, ?_⟩
  · rw [trace_shortOperator_mul_shortOperator hu hxu.symm hw hyw.symm, hk]
  · rw [commute_iff_polar_reduceModTwo_leechModTwoHom_eq_zero, ← hxu, ← hyw,
      QuadraticForm.polar_reduceModTwo_mk, IntegralLattice.polar_quadraticForm,
      ZMod.intCast_eq_zero_iff_even]
  · -- When the inner product is `4` or `-4`, the difference or the sum of `u` and `w` has norm
    -- zero, so `u` is `w` or `-w`, and the classes of `u` and `w` agree.
    have hcls (h : (Submodule.Quotient.mk u : QuotSMulTop (2 : ℤ) leechLattice) =
        Submodule.Quotient.mk w) : x = y ∨ x = DiagonalExtension.ofLoop (-1) * y :=
      (leechModTwoHom_eq_iff θ).mp
        (Multiplicative.toAdd.injective (hxu.symm.trans (h.trans hyw)))
    have hpos : leechLattice.norm.Anisotropic := by
      simpa only [leechLattice.norm_def] using isPosDef_leechLattice.anisotropic
    rcases leechLattice_integralForm_eq_or_of_mem_vectorsOfNorm_four hu hw with h | h | h
    · have h0 : u = w := Subtype.ext (sub_eq_zero.mp (hpos _ (by rw [hsub, h]; norm_num)))
      exact Or.inr (hcls (congrArg _ h0))
    · have h0 : u + w = 0 :=
        Subtype.ext (hpos _ (by rw [Submodule.coe_add, hadd, h]; norm_num))
      exact Or.inr (hcls (by simp [eq_neg_of_add_eq_zero_left h0]))
    · exact Or.inl h
  · rintro (h | h)
    · rw [mem_shortElements_iff, hmul']
      exact leechLattice.mk_mem_normClassesModTwo
        (IntegralLattice.mem_vectorsOfNorm.mpr (by rw [Submodule.coe_sub, hsub, h]; norm_num))
    · rw [mem_shortElements_iff, hmul]
      exact leechLattice.mk_mem_normClassesModTwo
        (IntegralLattice.mem_vectorsOfNorm.mpr (by rw [Submodule.coe_add, hadd, h]; norm_num))
  · intro h hxy
    rw [mem_shortElements_iff, hmul] at hxy
    exact Set.disjoint_left.mp
      (disjoint_normClassesModTwo_leechLattice (by norm_num) (by norm_num))
      (leechLattice.mk_mem_normClassesModTwo (x := u + w) (n := 8)
        (IntegralLattice.mem_vectorsOfNorm.mpr (by rw [Submodule.coe_add, hadd, h]; norm_num))) hxy

/-- **The trace of the product of the operators of two short elements whose product is short is
`4`**: minimal vectors above the two elements have inner product `2` or `-2`. -/
theorem trace_shortOperator_mul_shortOperator_of_mul_mem_shortElements {x y : DiagonalExtension θ}
    (hx : x ∈ shortElements θ) (hy : y ∈ shortElements θ) (hxy : x * y ∈ shortElements θ) :
    LinearMap.trace ℚ (Fin 24 → ℚ)
      ((shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) * shortOperator θ y) = 4 := by
  obtain ⟨k, hk, hc, h3, -, h0⟩ := exists_int_trace_shortOperator_mul_shortOperator_eq_sq hx hy
  obtain ⟨m, rfl⟩ := hc.mp (mul_comm_of_mem_shortElements_of_mul_mem hx hy hxy)
  -- The product of `x` with `x` or with `x_{-1} x` is central, so it is not short.
  have h2 : -2 ≤ m + m ∧ m + m ≤ 2 := h3.resolve_right <| by
    rintro (rfl | rfl)
    · exact one_notMem_shortElements θ (mul_self_eq_one_of_mem_shortElements hx ▸ hxy)
    · rw [mul_assoc, mul_self_eq_one_of_mem_shortElements hy,
        ofLoop_neg_one_mul_mem_shortElements_iff] at hxy
      exact one_notMem_shortElements θ hxy
  have hm0 : m + m ≠ 0 := fun h ↦ h0 h hxy
  obtain rfl | rfl : m = 1 ∨ m = -1 := by omega
  all_goals rw [hk]; norm_num

/-- **The trace of the product of the operators of two short elements that do not commute is
`1`**: minimal vectors above the two elements have inner product `1` or `-1`. -/
theorem trace_shortOperator_mul_shortOperator_of_not_commute {x y : DiagonalExtension θ}
    (hx : x ∈ shortElements θ) (hy : y ∈ shortElements θ) (hxy : ¬Commute x y) :
    LinearMap.trace ℚ (Fin 24 → ℚ)
      ((shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) * shortOperator θ y) = 1 := by
  obtain ⟨k, hk, hc, h3, -, -⟩ := exists_int_trace_shortOperator_mul_shortOperator_eq_sq hx hy
  obtain ⟨m, rfl⟩ := Int.not_even_iff_odd.mp fun he ↦ hxy (hc.mpr he)
  -- The elements `x` and `x_{-1} x` commute with `x`.
  have h2 : -2 ≤ 2 * m + 1 ∧ 2 * m + 1 ≤ 2 := h3.resolve_right <| by
    rintro (rfl | rfl)
    · exact hxy (Commute.refl x)
    · exact hxy (DiagonalExtension.commute_ofLoop_neg_one_mul_self y)
  obtain rfl | rfl : m = 0 ∨ m = -1 := by omega
  all_goals rw [hk]; norm_num

/-- **The trace of the product of the operators of two commuting short elements `x` and `y` is
zero** when `x y` is not short and `x` is neither `y` nor `x_{-1} y`: minimal vectors above the
two elements are orthogonal. -/
theorem trace_shortOperator_mul_shortOperator_eq_zero_of_commute_of_mul_notMem
    {x y : DiagonalExtension θ} (hx : x ∈ shortElements θ) (hy : y ∈ shortElements θ)
    (hc : Commute x y) (hxy : x * y ∉ shortElements θ) (h1 : x ≠ y)
    (h2 : x ≠ DiagonalExtension.ofLoop (-1) * y) :
    LinearMap.trace ℚ (Fin 24 → ℚ)
      ((shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) * shortOperator θ y) = 0 := by
  obtain ⟨k, hk, hc', h3, h4, -⟩ := exists_int_trace_shortOperator_mul_shortOperator_eq_sq hx hy
  obtain ⟨m, rfl⟩ := hc'.mp hc
  have h5 : -2 ≤ m + m ∧ m + m ≤ 2 := h3.resolve_right (not_or.mpr ⟨h1, h2⟩)
  have h6 : ¬(m + m = 2 ∨ m + m = -2) := fun h ↦ hxy (h4 h)
  obtain rfl : m = 0 := by omega
  rw [hk]
  norm_num

end TauCeti.BinaryGolay
