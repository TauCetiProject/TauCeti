/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AddChar.Basic
public import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.Parabolic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.WeylVectorMultiple

/-!
# Weyl alternating phase sums

Let `P` be a finite reduced crystallographic root pairing over `R`, with a base, Weyl group `W`,
sign character `ε` and Weyl vector `ρ`, let `(-, -)` be a Weyl-invariant symmetric bilinear form
on the weights (`RootPairing.InvariantForm`), and let `e : R → A` be an additive character with
values in a commutative ring. The **Weyl alternating phase sum** of two weights is

`B(x, y) = ∑_{w ∈ W} ε(w) e((x, w y))`.

Sawin (§1 equation (2) and §6 Proposition 7) expresses the unnormalized `S`-matrix of the quantum
group at a root of unity through the sums `∑_{w ∈ W} ε(w) s^{2 L (λ + ρ, w (μ + ρ))}`, where `s` is
a primitive `l L`-th root of unity and `L (-, -)` is integral on the weights. Over `ℂ`,
`s = exp(2 π i a / (l L))` with `a` prime to `l L`, and the additive character
`e(t) = exp(4 π i a t / l)` of `ℝ` agrees with `t ↦ s^{2 L t}` whenever `2 L t` is an integer, so
these sums are the phase sums `B(λ + ρ, μ + ρ)` for that `e`. This file develops the identities
among the finite sums `B` that hold for every additive character `e`.

* `B` is symmetric, `B(x, y) = B(y, x)` (`RootPairing.weylPhaseSum_comm`): the form is
  invariant and `ε(w⁻¹) = ε(w)`.
* `B` is alternating in each argument, `B(v x, y) = B(x, v y) = ε(v) B(x, y)`
  (`RootPairing.weylPhaseSum_smul_left`, `RootPairing.weylPhaseSum_smul_right`), so it vanishes
  when its first argument is fixed by an odd element of `W`, for instance when it lies on a
  reflecting hyperplane (`RootPairing.weylPhaseSum_eq_zero_of_smul_eq_self`,
  `RootPairing.weylPhaseSum_eq_zero_of_coroot'_eq_zero`). It is enough that the phases at
  `v w` and `w` agree for an odd `v` (`RootPairing.weylPhaseSum_eq_zero_of_forall_apply_eq`).
* A translation `t` for which `e((t, w y))` is the same number `c` for every `w` multiplies the sum
  by `c`, `B(x + t, y) = c B(x, y)` (`RootPairing.weylPhaseSum_add_left_of_forall_eq`). The scalar
  `c` may depend on the column `y`; the rows of `x + t` and `x` are proportional when a single `c`
  serves for every column `y`.
* Negating either argument inverts the phase, `B_e(-x, y) = B_e(x, -y) = B_{e⁻¹}(x, y)`
  (`RootPairing.weylPhaseSum_neg_left`, `RootPairing.weylPhaseSum_neg_right`).
* Duality: `λ ↦ -w₀ λ` replaces the phase by its inverse,
  `B_e(-w₀ λ + ρ, y) = ε(w₀) B_{e⁻¹}(λ + ρ, y)`
  (`RootPairing.weylPhaseSum_neg_longestElement_smul_add_weylVector`), so the normalized ratios of
  the dual label are those of the inverse phase
  (`RootPairing.weylPhaseSum_neg_longestElement_smul_add_weylVector_div`).
* The unit row is a product over the positive roots, by the Weyl denominator identity in its
  un-shifted form `e^{ρ} Δ = ∑_{w ∈ W} ε(w) e^{w ρ}`
  (`TauCeti.single_weylVector_mul_weylNumerator`). The identity `Δ = N(0)` is taken as a
  hypothesis, as in `TauCeti.eq_single_nsmul_weylVector_mul_prod_of_mul_weylDenominator_eq`: it is
  `TauCeti.weylDenominator_eq_weylNumerator_zero` for a root system over an ordered ring, and
  `TauCeti.weylDenominator_rootSystem_eq_weylNumerator_zero` for the root system of a semisimple
  Lie algebra over an algebraically closed field such as `ℂ`. Then
  `B(x, ρ) = ∏_{α > 0} (e((x, α)/2) - e(-(x, α)/2))`
  (`RootPairing.weylPhaseSum_weylVector_right`, and `RootPairing.weylPhaseSum_weylVector_left` for
  the row `B(ρ, y)`). When `n = ⟨x, α^∨⟩` is an integer the factor of `α` is `q_α^{n} - q_α^{-n}`
  with `q_α = e((α, α)/4)`, a unit of the coefficient ring
  (`RootPairing.weylPhaseSum_weylVector_right_eq_prod_units_zpow`, and
  `RootPairing.weylPhaseSum_weylVector_right_eq_prod_zpow` over a field); for the phase above
  `q_α = q^{(α, α)/2}` with `q = s^L`. Hence, when `B(ρ, ρ) ≠ 0`, the ratio
  `B(λ + ρ, ρ) / B(ρ, ρ)` is the quantum Weyl dimension
  `∏_{α > 0} [⟨λ + ρ, α^∨⟩]_{q_α} / [⟨ρ, α^∨⟩]_{q_α}`.
* In a domain, `B(x, ρ) ≠ 0` if and only if `e((x, α)) ≠ 1` for every positive root `α`
  (`RootPairing.weylPhaseSum_weylVector_right_ne_zero_iff`); for `x = ρ` this is the nonvanishing
  of the normalizing denominator `B(ρ, ρ)`.

## Main definitions

* `RootPairing.weylPhaseSum`: `B(x, y) = ∑_{w ∈ W} ε(w) e((x, w y))`.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications
  15 (2006), 1245–1277, arXiv:math/0308281v2, §1 equation (2) and §6 Proposition 7.
* V. G. Kac, *Infinite dimensional Lie algebras*, 3rd ed., Cambridge University Press (1990),
  §13.8, where the same alternating sums give the modular `S`-matrix of the affine algebras.
-/

public section

namespace RootPairing

open TauCeti

variable {ι R M N A : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [Finite ι] (b : P.Base) [CommRing A]

section Basic

variable [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] [Fintype P.weylGroup]

/-- **The Weyl alternating phase sum** `B(x, y) = ∑_{w ∈ W} ε(w) e((x, w y))` of two weights, for
a Weyl-invariant form `(-, -)` and an additive character `e`. -/
noncomputable def weylPhaseSum (B : P.InvariantForm) (e : AddChar R A) (x y : M) : A :=
  ∑ w : P.weylGroup, (weylSign P b w : ℤ) • e (B.form x (w • y))

variable (B : P.InvariantForm) (e : AddChar R A)

theorem weylPhaseSum_def (x y : M) :
    weylPhaseSum P b B e x y = ∑ w : P.weylGroup, (weylSign P b w : ℤ) • e (B.form x (w • y)) :=
  (rfl)

/-- **The Weyl phase sum is alternating in its second argument**: `B(x, v y) = ε(v) B(x, y)`. -/
@[simp]
theorem weylPhaseSum_smul_right (v : P.weylGroup) (x y : M) :
    weylPhaseSum P b B e x (v • y) = (weylSign P b v : ℤ) • weylPhaseSum P b B e x y := by
  rw [weylPhaseSum_def, weylPhaseSum_def, Finset.smul_sum]
  refine Fintype.sum_bijective (· * v) (Group.mulRight_bijective v) _ _ fun w ↦ ?_
  have hsign : weylSign P b v * weylSign P b (w * v) = weylSign P b w := by
    rw [map_mul, mul_left_comm, Int.units_mul_self, mul_one]
  simp only [smul_smul]
  rw [← Units.val_mul, hsign]

/-- **The Weyl phase sum is symmetric**: `B(x, y) = B(y, x)`. -/
theorem weylPhaseSum_comm (x y : M) : weylPhaseSum P b B e x y = weylPhaseSum P b B e y x := by
  rw [weylPhaseSum_def, weylPhaseSum_def]
  refine Fintype.sum_bijective (·⁻¹) inv_involutive.bijective _ _ fun w ↦ ?_
  have hB := B.symm.eq x (w • y)
  rw [RingHom.id_apply] at hB
  rw [map_inv, Int.units_inv_eq_self, hB, B.apply_weylGroup_smul_left w y x]

/-- **The Weyl phase sum is alternating in its first argument**: `B(v x, y) = ε(v) B(x, y)`. -/
@[simp]
theorem weylPhaseSum_smul_left (v : P.weylGroup) (x y : M) :
    weylPhaseSum P b B e (v • x) y = (weylSign P b v : ℤ) • weylPhaseSum P b B e x y := by
  rw [weylPhaseSum_comm, weylPhaseSum_smul_right, weylPhaseSum_comm]

/-- The Weyl phase sum vanishes when the phases at `v * w` and at `w` agree for an odd element `v`
of the Weyl group and every `w`. -/
theorem weylPhaseSum_eq_zero_of_forall_apply_eq {v : P.weylGroup} (hv : weylSign P b v = -1)
    {x y : M} (h : ∀ w : P.weylGroup, e (B.form x ((v * w) • y)) = e (B.form x (w • y))) :
    weylPhaseSum P b B e x y = 0 := by
  -- The summand at `v * w` has the phase of the summand at `w` and the opposite sign, so the
  -- sum telescopes against its reindexing by `w ↦ v * w`.
  let g : P.weylGroup → A := fun w ↦ if weylSign P b w = 1 then e (B.form x (w • y)) else 0
  calc weylPhaseSum P b B e x y = ∑ w : P.weylGroup, (g w - g (v * w)) := by
        rw [weylPhaseSum_def]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp only [g, map_mul, hv, h]
        rcases Int.units_eq_one_or (weylSign P b w) with hw | hw <;> simp [hw]
    _ = 0 := by
        rw [Finset.sum_sub_distrib, sub_eq_zero]
        exact (Fintype.sum_bijective (v * ·) (Group.mulLeft_bijective v) _ _ fun _ ↦ rfl).symm

/-- The Weyl phase sum vanishes when its first argument is fixed by an odd element of the Weyl
group. -/
theorem weylPhaseSum_eq_zero_of_smul_eq_self {v : P.weylGroup}
    (hv : weylSign P b v = -1) {x : M} (hx : v • x = x) (y : M) :
    weylPhaseSum P b B e x y = 0 := by
  refine weylPhaseSum_eq_zero_of_forall_apply_eq P b B e hv fun w ↦ ?_
  have h := InvariantForm.apply_weylGroup_smul P (B := B) v x (w • y)
  rw [hx] at h
  rw [mul_smul, h]

/-- The Weyl phase sum vanishes when its first argument lies on a reflecting hyperplane,
`⟨x, α^∨⟩ = 0`. -/
theorem weylPhaseSum_eq_zero_of_coroot'_eq_zero {i : ι} {x : M}
    (hx : P.coroot' i x = 0) (y : M) : weylPhaseSum P b B e x y = 0 :=
  weylPhaseSum_eq_zero_of_smul_eq_self P b B e (weylSign_ofIdx P b i)
    (ofIdx_smul_eq_self_of_coroot'_eq_zero hx) y

/-- **Translations with constant phase rescale the Weyl phase sum.** If `e((t, w y))` takes the
same value `c` for every `w ∈ W`, then `B(x + t, y) = c B(x, y)`. -/
theorem weylPhaseSum_add_left_of_forall_eq {t y : M} {c : A}
    (ht : ∀ w : P.weylGroup, e (B.form t (w • y)) = c) (x : M) :
    weylPhaseSum P b B e (x + t) y = c * weylPhaseSum P b B e x y := by
  simp only [weylPhaseSum_def, map_add, LinearMap.add_apply, AddChar.map_add_eq_mul, ht]
  rw [mul_comm c, Finset.sum_mul]
  simp only [smul_mul_assoc]

/-- Negating the first argument of the Weyl phase sum inverts the phase:
`B_e(-x, y) = B_{e⁻¹}(x, y)`. -/
@[simp]
theorem weylPhaseSum_neg_left (x y : M) :
    weylPhaseSum P b B e (-x) y = weylPhaseSum P b B e⁻¹ x y := by
  simp only [weylPhaseSum_def, map_neg, LinearMap.neg_apply, AddChar.inv_apply]

/-- Negating the second argument of the Weyl phase sum inverts the phase:
`B_e(x, -y) = B_{e⁻¹}(x, y)`. -/
@[simp]
theorem weylPhaseSum_neg_right (x y : M) :
    weylPhaseSum P b B e x (-y) = weylPhaseSum P b B e⁻¹ x y := by
  rw [weylPhaseSum_comm, weylPhaseSum_neg_left, weylPhaseSum_comm]

/-- A ring hom `f` of the coefficient ring (any `RingHomClass` map, such as a ring or algebra
equivalence) carries the Weyl phase sum of `e` to the Weyl phase sum of the composed character
`f ∘ e`: `f(B_e(x, y)) = B_{f ∘ e}(x, y)`. -/
@[simp]
theorem map_weylPhaseSum {A' F : Type*} [CommRing A'] [FunLike F A A'] [RingHomClass F A A']
    (f : F) (x y : M) :
    f (weylPhaseSum P b B e x y) = weylPhaseSum P b B ((f : A →* A').compAddChar e) x y := by
  simp only [weylPhaseSum_def, map_sum, map_zsmul, MonoidHom.coe_compAddChar,
    MonoidHom.coe_ofClass, Function.comp_apply]

end Basic

section WeylVector

variable [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] [Invertible (2 : R)]
  [Fintype P.weylGroup] (B : P.InvariantForm) (e : AddChar R A)

/-- **Duality for the Weyl phase sum.** The dual label `-w₀ λ` of `λ` has
`-w₀ λ + ρ = -w₀ (λ + ρ)`, so its phase sums are those of the inverse phase:
`B_e(-w₀ λ + ρ, y) = ε(w₀) B_{e⁻¹}(λ + ρ, y)`. -/
theorem weylPhaseSum_neg_longestElement_smul_add_weylVector (lam y : M) :
    weylPhaseSum P b B e (-(longestElement P b • lam) + weylVector P b) y =
      (weylSign P b (longestElement P b) : ℤ) •
        weylPhaseSum P b B e⁻¹ (lam + weylVector P b) y := by
  have h : -(longestElement P b • lam) + weylVector P b =
      -(longestElement P b • (lam + weylVector P b)) := by
    rw [smul_add, longestElement_smul_weylVector, neg_add, neg_neg]
  rw [h, weylPhaseSum_neg_left, weylPhaseSum_smul_left]

/-- The normalized Weyl phase sums of the dual label `-w₀ λ` are those of `λ` for the inverse
phase: `B_e(-w₀ λ + ρ, y) / B_e(ρ, ρ) = B_{e⁻¹}(λ + ρ, y) / B_{e⁻¹}(ρ, ρ)`. For a phase with
values of absolute value one, this is the complex conjugate of the row of `λ`. -/
theorem weylPhaseSum_neg_longestElement_smul_add_weylVector_div {F : Type*} [Field F]
    (e : AddChar R F) (lam y : M) :
    weylPhaseSum P b B e (-(longestElement P b • lam) + weylVector P b) y /
        weylPhaseSum P b B e (weylVector P b) (weylVector P b) =
      weylPhaseSum P b B e⁻¹ (lam + weylVector P b) y /
        weylPhaseSum P b B e⁻¹ (weylVector P b) (weylVector P b) := by
  have h0 := weylPhaseSum_neg_longestElement_smul_add_weylVector P b B e 0 (weylVector P b)
  simp only [smul_zero, neg_zero, zero_add] at h0
  rw [weylPhaseSum_neg_longestElement_smul_add_weylVector, h0, zsmul_eq_mul, zsmul_eq_mul,
    mul_div_mul_left]
  have hu := ((weylSign P b (longestElement P b)).isUnit.map (Int.castRingHom F)).ne_zero
  rwa [eq_intCast] at hu

end WeylVector

section Product

variable [CharZero R] [IsDomain R] [Invertible (2 : R)] [P.IsCrystallographic] [P.IsReduced]
  [Fintype P.weylGroup] (B : P.InvariantForm) (e : AddChar R A)
  (hΔ : weylDenominator P b = weylNumerator P b 0)
include hΔ

/-- **The unit row of the Weyl phase sum is a product over the positive roots**: the Weyl
denominator identity `Δ = N(0)` gives `B(x, ρ) = ∏_{α > 0} (e((x, α)/2) - e(-(x, α)/2))`. -/
theorem weylPhaseSum_weylVector_right (x : M) :
    weylPhaseSum P b B e x (weylVector P b) =
      ∏ i ∈ posRootsFinset P b,
        (e (⅟(2 : R) * B.form x (P.root i)) - e (-(⅟(2 : R) * B.form x (P.root i)))) := by
  -- Evaluate `e^{ρ} Δ = ∑_{w ∈ W} ε(w) e^{w ρ}`, the un-shifted Weyl numerator at `0` together with
  -- the denominator identity `Δ = N(0)`, at the torus point `e((x, -))`.
  have hN := single_weylVector_mul_weylNumerator P b 0
  rw [← hΔ] at hN
  have h := congrArg
    (AddMonoidAlgebra.lift ℤ A M (e.compAddMonoidHom (B.form x).toAddMonoidHom).toMonoidHom) hN
  simp only [weylDenominator_def, map_mul, map_prod, map_sub, map_one, map_sum,
    AddMonoidAlgebra.lift_single, AddChar.toMonoidHom_apply, AddChar.compAddMonoidHom_apply,
    toAdd_ofAdd, LinearMap.toAddMonoidHom_coe, one_smul, zero_add] at h
  have hρ : e (B.form x (weylVector P b)) =
      ∏ i ∈ posRootsFinset P b, e (⅟(2 : R) * B.form x (P.root i)) := by
    rw [weylVector_def, twoWeylVector_def, map_smul, map_sum, smul_eq_mul, Finset.mul_sum,
      AddChar.map_sum_eq_prod]
  rw [weylPhaseSum_def, ← h, hρ, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_sub, mul_one, ← AddChar.map_add_eq_mul, map_neg]
  congr 2
  linear_combination B.form x (P.root i) * mul_invOf_self (2 : R)

/-- **The unit row of the Weyl phase sum**: `B(ρ, y) = ∏_{α > 0} (e((y, α)/2) - e(-(y, α)/2))`. -/
theorem weylPhaseSum_weylVector_left (y : M) :
    weylPhaseSum P b B e (weylVector P b) y =
      ∏ i ∈ posRootsFinset P b,
        (e (⅟(2 : R) * B.form y (P.root i)) - e (-(⅟(2 : R) * B.form y (P.root i)))) := by
  rw [weylPhaseSum_comm, weylPhaseSum_weylVector_right P b B e hΔ]

/-- **Nonvanishing of the unit row.** With values in a domain, `B(x, ρ) ≠ 0` if and only if
`e((x, α)) ≠ 1` for every positive root `α`. For `x = ρ` this characterizes the nonvanishing of the
normalizing denominator `B(ρ, ρ)`. -/
theorem weylPhaseSum_weylVector_right_ne_zero_iff [IsDomain A] (x : M) :
    weylPhaseSum P b B e x (weylVector P b) ≠ 0 ↔
      ∀ i ∈ posRootsFinset P b, e (B.form x (P.root i)) ≠ 1 := by
  rw [weylPhaseSum_weylVector_right P b B e hΔ, Finset.prod_ne_zero_iff]
  refine forall₂_congr fun i _ ↦ ?_
  -- Each factor is the unit `e(-(x, α)/2)` times `e((x, α)) - 1`.
  set t := B.form x (P.root i)
  have h : e (⅟(2 : R) * t) - e (-(⅟(2 : R) * t)) = e (-(⅟(2 : R) * t)) * (e t - 1) := by
    rw [mul_sub, mul_one, ← AddChar.map_add_eq_mul]
    congr 2
    linear_combination t * mul_invOf_self (2 : R)
  rw [h, mul_ne_zero_iff, and_iff_right (e.val_isUnit _).ne_zero, sub_ne_zero]

/-- **The unit row in quantum-integer form.** If `x` has integer coroot values `⟨x, α^∨⟩ = n_α`
on the positive roots, then `B(x, ρ) = ∏_{α > 0} (q_α ^ n_α - q_α ^ (-n_α))`, where `q_α` is the
unit `e((α, α)/4)` of the coefficient ring. When `e` agrees with `t ↦ s^{2 L t}` on the values
involved, `q_α = q^{(α, α)/2}` with `q = s^L`, which is `q^{d_α}` for the form with `(α, α) = 2`
on short roots. -/
theorem weylPhaseSum_weylVector_right_eq_prod_units_zpow (x : M) (n : ι → ℤ)
    (hn : ∀ i ∈ posRootsFinset P b, P.coroot' i x = n i) :
    weylPhaseSum P b B e x (weylVector P b) =
      ∏ i ∈ posRootsFinset P b,
        (((e.toMonoidHom.toHomUnits (Multiplicative.ofAdd
              (⅟(2 : R) * ⅟(2 : R) * B.form (P.root i) (P.root i)))) ^ n i : Aˣ) -
          ((e.toMonoidHom.toHomUnits (Multiplicative.ofAdd
              (⅟(2 : R) * ⅟(2 : R) * B.form (P.root i) (P.root i)))) ^ (-n i) : Aˣ) : A) := by
  rw [weylPhaseSum_weylVector_right P b B e hΔ]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have h : ⅟(2 : R) * B.form x (P.root i) =
      n i • (⅟(2 : R) * ⅟(2 : R) * B.form (P.root i) (P.root i)) := by
    have h2 := B.two_mul_apply_root x i
    rw [hn i hi] at h2
    rw [zsmul_eq_mul]
    linear_combination (⅟(2 : R) * ⅟(2 : R)) * h2 -
      (⅟(2 : R) * B.form x (P.root i)) * mul_invOf_self (2 : R)
  rw [h, ← neg_zsmul, ← map_zpow e.toMonoidHom.toHomUnits, ← map_zpow e.toMonoidHom.toHomUnits,
    ← ofAdd_zsmul, ← ofAdd_zsmul]
  simp only [MonoidHom.coe_toHomUnits, AddChar.toMonoidHom_apply, toAdd_ofAdd]

/-- **The unit row in quantum-integer form, over a field.** If `x` has integer coroot values
`⟨x, α^∨⟩ = n_α` on the positive roots, then `B(x, ρ) = ∏_{α > 0} (q_α ^ n_α - q_α ^ (-n_α))` with
`q_α = e((α, α)/4)`. -/
theorem weylPhaseSum_weylVector_right_eq_prod_zpow {F : Type*} [Field F] (e : AddChar R F)
    (x : M) (n : ι → ℤ) (hn : ∀ i ∈ posRootsFinset P b, P.coroot' i x = n i) :
    weylPhaseSum P b B e x (weylVector P b) =
      ∏ i ∈ posRootsFinset P b,
        (e (⅟(2 : R) * ⅟(2 : R) * B.form (P.root i) (P.root i)) ^ n i -
          e (⅟(2 : R) * ⅟(2 : R) * B.form (P.root i) (P.root i)) ^ (-n i)) := by
  simp only [weylPhaseSum_weylVector_right_eq_prod_units_zpow P b B e hΔ x n hn,
    Units.val_zpow_eq_zpow_val, MonoidHom.coe_toHomUnits, AddChar.toMonoidHom_apply, toAdd_ofAdd]

end Product

end RootPairing
