/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.RepresentationRing.Basic

/-!
# Dimension, determinant, gamma and epsilon factors on `K∞`

This file defines the four invariants of archimedean parameters in the real Weil representation
ring `K∞ = TauCeti.ClassFieldTheory.RealWeilRepRing` that the explicit formula and the root
number computations of Chenevier–Taïbi use. On the basis `1, e, I_w` (`w ≥ 1`) they are:

* the dimension, with `dim 1 = dim e = 1` and `dim I_w = 2`; it is additive and multiplicative,
  so it is a ring homomorphism `K∞ →+* ℤ`, the evaluation of the character at the identity;
* the determinant, with `det 1 = 1`, `det e = e` and `det I_w = e ^ (w + 1)`, turning sums into
  products: an additive character `K∞ → K∞` with values in `{1, e}`;
* the archimedean gamma factor, with `Γ(s, 1) = Γ_ℝ(s)`, `Γ(s, e) = Γ_ℝ(s + 1)` and
  `Γ(s, I_w) = Γ_ℂ(s + w / 2)`, extended to virtual parameters by taking quotients;
* the archimedean epsilon factor, with `ε(1) = 1`, `ε(e) = i` and `ε(I_w) = i ^ (w + 1)`, an
  additive character `K∞ → ℂ`.

The weights of a parameter need no separate definition: they are recorded by the first component
of `TauCeti.ClassFieldTheory.RealWeilRepRing.character`, whose coefficient at `T ^ k` is the
multiplicity of the weight `k / 2`.

The formulas `det I₀ = e`, `Γ(s, I₀) = Γ_ℝ(s) Γ_ℝ(s + 1) = Γ_ℂ(s)` (Legendre duplication) and
`ε(I₀) = i` show that the conventions on `I_w` extend to `I₀ = 1 + e`, so the value lemmas below
are stated for every integer `w`.

## Main definitions

* `TauCeti.ClassFieldTheory.RealWeilRepRing.dim`: the dimension `K∞ →+* ℤ`.
* `TauCeti.ClassFieldTheory.RealWeilRepRing.det`: the determinant, an additive character
  `K∞ → K∞`.
* `TauCeti.ClassFieldTheory.RealWeilRepRing.gammaFactor`: the gamma factor `Γ(s, U)`, the
  product of the basis factors `TauCeti.ClassFieldTheory.RealWeilRepRing.gammaFactorBasis`
  (`TauCeti.ClassFieldTheory.RealWeilRepRing.gammaFactor_eq_prod`).
* `TauCeti.ClassFieldTheory.RealWeilRepRing.epsilonFactor`: the epsilon factor, an additive
  character `K∞ → ℂ`.

## Main results

* `TauCeti.ClassFieldTheory.RealWeilRepRing.det_eq_one_or_eq_sign`: every determinant is `1` or
  `e`.
* `TauCeti.ClassFieldTheory.RealWeilRepRing.gammaFactor_add`: `Γ(s, U + V) = Γ(s, U) Γ(s, V)`
  away from the poles `s ∈ -½ℕ` of the basis factors.
* `TauCeti.ClassFieldTheory.RealWeilRepRing.gammaFactor_add_of_mem_effectiveCone`: the same for
  effective `U` and `V`, at every `s`.
* `TauCeti.ClassFieldTheory.RealWeilRepRing.gammaFactor_ind`: `Γ(s, I_w) = Γ_ℂ(s + |w| / 2)` for
  every integer `w`, including `w = 0`.

## References

* G. Chenevier, O. Taïbi, *Discrete series multiplicities for classical groups over `ℤ` and
  level 1 algebraic cusp forms*, Publ. Math. IHÉS 131 (2020), §2.1.
-/

public noncomputable section

open Complex LaurentPolynomial Module

namespace TauCeti.ClassFieldTheory.RealWeilRepRing

/-! ### Additive characters given on the basis -/

/-- The `ℤ`-linear map `K∞ → Additive Mˣ` taking the value `g i` on the basis vector labelled
`i`, given by `Basis.constr`. -/
private def addHomOfBasis {M : Type*} [CommMonoid M] (g : Irr → Mˣ) :
    RealWeilRepRing →ₗ[ℤ] Additive Mˣ :=
  basis.constr ℤ fun i ↦ Additive.ofMul (g i)

/-- The additive character of `K∞` taking the value `g i` on the basis vector labelled `i`:
`x ↦ ∏ᵢ g i ^ nᵢ`, where `nᵢ` are the basis coefficients of `x`. -/
private def addCharOfBasis {M : Type*} [CommMonoid M] (g : Irr → Mˣ) :
    AddChar RealWeilRepRing M :=
  (Units.coeHom M).compAddChar (AddChar.toAddMonoidHomEquiv.symm (addHomOfBasis g).toAddMonoidHom)

private theorem addCharOfBasis_apply {M : Type*} [CommMonoid M] (g : Irr → Mˣ)
    (x : RealWeilRepRing) : addCharOfBasis g x = ((Additive.toMul (addHomOfBasis g x) : Mˣ) : M) :=
  (rfl)

private theorem addCharOfBasis_basis {M : Type*} [CommMonoid M] (g : Irr → Mˣ) (i : Irr) :
    addCharOfBasis g (basis i) = g i := by
  simp [addCharOfBasis_apply, addHomOfBasis]

/-! ### The dimension -/

/-- The dimension of a virtual parameter, the value of its character at the identity: the sum
of the coefficients of the restriction of the character to the circle. It is a ring
homomorphism, with `dim 1 = dim e = 1` and `dim I_w = 2`. -/
def dim : RealWeilRepRing →+* ℤ :=
  (eval₂ (RingHom.id ℤ) 1).comp ((RingHom.fst ℤ[T;T⁻¹] ℤ).comp character)

/-- The dimension is the value at `T = 1` of the restriction of the character to the circle. -/
theorem dim_apply (x : RealWeilRepRing) : dim x = eval₂ (RingHom.id ℤ) 1 (character x).1 :=
  (rfl)

/-- `dim e = 1`. -/
@[simp]
theorem dim_sign : dim sign = 1 := by
  simp [dim_apply]

/-- `dim I_w = 2`. -/
@[simp]
theorem dim_ind (w : ℤ) : dim (ind w) = 2 := by
  simp only [dim_apply, character_ind, map_add, eval₂_T, one_zpow, Units.val_one]
  norm_num

/-! ### The determinant -/

/-- The unit `e` of `K∞`, which is its own inverse. -/
private def signUnit : RealWeilRepRingˣ :=
  ⟨sign, sign, sign_mul_self, sign_mul_self⟩

@[simp]
private theorem val_signUnit : (signUnit : RealWeilRepRing) = sign :=
  (rfl)

/-- The determinant on the basis: `det 1 = 1`, `det e = e` and `det I_w = e ^ (w + 1)`. -/
private def detBasis : Irr → RealWeilRepRingˣ
  | .one => 1
  | .sign => signUnit
  | .ind w => signUnit ^ ((w : ℕ) + 1)

/-- The determinant of a virtual parameter, a one-dimensional parameter (`1` or `e`, by
`det_eq_one_or_eq_sign`). It turns sums into products, so it is an additive character of `K∞`
with values in its multiplicative monoid, with `det 1 = 1`, `det e = e` and
`det I_w = e ^ (w + 1)`. -/
def det : AddChar RealWeilRepRing RealWeilRepRing :=
  addCharOfBasis detBasis

private theorem det_basis (i : Irr) : det (basis i) = detBasis i :=
  addCharOfBasis_basis detBasis i

/-- The determinant of the trivial parameter. -/
@[simp]
theorem det_one : det 1 = 1 := by
  simpa [detBasis] using det_basis .one

/-- `det e = e`. -/
@[simp]
theorem det_sign : det sign = sign := by
  simpa [detBasis] using det_basis .sign

/-- `det (1 + e) = e`, the determinant of `I₀` in the simp normal form of `ind 0`. -/
@[simp]
theorem det_one_add_sign : det (1 + sign) = sign := by
  simp [AddChar.map_add_eq_mul]

/-- `det I_w = e ^ (|w| + 1)`; for `w = 0` this is `det (1 + e) = e`. -/
@[simp]
theorem det_ind (w : ℤ) : det (ind w) = sign ^ (w.natAbs + 1) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [ind_eq_basis hw, det_basis]
    simp [detBasis, PNat.toPNat'_coe (Int.natAbs_pos.2 hw)]

/-- The determinant of a virtual parameter is `1` or `e`. -/
theorem det_eq_one_or_eq_sign (x : RealWeilRepRing) : det x = 1 ∨ det x = sign := by
  have hspan : Submodule.span ℤ (Set.range basis) ≤
      (Subgroup.zpowers signUnit).toAddSubgroup.toIntSubmodule.comap (addHomOfBasis detBasis) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    suffices detBasis i ∈ Subgroup.zpowers signUnit by simpa [addHomOfBasis]
    rcases i with _ | _ | w
    exacts [one_mem _, Subgroup.mem_zpowers _, pow_mem (Subgroup.mem_zpowers _) _]
  have hx := hspan (basis.mem_span x)
  rw [Submodule.mem_comap, ← Submodule.mem_toAddSubgroup, AddSubgroup.toIntSubmodule_toAddSubgroup,
    Additive.mem_toAddSubgroup] at hx
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hx
  have hsq : signUnit ^ 2 = 1 := Units.ext (by simp [sq])
  rw [det, addCharOfBasis_apply, ← hk]
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · simp [zpow_mul, hsq]
  · simp [zpow_add_one, zpow_mul, hsq]

/-! ### The gamma factor -/

/-- The gamma factor on the basis vector labelled `i`: `Γ_ℝ(s)` for `1`, `Γ_ℝ(s + 1)` for `e`
and `Γ_ℂ(s + w / 2)` for `I_w`. -/
def gammaFactorBasis (s : ℂ) : Irr → ℂ
  | .one => Gammaℝ s
  | .sign => Gammaℝ (s + 1)
  | .ind w => Gammaℂ (s + (w : ℕ) / 2)

/-- The basis gamma factor of `1` is `Γ_ℝ(s)`. -/
@[simp]
theorem gammaFactorBasis_one (s : ℂ) : gammaFactorBasis s .one = Gammaℝ s :=
  (rfl)

/-- The basis gamma factor of `e` is `Γ_ℝ(s + 1)`. -/
@[simp]
theorem gammaFactorBasis_sign (s : ℂ) : gammaFactorBasis s .sign = Gammaℝ (s + 1) :=
  (rfl)

/-- The basis gamma factor of `I_w` is `Γ_ℂ(s + w / 2)`. -/
@[simp]
theorem gammaFactorBasis_ind (s : ℂ) (w : ℕ+) :
    gammaFactorBasis s (.ind w) = Gammaℂ (s + (w : ℕ) / 2) :=
  (rfl)

/-- The archimedean gamma factor `Γ(s, U)` of a virtual parameter `U = ∑ nᵢ bᵢ` in the basis
`1, e, I_w` (`w ≥ 1`): the product `∏ᵢ Γ(s, bᵢ) ^ nᵢ` of the factors `Γ(s, 1) = Γ_ℝ(s)`,
`Γ(s, e) = Γ_ℝ(s + 1)` and `Γ(s, I_w) = Γ_ℂ(s + w / 2)`. For effective `U` this is the usual
gamma factor of the parameter at every `s`, with Mathlib's value `0` at the poles of `Γ`; it is
multiplicative in `U` away from the poles `s ∈ -½ℕ` (`gammaFactor_add`), and on effective
parameters (`gammaFactor_add_of_mem_effectiveCone`). -/
def gammaFactor (s : ℂ) (x : RealWeilRepRing) : ℂ :=
  (basis.repr x).prod fun i n ↦ gammaFactorBasis s i ^ n

/-- The defining formula `Γ(s, U) = ∏ᵢ Γ(s, bᵢ) ^ nᵢ`, where `nᵢ` are the basis coefficients of
`U`. Unlike `gammaFactor_add`, it computes `Γ(s, U)` at the poles `s ∈ -½ℕ` for virtual `U`. -/
theorem gammaFactor_eq_prod (s : ℂ) (x : RealWeilRepRing) :
    gammaFactor s x = (basis.repr x).prod fun i n ↦ gammaFactorBasis s i ^ n :=
  (rfl)

/-- The gamma factor of the basis vector labelled `i` is `gammaFactorBasis s i`. -/
theorem gammaFactor_basis (s : ℂ) (i : Irr) :
    gammaFactor s (basis i) = gammaFactorBasis s i := by
  simp [gammaFactor_eq_prod]

/-- `Γ(s, 0) = 1`. -/
@[simp]
theorem gammaFactor_zero (s : ℂ) : gammaFactor s 0 = 1 := by
  simp [gammaFactor]

/-- `Γ(s, 1) = Γ_ℝ(s)`. -/
@[simp]
theorem gammaFactor_one (s : ℂ) : gammaFactor s 1 = Gammaℝ s := by
  simpa [gammaFactorBasis] using gammaFactor_basis s .one

/-- `Γ(s, e) = Γ_ℝ(s + 1)`. -/
@[simp]
theorem gammaFactor_sign (s : ℂ) : gammaFactor s sign = Gammaℝ (s + 1) := by
  simpa [gammaFactorBasis] using gammaFactor_basis s .sign

/-- None of the basis factors vanishes outside `-½ℕ`. -/
private theorem gammaFactorBasis_ne_zero {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n / 2) (i : Irr) :
    gammaFactorBasis s i ≠ 0 := by
  rcases i with _ | _ | w
  · rw [gammaFactorBasis, Ne, Gammaℝ_eq_zero_iff]
    rintro ⟨n, rfl⟩
    exact hs (4 * n) (by push_cast; ring)
  · rw [gammaFactorBasis, Ne, Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    exact hs (4 * n + 2) (by push_cast; linear_combination hn)
  · rw [gammaFactorBasis, Ne, Gammaℂ_eq_zero_iff]
    rintro ⟨m, hm⟩
    exact hs (2 * m + w) (by push_cast; linear_combination hm)

/-- `Γ(s, U + V) = Γ(s, U) Γ(s, V)` for `s` outside `-½ℕ`, where every basis factor is finite and
nonzero. -/
theorem gammaFactor_add {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n / 2) (x y : RealWeilRepRing) :
    gammaFactor s (x + y) = gammaFactor s x * gammaFactor s y := by
  rw [gammaFactor, gammaFactor, gammaFactor, map_add, Finsupp.prod_add_index' (fun _ ↦ zpow_zero _)
    (fun i _ _ ↦ zpow_add₀ (gammaFactorBasis_ne_zero hs i) _ _)]

/-- `Γ(s, -U) = Γ(s, U)⁻¹` at every `s`. -/
@[simp]
theorem gammaFactor_neg (s : ℂ) (x : RealWeilRepRing) :
    gammaFactor s (-x) = (gammaFactor s x)⁻¹ := by
  rw [gammaFactor, gammaFactor, map_neg, Finsupp.prod_neg_index fun _ ↦ zpow_zero _]
  simp only [zpow_neg, Finsupp.prod, Finset.prod_inv_distrib]

/-- `Γ(s, U + V) = Γ(s, U) Γ(s, V)` for effective `U` and `V`, at every `s`. -/
theorem gammaFactor_add_of_mem_effectiveCone (s : ℂ) {x y : RealWeilRepRing}
    (hx : x ∈ effectiveCone) (hy : y ∈ effectiveCone) :
    gammaFactor s (x + y) = gammaFactor s x * gammaFactor s y := by
  classical
  have hx' := mem_effectiveCone_iff.1 hx
  have hy' := mem_effectiveCone_iff.1 hy
  have h0 : ∀ i ∈ (basis.repr x).support ∪ (basis.repr y).support,
      gammaFactorBasis s i ^ (0 : ℤ) = 1 := fun _ _ ↦ zpow_zero _
  rw [gammaFactor, gammaFactor, gammaFactor, map_add,
    Finsupp.prod_of_support_subset _ Finsupp.support_add _ h0,
    Finsupp.prod_of_support_subset _ Finset.subset_union_left _ h0,
    Finsupp.prod_of_support_subset _ Finset.subset_union_right _ h0, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finsupp.add_apply]
  exact zpow_add' (Or.inr (by have := hx' i; have := hy' i; omega))

/-- `Γ(s, 1 + e) = Γ_ℝ(s) Γ_ℝ(s + 1) = Γ_ℂ(s)`, by the duplication formula: the gamma factor of
`I₀` in the simp normal form of `ind 0`. -/
@[simp]
theorem gammaFactor_one_add_sign (s : ℂ) : gammaFactor s (1 + sign) = Gammaℂ s := by
  rw [gammaFactor_add_of_mem_effectiveCone s one_mem_effectiveCone sign_mem_effectiveCone,
    gammaFactor_one, gammaFactor_sign, Gammaℝ_mul_Gammaℝ_add_one]

/-- `Γ(s, I_w) = Γ_ℂ(s + |w| / 2)` for every integer `w`. For `w = 0` this is the duplication
formula `Γ(s, 1 + e) = Γ_ℝ(s) Γ_ℝ(s + 1) = Γ_ℂ(s)`. -/
@[simp]
theorem gammaFactor_ind (s : ℂ) (w : ℤ) : gammaFactor s (ind w) = Gammaℂ (s + |w| / 2) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [ind_eq_basis hw, gammaFactor_basis]
    simp [gammaFactorBasis, PNat.toPNat'_coe (Int.natAbs_pos.2 hw)]

/-! ### The epsilon factor -/

/-- The epsilon factor on the basis: `1`, `i` and `i ^ (w + 1)`. -/
private def epsilonFactorBasis : Irr → ℂˣ
  | .one => 1
  | .sign => Units.mk0 I I_ne_zero
  | .ind w => Units.mk0 I I_ne_zero ^ ((w : ℕ) + 1)

/-- The archimedean epsilon factor `ε(U)` of a virtual parameter. It turns sums into products, so
it is an additive character `K∞ → ℂ`, with `ε(1) = 1`, `ε(e) = i` and `ε(I_w) = i ^ (w + 1)`. -/
def epsilonFactor : AddChar RealWeilRepRing ℂ :=
  addCharOfBasis epsilonFactorBasis

private theorem epsilonFactor_basis (i : Irr) : epsilonFactor (basis i) = epsilonFactorBasis i :=
  addCharOfBasis_basis epsilonFactorBasis i

/-- `ε(1) = 1`. -/
@[simp]
theorem epsilonFactor_one : epsilonFactor 1 = 1 := by
  simpa [epsilonFactorBasis] using epsilonFactor_basis .one

/-- `ε(e) = i`. -/
@[simp]
theorem epsilonFactor_sign : epsilonFactor sign = I := by
  simpa [epsilonFactorBasis] using epsilonFactor_basis .sign

/-- `ε(1 + e) = i`, the epsilon factor of `I₀` in the simp normal form of `ind 0`. -/
@[simp]
theorem epsilonFactor_one_add_sign : epsilonFactor (1 + sign) = I := by
  simp [AddChar.map_add_eq_mul]

/-- `ε(I_w) = i ^ (|w| + 1)`; for `w = 0` this is `ε(1 + e) = i`. -/
@[simp]
theorem epsilonFactor_ind (w : ℤ) : epsilonFactor (ind w) = I ^ (w.natAbs + 1) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [ind_eq_basis hw, epsilonFactor_basis]
    simp [epsilonFactorBasis, PNat.toPNat'_coe (Int.natAbs_pos.2 hw)]

/-! ### Examples -/

-- `I₁₁`, the parameter of the discriminant form `Δ`, has dimension `2`, determinant
-- `e ^ 12 = 1` and epsilon factor `i ^ 12 = 1`.
example : dim (ind 11) = 2 ∧ det (ind 11) = 1 ∧ epsilonFactor (ind 11) = 1 := by
  refine ⟨dim_ind 11, ?_, ?_⟩
  · rw [det_ind, (by norm_num : (11 : ℤ).natAbs + 1 = 2 * 6), pow_mul, sq, sign_mul_self, one_pow]
  · norm_num [pow_mul, I_pow_four]

-- `I₀ = 1 + e`: its gamma factor is `Γ_ℝ(s) Γ_ℝ(s + 1) = Γ_ℂ(s)`, and `ε(I₀) = i`.
example (s : ℂ) : gammaFactor s (ind 0) = Gammaℝ s * Gammaℝ (s + 1) ∧ epsilonFactor (ind 0) = I :=
  ⟨by rw [gammaFactor_ind, Gammaℝ_mul_Gammaℝ_add_one]; simp, by rw [epsilonFactor_ind]; simp⟩

end TauCeti.ClassFieldTheory.RealWeilRepRing
