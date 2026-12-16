/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.WeylAction
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.BaseChange
public import TauCeti.NumberTheory.HigherColeman.Weight
public import TauCeti.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.RootSystem.Weyl.Automorphism

/-!
# The four weights of the Siegel threefold

The Siegel threefold is the Shimura variety of `GSp₄`. In the higher Hida and Coleman theory of
Boxer and Pilloni its strata are indexed by Kostant's representatives `^MW` of the cosets
`W_M \ W`, where `M = GL₂ × GL₁` is the Levi subgroup of the Siegel parabolic, and to a stratum
`w` and a weight `ν` of the torus they attach the weight `κ_w(ν) = -w₀,M w (ν + ρ) - ρ` of an
automorphic vector bundle (`TauCeti.stratumBundleWeight`). This file computes the four weights
`κ_w(ν)` and their Serre duals, and the strata compatible with the weights `(k + 2, 2)`, on the
root datum `TauCeti.gspRootDatum` of `GSp₄` with the conventions of Boxer and Pilloni.

## Conventions

A weight of the diagonal torus `diag(z₁, z₂, t/z₁, t/z₂)` is written `(m, u)` for the character
`t^m z₁^{u₁} z₂^{u₂}` (`TauCeti.SymplecticSimilitude.Weight`, where `u₁ = u 0` and `u₂ = u 1`).
Boxer and Pilloni write it `(u₁, u₂; k)`, with central coordinate `k = 2m + u₁ + u₂`
(`TauCeti.SymplecticSimilitude.coverPullback`); `(u₁, u₂)` are its derived coordinates.

Their parabolic is the lower Siegel parabolic and their Borel subgroup lies inside it, so their
positive roots are not those of `TauCeti.gspBase`. Their base is a second base of the same root
datum, `TauCeti.SiegelThreefold.integralBase`: the image of `TauCeti.gspBase` under the reflection
in `e₁ + e₂ - e_t`, where `e_t` is the multiplier weight. Its simple roots are `e₁ - e₂` and
`e_t - 2e₁`, and its positive roots are `e₁ - e₂`, `e_t - 2e₁`, `e_t - 2e₂` and `e_t - e₁ - e₂`.
So `2ρ = (3, (-2, -4))`, that is `ρ = (-1, -2)` in derived coordinates, `2ρ_nc = (3, (-3, -3))`,
both of central degree `0`, and a weight is dominant exactly when `0 ≥ u₁ ≥ u₂`.

The Weyl vector `ρ` needs `2` to be invertible, so the weights `κ_w(ν)` live in the
rational weight space `ℚ ⊗ X*(T)` of `TauCeti.SiegelThreefold.rootPairing`, with the base
`TauCeti.SiegelThreefold.base`; a lattice weight `(m, u)` is `1 ⊗ (m, u)` there. The Siegel Levi
is the set `TauCeti.SiegelThreefold.leviSet = {e₁ - e₂}` of simple roots. Its Weyl group is
`{1, s₀}`, so `w₀,M = s₀`, where `s₀` and `s₁` are the reflections in `e₁ - e₂` and `e_t - 2e₁`
(`TauCeti.SiegelThreefold.shortReflection`, `TauCeti.SiegelThreefold.longReflection`). In the
coordinates of Boxer and Pilloni, `s₀ (u₁, u₂; k) = (u₂, u₁; k)` and
`s₁ (u₁, u₂; k) = (-u₁, u₂; k)`.

## The four weights

Kostant's representatives are `1, s₁, s₁s₀, s₁s₀s₁` (`TauCeti.SiegelThreefold.kostantRep`), of
lengths `0, 1, 2, 3`; on derived coordinates they act by `(a, b) ↦ (a, b), (-a, b), (-b, a),
(-b, -a)`. The weight `κ_r(ν)` of the representative of length `r` is
`TauCeti.SiegelThreefold.bundleWeight r ν`; in derived coordinates

* `κ₀(ν) = (3 - ν₂, 3 - ν₁)`, `κ₁(ν) = (3 - ν₂, ν₁ + 1)`,
* `κ₂(ν) = (2 - ν₁, ν₂)`, `κ₃(ν) = (ν₁, ν₂)`,

and its central coordinate is the negative of that of `ν`. The derived coordinates alone do not
determine a weight of `GSp₄`: the multiplier coordinate of the character lattice restores the
central one.

## Main definitions

* `TauCeti.SiegelThreefold.integralBase`: the base of Boxer and Pilloni of `TauCeti.gspRootDatum`.
* `TauCeti.SiegelThreefold.rootPairing` and `TauCeti.SiegelThreefold.base`: the rational root
  datum of `GSp₄` and its base.
* `TauCeti.SiegelThreefold.leviSet`: the simple root `e₁ - e₂` of the Siegel Levi.
* `TauCeti.SiegelThreefold.shortReflection` and `TauCeti.SiegelThreefold.longReflection`: the
  simple reflections `s₀` and `s₁`.
* `TauCeti.SiegelThreefold.kostantRep`: Kostant's representatives `1, s₁, s₁s₀, s₁s₀s₁`.
* `TauCeti.SiegelThreefold.bundleWeight`: the four weights `κ_r(ν)` on the character lattice.

## Main results

* `TauCeti.SiegelThreefold.twoWeylVector_integralBase`, `TauCeti.SiegelThreefold.weylVector_base`
  and `TauCeti.SiegelThreefold.twoParabolicWeylVector_base`: `2ρ`, `ρ` and `2ρ_nc`.
* `TauCeti.SiegelThreefold.tmul_mem_dominantChamber_iff`: dominance is `0 ≥ u₁ ≥ u₂`.
* `TauCeti.SiegelThreefold.isMinimalCosetRep_inv_iff` and
  `TauCeti.SiegelThreefold.length_kostantRep`: the minimal representatives of `W_M \ W` are the
  four Kostant representatives, of lengths `0, 1, 2, 3`.
* `TauCeti.SiegelThreefold.stratumBundleWeight_kostantRep`: `κ_w(ν)` is the displayed weight,
  with central coordinate negated (`TauCeti.SiegelThreefold.centralDegree_bundleWeight`), and
  `TauCeti.SiegelThreefold.stratumTorusWeight_bundleWeight`: `ν_w(κ_w(ν)) = ν`.
* `TauCeti.SiegelThreefold.serreDualWeight_one_tmul`: the Serre dual of `κ` is
  `(3 - κ₂, 3 - κ₁)`, and `TauCeti.SiegelThreefold.serreDualWeight_stratumBundleWeight_kostantRep`:
  Serre duality exchanges `κ_r` with `κ_{3 - r}`.
* `TauCeti.SiegelThreefold.stratumBundleWeight_kostantRep_zero_neg_two`: `ν = (0, -2)` gives
  `(5, 3), (5, 1), (2, -2), (0, -2)`, and
  `TauCeti.SiegelThreefold.stratumTorusWeight_kostantRep_zero_neg_two`: substituting each returns
  `ν`.
* `TauCeti.SiegelThreefold.stratumBundleWeight_kostantRep_zero_eq_kostantRep_one_iff`: the
  singular wall `ν₁ = 1`, where `κ₀(ν) = κ₁(ν)`;
  `TauCeti.SiegelThreefold.stratumBundleWeight_kostantRep_one_one_sub` computes it at
  `ν = (1, 1 - k)`.
* `TauCeti.SiegelThreefold.serreDualWeight_five_three` and
  `TauCeti.SiegelThreefold.serreDualWeight_five_one`: `(5, 3) ↔ (0, -2)` and `(5, 1) ↔ (2, -2)`.
* `TauCeti.SiegelThreefold.plusCompatibleStrata_add_two_two`: for `k ≥ 0` the strata compatible
  with `κ = (k + 2, 2)` for the `+` supports are the first two representatives.

## References

* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, §3.1.
* G. Boxer and V. Pilloni, *Higher Coleman theory*, §§1.1–1.3 and §5.14.3.
-/

public section

open TensorProduct

namespace TauCeti.SiegelThreefold

open GLSymplecticFin SymplecticSimilitude RootPairing

/-! ### The base of Boxer and Pilloni -/

private theorem reflectionPerm_eq_of_root {p q r : RootSubgroupIndex 2}
    (h : (Symplectic.diagonalRootDatum.{0} 2).root r =
      (Symplectic.diagonalRootDatum.{0} 2).reflection p
        ((Symplectic.diagonalRootDatum.{0} 2).root q)) :
    (gspRootDatum.{0} 2).reflectionPerm p q = r := by
  rw [gspRootDatum_reflectionPerm, Symplectic.diagonalRootDatum_reflectionPerm,
    Symplectic.diagonalReflectionIndex_eq_iff]
  exact h

/-- **The base of Boxer and Pilloni** of the root datum of `GSp₄`, with simple roots `e₁ - e₂` and
`e_t - 2e₁`: the image of `TauCeti.gspBase` under the reflection in `e₁ + e₂ - e_t`. Its positive
roots are `e₁ - e₂`, `e_t - 2e₁`, `e_t - 2e₂` and `e_t - e₁ - e₂`. -/
noncomputable def integralBase : (gspRootDatum.{0} 2).Base :=
  (gspBase.{0} 2).map (RootPairing.Equiv.reflection _ (.positiveSum 0 1 Fin.zero_lt_one))

/-- `TauCeti.SiegelThreefold.integralBase` is the image of `TauCeti.gspBase` under the reflection
in `e₁ + e₂ - e_t`. -/
theorem integralBase_def :
    integralBase =
      (gspBase.{0} 2).map (RootPairing.Equiv.reflection _ (.positiveSum 0 1 Fin.zero_lt_one)) :=
  (rfl)

/-- The simple roots of `TauCeti.SiegelThreefold.integralBase` are `e₁ - e₂` and `e_t - 2e₁`. -/
theorem mem_integralBase_support (p : RootSubgroupIndex 2) :
    p ∈ integralBase.support ↔ p = .difference 0 1 Fin.zero_ne_one ∨ p = .negativeLong 0 := by
  have h₀ : (gspRootDatum.{0} 2).reflectionPerm (.positiveSum 0 1 Fin.zero_lt_one)
      (Symplectic.diagonalSimpleRootIndex 2 0) = .difference 0 1 Fin.zero_ne_one := by
    rw [Symplectic.diagonalSimpleRootIndex_of_lt 0 (by decide)]
    exact reflectionPerm_eq_of_root (by ext ⟨a⟩; fin_cases a <;> simp)
  have h₁ : (gspRootDatum.{0} 2).reflectionPerm (.positiveSum 0 1 Fin.zero_lt_one)
      (Symplectic.diagonalSimpleRootIndex 2 1) = .negativeLong 0 := by
    rw [Symplectic.diagonalSimpleRootIndex_of_not_lt 1 (by decide)]
    exact reflectionPerm_eq_of_root (by ext ⟨a⟩; fin_cases a <;> simp)
  rw [integralBase, Base.mem_support_map_iff, mem_gspBase_support,
    RootPairing.Equiv.reflection_indexEquiv, reflectionPerm_symm, Fin.exists_fin_two,
    eq_comm, eq_comm (a := Symplectic.diagonalSimpleRootIndex 2 1), ← Equiv.eq_symm_apply,
    ← Equiv.eq_symm_apply, reflectionPerm_symm, h₀, h₁]

private theorem not_isPos_of_root_eq_neg {p q : RootSubgroupIndex 2} (hq : integralBase.IsPos q)
    (h : (gspRootDatum.{0} 2).root p = -(gspRootDatum.{0} 2).root q) :
    ¬integralBase.IsPos p := by
  let _ := (gspRootDatum.{0} 2).indexNeg
  rw [show p = -q from (root_eq_neg_iff _).1 h, Base.IsPos.neg_iff_not, not_not]
  exact hq

/-- The root `eᵢ - eⱼ` is positive for `TauCeti.SiegelThreefold.integralBase` exactly when
`i < j`. -/
theorem integralBase_isPos_difference_iff {i j : Fin 2} (hij : i ≠ j) :
    integralBase.IsPos (.difference i j hij) ↔ i < j := by
  have h : integralBase.IsPos (.difference 0 1 Fin.zero_ne_one) :=
    Base.isPos_of_mem_support ((mem_integralBase_support _).2 (Or.inl rfl))
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact iff_of_true h (by decide)
  · exact iff_of_false (not_isPos_of_root_eq_neg h (by simp)) (by decide)
  · exact absurd rfl hij

/-- The root `e_t - e₁ - e₂` is positive for `TauCeti.SiegelThreefold.integralBase`. -/
theorem integralBase_isPos_negativeSum {i j : Fin 2} (hij : i < j) :
    integralBase.IsPos (.negativeSum i j hij) := by
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  refine ((integralBase_isPos_difference_iff Fin.zero_ne_one).2 Fin.zero_lt_one).add
    (Base.isPos_of_mem_support ((mem_integralBase_support _).2 (Or.inr rfl))) ?_
  ext ⟨a⟩
  · fin_cases a <;> simp
  · simp

/-- The roots `e_t - 2eᵢ` are positive for `TauCeti.SiegelThreefold.integralBase`. -/
theorem integralBase_isPos_negativeLong (i : Fin 2) : integralBase.IsPos (.negativeLong i) := by
  fin_cases i
  · exact Base.isPos_of_mem_support ((mem_integralBase_support _).2 (Or.inr rfl))
  · refine (integralBase_isPos_negativeSum Fin.zero_lt_one).add
      ((integralBase_isPos_difference_iff Fin.zero_ne_one).2 Fin.zero_lt_one) ?_
    ext ⟨a⟩
    · fin_cases a <;> simp
    · simp

/-- The roots `2eᵢ - e_t` are negative for `TauCeti.SiegelThreefold.integralBase`. -/
theorem not_integralBase_isPos_positiveLong (i : Fin 2) :
    ¬integralBase.IsPos (.positiveLong i) :=
  not_isPos_of_root_eq_neg (integralBase_isPos_negativeLong i) (by simp)

/-- The root `e₁ + e₂ - e_t` is negative for `TauCeti.SiegelThreefold.integralBase`. -/
theorem not_integralBase_isPos_positiveSum {i j : Fin 2} (hij : i < j) :
    ¬integralBase.IsPos (.positiveSum i j hij) :=
  not_isPos_of_root_eq_neg (integralBase_isPos_negativeSum hij) (by simp)

/-- **The sum of the positive roots** of `TauCeti.SiegelThreefold.integralBase` is
`2ρ = (3, (-2, -4))`: the sum of `e₁ - e₂`, `e_t - 2e₁`, `e_t - 2e₂` and `e_t - e₁ - e₂`. -/
theorem twoWeylVector_integralBase :
    twoWeylVector (gspRootDatum.{0} 2) integralBase = toGspCharacterLattice 2 (3, ![-2, -4]) := by
  classical
  have hpos : posRootsFinset (gspRootDatum.{0} 2) integralBase =
      {.difference 0 1 Fin.zero_ne_one, .negativeLong 0, .negativeLong 1,
        .negativeSum 0 1 Fin.zero_lt_one} := by
    ext p
    simp only [mem_posRootsFinset, mem_posRoots, Finset.mem_insert, Finset.mem_singleton]
    rcases p with i | i | ⟨i, j, hij⟩ | ⟨i, j, hij⟩ | ⟨i, j, hij⟩
    · simp [not_integralBase_isPos_positiveLong]
    · fin_cases i <;> simp [integralBase_isPos_negativeLong]
    · fin_cases i <;> fin_cases j <;> simp_all [integralBase_isPos_difference_iff]
    · simp [not_integralBase_isPos_positiveSum]
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      simp [integralBase_isPos_negativeSum]
  rw [twoWeylVector_def, hpos, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  ext ⟨a⟩
  · fin_cases a <;> simp
  · simp

/-- **Dominance for `TauCeti.SiegelThreefold.integralBase`**: a weight `(m, u)` is dominant
exactly when `0 ≥ u₁ ≥ u₂`. -/
theorem toGspCharacterLattice_mem_dominantChamber_integralBase_iff (wt : Weight 2) :
    toGspCharacterLattice 2 wt ∈ dominantChamber (gspRootDatum.{0} 2) integralBase ↔
      wt.2 1 ≤ wt.2 0 ∧ wt.2 0 ≤ 0 := by
  simp only [mem_dominantChamber, mem_integralBase_support, forall_eq_or_imp, forall_eq,
    coroot'_difference_toGspCharacterLattice, coroot'_negativeLong_toGspCharacterLattice]
  omega

/-! ### The rational root datum -/

/-- **The rational root datum of `GSp₄`**: `TauCeti.gspRootDatum` with its scalars extended to
`ℚ`, on `ℚ ⊗ X*(T)` and `ℚ ⊗ X_*(T)`. The Weyl vector `ρ`, and with it the weights `κ_w(ν)`,
live in `ℚ ⊗ X*(T)`, where a lattice weight `(m, u)` is `1 ⊗ (m, u)`. -/
noncomputable abbrev rootPairing := (gspRootDatum.{0} 2).baseChange ℚ

/-- The base of Boxer and Pilloni of the rational root datum of `GSp₄`. -/
noncomputable def base : rootPairing.Base :=
  integralBase.baseChange ℚ

/-- `TauCeti.SiegelThreefold.base` is `TauCeti.SiegelThreefold.integralBase` over `ℚ`. -/
theorem base_def : base = integralBase.baseChange ℚ :=
  (rfl)

/-- The simple roots of `TauCeti.SiegelThreefold.base` are `e₁ - e₂` and `e_t - 2e₁`. -/
theorem mem_base_support (p : RootSubgroupIndex 2) :
    p ∈ base.support ↔ p = .difference 0 1 Fin.zero_ne_one ∨ p = .negativeLong 0 := by
  rw [base, Base.support_baseChange, mem_integralBase_support]

/-- The positive roots of `TauCeti.SiegelThreefold.base` are those of
`TauCeti.SiegelThreefold.integralBase`. -/
@[simp]
theorem base_isPos_iff (p : RootSubgroupIndex 2) : base.IsPos p ↔ integralBase.IsPos p := by
  rw [base, Base.isPos_baseChange_iff]

private theorem invOf_two_tmul_two_smul (x : (ULift.{0} (Fin 2) →₀ ℤ) × ℤ) :
    (⅟2 : ℚ) ⊗ₜ[ℤ] ((2 : ℤ) • x) = (1 : ℚ) ⊗ₜ x := by
  rw [← smul_tmul, zsmul_eq_mul, Int.cast_ofNat, mul_invOf_self]

/-- **The Weyl vector** of `TauCeti.SiegelThreefold.base` is `ρ = ½ ⊗ (3, (-2, -4))`, that is
`(-1, -2)` in derived coordinates, of central degree `0`. -/
theorem weylVector_base :
    weylVector rootPairing base = (⅟2 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (3, ![-2, -4]) := by
  rw [base, RootPairing.weylVector_baseChange, twoWeylVector_integralBase]

/-- The `ρ`-shift of a lattice weight `ν` is `ν + ρ = ½ ⊗ (2ν + (3, (-2, -4)))`. -/
theorem one_tmul_add_weylVector (ν : Weight 2) :
    (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 ν + weylVector rootPairing base =
      (⅟2 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 ((2 : ℤ) • ν + (3, ![-2, -4])) := by
  rw [weylVector_base, ← invOf_two_tmul_two_smul, ← map_zsmul, ← tmul_add, ← map_add]

/-- **Dominance for `TauCeti.SiegelThreefold.base`**: for `a > 0`, the weight `a ⊗ (m, u)` is
dominant exactly when `0 ≥ u₁ ≥ u₂`. -/
theorem tmul_mem_dominantChamber_iff {a : ℚ} (ha : 0 < a) (wt : Weight 2) :
    a ⊗ₜ[ℤ] toGspCharacterLattice 2 wt ∈ dominantChamber rootPairing base ↔
      wt.2 1 ≤ wt.2 0 ∧ wt.2 0 ≤ 0 := by
  rw [← toGspCharacterLattice_mem_dominantChamber_integralBase_iff]
  simp only [mem_dominantChamber, base, Base.support_baseChange, baseChange_coroot'_tmul]
  refine forall₂_congr fun i _ ↦ ?_
  rw [algebraMap_int_eq, eq_intCast, mul_nonneg_iff_of_pos_left ha, Int.cast_nonneg_iff]

/-! ### The simple reflections -/

/-- The simple reflection `s₀` in the root `e₁ - e₂`. On the coordinates `(u₁, u₂; k)` of Boxer
and Pilloni it is `(u₁, u₂; k) ↦ (u₂, u₁; k)`, and it is the longest element `w₀,M` of the Weyl
group of the Siegel Levi. -/
noncomputable def shortReflection : rootPairing.weylGroup :=
  weylGroup.ofIdx rootPairing (.difference 0 1 Fin.zero_ne_one)

/-- `s₀` is the reflection in the root `e₁ - e₂`. -/
theorem shortReflection_def :
    shortReflection = weylGroup.ofIdx rootPairing (.difference 0 1 Fin.zero_ne_one) :=
  (rfl)

/-- The simple reflection `s₁` in the root `e_t - 2e₁`. On the coordinates `(u₁, u₂; k)` of Boxer
and Pilloni it is `(u₁, u₂; k) ↦ (-u₁, u₂; k)`. -/
noncomputable def longReflection : rootPairing.weylGroup :=
  weylGroup.ofIdx rootPairing (.negativeLong 0)

/-- `s₁` is the reflection in the root `e_t - 2e₁`. -/
theorem longReflection_def : longReflection = weylGroup.ofIdx rootPairing (.negativeLong 0) :=
  (rfl)

/-- `s₀` is an involution. -/
@[simp]
theorem shortReflection_mul_self : shortReflection * shortReflection = 1 :=
  weylGroup.ofIdx_mul_self _ _

/-- `s₁` is an involution. -/
@[simp]
theorem longReflection_mul_self : longReflection * longReflection = 1 :=
  weylGroup.ofIdx_mul_self _ _

/-- `s₀` is its own inverse. -/
@[simp]
theorem shortReflection_inv : shortReflection⁻¹ = shortReflection :=
  weylGroup.ofIdx_inv_eq _ _

/-- `s₁` is its own inverse. -/
@[simp]
theorem longReflection_inv : longReflection⁻¹ = longReflection :=
  weylGroup.ofIdx_inv_eq _ _

/-- `s₀` is the simple reflection of the Coxeter system of `TauCeti.SiegelThreefold.base` at
`e₁ - e₂`. -/
theorem weylCoxeterSystem_simple_difference
    (h : RootSubgroupIndex.difference 0 1 Fin.zero_ne_one ∈ base.support) :
    (weylCoxeterSystem rootPairing base).simple ⟨.difference 0 1 Fin.zero_ne_one, h⟩ =
      shortReflection :=
  weylCoxeterSystem_simple _ _ _

/-- `s₁` is the simple reflection of the Coxeter system of `TauCeti.SiegelThreefold.base` at
`e_t - 2e₁`. -/
theorem weylCoxeterSystem_simple_negativeLong
    (h : RootSubgroupIndex.negativeLong 0 ∈ base.support) :
    (weylCoxeterSystem rootPairing base).simple ⟨.negativeLong 0, h⟩ = longReflection :=
  weylCoxeterSystem_simple _ _ _

/-- `s₀` exchanges the two pairs: `(m, u₁, u₂) ↦ (m, u₂, u₁)`. -/
theorem shortReflection_smul_tmul (a : ℚ) (wt : Weight 2) :
    shortReflection • (a ⊗ₜ[ℤ] toGspCharacterLattice 2 wt) =
      a ⊗ₜ[ℤ] toGspCharacterLattice 2 (permWeight (Equiv.swap 0 1) wt) := by
  rw [shortReflection, weylGroup.ofIdx_smul, Equiv.reflection_smul, baseChange_reflection_tmul,
    reflection_difference_toGspCharacterLattice]

/-- `s₁` flips the first pair: `(m, u₁, u₂) ↦ (m + u₁, -u₁, u₂)`. -/
theorem longReflection_smul_tmul (a : ℚ) (wt : Weight 2) :
    longReflection • (a ⊗ₜ[ℤ] toGspCharacterLattice 2 wt) =
      a ⊗ₜ[ℤ] toGspCharacterLattice 2 (flipWeight 0 wt) := by
  rw [longReflection, weylGroup.ofIdx_smul, Equiv.reflection_smul, baseChange_reflection_tmul,
    reflection_negativeLong_toGspCharacterLattice]

private theorem permWeight_swap_zero_one (wt : Weight 2) :
    permWeight (Equiv.swap 0 1) wt = (wt.1, ![wt.2 1, wt.2 0]) := by
  ext i
  · simp
  · fin_cases i <;> simp

private theorem flipWeight_zero (wt : Weight 2) :
    flipWeight 0 wt = (wt.1 + wt.2 0, ![-wt.2 0, wt.2 1]) := by
  ext i
  · simp
  · fin_cases i <;> simp

private theorem weylGroupToPerm_shortReflection_apply (p : RootSubgroupIndex 2) :
    rootPairing.weylGroupToPerm shortReflection p =
      (gspRootDatum.{0} 2).reflectionPerm (.difference 0 1 Fin.zero_ne_one) p := by
  rw [shortReflection, weylGroupToPerm_ofIdx_apply, baseChange_reflectionPerm]

private theorem weylGroupToPerm_longReflection_apply (p : RootSubgroupIndex 2) :
    rootPairing.weylGroupToPerm longReflection p =
      (gspRootDatum.{0} 2).reflectionPerm (.negativeLong 0) p := by
  rw [longReflection, weylGroupToPerm_ofIdx_apply, baseChange_reflectionPerm]

/-! ### The Siegel Levi -/

/-- **The Siegel Levi** `M = GL₂ × GL₁`, as its set `{e₁ - e₂}` of simple roots. -/
def leviSet : Set base.support :=
  {⟨.difference 0 1 Fin.zero_ne_one, (mem_base_support _).2 (Or.inl rfl)⟩}

/-- The only simple root of the Siegel Levi is `e₁ - e₂`. -/
@[simp]
theorem mem_leviSet {p : base.support} :
    p ∈ leviSet ↔ (p : RootSubgroupIndex 2) = .difference 0 1 Fin.zero_ne_one := by
  rw [leviSet, Set.mem_singleton_iff, Subtype.ext_iff]

/-- **The Weyl group of the Siegel Levi** is `{1, s₀}`. -/
theorem eq_one_or_eq_shortReflection_of_mem_parabolic {v : rootPairing.weylGroup}
    (hv : v ∈ (weylCoxeterSystem rootPairing base).parabolic leviSet) :
    v = 1 ∨ v = shortReflection := by
  have hle : (weylCoxeterSystem rootPairing base).parabolic leviSet ≤
      Subgroup.closure {shortReflection} := by
    rw [CoxeterSystem.parabolic_le_iff]
    rintro ⟨p, hp⟩ hpJ
    rw [mem_leviSet] at hpJ
    subst hpJ
    rw [weylCoxeterSystem_simple_difference]
    exact Subgroup.subset_closure rfl
  replace hv := hle hv
  induction hv using Subgroup.closure_induction with
  | mem x hx => exact Or.inr hx
  | one => exact Or.inl rfl
  | mul x y _ _ hx hy => rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
  | inv x _ hx => rcases hx with rfl | rfl <;> simp

/-- `s₀` lies in the Weyl group of the Siegel Levi. -/
theorem shortReflection_mem_parabolic :
    shortReflection ∈ (weylCoxeterSystem rootPairing base).parabolic leviSet := by
  rw [← weylCoxeterSystem_simple_difference ((mem_base_support _).2 (Or.inl rfl))]
  exact CoxeterSystem.simple_mem_parabolic _ rfl

/-- **`s₀` is the longest element `w₀,M`** of the Weyl group of the Siegel Levi. -/
theorem length_le_length_shortReflection {v : rootPairing.weylGroup}
    (hv : v ∈ (weylCoxeterSystem rootPairing base).parabolic leviSet) :
    (weylCoxeterSystem rootPairing base).length v ≤
      (weylCoxeterSystem rootPairing base).length shortReflection := by
  rcases eq_one_or_eq_shortReflection_of_mem_parabolic hv with rfl | rfl
  · simp
  · exact le_rfl

/-- **The sum of the noncompact positive roots** is `2ρ_nc = 1 ⊗ (3, (-3, -3))`, that is
`(-3, -3)` in derived coordinates, of central degree `0`. -/
theorem twoParabolicWeylVector_base :
    twoParabolicWeylVector rootPairing base leviSet =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (3, ![-3, -3]) := by
  have h := smul_weylVector_eq_twoParabolicWeylVector_sub shortReflection_mem_parabolic
    (fun v hv ↦ length_le_length_shortReflection hv)
  rw [eq_sub_iff_add_eq, weylVector_base, shortReflection_smul_tmul, ← tmul_add,
    ← map_add] at h
  rw [← h, ← invOf_two_tmul_two_smul, ← map_zsmul]
  congr 2
  ext i
  · simp [permWeight_apply]
  · fin_cases i <;> simp [permWeight_apply, Matrix.vecHead, Matrix.vecTail]

/-! ### Kostant's representatives -/

/-- **Kostant's representatives** `1, s₁, s₁s₀, s₁s₀s₁` of the cosets `W_M \ W` of the Weyl group
of the Siegel Levi, listed by length (`TauCeti.SiegelThreefold.length_kostantRep`). They are the
minimal representatives (`TauCeti.SiegelThreefold.isMinimalCosetRep_inv_iff`). -/
noncomputable def kostantRep : Fin 4 → rootPairing.weylGroup :=
  ![1, longReflection, longReflection * shortReflection,
    longReflection * shortReflection * longReflection]

/-- The representative of length `0` is `1`. -/
@[simp]
theorem kostantRep_zero : kostantRep 0 = 1 :=
  (rfl)

/-- The representative of length `1` is `s₁`. -/
@[simp]
theorem kostantRep_one : kostantRep 1 = longReflection :=
  (rfl)

/-- The representative of length `2` is `s₁s₀`. -/
@[simp]
theorem kostantRep_two : kostantRep 2 = longReflection * shortReflection :=
  (rfl)

/-- The representative of length `3` is `s₁s₀s₁`. -/
@[simp]
theorem kostantRep_three : kostantRep 3 = longReflection * shortReflection * longReflection :=
  (rfl)

/-- **Kostant's representatives in coordinates**: on derived coordinates they act by
`(a, b) ↦ (a, b), (-a, b), (-b, a), (-b, -a)`, and the multiplier coordinate moves so that the
central degree `2m + u₁ + u₂` is kept. -/
theorem kostantRep_smul_tmul (r : Fin 4) (a : ℚ) (wt : Weight 2) :
    kostantRep r • (a ⊗ₜ[ℤ] toGspCharacterLattice 2 wt) =
      a ⊗ₜ[ℤ] toGspCharacterLattice 2
        (![wt, (wt.1 + wt.2 0, ![-wt.2 0, wt.2 1]), (wt.1 + wt.2 1, ![-wt.2 1, wt.2 0]),
          (wt.1 + wt.2 0 + wt.2 1, ![-wt.2 1, -wt.2 0])] r) := by
  fin_cases r <;>
    simp [mul_smul, shortReflection_smul_tmul, longReflection_smul_tmul, permWeight_swap_zero_one,
      flipWeight_zero]

private theorem reflectionPerm_values :
    (gspRootDatum.{0} 2).reflectionPerm (.negativeLong 0) (.difference 0 1 Fin.zero_ne_one) =
        .negativeSum 0 1 Fin.zero_lt_one ∧
      (gspRootDatum.{0} 2).reflectionPerm (.difference 0 1 Fin.zero_ne_one)
        (.negativeSum 0 1 Fin.zero_lt_one) = .negativeSum 0 1 Fin.zero_lt_one ∧
      (gspRootDatum.{0} 2).reflectionPerm (.negativeLong 0) (.negativeSum 0 1 Fin.zero_lt_one) =
        .difference 0 1 Fin.zero_ne_one ∧
      (gspRootDatum.{0} 2).reflectionPerm (.difference 0 1 Fin.zero_ne_one) (.negativeLong 0) =
        .negativeLong 1 ∧
      (gspRootDatum.{0} 2).reflectionPerm (.negativeLong 0) (.negativeLong 1) = .negativeLong 1 ∧
      (gspRootDatum.{0} 2).reflectionPerm (.difference 0 1 Fin.zero_ne_one)
        (.difference 0 1 Fin.zero_ne_one) = .difference 1 0 Fin.zero_ne_one.symm := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact reflectionPerm_eq_of_root (by ext ⟨a⟩; fin_cases a <;> simp)

/-- Kostant's representatives are minimal representatives of the cosets `W_M w`: `w⁻¹` has no
descent in the Siegel Levi. -/
theorem isMinimalCosetRep_kostantRep_inv (r : Fin 4) :
    (weylCoxeterSystem rootPairing base).IsMinimalCosetRep leviSet (kostantRep r)⁻¹ := by
  obtain ⟨h₁, h₂, h₃, -⟩ := reflectionPerm_values
  rw [CoxeterSystem.isMinimalCosetRep_iff]
  rintro ⟨p, hp⟩ hpJ
  rw [mem_leviSet] at hpJ
  subst hpJ
  rw [isRightDescent_weylCoxeterSystem_iff, not_not, base_isPos_iff]
  fin_cases r <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, kostantRep_zero, kostantRep_one,
      kostantRep_two, kostantRep_three, inv_one, map_one, Equiv.Perm.one_apply, mul_inv_rev,
      shortReflection_inv, longReflection_inv, map_mul, Equiv.Perm.mul_apply,
      weylGroupToPerm_longReflection_apply, weylGroupToPerm_shortReflection_apply, h₁, h₂, h₃,
      integralBase_isPos_negativeSum, (integralBase_isPos_difference_iff _).2 Fin.zero_lt_one]

/-- **Kostant's representatives have lengths `0, 1, 2, 3`.** -/
theorem length_kostantRep (r : Fin 4) :
    (weylCoxeterSystem rootPairing base).length (kostantRep r) = r := by
  set cs := weylCoxeterSystem rootPairing base
  obtain ⟨h₁, -, -, h₄, h₅, -⟩ := reflectionPerm_values
  have hS := (mem_base_support (.difference 0 1 Fin.zero_ne_one)).2 (Or.inl rfl)
  have hL := (mem_base_support (.negativeLong 0)).2 (Or.inr rfl)
  have hl₁ : cs.length longReflection = 1 := by
    rw [← weylCoxeterSystem_simple_negativeLong hL, cs.length_simple]
  have hl₂ : cs.length (longReflection * shortReflection) = 2 := by
    have : ¬cs.IsRightDescent longReflection ⟨_, hS⟩ := by
      rw [isRightDescent_weylCoxeterSystem_iff, not_not, base_isPos_iff,
        weylGroupToPerm_longReflection_apply, h₁]
      exact integralBase_isPos_negativeSum _
    rw [← weylCoxeterSystem_simple_difference hS, cs.not_isRightDescent_iff.mp this, hl₁]
  have hl₃ : cs.length (longReflection * shortReflection * longReflection) = 3 := by
    have : ¬cs.IsRightDescent (longReflection * shortReflection) ⟨_, hL⟩ := by
      rw [isRightDescent_weylCoxeterSystem_iff, not_not, base_isPos_iff, map_mul,
        Equiv.Perm.mul_apply, weylGroupToPerm_shortReflection_apply, h₄,
        weylGroupToPerm_longReflection_apply, h₅]
      exact integralBase_isPos_negativeLong _
    have h := cs.not_isRightDescent_iff.mp this
    rwa [weylCoxeterSystem_simple_negativeLong, hl₂] at h
  fin_cases r
  · exact cs.length_one
  · exact hl₁
  · exact hl₂
  · exact hl₃

private theorem not_isMinimalCosetRep_of_not_isPos {u : rootPairing.weylGroup}
    (h : ¬integralBase.IsPos (rootPairing.weylGroupToPerm u (.difference 0 1 Fin.zero_ne_one))) :
    ¬(weylCoxeterSystem rootPairing base).IsMinimalCosetRep leviSet u := by
  rw [CoxeterSystem.isMinimalCosetRep_iff, not_forall]
  refine ⟨⟨.difference 0 1 Fin.zero_ne_one, (mem_base_support _).2 (Or.inl rfl)⟩, ?_⟩
  simpa [isRightDescent_weylCoxeterSystem_iff] using h

/-- A minimal representative `w s` obtained from a Kostant representative `w` and a simple
reflection `s` is again a Kostant representative. -/
private theorem kostantRep_mul_simple_mem_range {r : Fin 4} {p : base.support}
    (h : (weylCoxeterSystem rootPairing base).IsMinimalCosetRep leviSet
      (kostantRep r * (weylCoxeterSystem rootPairing base).simple p)⁻¹) :
    kostantRep r * (weylCoxeterSystem rootPairing base).simple p ∈ Set.range kostantRep := by
  obtain ⟨h₁, h₂, h₃, -, -, h₆⟩ := reflectionPerm_values
  obtain ⟨p, hp⟩ := p
  have hd : ¬integralBase.IsPos (.difference 1 0 Fin.zero_ne_one.symm) := by
    rw [integralBase_isPos_difference_iff]
    decide
  rcases (mem_base_support p).1 hp with rfl | rfl
  · rw [weylCoxeterSystem_simple_difference] at h ⊢
    fin_cases r
    · refine absurd h (not_isMinimalCosetRep_of_not_isPos ?_)
      simp only [Fin.zero_eta, kostantRep_zero, one_mul, shortReflection_inv,
        weylGroupToPerm_shortReflection_apply, h₆]
      exact hd
    · exact ⟨2, rfl⟩
    · exact ⟨1, by simp [mul_assoc]⟩
    · refine absurd h (not_isMinimalCosetRep_of_not_isPos ?_)
      simp only [Fin.reduceFinMk, kostantRep_three, mul_inv_rev, shortReflection_inv,
        longReflection_inv, map_mul, Equiv.Perm.mul_apply, weylGroupToPerm_longReflection_apply,
        weylGroupToPerm_shortReflection_apply, h₁, h₂, h₃, h₆]
      exact hd
  · rw [weylCoxeterSystem_simple_negativeLong] at h ⊢
    fin_cases r
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, by simp [mul_assoc]⟩

/-- **The minimal representatives of `W_M \ W` are Kostant's representatives**: `w` is the
minimal representative of its coset `W_M w` exactly when it is one of `1, s₁, s₁s₀, s₁s₀s₁`. -/
theorem isMinimalCosetRep_inv_iff {w : rootPairing.weylGroup} :
    (weylCoxeterSystem rootPairing base).IsMinimalCosetRep leviSet w⁻¹ ↔
      w ∈ Set.range kostantRep := by
  refine ⟨fun hw ↦ ?_, by rintro ⟨r, rfl⟩; exact isMinimalCosetRep_kostantRep_inv r⟩
  set cs := weylCoxeterSystem rootPairing base
  induction w using cs.induction_on_rightDescent with
  | one => exact ⟨0, rfl⟩
  | step w p hp ih =>
    have hmin : cs.IsMinimalCosetRep leviSet (w * cs.simple p)⁻¹ := by
      rw [mul_inv_rev, cs.inv_simple]
      exact hw.simple_mul_of_isLeftDescent cs (cs.isLeftDescent_inv_iff.mpr hp)
    obtain ⟨r, hr⟩ := ih hmin
    have hw' : w = kostantRep r * cs.simple p := by rw [hr, cs.simple_mul_simple_cancel_right]
    rw [hw'] at hw ⊢
    exact kostantRep_mul_simple_mem_range hw

/-! ### The four weights -/

/-- **The four weights** `κ_r(ν)` of the Siegel threefold on the character lattice of `GSp₄`: the
bundle weight `κ_w(ν)` of the torus weight `ν = (m, u)` on the stratum of Kostant's representative
`w` of length `r` (`TauCeti.SiegelThreefold.stratumBundleWeight_kostantRep`). In derived
coordinates they are `(3 - ν₂, 3 - ν₁)`, `(3 - ν₂, ν₁ + 1)`, `(2 - ν₁, ν₂)` and `(ν₁, ν₂)`, and
the central coordinate of `κ_r(ν)` is that of `ν` negated
(`TauCeti.SiegelThreefold.centralDegree_bundleWeight`). -/
def bundleWeight (r : Fin 4) (ν : Weight 2) : Weight 2 :=
  ![(-ν.1 - 3, ![3 - ν.2 1, 3 - ν.2 0]),
    (-ν.1 - ν.2 0 - 2, ![3 - ν.2 1, ν.2 0 + 1]),
    (-ν.1 - ν.2 1 - 1, ![2 - ν.2 0, ν.2 1]),
    (-ν.1 - ν.2 0 - ν.2 1, ν.2)] r

/-- `κ₀(m, u) = (-m - 3, (3 - u₂, 3 - u₁))`. -/
@[simp]
theorem bundleWeight_zero (ν : Weight 2) :
    bundleWeight 0 ν = (-ν.1 - 3, ![3 - ν.2 1, 3 - ν.2 0]) :=
  (rfl)

/-- `κ₁(m, u) = (-m - u₁ - 2, (3 - u₂, u₁ + 1))`. -/
@[simp]
theorem bundleWeight_one (ν : Weight 2) :
    bundleWeight 1 ν = (-ν.1 - ν.2 0 - 2, ![3 - ν.2 1, ν.2 0 + 1]) :=
  (rfl)

/-- `κ₂(m, u) = (-m - u₂ - 1, (2 - u₁, u₂))`. -/
@[simp]
theorem bundleWeight_two (ν : Weight 2) :
    bundleWeight 2 ν = (-ν.1 - ν.2 1 - 1, ![2 - ν.2 0, ν.2 1]) :=
  (rfl)

/-- `κ₃(m, u) = (-m - u₁ - u₂, u)`. -/
@[simp]
theorem bundleWeight_three (ν : Weight 2) :
    bundleWeight 3 ν = (-ν.1 - ν.2 0 - ν.2 1, ν.2) :=
  (rfl)

/-- **The central coordinate of `κ_r(ν)` is that of `ν` negated.** -/
@[simp]
theorem centralDegree_bundleWeight (r : Fin 4) (ν : Weight 2) :
    centralDegree 2 (bundleWeight r ν) = -centralDegree 2 ν := by
  fin_cases r <;> simp [centralDegree_apply, Fin.sum_univ_two] <;> ring

/-- **The four weights of the Siegel threefold**: on the stratum of Kostant's representative of
length `r`, the bundle weight `κ_w(ν) = -w₀,M w (ν + ρ) - ρ` of a lattice weight `ν` is the lattice
weight `TauCeti.SiegelThreefold.bundleWeight r ν`. -/
theorem stratumBundleWeight_kostantRep (r : Fin 4) (ν : Weight 2) :
    stratumBundleWeight rootPairing base shortReflection (kostantRep r)
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 ν) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (bundleWeight r ν) := by
  rw [← add_left_inj (weylVector rootPairing base), stratumBundleWeight_add_weylVector,
    one_tmul_add_weylVector, one_tmul_add_weylVector, mul_smul, kostantRep_smul_tmul,
    shortReflection_smul_tmul, ← tmul_neg, ← map_neg]
  congr 2
  fin_cases r <;> ext i <;> try fin_cases i
  all_goals simp [permWeight_apply, Matrix.vecHead, Matrix.vecTail]
  all_goals ring

/-- **Substituting `κ_r(ν)` returns `ν`**: the torus weight `ν_w` of the weight `κ_r(ν)` on the
stratum of the matching representative `w` is `ν`. -/
theorem stratumTorusWeight_bundleWeight (r : Fin 4) (ν : Weight 2) :
    stratumTorusWeight rootPairing base shortReflection (kostantRep r)
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (bundleWeight r ν)) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 ν := by
  rw [← stratumBundleWeight_kostantRep,
    stratumTorusWeight_stratumBundleWeight shortReflection_mul_self]

/-- **The Serre dual weight** of `κ = (m, u)` is `κ^∨ = (-m - 3, (3 - u₂, 3 - u₁))`: in derived
coordinates `(3 - κ₂, 3 - κ₁)`, with the central coordinate negated. -/
theorem serreDualWeight_one_tmul (κ : Weight 2) :
    serreDualWeight rootPairing base leviSet shortReflection
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 κ) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-κ.1 - 3, ![3 - κ.2 1, 3 - κ.2 0]) := by
  rw [serreDualWeight_def, twoParabolicWeylVector_base, shortReflection_smul_tmul, ← tmul_neg,
    ← tmul_sub, ← map_neg, ← map_sub]
  congr 2
  ext i
  · simp [permWeight_apply]
  · fin_cases i <;> simp [permWeight_apply, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- **Serre duality exchanges `κ_r` with `κ_{3 - r}`**: `κ_r(ν)^∨ = κ_{3 - r}(ν*)`, where
`ν* = (-m - u₁ - u₂, u)` has the derived coordinates of `ν = (m, u)` and the negated central
coordinate. -/
theorem serreDualWeight_stratumBundleWeight_kostantRep (r : Fin 4) (ν : Weight 2) :
    serreDualWeight rootPairing base leviSet shortReflection
        (stratumBundleWeight rootPairing base shortReflection (kostantRep r)
          ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 ν)) =
      stratumBundleWeight rootPairing base shortReflection (kostantRep r.rev)
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-ν.1 - ν.2 0 - ν.2 1, ν.2)) := by
  rw [stratumBundleWeight_kostantRep, stratumBundleWeight_kostantRep, serreDualWeight_one_tmul]
  congr 2
  fin_cases r <;> ext i <;> try fin_cases i
  all_goals simp
  all_goals ring

/-! ### Particular weights -/

/-- **The weights of `ν = (0, -2)`**: on the strata of lengths `0, 1, 2, 3`, the torus weight
`ν = (m, (0, -2))` gives the weights `(5, 3), (5, 1), (2, -2), (0, -2)` in derived coordinates. -/
theorem stratumBundleWeight_kostantRep_zero_neg_two (m : ℤ) (r : Fin 4) :
    stratumBundleWeight rootPairing base shortReflection (kostantRep r)
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![0, -2])) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2
        (![-m - 3, -m - 2, -m + 1, -m + 2] r, ![![5, 3], ![5, 1], ![2, -2], ![0, -2]] r) := by
  rw [stratumBundleWeight_kostantRep]
  congr 2
  fin_cases r <;> ext i <;> try fin_cases i
  all_goals simp
  ring

/-- **The weights of `ν = (0, -2)` return `ν`**: on the strata of lengths `0, 1, 2, 3`, the torus
weight of `(5, 3), (5, 1), (2, -2), (0, -2)` in derived coordinates, with the central coordinates
of `TauCeti.SiegelThreefold.stratumBundleWeight_kostantRep_zero_neg_two`, is `ν = (m, (0, -2))`. -/
theorem stratumTorusWeight_kostantRep_zero_neg_two (m : ℤ) (r : Fin 4) :
    stratumTorusWeight rootPairing base shortReflection (kostantRep r)
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2
          (![-m - 3, -m - 2, -m + 1, -m + 2] r, ![![5, 3], ![5, 1], ![2, -2], ![0, -2]] r)) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![0, -2]) := by
  rw [← stratumBundleWeight_kostantRep_zero_neg_two,
    stratumTorusWeight_stratumBundleWeight shortReflection_mul_self]

/-- **The singular wall** `ν₁ = 1`: the first two strata give the same weight `κ₀(ν) = κ₁(ν)`
exactly when `ν₁ = 1`. -/
theorem stratumBundleWeight_kostantRep_zero_eq_kostantRep_one_iff (ν : Weight 2) :
    stratumBundleWeight rootPairing base shortReflection (kostantRep 0)
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 ν) =
      stratumBundleWeight rootPairing base shortReflection (kostantRep 1)
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 ν) ↔ ν.2 0 = 1 := by
  rw [stratumBundleWeight_kostantRep, stratumBundleWeight_kostantRep]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (fun x ↦ x.2 1)
      ((toGspCharacterLattice 2).injective ((gspRootDatum.{0} 2).tensorProduct_mk_injective ℚ h))
    simp only [bundleWeight_zero, bundleWeight_one, Matrix.cons_val_one, Matrix.cons_val_zero] at h'
    omega
  · congr 2
    ext i
    · simp
      omega
    · fin_cases i <;> simp
      omega

/-- **The weights on the wall**: the torus weight `ν = (m, (1, 1 - k))` gives the same weight
`κ₀(ν) = κ₁(ν) = (-m - 3, (k + 2, 2))` on the first two strata. -/
theorem stratumBundleWeight_kostantRep_one_one_sub (m k : ℤ) :
    stratumBundleWeight rootPairing base shortReflection (kostantRep 0)
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![1, 1 - k])) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-m - 3, ![k + 2, 2]) ∧
    stratumBundleWeight rootPairing base shortReflection (kostantRep 1)
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![1, 1 - k])) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-m - 3, ![k + 2, 2]) := by
  simp only [stratumBundleWeight_kostantRep]
  constructor <;> congr 2 <;> ext i <;> try fin_cases i
  all_goals simp
  all_goals ring

/-- **The Serre duals of `(5, 3)` and `(0, -2)`** are `(0, -2)` and `(5, 3)`, with the central
coordinate negated. -/
theorem serreDualWeight_five_three (m : ℤ) :
    serreDualWeight rootPairing base leviSet shortReflection
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![5, 3])) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-m - 3, ![0, -2]) ∧
    serreDualWeight rootPairing base leviSet shortReflection
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![0, -2])) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-m - 3, ![5, 3]) := by
  simp only [serreDualWeight_one_tmul]
  norm_num

/-- **The Serre duals of `(5, 1)` and `(2, -2)`** are `(2, -2)` and `(5, 1)`, with the central
coordinate negated. -/
theorem serreDualWeight_five_one (m : ℤ) :
    serreDualWeight rootPairing base leviSet shortReflection
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![5, 1])) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-m - 3, ![2, -2]) ∧
    serreDualWeight rootPairing base leviSet shortReflection
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![2, -2])) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-m - 3, ![5, 1]) := by
  simp only [serreDualWeight_one_tmul]
  norm_num

/-- **The compatible strata of `κ = (k + 2, 2)`**: for `k ≥ 0`, where `κ + ρ = (k + 1, 0)` is
singular, the strata compatible with `κ` for the `+` supports are exactly the first two Kostant
representatives. On the stratum of length `r`, `κ` is `κ_r(ν)` for `ν = (1, 1 - k)`, `(1, 1 - k)`,
`(-k, 2)` and `(k + 2, 2)` in derived coordinates, and `ν + ρ` is dominant only for `r ≤ 1`. -/
theorem plusCompatibleStrata_add_two_two (m k : ℤ) (hk : 0 ≤ k) :
    plusCompatibleStrata rootPairing base leviSet shortReflection
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k + 2, 2])) =
      {kostantRep 0, kostantRep 1} := by
  have hκ (r : Fin 4) : (m, ![k + 2, 2]) = bundleWeight r
      (![(-m - 3, ![1, 1 - k]), (-m - 3, ![1, 1 - k]), (-m - 3, ![-k, 2]),
        (-m - k - 4, ![k + 2, 2])] r) := by
    fin_cases r <;> ext i <;> try fin_cases i
    all_goals simp
    all_goals ring
  have hr (r : Fin 4) : kostantRep r ∈ plusCompatibleStrata rootPairing base leviSet
      shortReflection ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k + 2, 2])) ↔
        r = 0 ∨ r = 1 := by
    rw [mem_plusCompatibleStrata_iff_stratumTorusWeight, hκ r, stratumTorusWeight_bundleWeight,
      one_tmul_add_weylVector, tmul_mem_dominantChamber_iff (invOf_pos.2 two_pos),
      and_iff_right (isMinimalCosetRep_kostantRep_inv r)]
    fin_cases r <;> simp <;> omega
  ext w
  refine ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := isMinimalCosetRep_inv_iff.1 (mem_plusCompatibleStrata.1 hw).1
    rcases (hr r).1 hw with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro (rfl | rfl)
    exacts [(hr 0).2 (Or.inl rfl), (hr 1).2 (Or.inr rfl)]

end TauCeti.SiegelThreefold
