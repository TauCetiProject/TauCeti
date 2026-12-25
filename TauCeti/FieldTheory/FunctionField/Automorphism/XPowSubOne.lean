/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic
import TauCeti.FieldTheory.Kummer.Dihedral
import TauCeti.FieldTheory.RatFunc.Mobius
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Automorphisms of `y² = x²ⁿ - 1`

Let `F = k(x, y)` with `y² = x²ⁿ - 1`, over a field `k` in which `2n ≠ 0`. Its branch points over
`k(x)` are the `2n`-th roots of unity, and the dihedral symmetries of that set lift to `F`: for
every `2n`-th root of unity `ζ ∈ k`,

* `x ↦ ζ x`, `y ↦ ε y` is a `k`-automorphism of `F` whenever `ε² = 1`
  (`TauCeti.rotationAlgEquivOfSqEqXPowSubOne`), and
* `x ↦ ζ / x`, `y ↦ η y / xⁿ` is a `k`-automorphism of `F` whenever `η² = -1`
  (`TauCeti.reflectionAlgEquivOfSqEqXPowSubOne`).

These are exactly the `k`-automorphisms of `F` that act on `x` by `x ↦ ζ x` or `x ↦ ζ / x`, the
subgroup `TauCeti.algEquivSubgroupDihedralOn k x (2 * n)`
(`TauCeti.mem_algEquivSubgroupDihedralOn_iff_of_sq_eq_X_pow_sub_one`). Counting them, the
subgroup has `|μ₂ₙ(k)| · |μ₄(k)|` elements
(`TauCeti.natCard_algEquivSubgroupDihedralOn_of_sq_eq_X_pow_sub_one`): a `k`-automorphism acting
on `x` by `x ↦ ζ x` sends `y` to `ε y` with `ε² = 1`, one acting by `x ↦ ζ / x` sends `y` to
`η y / xⁿ` with `η² = -1` (the scalar `η` lies in `k` because `k` is the exact constant field of
`F`), and the solutions of `ε² = ± 1` are the fourth roots of unity. Over a field containing a
primitive `2n`-th root of unity and a square root of `-1` this is a group of order `8n`.

For `n = 3` the field `y² = x⁶ - 1` has genus `2`. Over a field containing a primitive sixth root
of unity and a square root `i` of `-1`, such as `ℚ(ζ₁₂)` or `ℂ`, its automorphisms `x ↦ ζ x`,
`y ↦ ± y` and `x ↦ ζ / x`, `y ↦ ± i y / x³` (among them `x ↦ 1 / x`, `y ↦ i y / x³`) form a group
of order `24`
(`TauCeti.natCard_algEquivSubgroupDihedralOn_eq_twenty_four_of_sq_eq_X_pow_six_sub_one`), below
the Hurwitz bound `84 (g - 1) = 84`.

## Main definitions

* `TauCeti.algEquivSubgroupDihedralOn`: the `k`-automorphisms acting on a given element `x` by
  `x ↦ ζ x` or `x ↦ ζ / x` for an `m`-th root of unity `ζ`. They act dihedrally on `x`; the
  subgroup itself need not be dihedral.
* `TauCeti.rotationAlgEquivOfSqEqXPowSubOne` and `TauCeti.reflectionAlgEquivOfSqEqXPowSubOne`:
  the automorphisms of `y² = x²ⁿ - 1` listed above.

## Main results

* `TauCeti.eq_rotationAlgEquivOfSqEqXPowSubOne_iff` and
  `TauCeti.eq_reflectionAlgEquivOfSqEqXPowSubOne_iff`: the rotations and the reflections are
  characterized by their values on `x` and `y`.
* `TauCeti.mem_algEquivSubgroupDihedralOn_iff_of_sq_eq_X_pow_sub_one`: the automorphisms acting on
  `x` by `x ↦ ζ x` or `x ↦ ζ / x` are the rotations and the reflections above.
* `TauCeti.natCard_algEquivSubgroupDihedralOn_of_sq_eq_X_pow_sub_one`: the subgroup has
  `|μ₂ₙ(k)| · |μ₄(k)|` elements.
* `TauCeti.natCard_algEquivSubgroupDihedralOn_of_sq_eq_X_pow_sub_one_of_isPrimitiveRoot`: with a
  primitive `2n`-th and a primitive fourth root of unity in `k`, it has `8n` elements.
* `TauCeti.genus_eq_of_sq_eq_X_pow_sub_one`: `y² = x²ⁿ - 1` has genus `n - 1`.
* `TauCeti.natCard_algEquivSubgroupDihedralOn_eq_twenty_four_of_sq_eq_X_pow_six_sub_one`: the
  genus-two field `y² = x⁶ - 1` has a group of `24` automorphisms.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Example 3.7.6 and Exercise 3.18.
-/

public section

open Polynomial

open scoped IntermediateField

namespace TauCeti

/-! ### Automorphisms acting on an element by `x ↦ ζ x^{± 1}` -/

section Subgroup

variable (k : Type*) {F : Type*} [CommRing k] [CommRing F] [Algebra k F]

/-- The predicate defining `TauCeti.algEquivSubgroupDihedralOn`: `σ x = ζ x` or `σ x * x = ζ` for
an `m`-th root of unity `ζ`. -/
private def IsDihedralOn (x : F) (m : ℕ) (σ : F ≃ₐ[k] F) : Prop :=
  ∃ ζ ∈ rootsOfUnity m k, σ x = algebraMap k F (ζ : k) * x ∨ σ x * x = algebraMap k F (ζ : k)

/-- In `F`, the image of `ζ⁻¹` is the inverse of the image of a unit `ζ` of `k`. -/
private theorem algebraMap_inv_mul_algebraMap (ζ : kˣ) :
    algebraMap k F ((ζ⁻¹ : kˣ) : k) * algebraMap k F (ζ : k) = 1 := by
  rw [← map_mul, Units.inv_mul, map_one]

private theorem IsDihedralOn.mul {x : F} {m : ℕ} {σ τ : F ≃ₐ[k] F} (hσ : IsDihedralOn k x m σ)
    (hτ : IsDihedralOn k x m τ) : IsDihedralOn k x m (σ * τ) := by
  obtain ⟨ζ, hζ, hσ | hσ⟩ := hσ <;> obtain ⟨ζ', hζ', hτ | hτ⟩ := hτ
  · -- `x ↦ ζ' x ↦ ζ ζ' x`
    refine ⟨ζ * ζ', mul_mem hζ hζ', Or.inl ?_⟩
    rw [AlgEquiv.mul_apply, hτ, map_mul, AlgEquiv.commutes, hσ, Units.val_mul, map_mul]
    ring
  · -- `x ↦ ζ' / x ↦ ζ' / (ζ x)`
    refine ⟨ζ⁻¹ * ζ', mul_mem (inv_mem hζ) hζ', Or.inr ?_⟩
    have h := congr(σ $hτ)
    rw [map_mul, AlgEquiv.commutes, hσ] at h
    rw [AlgEquiv.mul_apply, Units.val_mul, map_mul, ← h]
    linear_combination -(σ (τ x) * x) * algebraMap_inv_mul_algebraMap k (F := F) ζ
  · -- `x ↦ ζ' x ↦ ζ' ζ / x`
    refine ⟨ζ' * ζ, mul_mem hζ' hζ, Or.inr ?_⟩
    rw [AlgEquiv.mul_apply, hτ, map_mul, AlgEquiv.commutes, mul_assoc, hσ, Units.val_mul,
      map_mul]
  · -- `x ↦ ζ' / x ↦ ζ' x / ζ`
    refine ⟨ζ⁻¹ * ζ', mul_mem (inv_mem hζ) hζ', Or.inl ?_⟩
    have h := congr(σ $hτ)
    rw [map_mul, AlgEquiv.commutes] at h
    rw [AlgEquiv.mul_apply, Units.val_mul, map_mul]
    linear_combination (algebraMap k F ((ζ⁻¹ : kˣ) : k)) * x * h -
      (algebraMap k F ((ζ⁻¹ : kˣ) : k)) * σ (τ x) * hσ -
      σ (τ x) * algebraMap_inv_mul_algebraMap k (F := F) ζ

private theorem IsDihedralOn.inv {x : F} {m : ℕ} {σ : F ≃ₐ[k] F} (hσ : IsDihedralOn k x m σ) :
    IsDihedralOn k x m σ⁻¹ := by
  obtain ⟨ζ, hζ, hσ | hσ⟩ := hσ
  · -- `x = σ⁻¹ (ζ x) = ζ σ⁻¹ x`
    refine ⟨ζ⁻¹, inv_mem hζ, Or.inl ?_⟩
    have h := congr(σ⁻¹ $hσ)
    rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply, map_mul, AlgEquiv.commutes] at h
    rw [AlgEquiv.aut_inv]
    linear_combination -(algebraMap k F ((ζ⁻¹ : kˣ) : k)) * h -
      σ.symm x * algebraMap_inv_mul_algebraMap k (F := F) ζ
  · -- `ζ = σ⁻¹ (σ x * x) = x * σ⁻¹ x`
    refine ⟨ζ, hζ, Or.inr ?_⟩
    have h := congr(σ⁻¹ $hσ)
    rw [AlgEquiv.aut_inv, map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.commutes] at h
    rw [AlgEquiv.aut_inv, mul_comm, h]

/-- The `k`-automorphisms `σ` of `F` acting on `x` by `x ↦ ζ x` or `x ↦ ζ / x` (that is,
`σ x * x = ζ`) for an `m`-th root of unity `ζ` of `k`. When `F` contains the rational function
field `k(x)`, they act on it through the dihedral group of the linear fractional transformations
`x ↦ ζ x` and `x ↦ ζ / x`. -/
def algEquivSubgroupDihedralOn (x : F) (m : ℕ) : Subgroup (F ≃ₐ[k] F) where
  carrier := {σ | IsDihedralOn k x m σ}
  one_mem' := ⟨1, one_mem _, Or.inl (by simp)⟩
  mul_mem' := IsDihedralOn.mul k
  inv_mem' := IsDihedralOn.inv k

variable {k}

/-- Membership in `TauCeti.algEquivSubgroupDihedralOn`: `σ` sends `x` to `ζ x` or to `ζ / x` for
an `m`-th root of unity `ζ`. -/
@[simp]
theorem mem_algEquivSubgroupDihedralOn_iff {x : F} {m : ℕ} {σ : F ≃ₐ[k] F} :
    σ ∈ algEquivSubgroupDihedralOn k x m ↔ ∃ ζ ∈ rootsOfUnity m k,
      σ x = algebraMap k F (ζ : k) * x ∨ σ x * x = algebraMap k F (ζ : k) :=
  Iff.rfl

end Subgroup

/-! ### The field `y² = x²ⁿ - 1` -/

variable {k F : Type*} [Field k] [Field F] [Algebra (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F] {n : ℕ} {y : F}

/-- The image of an `m`-th root of unity of `k` in a `k`-algebra is an `m`-th root of unity. -/
private theorem algebraMap_pow_eq_one {A : Type*} [Semiring A] [Algebra k A] {m : ℕ} {c : k}
    (hc : c ^ m = 1) : algebraMap k A c ^ m = 1 := by
  rw [← map_pow, hc, map_one]

section Model

variable (hn : (2 * n : k) ≠ 0) (hgen : (RatFunc k)⟮y⟯ = ⊤)
  (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (X ^ (2 * n) - 1)))

include hn in
/-- `x²ⁿ - 1` is squarefree when `2n ≠ 0` in `k`. -/
private theorem squarefree_X_pow_sub_one : Squarefree (X ^ (2 * n) - 1 : k[X]) :=
  (X_pow_sub_one_separable_iff.mpr (by exact_mod_cast hn)).squarefree

private theorem natDegree_X_pow_sub_one : (X ^ (2 * n) - 1 : k[X]).natDegree = 2 * n := by
  rw [← C_1, natDegree_X_pow_sub_C]

include hn in
private theorem natDegree_X_pow_sub_one_pos : 0 < (X ^ (2 * n) - 1 : k[X]).natDegree := by
  rw [natDegree_X_pow_sub_one]
  have : n ≠ 0 := by rintro rfl; simp at hn
  omega

omit [Algebra k F] [IsScalarTower k (RatFunc k) F] in
include hn hgen hy in
private theorem finrank_eq_two : Module.finrank (RatFunc k) F = 2 :=
  finrank_ratFunc_eq_two_of_sq_eq (squarefree_X_pow_sub_one hn) (natDegree_X_pow_sub_one_pos hn)
    hgen hy

omit [Algebra k F] [IsScalarTower k (RatFunc k) F] in
include hy in
/-- The defining equation in the coordinates `x` and `y`. -/
private theorem sq_eq_X_pow_sub_one :
    y ^ 2 = algebraMap (RatFunc k) F RatFunc.X ^ (2 * n) - 1 := by
  simp [hy, RatFunc.algebraMap_X]

omit [Algebra k F] [IsScalarTower k (RatFunc k) F] in
include hn hy in
private theorem gen_ne_zero : y ≠ 0 := by
  rintro rfl
  have h := hy
  rw [zero_pow two_ne_zero, eq_comm, map_eq_zero_iff _ (algebraMap (RatFunc k) F).injective,
    map_eq_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))] at h
  exact (squarefree_X_pow_sub_one hn).ne_zero h

omit [Algebra k F] [IsScalarTower k (RatFunc k) F] in
private theorem X_ne_zero : algebraMap (RatFunc k) F RatFunc.X ≠ 0 :=
  (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero

private theorem algebraMap_X_pow_sub_one :
    algebraMap k[X] (RatFunc k) (X ^ (2 * n) - 1) = RatFunc.X ^ (2 * n) - 1 := by
  simp [RatFunc.algebraMap_X]

/-- The rotation `x ↦ ζ x` of `k(x)` fixes `x²ⁿ - 1`. -/
private theorem rescale_X_pow_sub_one (ζ : rootsOfUnity (2 * n) k) :
    RatFunc.rescale (ζ : kˣ) (algebraMap k[X] (RatFunc k) (X ^ (2 * n) - 1)) =
      algebraMap k[X] (RatFunc k) (X ^ (2 * n) - 1) := by
  rw [algebraMap_X_pow_sub_one]
  simp [mul_pow, ← RatFunc.algebraMap_eq_C,
    algebraMap_pow_eq_one ((mem_rootsOfUnity' _ _).mp ζ.property)]

/-- The inversion `x ↦ ζ / x` of `k(x)` sends `x²ⁿ - 1` to `x⁻²ⁿ - 1`. -/
private theorem inversionAut_X_pow_sub_one (ζ : rootsOfUnity (2 * n) k) :
    RatFunc.inversionAut (ζ : kˣ) (algebraMap k[X] (RatFunc k) (X ^ (2 * n) - 1)) =
      (RatFunc.X ^ (2 * n))⁻¹ - 1 := by
  rw [algebraMap_X_pow_sub_one]
  simp [div_pow, ← RatFunc.algebraMap_eq_C,
    algebraMap_pow_eq_one ((mem_rootsOfUnity' _ _).mp ζ.property)]

/-- **The rotations of `y² = x²ⁿ - 1`.** For a `2n`-th root of unity `ζ` and `ε` with `ε² = 1`,
the `k`-automorphism of `F` with `x ↦ ζ x` and `y ↦ ε y`. -/
noncomputable def rotationAlgEquivOfSqEqXPowSubOne (ζ : rootsOfUnity (2 * n) k) {ε : k}
    (hε : ε ^ 2 = 1) : F ≃ₐ[k] F :=
  kummerExtend hy hgen (finrank_eq_two hn hgen hy) (RatFunc.rescale (ζ : kˣ))
    (algebraMap k F ε * y) (by
      rw [rescale_X_pow_sub_one, mul_pow, algebraMap_pow_eq_one hε, one_mul, hy])

/-- The rotation multiplies `x` by `ζ`. -/
@[simp]
theorem rotationAlgEquivOfSqEqXPowSubOne_apply_X (ζ : rootsOfUnity (2 * n) k) {ε : k}
    (hε : ε ^ 2 = 1) :
    rotationAlgEquivOfSqEqXPowSubOne hn hgen hy ζ hε (algebraMap (RatFunc k) F RatFunc.X) =
      algebraMap k F (ζ : kˣ) * algebraMap (RatFunc k) F RatFunc.X := by
  simp [rotationAlgEquivOfSqEqXPowSubOne, IsScalarTower.algebraMap_apply k (RatFunc k) F]

/-- The rotation multiplies `y` by `ε`. -/
@[simp]
theorem rotationAlgEquivOfSqEqXPowSubOne_apply_gen (ζ : rootsOfUnity (2 * n) k) {ε : k}
    (hε : ε ^ 2 = 1) :
    rotationAlgEquivOfSqEqXPowSubOne hn hgen hy ζ hε y = algebraMap k F ε * y := by
  simp [rotationAlgEquivOfSqEqXPowSubOne]

/-- A `k`-automorphism of `F` is the rotation by `ζ` and `ε` exactly when it sends `x` to `ζ x` and
`y` to `ε y`. -/
theorem eq_rotationAlgEquivOfSqEqXPowSubOne_iff (σ : F ≃ₐ[k] F) (ζ : rootsOfUnity (2 * n) k)
    {ε : k} (hε : ε ^ 2 = 1) :
    σ = rotationAlgEquivOfSqEqXPowSubOne hn hgen hy ζ hε ↔
      σ (algebraMap (RatFunc k) F RatFunc.X) =
          algebraMap k F (ζ : kˣ) * algebraMap (RatFunc k) F RatFunc.X ∧
        σ y = algebraMap k F ε * y := by
  refine ⟨?_, fun ⟨hx, hgy⟩ ↦ RatFunc.algEquiv_ext_of_adjoin_eq_top hgen ?_ fun z hz ↦ ?_⟩
  · rintro rfl
    simp
  · rw [hx, rotationAlgEquivOfSqEqXPowSubOne_apply_X]
  · rw [Set.mem_singleton_iff.mp hz, hgy, rotationAlgEquivOfSqEqXPowSubOne_apply_gen]

omit [IsScalarTower k (RatFunc k) F] in
include hy in
/-- The reflection's image `η y / xⁿ` of `y` squares to `x⁻²ⁿ - 1`, the image of `x²ⁿ - 1` under
`x ↦ ζ / x`. -/
private theorem sq_algebraMap_div_X_pow_mul_gen {η : k} (hη : η ^ 2 = -1) :
    (algebraMap k F η / algebraMap (RatFunc k) F RatFunc.X ^ n * y) ^ 2 =
      (algebraMap (RatFunc k) F RatFunc.X ^ (2 * n))⁻¹ - 1 := by
  have hX := X_ne_zero (k := k) (F := F)
  have hη' : algebraMap k F η ^ 2 = -1 := by simpa using congr(algebraMap k F $hη)
  rw [mul_pow, div_pow, hη', sq_eq_X_pow_sub_one hy]
  field_simp
  ring

/-- **The reflections of `y² = x²ⁿ - 1`.** For a `2n`-th root of unity `ζ` and `η` with
`η² = -1`, the `k`-automorphism of `F` with `x ↦ ζ / x` and `y ↦ η y / xⁿ`. -/
noncomputable def reflectionAlgEquivOfSqEqXPowSubOne (ζ : rootsOfUnity (2 * n) k) {η : k}
    (hη : η ^ 2 = -1) : F ≃ₐ[k] F :=
  kummerExtend hy hgen (finrank_eq_two hn hgen hy) (RatFunc.inversionAut (ζ : kˣ))
    (algebraMap k F η / algebraMap (RatFunc k) F RatFunc.X ^ n * y) (by
      rw [sq_algebraMap_div_X_pow_mul_gen hy hη, inversionAut_X_pow_sub_one]
      simp)

/-- The reflection sends `x` to `ζ / x`. -/
@[simp]
theorem reflectionAlgEquivOfSqEqXPowSubOne_apply_X (ζ : rootsOfUnity (2 * n) k) {η : k}
    (hη : η ^ 2 = -1) :
    reflectionAlgEquivOfSqEqXPowSubOne hn hgen hy ζ hη (algebraMap (RatFunc k) F RatFunc.X) =
      algebraMap k F (ζ : kˣ) / algebraMap (RatFunc k) F RatFunc.X := by
  simp [reflectionAlgEquivOfSqEqXPowSubOne, IsScalarTower.algebraMap_apply k (RatFunc k) F]

/-- The reflection sends `y` to `η y / xⁿ`. -/
@[simp]
theorem reflectionAlgEquivOfSqEqXPowSubOne_apply_gen (ζ : rootsOfUnity (2 * n) k) {η : k}
    (hη : η ^ 2 = -1) :
    reflectionAlgEquivOfSqEqXPowSubOne hn hgen hy ζ hη y =
      algebraMap k F η * y / algebraMap (RatFunc k) F RatFunc.X ^ n := by
  rw [reflectionAlgEquivOfSqEqXPowSubOne, kummerExtend_apply_gen, div_mul_eq_mul_div]

/-- A `k`-automorphism of `F` is the reflection by `ζ` and `η` exactly when it sends `x` to
`ζ / x` and `y` to `η y / xⁿ`. -/
theorem eq_reflectionAlgEquivOfSqEqXPowSubOne_iff (σ : F ≃ₐ[k] F) (ζ : rootsOfUnity (2 * n) k)
    {η : k} (hη : η ^ 2 = -1) :
    σ = reflectionAlgEquivOfSqEqXPowSubOne hn hgen hy ζ hη ↔
      σ (algebraMap (RatFunc k) F RatFunc.X) =
          algebraMap k F (ζ : kˣ) / algebraMap (RatFunc k) F RatFunc.X ∧
        σ y = algebraMap k F η * y / algebraMap (RatFunc k) F RatFunc.X ^ n := by
  refine ⟨?_, fun ⟨hx, hgy⟩ ↦ RatFunc.algEquiv_ext_of_adjoin_eq_top hgen ?_ fun z hz ↦ ?_⟩
  · rintro rfl
    simp
  · rw [hx, reflectionAlgEquivOfSqEqXPowSubOne_apply_X]
  · rw [Set.mem_singleton_iff.mp hz, hgy, reflectionAlgEquivOfSqEqXPowSubOne_apply_gen]

/-- The rotations act on `x` by `x ↦ ζ x`, so they lie in `TauCeti.algEquivSubgroupDihedralOn`. -/
theorem rotationAlgEquivOfSqEqXPowSubOne_mem_algEquivSubgroupDihedralOn
    (ζ : rootsOfUnity (2 * n) k) {ε : k} (hε : ε ^ 2 = 1) :
    rotationAlgEquivOfSqEqXPowSubOne hn hgen hy ζ hε ∈
      algEquivSubgroupDihedralOn k (algebraMap (RatFunc k) F RatFunc.X) (2 * n) :=
  mem_algEquivSubgroupDihedralOn_iff.mpr
    ⟨ζ, ζ.property, Or.inl (rotationAlgEquivOfSqEqXPowSubOne_apply_X hn hgen hy ζ hε)⟩

/-- The reflections act on `x` by `x ↦ ζ / x`, so they lie in
`TauCeti.algEquivSubgroupDihedralOn`. -/
theorem reflectionAlgEquivOfSqEqXPowSubOne_mem_algEquivSubgroupDihedralOn
    (ζ : rootsOfUnity (2 * n) k) {η : k} (hη : η ^ 2 = -1) :
    reflectionAlgEquivOfSqEqXPowSubOne hn hgen hy ζ hη ∈
      algEquivSubgroupDihedralOn k (algebraMap (RatFunc k) F RatFunc.X) (2 * n) :=
  mem_algEquivSubgroupDihedralOn_iff.mpr ⟨ζ, ζ.property, Or.inr (by
    rw [reflectionAlgEquivOfSqEqXPowSubOne_apply_X, div_mul_cancel₀ _ X_ne_zero])⟩

/-! ### Counting the automorphisms -/

/-- A fourth root of unity whose square is not `1` is a square root of `-1`. -/
private theorem sq_eq_neg_one_of_sq_ne_one (ε : rootsOfUnity 4 k) (h : ((ε : kˣ) : k) ^ 2 ≠ 1) :
    ((ε : kˣ) : k) ^ 2 = -1 := by
  have h4 : ((ε : kˣ) : k) ^ 2 * ((ε : kˣ) : k) ^ 2 = 1 := by
    rw [← pow_add]
    exact (mem_rootsOfUnity' _ _).mp ε.property
  exact (mul_self_eq_one_iff.mp h4).resolve_left h

open scoped Classical in
/-- The automorphisms of `y² = x²ⁿ - 1` indexed by a `2n`-th root of unity `ζ` and a fourth root
of unity `ε`: the rotation `x ↦ ζ x`, `y ↦ ε y` when `ε² = 1`, and the reflection `x ↦ ζ / x`,
`y ↦ ε y / xⁿ` when `ε² = -1`. -/
private noncomputable def param (p : rootsOfUnity (2 * n) k × rootsOfUnity 4 k) : F ≃ₐ[k] F :=
  if h : ((p.2 : kˣ) : k) ^ 2 = 1 then rotationAlgEquivOfSqEqXPowSubOne hn hgen hy p.1 h
  else reflectionAlgEquivOfSqEqXPowSubOne hn hgen hy p.1 (sq_eq_neg_one_of_sq_ne_one p.2 h)

private theorem param_mem (p : rootsOfUnity (2 * n) k × rootsOfUnity 4 k) :
    param hn hgen hy p ∈
      algEquivSubgroupDihedralOn k (algebraMap (RatFunc k) F RatFunc.X) (2 * n) := by
  unfold param
  split_ifs
  exacts [rotationAlgEquivOfSqEqXPowSubOne_mem_algEquivSubgroupDihedralOn ..,
    reflectionAlgEquivOfSqEqXPowSubOne_mem_algEquivSubgroupDihedralOn ..]

/-- A rotation never agrees with a reflection on `x`, since `x` is transcendental. -/
private theorem algebraMap_mul_X_ne_algebraMap_div_X {a : k} (ha : a ≠ 0) (b : k) :
    algebraMap k F a * algebraMap (RatFunc k) F RatFunc.X ≠
      algebraMap k F b / algebraMap (RatFunc k) F RatFunc.X := by
  intro h
  have hX := X_ne_zero (k := k) (F := F)
  have hsq : algebraMap (RatFunc k) F RatFunc.X ^ 2 = algebraMap k F (b / a) := by
    rw [map_div₀, eq_div_iff ((_root_.map_ne_zero _).mpr ha), ← (eq_div_iff hX).mp h]
    ring
  exact transcendental_algebraMap_X (k := k) (A := F)
    (IsAlgebraic.of_pow two_pos (hsq ▸ isAlgebraic_algebraMap _))

private theorem param_injective : Function.Injective (param hn hgen hy) := by
  have hX := X_ne_zero (k := k) (F := F)
  have hy0 := gen_ne_zero hn hy
  rintro ⟨ζ, ε⟩ ⟨ζ', ε'⟩ h
  have hx := congr($h (algebraMap (RatFunc k) F RatFunc.X))
  have hgy := congr($h y)
  simp only [param] at hx hgy
  split_ifs at hx hgy with h₁ h₂ h₂
  · simp only [rotationAlgEquivOfSqEqXPowSubOne_apply_X,
      rotationAlgEquivOfSqEqXPowSubOne_apply_gen] at hx hgy
    exact Prod.ext (rootsOfUnity.coe_injective
        ((algebraMap k F).injective (mul_right_cancel₀ hX hx)))
      (rootsOfUnity.coe_injective ((algebraMap k F).injective (mul_right_cancel₀ hy0 hgy)))
  · simp only [rotationAlgEquivOfSqEqXPowSubOne_apply_X,
      reflectionAlgEquivOfSqEqXPowSubOne_apply_X] at hx
    exact (algebraMap_mul_X_ne_algebraMap_div_X (ζ : kˣ).ne_zero _ hx).elim
  · simp only [rotationAlgEquivOfSqEqXPowSubOne_apply_X,
      reflectionAlgEquivOfSqEqXPowSubOne_apply_X] at hx
    exact (algebraMap_mul_X_ne_algebraMap_div_X (ζ' : kˣ).ne_zero _ hx.symm).elim
  · simp only [reflectionAlgEquivOfSqEqXPowSubOne_apply_X,
      reflectionAlgEquivOfSqEqXPowSubOne_apply_gen] at hx hgy
    exact Prod.ext (rootsOfUnity.coe_injective
        ((algebraMap k F).injective ((div_left_inj₀ hX).mp hx)))
      (rootsOfUnity.coe_injective ((algebraMap k F).injective
        (mul_right_cancel₀ hy0 ((div_left_inj₀ (pow_ne_zero _ hX)).mp hgy))))

/-- An automorphism acting on `x` by `x ↦ ζ x` multiplies `y` by a square root of `1`, so it is a
rotation. -/
private theorem exists_param_eq_of_apply_X_eq_mul (σ : F ≃ₐ[k] F) {ζ : kˣ}
    (hζ : ζ ∈ rootsOfUnity (2 * n) k)
    (hσx : σ (algebraMap (RatFunc k) F RatFunc.X) =
      algebraMap k F (ζ : k) * algebraMap (RatFunc k) F RatFunc.X) :
    ∃ p, param hn hgen hy p = σ := by
  have hy' := sq_eq_X_pow_sub_one hy
  have hζ' : ((ζ : kˣ) : k) ^ (2 * n) = 1 := (mem_rootsOfUnity' _ _).mp hζ
  have hsq : σ y ^ 2 = y ^ 2 := by
    rw [hy']
    simpa [hσx, mul_pow, algebraMap_pow_eq_one hζ'] using congr(σ $hy')
  obtain ⟨ε, hε, hσy⟩ : ∃ ε : k, ε ^ 2 = 1 ∧ σ y = algebraMap k F ε * y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact ⟨1, one_pow 2, by rw [h, map_one, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [h, map_neg, map_one, neg_one_mul]⟩
  have hε4 : ε ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hε, one_pow]
  refine ⟨(⟨ζ, hζ⟩, rootsOfUnity.mkOfPowEq ε hε4), ?_⟩
  have h₁ : ((rootsOfUnity.mkOfPowEq ε hε4 : kˣ) : k) ^ 2 = 1 := by
    rwa [rootsOfUnity.coe_mkOfPowEq]
  simp only [param, h₁, ↓reduceDIte]
  exact ((eq_rotationAlgEquivOfSqEqXPowSubOne_iff hn hgen hy σ _ _).mpr
    ⟨hσx, by simpa [rootsOfUnity.coe_mkOfPowEq] using hσy⟩).symm

/-- An automorphism acting on `x` by `x ↦ ζ / x` multiplies `y` by `η / xⁿ` for a square root
`η ∈ F` of `-1`, which lies in `k` because `k` is the exact constant field of `F`; so it is a
reflection. -/
private theorem exists_param_eq_of_apply_X_mul_eq (σ : F ≃ₐ[k] F) {ζ : kˣ}
    (hζ : ζ ∈ rootsOfUnity (2 * n) k)
    (hσx : σ (algebraMap (RatFunc k) F RatFunc.X) * algebraMap (RatFunc k) F RatFunc.X =
      algebraMap k F (ζ : k)) :
    ∃ p, param hn hgen hy p = σ := by
  set x := algebraMap (RatFunc k) F RatFunc.X with hxdef
  have hX : x ≠ 0 := X_ne_zero
  have hy0 := gen_ne_zero hn hy
  have hy' : y ^ 2 = x ^ (2 * n) - 1 := sq_eq_X_pow_sub_one hy
  have h2 : (2 : k) ≠ 0 := left_ne_zero_of_mul hn
  have hex := isIntegrallyClosedIn_of_sq_eq h2 (squarefree_X_pow_sub_one hn)
    (natDegree_X_pow_sub_one_pos hn) hgen hy
  have hζ' : ((ζ : kˣ) : k) ^ (2 * n) = 1 := (mem_rootsOfUnity' _ _).mp hζ
  have hσx' : σ x = algebraMap k F ((ζ : kˣ) : k) / x := eq_div_of_mul_eq hX hσx
  have hsq : (σ y * x ^ n / y) ^ 2 = -1 := by
    have hpow : σ y ^ 2 = (x ^ (2 * n))⁻¹ - 1 := by
      simpa [hσx', div_pow, algebraMap_pow_eq_one hζ'] using congr(σ $hy')
    have hden : x ^ (2 * n) - 1 ≠ 0 := hy' ▸ pow_ne_zero 2 hy0
    rw [div_pow, mul_pow, hpow, hy', ← pow_mul, mul_comm n 2]
    field_simp
    ring
  obtain ⟨η, hη⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow (R := k)
    two_pos (hsq ▸ isIntegral_one.neg)
  have hη2 : η ^ 2 = -1 :=
    (algebraMap k F).injective (by rw [map_pow, hη, hsq, map_neg, map_one])
  have hη4 : η ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hη2]; norm_num
  refine ⟨(⟨ζ, hζ⟩, rootsOfUnity.mkOfPowEq η hη4), ?_⟩
  have h₁ : ¬((rootsOfUnity.mkOfPowEq η hη4 : kˣ) : k) ^ 2 = 1 := by
    rw [rootsOfUnity.coe_mkOfPowEq, hη2]
    intro h
    exact h2 (by linear_combination -h)
  simp only [param, h₁, ↓reduceDIte]
  refine ((eq_reflectionAlgEquivOfSqEqXPowSubOne_iff hn hgen hy σ _ _).mpr ⟨hσx', ?_⟩).symm
  simp only [rootsOfUnity.coe_mkOfPowEq, hη, ← hxdef]
  field_simp

/-- Every automorphism acting on `x` by `x ↦ ζ x` or `x ↦ ζ / x` is a rotation or a
reflection. -/
private theorem param_surjective (σ : F ≃ₐ[k] F)
    (hσ : σ ∈ algEquivSubgroupDihedralOn k (algebraMap (RatFunc k) F RatFunc.X) (2 * n)) :
    ∃ p, param hn hgen hy p = σ := by
  obtain ⟨ζ, hζ, hσx | hσx⟩ := mem_algEquivSubgroupDihedralOn_iff.mp hσ
  exacts [exists_param_eq_of_apply_X_eq_mul hn hgen hy σ hζ hσx,
    exists_param_eq_of_apply_X_mul_eq hn hgen hy σ hζ hσx]

/-- **The automorphisms of `y² = x²ⁿ - 1` acting dihedrally on `x` are the rotations and the
reflections.** Let `F = k(x, y)` with `y² = x²ⁿ - 1` and `2n ≠ 0` in `k`. A `k`-automorphism of
`F` acts on `x` by `x ↦ ζ x` or `x ↦ ζ / x` for a `2n`-th root of unity `ζ` exactly when it is
one of the rotations `x ↦ ζ x`, `y ↦ ε y` (`ε² = 1`) or one of the reflections `x ↦ ζ / x`,
`y ↦ η y / xⁿ` (`η² = -1`). -/
theorem mem_algEquivSubgroupDihedralOn_iff_of_sq_eq_X_pow_sub_one (σ : F ≃ₐ[k] F) :
    σ ∈ algEquivSubgroupDihedralOn k (algebraMap (RatFunc k) F RatFunc.X) (2 * n) ↔
      (∃ (ζ : rootsOfUnity (2 * n) k) (ε : k) (hε : ε ^ 2 = 1),
        σ = rotationAlgEquivOfSqEqXPowSubOne hn hgen hy ζ hε) ∨
      ∃ (ζ : rootsOfUnity (2 * n) k) (η : k) (hη : η ^ 2 = -1),
        σ = reflectionAlgEquivOfSqEqXPowSubOne hn hgen hy ζ hη := by
  refine ⟨fun hσ ↦ ?_, ?_⟩
  · obtain ⟨⟨ζ, ε⟩, rfl⟩ := param_surjective hn hgen hy σ hσ
    unfold param
    split_ifs with h
    exacts [Or.inl ⟨ζ, _, h, rfl⟩, Or.inr ⟨ζ, _, sq_eq_neg_one_of_sq_ne_one ε h, rfl⟩]
  · rintro (⟨ζ, ε, hε, rfl⟩ | ⟨ζ, η, hη, rfl⟩)
    exacts [rotationAlgEquivOfSqEqXPowSubOne_mem_algEquivSubgroupDihedralOn ..,
      reflectionAlgEquivOfSqEqXPowSubOne_mem_algEquivSubgroupDihedralOn ..]

include hn hgen hy in
/-- **The automorphisms of `y² = x²ⁿ - 1` acting dihedrally on `x`.** Let `F = k(x, y)` with
`y² = x²ⁿ - 1` and `2n ≠ 0` in `k`. The `k`-automorphisms of `F` acting on `x` by `x ↦ ζ x` or
`x ↦ ζ / x` for a `2n`-th root of unity `ζ` are `|μ₂ₙ(k)| · |μ₄(k)|` in number: the rotations
`x ↦ ζ x`, `y ↦ ± y`, and the reflections `x ↦ ζ / x`, `y ↦ η y / xⁿ` with `η² = -1`. -/
theorem natCard_algEquivSubgroupDihedralOn_of_sq_eq_X_pow_sub_one :
    Nat.card (algEquivSubgroupDihedralOn k (algebraMap (RatFunc k) F RatFunc.X) (2 * n)) =
      Nat.card (rootsOfUnity (2 * n) k) * Nat.card (rootsOfUnity 4 k) := by
  rw [← Nat.card_prod]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun p ↦ ⟨param hn hgen hy p, param_mem hn hgen hy p⟩) ⟨fun p q h ↦ ?_, fun σ ↦ ?_⟩)).symm
  · exact param_injective hn hgen hy congr(($h : F ≃ₐ[k] F))
  · obtain ⟨p, hp⟩ := param_surjective hn hgen hy σ σ.property
    exact ⟨p, Subtype.ext hp⟩

end Model

/-- **A group of `8n` automorphisms of `y² = x²ⁿ - 1`.** Over a field containing a primitive
`2n`-th root of unity and a square root `i` of `-1`, the field `F = k(x, y)` with `y² = x²ⁿ - 1`
has `8n` automorphisms acting on `x` by `x ↦ ζ x` or `x ↦ ζ / x`, for `ζ` a `2n`-th root of
unity: `x ↦ ζ x`, `y ↦ ± y` and `x ↦ ζ / x`, `y ↦ ± i y / xⁿ`. -/
theorem natCard_algEquivSubgroupDihedralOn_of_sq_eq_X_pow_sub_one_of_isPrimitiveRoot [NeZero n]
    {ζ i : k} (hζ : IsPrimitiveRoot ζ (2 * n)) (hi : IsPrimitiveRoot i 4)
    (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (X ^ (2 * n) - 1))) :
    Nat.card (algEquivSubgroupDihedralOn k (algebraMap (RatFunc k) F RatFunc.X) (2 * n)) =
      8 * n := by
  have hn : (2 * n : k) ≠ 0 := by exact_mod_cast hζ.neZero'.out
  rw [natCard_algEquivSubgroupDihedralOn_of_sq_eq_X_pow_sub_one hn hgen hy,
    hζ.card_rootsOfUnity, hi.card_rootsOfUnity]
  ring

/-- **The genus of `y² = x²ⁿ - 1`** is `n - 1` when `2n ≠ 0` in `k`. -/
theorem genus_eq_of_sq_eq_X_pow_sub_one (hn : (2 * n : k) ≠ 0) (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (X ^ (2 * n) - 1))) :
    genus k F = n - 1 := by
  rw [genus_eq_of_sq_eq (left_ne_zero_of_mul hn) (squarefree_X_pow_sub_one hn)
    (natDegree_X_pow_sub_one_pos hn) hgen hy, natDegree_X_pow_sub_one]
  omega

/-- **A group of `24` automorphisms of the genus-two field `y² = x⁶ - 1`.** Over a field
containing a primitive sixth root of unity and a square root `i` of `-1` (for instance `ℚ(ζ₁₂)` or
`ℂ`), the automorphisms acting on `x` by `x ↦ ζ x` or `x ↦ ζ / x` with `ζ⁶ = 1` form a group of
order `24`: they are `x ↦ ζ x`, `y ↦ ± y` and `x ↦ ζ / x`, `y ↦ ± i y / x³`, among them
`x ↦ 1 / x`, `y ↦ i y / x³`. The field has genus `2` (`TauCeti.genus_eq_of_sq_eq_X_pow_sub_one`),
so this is below the Hurwitz bound `84 (g - 1) = 84`. -/
theorem natCard_algEquivSubgroupDihedralOn_eq_twenty_four_of_sq_eq_X_pow_six_sub_one {ζ i : k}
    (hζ : IsPrimitiveRoot ζ 6) (hi : IsPrimitiveRoot i 4) (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (X ^ 6 - 1))) :
    Nat.card (algEquivSubgroupDihedralOn k (algebraMap (RatFunc k) F RatFunc.X) 6) = 24 :=
  natCard_algEquivSubgroupDihedralOn_of_sq_eq_X_pow_sub_one_of_isPrimitiveRoot (n := 3) hζ hi
    hgen hy

end TauCeti
