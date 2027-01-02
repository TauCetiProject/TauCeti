/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.Normalizer
public import TauCeti.NumberTheory.HeckeRing.Associativity

import TauCeti.Algebra.Group.Subgroup.Normalizer
import TauCeti.NumberTheory.HeckeRing.ExactMul

/-!
# Hecke double cosets at a normalizing element

`GroupTheory/DoubleCoset/Normalizer.lean` collapses a double coset `ΓgΓ` to the single right
coset `Γg` when `g` normalizes `Γ`. This file draws the Hecke-ring consequences, for a Hecke
triple `(Δ, Γ, Γ)` and an `x : Δ` normalizing `Γ`:

* the underlying set of `HeckeCoset.mk Γ Γ x` is `Γx`, and so is the double coset of its chosen
  representative — the shape in which the slash sum of a double coset consumes a decomposition;
* the basis elements multiply with no structure constant to count,
  `[ΓxΓ] · [ΓyΓ] = [Γ(xy)Γ]`, as soon as **one** of the two factors normalizes `Γ` — the other
  is an arbitrary element of `Δ`. The product of the two double cosets is then exact
  (`DoubleCoset.IsExactMul.of_mem_normalizer_left` and
  `DoubleCoset.IsExactMul.of_mem_normalizer_right`), and the formula is a case of
  `HeckeCosetModule.single_mul_single_of_isExactMul`.

The last statement is what lets a submonoid of the normalizer of `Γ` act on the Hecke ring
through its basis elements, and, because the right factor is unconstrained, lets that action be
computed against an arbitrary basis element rather than only against another normalizing one.
For `Γ₁(N) ⊴ Γ₀(N)` it is the diamond direction of the `Γ₁(N)` Hecke ring, in
`HeckeRing/GL2/Gamma1/DiamondCosets.lean`.

## Main results

* `HeckeCoset.toSet_mk_eq_rightCoset_of_mem_normalizer` and
  `HeckeCoset.doubleCoset_out_mk_eq_rightCoset_of_mem_normalizer`: the double coset of a
  normalizing element is the single right coset `Γx`, at `x` itself and at the chosen
  representative.
* `HeckeCosetModule.single_mul_single_of_mem_normalizer` and
  `HeckeCosetModule.single_mul_single_of_mem_normalizer_right`: the basis element of a
  normalizing element times the basis element of an arbitrary one is the basis element of their
  product, with the normalizing factor on either side.
* `HeckeCosetModule.single_mul_single_eq_single_mul_of_mem_normalizer` and
  `HeckeCosetModule.single_mul_single_eq_single_mul_of_mem_normalizer_right`: the same products with
  arbitrary coefficients.
* `HeckeCosetModule.single_mem_center_iff`: a basis element is central in the Hecke ring if and only
  if it commutes with every basis element.
* `HeckeCosetModule.single_mem_center`: the double coset of a central element of `Δ` is central in
  the Hecke ring. Such an element normalizes `Γ` (`Subgroup.coe_mem_normalizer_of_mem_center`).
* `HeckeCosetModule.single_pow_of_mem_normalizer`: the powers `[ΓxΓ]ᵏ = [ΓxᵏΓ]` of the basis
  element of a normalizing `x ∈ Δ`, also when `x⁻¹ ∉ Δ`.
* `HeckeCosetModule.unitOfMemNormalizer`: when `x ∈ Δ` normalizes `Γ` and `x⁻¹ ∈ Δ`, the basis
  elements `[ΓxΓ]` and `[Γx⁻¹Γ]` form a two-sided unit of `𝕋 Δ Γ R`, whose `k`-th power is the
  basis element `[Γxᵏ Γ]` (`HeckeCosetModule.val_unitOfMemNormalizer_pow`), also for integer `k`
  (`HeckeCosetModule.val_unitOfMemNormalizer_zpow`).

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1.
-/

public section

open DoubleCoset MulOpposite

open scoped Pointwise

namespace HeckeCoset

variable {G : Type*} [Group G] {Δ : Submonoid G} {Γ : Subgroup G} {x y : Δ}

/-- **The double coset of a normalizing element is a single right coset**, `ΓxΓ = Γx`. -/
lemma toSet_mk_eq_rightCoset_of_mem_normalizer
    (hx : (x : G) ∈ Subgroup.normalizer (Γ : Set G)) :
    (mk Γ Γ x).toSet = op (x : G) • (Γ : Set G) :=
  (toSet_mk x).trans (DoubleCoset.doubleCoset_eq_rightCoset_of_mem_normalizer hx)

/-- The same collapse read at the chosen representative of `HeckeCoset.mk Γ Γ x`, which is the
shape a decomposition of a double coset into right cosets is stated in. -/
lemma doubleCoset_out_mk_eq_rightCoset_of_mem_normalizer
    (hx : (x : G) ∈ Subgroup.normalizer (Γ : Set G)) :
    DoubleCoset.doubleCoset (((mk Γ Γ x).out : Δ) : G) Γ Γ = op (x : G) • (Γ : Set G) :=
  (eq_iff.mp (Quotient.out_eq (mk Γ Γ x))).trans
    (DoubleCoset.doubleCoset_eq_rightCoset_of_mem_normalizer hx)

end HeckeCoset

namespace HeckeCosetModule

variable {G : Type*} [Group G] {Δ : Submonoid G} {Γ : Subgroup G} {x y : Δ}

/-- **A normalizing basis element multiplies any other**, `[ΓxΓ] · [ΓyΓ] = [Γ(xy)Γ]`, over any
coefficient semiring, when `x` normalizes `Γ`. `y` is arbitrary. The product of the two double
cosets is exact, so there is no structure constant to compute. -/
theorem single_mul_single_of_mem_normalizer [IsHeckeTriple Δ Γ Γ] (R : Type*) [Semiring R]
    (hx : (x : G) ∈ Subgroup.normalizer (Γ : Set G)) :
    single R (HeckeCoset.mk Γ Γ x) 1 * single R (HeckeCoset.mk Γ Γ y) 1 =
      single R (HeckeCoset.mk Γ Γ (x * y)) 1 :=
  single_mul_single_of_isExactMul R (.of_mem_normalizer_left hx)

/-- **A normalizing basis element multiplies any other from the right**, `[ΓxΓ] · [ΓyΓ] =
[Γ(xy)Γ]`, when `y` normalizes `Γ`. `x` is arbitrary. This is the mirror of
`single_mul_single_of_mem_normalizer`. -/
theorem single_mul_single_of_mem_normalizer_right [IsHeckeTriple Δ Γ Γ] (R : Type*) [Semiring R]
    (hy : (y : G) ∈ Subgroup.normalizer (Γ : Set G)) :
    single R (HeckeCoset.mk Γ Γ x) 1 * single R (HeckeCoset.mk Γ Γ y) 1 =
      single R (HeckeCoset.mk Γ Γ (x * y)) 1 :=
  single_mul_single_of_isExactMul R (.of_mem_normalizer_right hy)

/-- The product `[ΓxΓ] · [ΓyΓ] = [Γ(xy)Γ]` with coefficients, when `x` normalizes `Γ`. -/
theorem single_mul_single_eq_single_mul_of_mem_normalizer [IsHeckeTriple Δ Γ Γ] (R : Type*)
    [Semiring R] (hx : (x : G) ∈ Subgroup.normalizer (Γ : Set G)) (a b : R) :
    single R (HeckeCoset.mk Γ Γ x) a * single R (HeckeCoset.mk Γ Γ y) b =
      single R (HeckeCoset.mk Γ Γ (x * y)) (a * b) :=
  single_mul_single_eq_single_mul_of_isExactMul R (.of_mem_normalizer_left hx) a b

/-- The product `[ΓxΓ] · [ΓyΓ] = [Γ(xy)Γ]` with coefficients, when `y` normalizes `Γ`. -/
theorem single_mul_single_eq_single_mul_of_mem_normalizer_right [IsHeckeTriple Δ Γ Γ] (R : Type*)
    [Semiring R] (hy : (y : G) ∈ Subgroup.normalizer (Γ : Set G)) (a b : R) :
    single R (HeckeCoset.mk Γ Γ x) a * single R (HeckeCoset.mk Γ Γ y) b =
      single R (HeckeCoset.mk Γ Γ (x * y)) (a * b) :=
  single_mul_single_eq_single_mul_of_isExactMul R (.of_mem_normalizer_right hy) a b

open scoped HeckeCosetModule in
/-- A basis element is central in the Hecke ring if and only if it commutes with every basis
element. -/
theorem single_mem_center_iff [IsHeckeTriple Δ Γ Γ] (R : Type*) [Semiring R]
    {D : HeckeCoset Δ Γ Γ} :
    single R D 1 ∈ Submonoid.center (𝕋 Δ Γ R) ↔
      ∀ g : Δ, Commute (single R D 1) (single R (HeckeCoset.mk Γ Γ g) 1) := by
  refine ⟨fun h g ↦ (Submonoid.mem_center_iff.1 h _).symm,
    fun h ↦ Submonoid.mem_center_iff.2 fun f ↦ ?_⟩
  induction f using induction_linear with
  | h0 => exact (Commute.zero_left _).eq
  | hadd f g hf hg => exact (Commute.add_left hf hg).eq
  | hsingle E r =>
    induction E using HeckeCoset.induction with | h g =>
    have hg := (h g).eq
    simp only [single_mul_single, one_smul] at hg ⊢
    rw [hg]

open scoped HeckeCosetModule in
/-- **The double coset of a central element is central**: if `z` is central in `Δ`, then `[ΓzΓ]`
is central in the Hecke ring of `(Δ, Γ)`. -/
theorem single_mem_center [IsHeckeTriple Δ Γ Γ] (R : Type*) [Semiring R] {z : Δ}
    (hz : z ∈ Submonoid.center Δ) :
    single R (HeckeCoset.mk Γ Γ z) 1 ∈ Submonoid.center (𝕋 Δ Γ R) := by
  have hzΓ : (z : G) ∈ Subgroup.normalizer (Γ : Set G) :=
    Subgroup.coe_mem_normalizer_of_mem_center (IsHeckeTriple.left_le (Δ := Δ) (H₁ := Γ) Γ) hz
  refine (single_mem_center_iff R).2 fun g ↦ ?_
  rw [Commute, SemiconjBy, single_mul_single_of_mem_normalizer R hzΓ,
    single_mul_single_of_mem_normalizer_right R hzΓ, Submonoid.mem_center_iff.1 hz g]

/-- **Powers of a normalizing basis element**, `[ΓxΓ]ᵏ = [ΓxᵏΓ]`, over any coefficient semiring,
when `x ∈ Δ` normalizes `Γ`. Nothing is asked of `x⁻¹`, which need not lie in `Δ`. -/
theorem single_pow_of_mem_normalizer [IsHeckeTriple Δ Γ Γ] (R : Type*) [Semiring R]
    (hx : (x : G) ∈ Subgroup.normalizer (Γ : Set G)) (k : ℕ) :
    single R (HeckeCoset.mk Γ Γ x) 1 ^ k = single R (HeckeCoset.mk Γ Γ (x ^ k)) 1 := by
  -- `t ↦ [ΓtΓ]` is a homomorphism on the monoid of the elements of `Δ` that normalize `Γ`.
  have h := map_pow (Subgroup.singleHomOfIsExactMul Γ R
    (S := Δ ⊓ (Subgroup.normalizer (Γ : Set G)).toSubmonoid)
    (fun _ hs _ _ ↦ .of_mem_normalizer_left hs.2) inf_le_left) ⟨x, x.property, hx⟩ k
  rw [Subgroup.singleHomOfIsExactMul_apply, Subgroup.singleHomOfIsExactMul_apply] at h
  exact h.symm.trans (congrArg (single R · 1) (HeckeCoset.mk_congr_val (by simp)))

section Units

open scoped HeckeCosetModule

/-- **A normalizing element invertible in `Δ` gives a unit of the Hecke ring.** When `x ∈ Δ`
normalizes `Γ` and `x⁻¹ ∈ Δ`, `[ΓxΓ]` and `[Γx⁻¹Γ]` are two-sided inverses in `𝕋 Δ Γ R`. -/
noncomputable def unitOfMemNormalizer [IsHeckeTriple Δ Γ Γ] (R : Type*) [Semiring R] {x : G}
    (hx : x ∈ Δ) (hxi : x⁻¹ ∈ Δ) (hnorm : x ∈ Subgroup.normalizer (Γ : Set G)) : (𝕋 Δ Γ R)ˣ where
  val := single R (HeckeCoset.mk Γ Γ ⟨x, hx⟩) 1
  inv := single R (HeckeCoset.mk Γ Γ ⟨x⁻¹, hxi⟩) 1
  val_inv := by
    rw [single_mul_single_of_mem_normalizer R hnorm, one_def R, HeckeCoset.one_def]
    exact congrArg (single R · 1) (HeckeCoset.mk_congr_val (by simp))
  inv_val := by
    rw [single_mul_single_of_mem_normalizer_right R hnorm, one_def R, HeckeCoset.one_def]
    exact congrArg (single R · 1) (HeckeCoset.mk_congr_val (by simp))

/-- The underlying Hecke-ring element of `unitOfMemNormalizer` is the basis element `[ΓxΓ]`. -/
@[simp]
theorem val_unitOfMemNormalizer [IsHeckeTriple Δ Γ Γ] (R : Type*) [Semiring R]
    {x : G} (hx : x ∈ Δ) (hxi : x⁻¹ ∈ Δ) (hnorm : x ∈ Subgroup.normalizer (Γ : Set G)) :
    (unitOfMemNormalizer R hx hxi hnorm : 𝕋 Δ Γ R) = single R (HeckeCoset.mk Γ Γ ⟨x, hx⟩) 1 := (rfl)

/-- The inverse of `unitOfMemNormalizer` has underlying element the basis element `[Γx⁻¹Γ]`. -/
@[simp]
theorem val_inv_unitOfMemNormalizer [IsHeckeTriple Δ Γ Γ] (R : Type*) [Semiring R]
    {x : G} (hx : x ∈ Δ) (hxi : x⁻¹ ∈ Δ) (hnorm : x ∈ Subgroup.normalizer (Γ : Set G)) :
    (↑(unitOfMemNormalizer R hx hxi hnorm)⁻¹ : 𝕋 Δ Γ R) =
      single R (HeckeCoset.mk Γ Γ ⟨x⁻¹, hxi⟩) 1 := (rfl)

/-- The `k`-th power of `unitOfMemNormalizer` has underlying element the basis element `[Γxᵏ Γ]`,
by `single_pow_of_mem_normalizer`. -/
theorem val_unitOfMemNormalizer_pow [IsHeckeTriple Δ Γ Γ] (R : Type*) [Semiring R]
    {x : G} (hx : x ∈ Δ) (hxi : x⁻¹ ∈ Δ) (hnorm : x ∈ Subgroup.normalizer (Γ : Set G)) (k : ℕ) :
    (↑(unitOfMemNormalizer R hx hxi hnorm ^ k) : 𝕋 Δ Γ R) =
      single R (HeckeCoset.mk Γ Γ ⟨x ^ k, pow_mem hx k⟩) 1 := by
  rw [Units.val_pow_eq_pow_val, val_unitOfMemNormalizer]
  simpa only [SubmonoidClass.mk_pow] using single_pow_of_mem_normalizer R (x := ⟨x, hx⟩) hnorm k

/-- The `n`-th power of `unitOfMemNormalizer`, for an integer `n` with `xⁿ ∈ Δ`, has underlying
element the basis element `[ΓxⁿΓ]`. -/
theorem val_unitOfMemNormalizer_zpow [IsHeckeTriple Δ Γ Γ] (R : Type*) [Semiring R]
    {x : G} (hx : x ∈ Δ) (hxi : x⁻¹ ∈ Δ) (hnorm : x ∈ Subgroup.normalizer (Γ : Set G)) (n : ℤ)
    (hn : x ^ n ∈ Δ) :
    (↑(unitOfMemNormalizer R hx hxi hnorm ^ n) : 𝕋 Δ Γ R) =
      single R (HeckeCoset.mk Γ Γ ⟨x ^ n, hn⟩) 1 := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, val_unitOfMemNormalizer_pow]
    exact congrArg (single R · 1) (HeckeCoset.mk_congr_val (zpow_natCast x k).symm)
  · have hinv : (unitOfMemNormalizer R hx hxi hnorm)⁻¹ =
        unitOfMemNormalizer R hxi (by rwa [inv_inv]) (inv_mem hnorm) := Units.ext (by simp)
    rw [zpow_neg, zpow_natCast, ← inv_pow, hinv, val_unitOfMemNormalizer_pow]
    exact congrArg (single R · 1) (HeckeCoset.mk_congr_val (by simp))

end Units

end HeckeCosetModule

end
