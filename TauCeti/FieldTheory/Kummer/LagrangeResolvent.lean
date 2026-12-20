/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.RingTheory.RootsOfUnity.Orthogonality
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Lagrange resolvents of a field automorphism

When `σ ^ n = 1` and `η ^ n = 1` with `n > 0`, the Lagrange resolvent
`(η, y) = ∑ k < n, ηᵏ σᵏ(y)` lies in the `η⁻¹`-eigenspace of `σ`.
If the base field contains a primitive `n`-th root of unity,
`IsPrimitiveRoot.sum_inv_pow_mul_lagrangeResolvent` recovers every term of the orbit segment
from the resolvents. This inversion does not require `σ ^ n = 1`.

For a generator of a cyclic Galois group of order `n` and a primitive `n`-th root `ζ` in the
base field, Dedekind independence gives a nonzero `(ζ, y)`. Every such resolvent generates the
extension and has its `n`-th power in the base field. This gives explicit radical generators
for cyclic extensions.

## References

* J.-P. Escofier, *Galois Theory*, §§10.5–10.6, pp. 182–184.
* J. S. Milne, *Fields and Galois Theory*, v5.10, Proposition 5.27. The stabilizer argument
  parallels the eigenvector step in Mathlib's `exists_root_adjoin_eq_top_of_isCyclic`.
* See also lean-POLY, `POLY/Galois/Kummer.lean` (commit `ee86ee8`), for the function form of
  the resolvent and inversion at index zero.
-/

public noncomputable section

open Finset IntermediateField
open Polynomial (nthRootsFinset)

namespace AlgEquiv

section Algebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- The Lagrange resolvent of length `n` with weight `η`, linear in the element being resolved. -/
def lagrangeResolvent (σ : A ≃ₐ[R] A) (n : ℕ) (η : R) : A →ₗ[R] A :=
  ∑ k ∈ range n, η ^ k • (σ ^ k).toLinearMap

/-- As a linear map, the resolvent is a linear combination of powers of the automorphism. -/
theorem lagrangeResolvent_def (σ : A ≃ₐ[R] A) (n : ℕ) (η : R) :
    σ.lagrangeResolvent n η = ∑ k ∈ range n, η ^ k • (σ ^ k).toLinearMap :=
  (rfl)

/-- Evaluation of the resolvent as a weighted sum of iterates. -/
theorem lagrangeResolvent_apply (σ : A ≃ₐ[R] A) (n : ℕ) (η : R) (y : A) :
    σ.lagrangeResolvent n η y = ∑ k ∈ range n, algebraMap R A (η ^ k) * (σ ^ k) y := by
  rw [lagrangeResolvent_def, LinearMap.sum_apply]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.smul_apply, toLinearMap_apply, Algebra.smul_def]

/-- The empty resolvent is the zero map. -/
@[simp]
theorem lagrangeResolvent_zero_length (σ : A ≃ₐ[R] A) (η : R) : σ.lagrangeResolvent 0 η = 0 := by
  simp [lagrangeResolvent_def]

/-- If both the automorphism and the weight have `n`-th power one, applying the automorphism
to a resolvent and multiplying by the weight recovers the resolvent. -/
theorem lagrangeResolvent_apply_mul {σ : A ≃ₐ[R] A} {n : ℕ} (hσ : σ ^ n = 1)
    {η : R} (hη : η ^ n = 1) (y : A) :
    algebraMap R A η * σ (σ.lagrangeResolvent n η y) = σ.lagrangeResolvent n η y := by
  have shift (k : ℕ) :
      algebraMap R A η * σ (algebraMap R A (η ^ k) * (σ ^ k) y) =
        algebraMap R A (η ^ (k + 1)) * (σ ^ (k + 1)) y := by
    simp only [map_mul, commutes, pow_succ', mul_apply, mul_assoc]
  rw [lagrangeResolvent_apply, map_sum, mul_sum]
  simp_rw [shift]
  cases n with
  | zero => simp
  | succ m =>
    rw [sum_range_succ, sum_range_succ' _ m, hσ, hη]
    simp

end Algebra

/-- Dedekind independence ensures that for any weight some resolvent of length `orderOf σ`
is nonzero when `σ` has finite order. -/
theorem exists_lagrangeResolvent_ne_zero {R A : Type*} [CommSemiring R] [CommRing A]
    [IsDomain A] [Algebra R A] {σ : A ≃ₐ[R] A} (hσ : 0 < orderOf σ) (η : R) :
    ∃ y : A, σ.lagrangeResolvent (orderOf σ) η y ≠ 0 := by
  by_contra! h
  -- As in Mathlib's `minpoly_algEquiv_toLinearMap`, restrict Dedekind independence
  -- to the distinct powers of σ. Work over A so the scalar map need not be injective.
  have hli := ((linearIndependent_algHom_toLinearMap R A A).comp _
    AlgEquiv.coe_toAlgHom_injective).comp _
      (Subtype.val_injective.comp (finEquivPowers (orderOf_pos_iff.mp hσ)).injective)
  have h0 := Fintype.linearIndependent_iff.mp hli
    (fun k ↦ algebraMap R A (η ^ (k : ℕ))) (LinearMap.ext fun y ↦ by
      have hy := h y
      rw [lagrangeResolvent_apply, ← Fin.sum_univ_eq_sum_range
        (fun k ↦ algebraMap R A (η ^ k) * (σ ^ k) y)] at hy
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, Function.comp_apply,
        finEquivPowers_apply, AlgHom.toLinearMap_apply, toAlgHom_apply, smul_eq_mul,
        LinearMap.zero_apply] using hy) ⟨0, hσ⟩
  simp at h0

/-- Inversion of the Lagrange resolvents at index `r`. At `r = 0` their sum is `n • y`. -/
theorem _root_.IsPrimitiveRoot.sum_inv_pow_mul_lagrangeResolvent {F E : Type*}
    [Field F] [Semiring E] [Algebra F E] {n : ℕ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ n) (σ : E ≃ₐ[F] E) (y : E) {r : ℕ} (hr : r < n) :
    ∑ η ∈ nthRootsFinset n (1 : F), algebraMap F E (η⁻¹ ^ r) * σ.lagrangeResolvent n η y =
      (n : E) * (σ ^ r) y := by
  -- Reindex by powers of ζ and apply character orthogonality at the frequency k - r.
  have orth (k : ℕ) (hk : k < n) :
      ∑ η ∈ nthRootsFinset n (1 : F), η⁻¹ ^ r * η ^ k = if k = r then (n : F) else 0 := by
    have reindex := congrArg Multiplicative.toAdd (hζ.prod_nthRootsFinset_eq_prod_range
      fun η ↦ Multiplicative.ofAdd (η⁻¹ ^ r * η ^ k))
    simp only [toAdd_prod, toAdd_ofAdd] at reindex
    have hdvd : (n : ℤ) ∣ (k : ℤ) - r ↔ k = r :=
      ⟨fun h ↦ (Nat.modEq_iff_dvd.2 h).symm.eq_of_lt_of_lt hk hr, fun h ↦ by simp [h]⟩
    have hsum := hζ.sum_zpow_pow_eq ((k : ℤ) - r)
    simp only [hdvd] at hsum
    rw [reindex, ← hsum, Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [zpow_sub₀ (hζ.ne_zero (Nat.zero_lt_of_lt hr).ne'), zpow_natCast, mul_pow,
      div_eq_inv_mul, inv_pow, pow_right_comm ζ j]
  simp_rw [lagrangeResolvent_apply, mul_sum, ← mul_assoc, ← map_mul]
  rw [sum_comm, sum_eq_single_of_mem r (mem_range.mpr hr)]
  · rw [← sum_mul, ← map_sum, orth r hr]
    simp
  · intro k hk hkr
    rw [← sum_mul, ← map_sum, orth k (mem_range.mp hk)]
    simp [hkr]

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [IsGalois F E] {σ : E ≃ₐ[F] E}

/-- For a generator `σ` of the Galois group and a common period `n` of `σ` and `η`, both
the `n`-th power of the resolvent and its product with the inverse-weight resolvent lie in
the base field. -/
theorem lagrangeResolvent_mem_range (hgen : ∀ τ, τ ∈ Subgroup.zpowers σ)
    {n : ℕ} (hσ : σ ^ n = 1) {η : F} (hη : η ^ n = 1) (y : E) :
    σ.lagrangeResolvent n η y ^ n ∈ (algebraMap F E).range ∧
      σ.lagrangeResolvent n η y * σ.lagrangeResolvent n η⁻¹ y ∈ (algebraMap F E).range := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have fixed (x : E) (hx : σ x = x) : x ∈ (algebraMap F E).range := by
    have hx' := (mem_fixedField_zpowers_iff σ x).mpr hx
    rw [(Subgroup.eq_top_iff' _).mpr hgen, InfiniteGalois.fixedField_bot, mem_bot] at hx'
    exact hx'
  have h := lagrangeResolvent_apply_mul hσ hη y
  refine ⟨fixed _ ?_, fixed _ ?_⟩
  · simpa only [mul_pow, ← map_pow, hη, map_one, one_mul] using congrArg (· ^ n) h
  · have hi := lagrangeResolvent_apply_mul hσ (show η⁻¹ ^ n = 1 by simp [inv_pow, hη]) y
    have hu := (IsUnit.of_pow_eq_one hη hn).map (algebraMap F E)
    rw [map_inv₀] at hi
    simpa only [mul_mul_mul_comm (algebraMap F E η), mul_inv_cancel₀ hu.ne_zero, one_mul,
      map_mul] using congrArg₂ (· * ·) h hi

/-- Every nonzero resolvent at a primitive root of order `orderOf σ` generates the cyclic
Galois extension, and its power of that order belongs to the base field. -/
theorem adjoin_lagrangeResolvent_eq_top (hgen : ∀ τ, τ ∈ Subgroup.zpowers σ) {ζ : F}
    (hζ : IsPrimitiveRoot ζ (orderOf σ)) {y : E}
    (hy : σ.lagrangeResolvent (orderOf σ) ζ y ≠ 0) :
    F⟮σ.lagrangeResolvent (orderOf σ) ζ y⟯ = ⊤ ∧
      σ.lagrangeResolvent (orderOf σ) ζ y ^ orderOf σ ∈ (algebraMap F E).range := by
  refine ⟨?_, (lagrangeResolvent_mem_range hgen (pow_orderOf_eq_one σ) hζ.pow_eq_one y).1⟩
  have hn : orderOf σ ≠ 0 := fun h ↦ hy (by simp [h])
  have heig := lagrangeResolvent_apply_mul (pow_orderOf_eq_one σ) hζ.pow_eq_one y
  rw [← eq_inv_mul_iff_mul_eq₀ ((map_ne_zero _).mpr (hζ.ne_zero hn)), ← map_inv₀,
    mul_comm] at heig
  -- A power fixing the nonzero resolvent has eigenvalue one, so its exponent is a multiple
  -- of the order of σ.
  rw [← fixingSubgroup_eq_bot_iff, fixingSubgroup_adjoin_simple, eq_bot_iff]
  intro τ hτ
  obtain ⟨k, rfl⟩ := (orderOf_pos_iff.mp (Nat.pos_of_ne_zero hn)).mem_powers_iff_mem_zpowers.mpr
    (hgen τ)
  rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at hτ
  rw [σ.pow_apply_eq_mul_pow (σ.commutes ζ⁻¹) heig, mul_eq_left₀ hy] at hτ
  rw [← map_pow, map_eq_one_iff _ (algebraMap F E).injective] at hτ
  exact Subgroup.mem_bot.mpr (orderOf_dvd_iff_pow_eq_one.mp (hζ.inv.dvd_of_pow_eq_one k hτ))

end AlgEquiv
