/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TermCongr

/-!
# Algebra automorphisms acting on an element by `x ↦ ζ x^{± 1}`

Let `F` be a `k`-algebra, `x ∈ F` and `m` a natural number. The `k`-algebra automorphisms of `F`
sending `x` to `ζ x` or to `ζ / x` (that is, `σ x * x = ζ`) for an `m`-th root of unity `ζ` of `k`
form a subgroup of `F ≃ₐ[k] F`. When `m ≠ 0` and `x` generates a rational function field `k(x)`
inside `F`, these automorphisms act on it through the dihedral group of the linear fractional
transformations `x ↦ ζ x` and `x ↦ ζ / x`; the subgroup itself need not be dihedral. It is used
for the automorphisms of `y² = x²ⁿ - 1` in
`TauCeti/FieldTheory/FunctionField/Automorphism/XPowSubOne.lean`.

## Main definitions

* `TauCeti.algEquivSubgroupDihedralOn`: the `k`-automorphisms acting on `x` by `x ↦ ζ x` or
  `x ↦ ζ / x` for an `m`-th root of unity `ζ`.

## Main results

* `TauCeti.mem_algEquivSubgroupDihedralOn_iff`: the membership criterion.
-/

public section

namespace TauCeti

variable (k : Type*) {F : Type*} [CommSemiring k] [CommSemiring F] [Algebra k F]

/-- The predicate defining `TauCeti.algEquivSubgroupDihedralOn`: `σ x = ζ x` or `σ x * x = ζ` for
an `m`-th root of unity `ζ`. -/
private def IsDihedralOn (x : F) (m : ℕ) (σ : F ≃ₐ[k] F) : Prop :=
  ∃ ζ ∈ rootsOfUnity m k, σ x = algebraMap k F (ζ : k) * x ∨ σ x * x = algebraMap k F (ζ : k)

private theorem IsDihedralOn.mul {x : F} {m : ℕ} {σ τ : F ≃ₐ[k] F} (hσ : IsDihedralOn k x m σ)
    (hτ : IsDihedralOn k x m τ) : IsDihedralOn k x m (σ * τ) := by
  obtain ⟨ζ, hζ, hσ | hσ⟩ := hσ <;> obtain ⟨ζ', hζ', hτ | hτ⟩ := hτ
  · -- `x ↦ ζ' x ↦ ζ ζ' x`
    refine ⟨ζ * ζ', mul_mem hζ hζ', Or.inl ?_⟩
    simp only [AlgEquiv.mul_apply, hτ, map_mul, AlgEquiv.commutes, hσ, Units.val_mul]
    ring
  · -- `x ↦ ζ' / x ↦ ζ' / (ζ x)`
    refine ⟨ζ⁻¹ * ζ', mul_mem (inv_mem hζ) hζ', Or.inr ?_⟩
    have h := congr(σ $hτ)
    rw [map_mul, AlgEquiv.commutes, hσ] at h
    calc σ (τ x) * x
        = algebraMap k F ((ζ⁻¹ : kˣ) : k) * algebraMap k F (ζ : k) * (σ (τ x) * x) := by
          rw [map_mul_eq_one (algebraMap k F) ζ.inv_mul, one_mul]
      _ = algebraMap k F ((ζ⁻¹ : kˣ) : k) * (σ (τ x) * (algebraMap k F (ζ : k) * x)) := by ring
      _ = _ := by rw [h, Units.val_mul, map_mul]
  · -- `x ↦ ζ' x ↦ ζ' ζ / x`
    refine ⟨ζ' * ζ, mul_mem hζ' hζ, Or.inr ?_⟩
    simp only [AlgEquiv.mul_apply, hτ, map_mul, AlgEquiv.commutes, mul_assoc, hσ, Units.val_mul]
  · -- `x ↦ ζ' / x ↦ ζ' x / ζ`
    refine ⟨ζ⁻¹ * ζ', mul_mem (inv_mem hζ) hζ', Or.inl ?_⟩
    have h := congr(σ $hτ)
    rw [map_mul, AlgEquiv.commutes] at h
    calc σ (τ x)
        = algebraMap k F ((ζ⁻¹ : kˣ) : k) * algebraMap k F (ζ : k) * σ (τ x) := by
          rw [map_mul_eq_one (algebraMap k F) ζ.inv_mul, one_mul]
      _ = algebraMap k F ((ζ⁻¹ : kˣ) : k) * (σ (τ x) * σ x) * x := by rw [← hσ]; ring
      _ = _ := by rw [h, Units.val_mul, map_mul]

private theorem IsDihedralOn.inv {x : F} {m : ℕ} {σ : F ≃ₐ[k] F} (hσ : IsDihedralOn k x m σ) :
    IsDihedralOn k x m σ⁻¹ := by
  obtain ⟨ζ, hζ, hσ | hσ⟩ := hσ
  · -- `x = σ⁻¹ (ζ x) = ζ σ⁻¹ x`
    refine ⟨ζ⁻¹, inv_mem hζ, Or.inl ?_⟩
    have h := congr(σ⁻¹ $hσ)
    rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply, map_mul, AlgEquiv.commutes] at h
    calc σ⁻¹ x
        = algebraMap k F ((ζ⁻¹ : kˣ) : k) * algebraMap k F (ζ : k) * σ.symm x := by
          rw [map_mul_eq_one (algebraMap k F) ζ.inv_mul, one_mul, AlgEquiv.aut_inv]
      _ = _ := by rw [mul_assoc, ← h]
  · -- `ζ = σ⁻¹ (σ x * x) = x * σ⁻¹ x`
    refine ⟨ζ, hζ, Or.inr ?_⟩
    have h := congr(σ⁻¹ $hσ)
    rw [AlgEquiv.aut_inv, map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.commutes] at h
    rw [AlgEquiv.aut_inv, mul_comm, h]

/-- The `k`-automorphisms `σ` of `F` acting on `x` by `x ↦ ζ x` or `x ↦ ζ / x` (that is,
`σ x * x = ζ`) for an `m`-th root of unity `ζ` of `k`. When `m ≠ 0` and `F` contains the rational
function field `k(x)`, they act on it through the dihedral group of the linear fractional
transformations `x ↦ ζ x` and `x ↦ ζ / x`. For `m = 0` every unit `ζ` of `k` is allowed, and the
group of these transformations is the generalized dihedral group of `kˣ`. -/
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

end TauCeti
