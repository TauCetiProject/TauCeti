/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion
public import TauCeti.RepresentationTheory.HeckeOperator

import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing

/-!
# Inverse-transpose duality for minuscule double cosets and Hecke operators of `GL_n`

Let `R` be a commutative ring with an algebra map to a field `K`, let `K₀ = integralGL R K (Fin n)`,
and let `η_j = diag(π^{(j)}, 1^{(n - j)})` (`HeckeRing.GLn.minusculeDiag`) for `π ∈ Kˣ` and `j ≤ n`.
The inverse-transpose automorphism `θ(g) = (g⁻¹)ᵀ` (`Matrix.GeneralLinearGroup.inverseTranspose`)
preserves `K₀` and inverts diagonal matrices, so `g ↦ η_n · θ(g)` descends to an involution on
`GL_n(K) ⧸ K₀` swapping `K₀ η_j K₀` and `K₀ η_{n - j} K₀`. On any representation `ρ` of `GL_n(K)`
and `K₀`-invariant vector `v`, `[K₀ η_j K₀]` for `ρ ∘ θ` equals `ρ(η_n⁻¹) ∘ [K₀ η_{n - j} K₀]`.

## Main definitions

* `HeckeRing.GLn.inverseTransposeCosetEquiv`: the involution `g K₀ ↦ η_n · θ(g) K₀` on
  `GL_n(K) ⧸ K₀`.

## Main results

* `HeckeRing.GLn.inverseTranspose_minusculeDiag`: `θ(η_j) = η_j⁻¹`.
* `HeckeRing.GLn.minusculeDiag_self_mul_inverseTranspose_mem_doubleCoset_iff`: action of
  `g ↦ η_n · θ(g)` on minuscule double cosets.
* `HeckeRing.GLn.inverseTransposeCosetEquiv_apply_mk`,
  `HeckeRing.GLn.inverseTransposeCosetEquiv_symm`,
  `HeckeRing.GLn.exists_out_inverseTransposeCosetEquiv`,
  `HeckeRing.GLn.out_inverseTransposeCosetEquiv_mem_doubleCoset_iff`,
  `HeckeRing.GLn.doubleCosetOperator_comp_inverseTranspose_minusculeDiag`: coset-evaluation API,
  representative formula, coset-membership duality, and representation-theoretic duality of
  minuscule double coset operators.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), Chapter 3.
* Adapted from `grh-lean` (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026
  Anthropic PBC): `New.mem_partialCosets_invTransposeGL_iff` and `New.partialHecke_dual` (`m = 0`)
  in `src/Lib/LocalGL/Iwahori/HeckeDegrees.lean`, generalized to any commutative ring `R`, field
  `K`, `π : Kˣ`, and representation over a commutative semiring `A`.
-/

public section

open Matrix DoubleCoset TauCeti
open scoped Pointwise

namespace HeckeRing.GLn

section MatrixDuality

variable {K : Type*} [Field K] {n : ℕ}

/-- Inverse transpose acts on the minuscule diagonal matrix `η_j` by inversion. -/
@[simp]
theorem inverseTranspose_minusculeDiag (π : Kˣ) (n j : ℕ) :
    GeneralLinearGroup.inverseTranspose (minusculeDiag π n j) = (minusculeDiag π n j)⁻¹ := by
  rw [minusculeDiag_def, inverseTranspose_diagGL, ← map_inv, Pi.inv_def]

variable {R : Type*} [CommRing R] [Algebra R K]

/-- **Duality of minuscule double cosets.** For `j ≤ n`, `g ↦ η_n · θ(g)` carries `K₀ η_j K₀`
bijectively onto `K₀ η_{n - j} K₀`. -/
theorem minusculeDiag_self_mul_inverseTranspose_mem_doubleCoset_iff (π : Kˣ) {j : ℕ} (hj : j ≤ n)
    (g : GL (Fin n) K) :
    minusculeDiag π n n * GeneralLinearGroup.inverseTranspose g ∈
        doubleCoset (minusculeDiag π n (n - j))
          (integralGL R K (Fin n)) (integralGL R K (Fin n)) ↔
      g ∈ doubleCoset (minusculeDiag π n j)
        (integralGL R K (Fin n)) (integralGL R K (Fin n)) := by
  have hc := Subgroup.mem_center_iff.mp (minusculeDiag_self_mem_center π n)
  rw [← DoubleCoset.doubleCoset_eq_of_mem (minusculeDiag_self_mul_inv_mem_doubleCoset π hj),
    ← inverseTranspose_minusculeDiag π n j]
  have hcentral (x a : GL (Fin n) K) :
      minusculeDiag π n n * x ∈ doubleCoset (minusculeDiag π n n * a)
          (integralGL R K (Fin n)) (integralGL R K (Fin n)) ↔
        x ∈ doubleCoset a (integralGL R K (Fin n)) (integralGL R K (Fin n)) := by
    simp only [mem_doubleCoset]
    refine ⟨?_, ?_⟩
    · rintro ⟨k₁, hk₁, k₂, hk₂, h⟩
      refine ⟨k₁, hk₁, k₂, hk₂, mul_left_cancel (a := minusculeDiag π n n) ?_⟩
      simpa only [← mul_assoc, ← hc k₁] using h
    · rintro ⟨k₁, hk₁, k₂, hk₂, rfl⟩
      exact ⟨k₁, hk₁, k₂, hk₂, by simp only [← mul_assoc, hc k₁]⟩
  rw [hcentral, inverseTranspose_mem_doubleCoset_integralGL_iff]

end MatrixDuality

section RepresentationDuality

variable {R K A W : Type*} [CommRing R] [Field K] [Algebra R K]
  [CommSemiring A] [AddCommMonoid W] [Module A W] {n : ℕ}

variable (R) in
/-- The involution `g K₀ ↦ (η_n · θ(g)) K₀` on `GL_n(K) ⧸ integralGL R K (Fin n)`. -/
def inverseTransposeCosetEquiv (π : Kˣ) (n : ℕ) :
    GL (Fin n) K ⧸ integralGL R K (Fin n) ≃ GL (Fin n) K ⧸ integralGL R K (Fin n) :=
  Function.Involutive.toPerm
    (Quotient.lift (fun g ↦ ((minusculeDiag π n n * GeneralLinearGroup.inverseTranspose g :
        GL (Fin n) K) : GL (Fin n) K ⧸ integralGL R K (Fin n)))
      fun g₁ g₂ h ↦ QuotientGroup.eq.mpr <| by
        have h' : g₁⁻¹ * g₂ ∈ integralGL R K (Fin n) := QuotientGroup.eq.mp (Quotient.sound h)
        have heq : (minusculeDiag π n n * GeneralLinearGroup.inverseTranspose g₁)⁻¹ *
            (minusculeDiag π n n * GeneralLinearGroup.inverseTranspose g₂) =
            GeneralLinearGroup.inverseTranspose (g₁⁻¹ * g₂) := by rw [map_mul, map_inv]; group
        rw [heq]; exact inverseTranspose_mem_integralGL_iff.mpr h')
    (Quotient.ind fun g ↦ QuotientGroup.eq.mpr <| by
      simp only [map_mul, inverseTranspose_minusculeDiag,
        GeneralLinearGroup.inverseTranspose_inverseTranspose, ← mul_assoc, mul_inv_cancel, one_mul,
        inv_mul_cancel, one_mem])

variable (R) in
/-- Value of `inverseTransposeCosetEquiv` on a coset `g K₀`. -/
@[simp]
theorem inverseTransposeCosetEquiv_apply_mk (π : Kˣ) (n : ℕ) (g : GL (Fin n) K) :
    inverseTransposeCosetEquiv R π n (g : GL (Fin n) K ⧸ integralGL R K (Fin n)) =
      ((minusculeDiag π n n * GeneralLinearGroup.inverseTranspose g : GL (Fin n) K) :
        GL (Fin n) K ⧸ integralGL R K (Fin n)) :=
  by
    -- `Function.Involutive.toPerm` and `Quotient.lift` compute definitionally on `Quotient.mk`.
    rfl

variable (R) in
/-- `inverseTransposeCosetEquiv` is its own inverse. -/
@[simp]
theorem inverseTransposeCosetEquiv_symm (π : Kˣ) (n : ℕ) :
    (inverseTransposeCosetEquiv R π n).symm = inverseTransposeCosetEquiv R π n :=
  Function.Involutive.toPerm_symm _

/-- Representative formula for `inverseTransposeCosetEquiv`: `(e q).out = η_n · θ(q.out) · k` for
some `k ∈ integralGL R K (Fin n)`. -/
theorem exists_out_inverseTransposeCosetEquiv (π : Kˣ)
    (q : GL (Fin n) K ⧸ integralGL R K (Fin n)) :
    ∃ k ∈ integralGL R K (Fin n), (inverseTransposeCosetEquiv R π n q).out =
      minusculeDiag π n n * GeneralLinearGroup.inverseTranspose q.out * k := by
  have hrel : ((minusculeDiag π n n * GeneralLinearGroup.inverseTranspose q.out : GL (Fin n) K) :
      GL (Fin n) K ⧸ integralGL R K (Fin n)) = inverseTransposeCosetEquiv R π n q := by
    rw [← inverseTransposeCosetEquiv_apply_mk, QuotientGroup.out_eq']
  exact ⟨_, QuotientGroup.eq.mp (hrel.trans (QuotientGroup.out_eq' _).symm), by group⟩

/-- `inverseTransposeCosetEquiv` swaps membership in the minuscule double cosets of `η_j` and
`η_{n - j}` on chosen coset representatives. -/
theorem out_inverseTransposeCosetEquiv_mem_doubleCoset_iff (π : Kˣ) {j : ℕ} (hj : j ≤ n)
    (q : GL (Fin n) K ⧸ integralGL R K (Fin n)) :
    (inverseTransposeCosetEquiv R π n q).out ∈
        doubleCoset (minusculeDiag π n (n - j))
          (integralGL R K (Fin n)) (integralGL R K (Fin n)) ↔
      q.out ∈ doubleCoset (minusculeDiag π n j)
        (integralGL R K (Fin n)) (integralGL R K (Fin n)) := by
  obtain ⟨k, hk, hout⟩ := exists_out_inverseTransposeCosetEquiv (R := R) π q
  rw [hout, DoubleCoset.mul_mem_doubleCoset_iff_right hk,
    minusculeDiag_self_mul_inverseTranspose_mem_doubleCoset_iff (R := R) π hj]

/-- **Duality of minuscule Hecke operators on representations.** On any `GL_n(R)`-invariant vector
`v`, `[K₀ η_j K₀]` for `ρ ∘ θ` equals `ρ(η_n⁻¹)` applied to `[K₀ η_{n - j} K₀]` for `ρ`. -/
theorem doubleCosetOperator_comp_inverseTranspose_minusculeDiag
    (ρ : Representation A (GL (Fin n) K) W) (π : Kˣ) {j : ℕ} (hj : j ≤ n) {v : W}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    Representation.doubleCosetOperator (ρ.comp GeneralLinearGroup.inverseTranspose.toMonoidHom)
        (integralGL R K (Fin n)) (minusculeDiag π n j) v =
      ρ (minusculeDiag π n n)⁻¹
        (ρ.doubleCosetOperator (integralGL R K (Fin n)) (minusculeDiag π n (n - j)) v) := by
  rw [Representation.doubleCosetOperator_def, Representation.doubleCosetOperator_def]
  exact Representation.heckeOperator_comp_apply_eq_of_equiv (inverseTransposeCosetEquiv R π n)
    (fun q ↦ by
      by_cases hq : q.out ∈ doubleCoset (minusculeDiag π n j)
          (integralGL R K (Fin n)) (integralGL R K (Fin n))
      · rw [Set.indicator_of_mem
            ((out_inverseTransposeCosetEquiv_mem_doubleCoset_iff (R := R) π hj q).mpr hq),
          Set.indicator_of_mem hq, Pi.one_apply, Pi.one_apply]
      · rw [Set.indicator_of_notMem
            (mt (out_inverseTransposeCosetEquiv_mem_doubleCoset_iff (R := R) π hj q).mp hq),
          Set.indicator_of_notMem hq])
    (exists_out_inverseTransposeCosetEquiv (R := R) π) hv

end RepresentationDuality

end HeckeRing.GLn
