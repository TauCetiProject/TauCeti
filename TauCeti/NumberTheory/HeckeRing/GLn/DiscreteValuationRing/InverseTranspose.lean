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
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
import TauCeti.RepresentationTheory.HeckeOperator.Pullback

/-!
# Inverse-transpose duality for minuscule double cosets and Hecke operators of `GL_n`

Let `R` be a commutative ring with an algebra map to a field `K`, let `K₀ = integralGL R K (Fin n)`,
and let `η_j = diag(π^{(j)}, 1^{(n - j)})` (`HeckeRing.GLn.minusculeDiag`) for `π ∈ Kˣ` and `j : ℕ`.
The inverse-transpose automorphism `θ(g) = (g⁻¹)ᵀ` (`Matrix.GeneralLinearGroup.inverseTranspose`)
preserves `K₀` and inverts diagonal matrices, so `g ↦ η_n · θ(g)` swaps `K₀ η_j K₀` and
`K₀ η_{n - j} K₀`. Since the transpose is `g ↦ θ(g⁻¹)`, it preserves `K₀ η_j K₀` and swaps left
and right cosets of `K₀`. On any representation `ρ` of `GL_n(K)` and `K₀`-invariant vector `v`,
`[K₀ η_j K₀]` for `ρ ∘ θ` equals `ρ(η_n⁻¹) ∘ [K₀ η_{n - j} K₀]`.

## Main results

* `HeckeRing.GLn.minusculeDiag_self_mul_inverseTranspose_mem_doubleCoset_iff`: action of
  `g ↦ η_n · θ(g)` on minuscule double cosets.
* `HeckeRing.GLn.transpose_mem_doubleCoset_minusculeDiag_iff`: transposition preserves
  `K₀ η_j K₀`.
* `HeckeRing.GLn.transpose_inv_mul_transpose_mem_integralGL_iff`: transposition swaps left and
  right cosets of `GL_ι(R)`, `gᵀ K₀ = hᵀ K₀` exactly when `K₀ g = K₀ h`.
* `HeckeRing.GLn.doubleCosetOperator_comp_inverseTranspose_minusculeDiag`: representation-theoretic
  duality of minuscule double coset operators under inverse transpose.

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
variable {R : Type*} [CommRing R] [Algebra R K]

/-- **Duality of minuscule double cosets.** `g ↦ η_n · θ(g)` carries `K₀ η_j K₀` bijectively onto
`K₀ η_{n - j} K₀`. -/
theorem minusculeDiag_self_mul_inverseTranspose_mem_doubleCoset_iff (π : Kˣ) (j : ℕ)
    (g : GL (Fin n) K) :
    minusculeDiag π n n * GeneralLinearGroup.inverseTranspose g ∈
        doubleCoset (minusculeDiag π n (n - j))
          (integralGL R K (Fin n)) (integralGL R K (Fin n)) ↔
      g ∈ doubleCoset (minusculeDiag π n j)
        (integralGL R K (Fin n)) (integralGL R K (Fin n)) := by
  have hsub : n - min j n = n - j := by omega
  rw [← minusculeDiag_min π n j, ← hsub,
    ← DoubleCoset.doubleCoset_eq_of_mem
      (minusculeDiag_self_mul_inv_mem_doubleCoset π (min_le_right j n)),
    ← inverseTranspose_minusculeDiag π n (min j n),
    DoubleCoset.mul_mem_doubleCoset_mul_iff_of_mem_center (minusculeDiag_self_mem_center π n),
    inverseTranspose_mem_doubleCoset_integralGL_iff]

/-- **Transposition preserves `K₀ η_j K₀`.** -/
theorem transpose_mem_doubleCoset_minusculeDiag_iff (π : Kˣ) (j : ℕ) (g : GL (Fin n) K) :
    (GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop ∈
        doubleCoset (minusculeDiag π n j) (integralGL R K (Fin n)) (integralGL R K (Fin n)) ↔
      g ∈ doubleCoset (minusculeDiag π n j) (integralGL R K (Fin n)) (integralGL R K (Fin n)) := by
  -- `gᵀ = θ(g⁻¹)` for the inverse transpose `θ`, which sends `η_j⁻¹` to `η_j`
  have hη : minusculeDiag π n j = GeneralLinearGroup.inverseTranspose (minusculeDiag π n j)⁻¹ := by
    rw [map_inv, inverseTranspose_minusculeDiag, inv_inv]
  conv_lhs => rw [hη]
  rw [GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv,
    inverseTranspose_mem_doubleCoset_integralGL_iff, inv_mem_doubleCoset_inv_iff]

/-- **Transposition swaps left and right cosets of `GL_ι(R)`**: `gᵀ K₀ = hᵀ K₀` exactly when
`K₀ g = K₀ h`. -/
theorem transpose_inv_mul_transpose_mem_integralGL_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g h : GL ι K) :
    ((GeneralLinearGroup.transposeMulEquiv ι g).unop)⁻¹ *
        (GeneralLinearGroup.transposeMulEquiv ι h).unop ∈ integralGL R K ι ↔
      h * g⁻¹ ∈ integralGL R K ι := by
  simp only [GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv, ← map_inv,
    ← map_mul, inverseTranspose_mem_integralGL_iff, ← inv_mem_iff (x := h * g⁻¹),
    _root_.mul_inv_rev, inv_inv]

end MatrixDuality

section RepresentationDuality

variable {R K A W : Type*} [CommRing R] [Field K] [Algebra R K]
  [CommSemiring A] [AddCommMonoid W] [Module A W] {n : ℕ}

/-- **Duality of minuscule Hecke operators on representations.** On any `GL_n(R)`-invariant vector
`v`, `[K₀ η_j K₀]` for `ρ ∘ θ` equals `ρ(η_n⁻¹)` applied to `[K₀ η_{n - j} K₀]` for `ρ`. -/
theorem doubleCosetOperator_comp_inverseTranspose_minusculeDiag
    (ρ : Representation A (GL (Fin n) K) W) (π : Kˣ) (j : ℕ) {v : W}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    Representation.doubleCosetOperator (ρ.comp GeneralLinearGroup.inverseTranspose.toMonoidHom)
        (integralGL R K (Fin n)) (minusculeDiag π n j) v =
      ρ (minusculeDiag π n n)⁻¹
        (ρ.doubleCosetOperator (integralGL R K (Fin n)) (minusculeDiag π n (n - j)) v) := by
  classical
  have hcomap : (integralGL R K (Fin n)).comap GeneralLinearGroup.inverseTranspose.toMonoidHom =
      integralGL R K (Fin n) := by
    ext g; exact inverseTranspose_mem_integralGL_iff
  have hfun : (fun g : GL (Fin n) K ↦
      (doubleCoset (minusculeDiag π n (n - j))
          (integralGL R K (Fin n)) (integralGL R K (Fin n))).indicator (1 : GL (Fin n) K → A)
        ((minusculeDiag π n n)⁻¹⁻¹ * GeneralLinearGroup.inverseTranspose.toMonoidHom g)) =
      (doubleCoset (minusculeDiag π n j)
          (integralGL R K (Fin n)) (integralGL R K (Fin n))).indicator 1 := by
    ext g
    rw [inv_inv, MulEquiv.coe_toMonoidHom, Set.indicator_apply, Set.indicator_apply,
      Pi.one_apply, Pi.one_apply]
    simp only [minusculeDiag_self_mul_inverseTranspose_mem_doubleCoset_iff (R := R) π j g]
  rw [Representation.doubleCosetOperator_def, Representation.doubleCosetOperator_def]
  have h := Representation.heckeOperator_comp_apply_inv_mul (ρ := ρ) (K := integralGL R K (Fin n))
    (f := (doubleCoset (minusculeDiag π n (n - j))
      (integralGL R K (Fin n)) (integralGL R K (Fin n))).indicator (1 : GL (Fin n) K → A))
    GeneralLinearGroup.inverseTranspose.toMonoidHom
    (QuotientGroup.mk_surjective.comp GeneralLinearGroup.inverseTranspose.surjective)
    (fun g k hk ↦ by
      rw [Set.indicator_apply, Set.indicator_apply, Pi.one_apply, Pi.one_apply]
      simp only [DoubleCoset.mul_mem_doubleCoset_iff_right hk])
    hv (minusculeDiag π n n)⁻¹
  rwa [hcomap, hfun] at h

end RepresentationDuality

end HeckeRing.GLn
