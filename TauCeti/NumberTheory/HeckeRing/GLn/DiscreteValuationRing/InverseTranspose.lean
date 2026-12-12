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
import TauCeti.RepresentationTheory.HeckeOperator.Pullback

/-!
# Inverse-transpose duality for minuscule double cosets and Hecke operators of `GL_n`

Let `R` be a commutative ring with an algebra map to a field `K`, let `K₀ = integralGL R K (Fin n)`,
and let `η_j = diag(π^{(j)}, 1^{(n - j)})` (`HeckeRing.GLn.minusculeDiag`) for `π ∈ Kˣ` and `j : ℕ`.
The inverse-transpose automorphism `θ(g) = (g⁻¹)ᵀ` (`Matrix.GeneralLinearGroup.inverseTranspose`)
preserves `K₀` and inverts diagonal matrices, so `g ↦ η_n · θ(g)` swaps `K₀ η_j K₀` and
`K₀ η_{n - j} K₀`; since the transpose is `g ↦ θ(g⁻¹)`, it preserves `K₀ η_j K₀`
(`HeckeRing.GLn.transpose_mem_doubleCoset_minusculeDiag_iff`, in
`TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule`).

More generally, if `g ↦ c⁻¹ · θ(g)` pulls a right-`K₀`-stable set `S'` back to `S`, then on any
representation `ρ` of `GL_n(K)` and `K₀`-invariant vector `v`, the `S`-indicator Hecke operator for
`ρ ∘ θ` equals `ρ c` composed with the `S'`-indicator Hecke operator for `ρ`; the minuscule duality
`[K₀ η_j K₀]` for `ρ ∘ θ` equaling `ρ(η_n⁻¹) ∘ [K₀ η_{n - j} K₀]` is the special case
`S = K₀ η_j K₀`, `S' = K₀ η_{n - j} K₀`, and `c = η_n⁻¹`.

## Main results

* `HeckeRing.GLn.minusculeDiag_self_mul_inverseTranspose_mem_doubleCoset_iff`: action of
  `g ↦ η_n · θ(g)` on minuscule double cosets.
* `HeckeRing.GLn.heckeOperator_comp_inverseTranspose_indicator`: general inverse-transpose duality
  for right-`K₀`-invariant indicator Hecke operators.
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

end MatrixDuality

section RepresentationDuality

variable {R K A W : Type*} [CommRing R] [Field K] [Algebra R K]
  [CommSemiring A] [AddCommMonoid W] [Module A W] {n : ℕ}

/-- **Inverse-transpose duality for right-`GL_n(R)`-invariant indicator Hecke operators.**
If `S'` is stable under right multiplication by `integralGL R K (Fin n)` and
`g ↦ c⁻¹ * (g⁻¹)ᵀ` pulls `S'` back to `S`, then on any `GL_n(R)`-invariant vector `v`, the Hecke
operator of `S.indicator 1` for `ρ ∘ θ` equals `ρ c` applied to the Hecke operator of
`S'.indicator 1` for `ρ`. -/
theorem heckeOperator_comp_inverseTranspose_indicator
    (ρ : Representation A (GL (Fin n) K) W) {S S' : Set (GL (Fin n) K)}
    (hS'_right : ∀ g, ∀ k ∈ integralGL R K (Fin n), g * k ∈ S' ↔ g ∈ S')
    (c : GL (Fin n) K)
    (hS : ∀ g : GL (Fin n) K, c⁻¹ * GeneralLinearGroup.inverseTranspose g ∈ S' ↔ g ∈ S)
    {v : W}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    Representation.heckeOperator (ρ.comp GeneralLinearGroup.inverseTranspose.toMonoidHom)
        (integralGL R K (Fin n)) (S.indicator 1) v =
      ρ c (ρ.heckeOperator (integralGL R K (Fin n)) (S'.indicator 1) v) := by
  classical
  have hcomap : (integralGL R K (Fin n)).comap GeneralLinearGroup.inverseTranspose.toMonoidHom =
      integralGL R K (Fin n) := by
    ext g; exact inverseTranspose_mem_integralGL_iff
  have hfun : (fun g : GL (Fin n) K ↦
      S'.indicator (1 : GL (Fin n) K → A)
        (c⁻¹ * GeneralLinearGroup.inverseTranspose.toMonoidHom g)) =
      S.indicator 1 := by
    ext g
    simp [Set.indicator_apply, hS g]
  have h := Representation.heckeOperator_comp_apply_inv_mul (ρ := ρ) (K := integralGL R K (Fin n))
    (f := S'.indicator (1 : GL (Fin n) K → A))
    GeneralLinearGroup.inverseTranspose.toMonoidHom
    (QuotientGroup.mk_surjective.comp GeneralLinearGroup.inverseTranspose.surjective)
    (fun g k hk ↦ by simp [Set.indicator_apply, hS'_right g k hk]) hv c
  rwa [hcomap, hfun] at h

/-- **Duality of minuscule Hecke operators on representations.** On any `GL_n(R)`-invariant vector
`v`, `[K₀ η_j K₀]` for `ρ ∘ θ` equals `ρ(η_n⁻¹)` applied to `[K₀ η_{n - j} K₀]` for `ρ`. -/
theorem doubleCosetOperator_comp_inverseTranspose_minusculeDiag
    (ρ : Representation A (GL (Fin n) K) W) (π : Kˣ) (j : ℕ) {v : W}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    Representation.doubleCosetOperator (ρ.comp GeneralLinearGroup.inverseTranspose.toMonoidHom)
        (integralGL R K (Fin n)) (minusculeDiag π n j) v =
      ρ (minusculeDiag π n n)⁻¹
        (ρ.doubleCosetOperator (integralGL R K (Fin n)) (minusculeDiag π n (n - j)) v) := by
  rw [Representation.doubleCosetOperator_def, Representation.doubleCosetOperator_def]
  exact heckeOperator_comp_inverseTranspose_indicator ρ
    (fun _ _ hk ↦ DoubleCoset.mul_mem_doubleCoset_iff_right hk) (minusculeDiag π n n)⁻¹
    (fun g ↦ by
      rw [inv_inv]
      exact minusculeDiag_self_mul_inverseTranspose_mem_doubleCoset_iff (R := R) π j g) hv

end RepresentationDuality

end HeckeRing.GLn
