/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Charpoly
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations
import TauCeti.Analysis.Normed.Ring.CompactMonoid
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul

/-!
# Characteristic polynomials and approximation under character twists

Twisting a continuous representation `ρ : ContinuousRep Γ A M` on a finite free module `M` by a
continuous character `χ : Γ →ₜ* Aˣ` scales the roots of `(ρ g).charpoly` by `χ g`
(`TauCeti.ContinuousRep.charpoly_twist_apply`). Hence for any `Q : A[X]` with
`Q.natDegree = Module.finrank A M`, the `i`-th coefficient of
`(ρ.twist χ g).charpoly - Q.scaleRoots (χ g : A)` is `((ρ g).charpoly - Q).coeff i` multiplied by
`(χ g : A) ^ (Module.finrank A M - i)`. Over a seminormed commutative ring with `‖1‖ = 1`, this
preserves coefficient-wise norm bounds whenever `‖(χ g : A)‖ ≤ 1`, preserves exact norms when
`‖(χ g : A)‖ = 1` and the norm is multiplicative (in particular on any compact monoid `Γ`), and
transfers fiberwise characteristic-polynomial approximation along any filter `l : Filter D`.

## Main results

* `TauCeti.ContinuousRep.charpoly_twist_apply`: `(ρ.twist χ g).charpoly` equals
  `(ρ g).charpoly.scaleRoots (χ g : A)`.
* `TauCeti.ContinuousRep.coeff_charpoly_twist_sub_scaleRoots`: coefficient identity for
  `(ρ.twist χ g).charpoly - Q.scaleRoots (χ g : A)` when `Q.natDegree = Module.finrank A M`.
* `TauCeti.ContinuousRep.norm_coeff_charpoly_twist_sub_scaleRoots_le` and
  `TauCeti.ContinuousRep.norm_coeff_charpoly_twist_sub_scaleRoots_eq`: coefficient-wise norm bound
  (for `‖(χ g : A)‖ ≤ 1`) and exact norm preservation (for `‖(χ g : A)‖ = 1` with multiplicative
  norm).
* `TauCeti.ContinuousRep.eventually_norm_coeff_charpoly_twist_sub_le` and
  `TauCeti.ContinuousRep.eventually_norm_coeff_charpoly_twist_sub_le_of_compactSpace`: transfer of
  fiberwise characteristic-polynomial approximation along any filter under character twists.

## Provenance

Adapted and generalized (from `GL`-valued `p`-adic Galois representations along `mostFrobenii` to
basis-independent `ContinuousRep` over arbitrary seminormed commutative rings and filters) from
`New.GaloisRep.Attached.twistByChar_of_scaleRoots_eq` in `src/Lib/GaloisRep/Main/AllRanks.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean at commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter Polynomial

namespace TauCeti.ContinuousRep

section Algebraic

variable {Γ A M : Type*} [Monoid Γ] [TopologicalSpace Γ] [CommRing A] [TopologicalSpace A]
  [AddCommGroup M] [Module A M] [TopologicalSpace M] [ContinuousSMul A M]
  [Module.Free A M] [Module.Finite A M]

/-- **Characteristic polynomial of a twisted continuous representation.** Twisting `ρ` by a
continuous character `χ : Γ →ₜ* Aˣ` scales the roots of `(ρ g).charpoly` by `χ g`. -/
@[simp]
theorem charpoly_twist_apply (ρ : ContinuousRep Γ A M) (χ : Γ →ₜ* Aˣ) (g : Γ) :
    (ρ.twist χ g).charpoly = (ρ g).charpoly.scaleRoots (χ g : A) := by
  by_cases hA : Subsingleton A
  · exact Subsingleton.elim _ _
  have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
  rw [twist_apply_eq_smul, LinearMap.charpoly_units_smul]
  ext i
  have hcomp : ((ρ g).charpoly.comp (C (((χ g)⁻¹ : Aˣ) : A) * X)).coeff i =
      (ρ g).charpoly.coeff i * (((χ g)⁻¹ : Aˣ) : A) ^ i := by
    simp +contextual [Polynomial.comp_eq_sum_left, Polynomial.sum_def, mul_pow,
      ← Polynomial.C_pow, -map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Polynomial.coeff_C_mul, hcomp, Polynomial.coeff_scaleRoots, LinearMap.charpoly_natDegree]
  by_cases hi : i ≤ Module.finrank A M
  · have hpow : (χ g : A) ^ Module.finrank A M * (((χ g)⁻¹ : Aˣ) : A) ^ i =
        (χ g : A) ^ (Module.finrank A M - i) := by
      nth_rw 1 [← Nat.sub_add_cancel hi]
      rw [pow_add, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
    rw [← mul_assoc, mul_comm ((χ g : A) ^ _), mul_assoc, hpow]
  · have hzero : (ρ g).charpoly.coeff i = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (LinearMap.charpoly_natDegree (ρ g) ▸ Nat.lt_of_not_ge hi)
    simp [hzero]

/-- For a polynomial `Q : A[X]` of degree `Module.finrank A M`, the `i`-th coefficient of
`(ρ.twist χ g).charpoly - Q.scaleRoots (χ g : A)` is `((ρ g).charpoly - Q).coeff i` multiplied by
`(χ g : A) ^ (Module.finrank A M - i)`. -/
theorem coeff_charpoly_twist_sub_scaleRoots (ρ : ContinuousRep Γ A M) (χ : Γ →ₜ* Aˣ) (g : Γ)
    {Q : A[X]} (hQ : Q.natDegree = Module.finrank A M) (i : ℕ) :
    ((ρ.twist χ g).charpoly - Q.scaleRoots (χ g : A)).coeff i =
      ((ρ g).charpoly - Q).coeff i * (χ g : A) ^ (Module.finrank A M - i) := by
  by_cases hA : Subsingleton A
  · exact Subsingleton.elim _ _
  have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
  rw [charpoly_twist_apply, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_scaleRoots,
    Polynomial.coeff_scaleRoots, LinearMap.charpoly_natDegree, hQ, sub_mul]

end Algebraic

section Normed

variable {Γ A M : Type*} [Monoid Γ] [TopologicalSpace Γ] [SeminormedCommRing A] [NormOneClass A]
  [AddCommGroup M] [Module A M] [TopologicalSpace M] [ContinuousSMul A M]
  [Module.Free A M] [Module.Finite A M]

/-- If `‖(χ g : A)‖ ≤ 1` and `Q.natDegree = Module.finrank A M`, twisting `ρ` by `χ` does not
increase the norm of any coefficient of `(ρ g).charpoly - Q`. -/
theorem norm_coeff_charpoly_twist_sub_scaleRoots_le (ρ : ContinuousRep Γ A M) (χ : Γ →ₜ* Aˣ)
    {g : Γ} (hχ : ‖(χ g : A)‖ ≤ 1) {Q : A[X]} (hQ : Q.natDegree = Module.finrank A M) (i : ℕ) :
    ‖((ρ.twist χ g).charpoly - Q.scaleRoots (χ g : A)).coeff i‖ ≤
      ‖((ρ g).charpoly - Q).coeff i‖ := by
  rw [coeff_charpoly_twist_sub_scaleRoots ρ χ g hQ i]
  calc
    ‖((ρ g).charpoly - Q).coeff i * (χ g : A) ^ (Module.finrank A M - i)‖
      ≤ ‖((ρ g).charpoly - Q).coeff i‖ * ‖(χ g : A) ^ (Module.finrank A M - i)‖ := norm_mul_le _ _
    _ ≤ ‖((ρ g).charpoly - Q).coeff i‖ * ‖(χ g : A)‖ ^ (Module.finrank A M - i) :=
      mul_le_mul_of_nonneg_left (norm_pow_le _ _) (norm_nonneg _)
    _ ≤ ‖((ρ g).charpoly - Q).coeff i‖ * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hχ) (norm_nonneg _)
    _ = ‖((ρ g).charpoly - Q).coeff i‖ := mul_one _

/-- When the norm on `A` is multiplicative, `‖(χ g : A)‖ = 1`, and
`Q.natDegree = Module.finrank A M`, twisting `ρ` by `χ` preserves the exact norm of every
coefficient of `(ρ g).charpoly - Q`. -/
theorem norm_coeff_charpoly_twist_sub_scaleRoots_eq [NormMulClass A]
    (ρ : ContinuousRep Γ A M) (χ : Γ →ₜ* Aˣ) {g : Γ} (hχ : ‖(χ g : A)‖ = 1)
    {Q : A[X]} (hQ : Q.natDegree = Module.finrank A M) (i : ℕ) :
    ‖((ρ.twist χ g).charpoly - Q.scaleRoots (χ g : A)).coeff i‖ =
      ‖((ρ g).charpoly - Q).coeff i‖ := by
  rw [coeff_charpoly_twist_sub_scaleRoots ρ χ g hQ i, norm_mul, norm_pow, hχ, one_pow, mul_one]

/-- **Transfer of characteristic-polynomial approximation under character twists.** Along any
filter `l : Filter D` and fiber relation `R : D → Γ → Prop`, if `(ρ x).charpoly` is approximated
within `η` by `Q y` whenever `R y x`, and eventually `χ x = z y` on the fiber with `‖z y‖ ≤ 1`,
`(Q y).natDegree = Module.finrank A M`, and `(Q y).scaleRoots (z y) = P y`, then
`(ρ.twist χ x).charpoly` is approximated within `η` by `P y`. -/
theorem eventually_norm_coeff_charpoly_twist_sub_le {D : Type*} {l : Filter D}
    (ρ : ContinuousRep Γ A M) (χ : Γ →ₜ* Aˣ) {R : D → Γ → Prop} {Q P : D → A[X]} {z : D → A}
    {η : ℝ}
    (hρ : ∀ᶠ y in l, ∀ x : Γ, R y x → ∀ i : ℕ, ‖((ρ x).charpoly - Q y).coeff i‖ ≤ η)
    (hscale : ∀ᶠ y in l, (∀ x : Γ, R y x → (χ x : A) = z y) ∧ ‖z y‖ ≤ 1 ∧
      (Q y).natDegree = Module.finrank A M ∧ (Q y).scaleRoots (z y) = P y) :
    ∀ᶠ y in l, ∀ x : Γ, R y x → ∀ i : ℕ, ‖((ρ.twist χ x).charpoly - P y).coeff i‖ ≤ η := by
  filter_upwards [hρ, hscale] with y hy ⟨hχz, hz_norm, hQ_deg, hQP⟩ x hRx i
  rw [← hQP, ← hχz x hRx]
  exact (norm_coeff_charpoly_twist_sub_scaleRoots_le ρ χ (hχz x hRx ▸ hz_norm) hQ_deg i).trans
    (hy x hRx i)

/-- **Compact-monoid transfer of characteristic-polynomial approximation under character twists.**
When `Γ` is compact and the norm on `A` is multiplicative, every continuous character
`χ : Γ →ₜ* Aˣ` automatically takes values of norm `1`, so fiberwise characteristic-polynomial
approximation transfers to `ρ.twist χ` with no separate norm hypothesis on `z`. -/
theorem eventually_norm_coeff_charpoly_twist_sub_le_of_compactSpace {D : Type*} {l : Filter D}
    [CompactSpace Γ] [NormMulClass A]
    (ρ : ContinuousRep Γ A M) (χ : Γ →ₜ* Aˣ) {R : D → Γ → Prop} {Q P : D → A[X]} {z : D → A}
    {η : ℝ}
    (hρ : ∀ᶠ y in l, ∀ x : Γ, R y x → ∀ i : ℕ, ‖((ρ x).charpoly - Q y).coeff i‖ ≤ η)
    (hscale : ∀ᶠ y in l, (∀ x : Γ, R y x → (χ x : A) = z y) ∧
      (Q y).natDegree = Module.finrank A M ∧ (Q y).scaleRoots (z y) = P y) :
    ∀ᶠ y in l, ∀ x : Γ, R y x → ∀ i : ℕ, ‖((ρ.twist χ x).charpoly - P y).coeff i‖ ≤ η := by
  filter_upwards [hρ, hscale] with y hy ⟨hχz, hQ_deg, hQP⟩ x hRx i
  rw [← hQP, ← hχz x hRx,
    norm_coeff_charpoly_twist_sub_scaleRoots_eq ρ χ (χ.norm_apply_eq_one_of_compactSpace x)
      hQ_deg i]
  exact hy x hRx i

end Normed

end TauCeti.ContinuousRep
