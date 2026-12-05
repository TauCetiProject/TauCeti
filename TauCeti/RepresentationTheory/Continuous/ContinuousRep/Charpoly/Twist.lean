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
import TauCeti.Analysis.Normed.Algebra.ScaleRoots
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Ring.CompactMonoid
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul

/-!
# Characteristic polynomials and approximation under character twists

Twisting a continuous representation `ρ : ContinuousRep Γ A M` on a finite free module `M` by a
continuous character `χ : Γ →ₜ* Aˣ` scales the roots of `(ρ g).charpoly` by `χ g`
(`TauCeti.ContinuousRep.charpoly_twist_apply`). Combined with the general root-scaling difference
bounds (`Polynomial.norm_coeff_scaleRoots_sub_scaleRoots_le` and
`Polynomial.norm_coeff_scaleRoots_sub_scaleRoots_eq`), this transfers fiberwise
characteristic-polynomial approximation along any filter `l : Filter D` over any seminormed
commutative ring whenever `‖(χ g : A)‖ ≤ 1`, and unconditionally when `Γ` is a compact monoid and
the norm is multiplicative.

## Main results

* `TauCeti.ContinuousRep.charpoly_twist_apply`: `(ρ.twist χ g).charpoly` equals
  `(ρ g).charpoly.scaleRoots (χ g : A)`.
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
  rw [twist_apply_eq_smul, LinearMap.charpoly_smul_eq_scaleRoots]

end Algebraic

section Normed

variable {Γ A M : Type*} [Monoid Γ] [TopologicalSpace Γ] [SeminormedCommRing A]
  [AddCommGroup M] [Module A M] [TopologicalSpace M] [ContinuousSMul A M]
  [Module.Free A M] [Module.Finite A M]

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
  by_cases hA : Nontrivial A
  · rw [← hQP, ← hχz x hRx, charpoly_twist_apply]
    exact (Polynomial.norm_coeff_scaleRoots_sub_scaleRoots_le (LinearMap.charpoly_natDegree _)
      hQ_deg (hχz x hRx ▸ hz_norm) i).trans (hy x hRx i)
  · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hA
    rw [Subsingleton.elim (((ρ.twist χ x).charpoly - P y).coeff i)
      (((ρ x).charpoly - Q y).coeff i)]
    exact hy x hRx i

/-- **Compact-monoid transfer of characteristic-polynomial approximation under character twists.**
When `Γ` is compact and the norm on `A` is multiplicative, every continuous character
`χ : Γ →ₜ* Aˣ` automatically preserves coefficient norms, so fiberwise characteristic-polynomial
approximation transfers to `ρ.twist χ` with no separate norm hypothesis on `z`. -/
theorem eventually_norm_coeff_charpoly_twist_sub_le_of_compactSpace {D : Type*} {l : Filter D}
    [CompactSpace Γ] [NormMulClass A]
    (ρ : ContinuousRep Γ A M) (χ : Γ →ₜ* Aˣ) {R : D → Γ → Prop} {Q P : D → A[X]} {z : D → A}
    {η : ℝ}
    (hρ : ∀ᶠ y in l, ∀ x : Γ, R y x → ∀ i : ℕ, ‖((ρ x).charpoly - Q y).coeff i‖ ≤ η)
    (hscale : ∀ᶠ y in l, (∀ x : Γ, R y x → (χ x : A) = z y) ∧
      (Q y).natDegree = Module.finrank A M ∧ (Q y).scaleRoots (z y) = P y) :
    ∀ᶠ y in l, ∀ x : Γ, R y x → ∀ i : ℕ, ‖((ρ.twist χ x).charpoly - P y).coeff i‖ ≤ η := by
  rcases TauCeti.norm_one_eq_zero_or_eq_one (M := A) with h0 | h1
  · filter_upwards [hρ, hscale] with y hy ⟨_, _, _⟩ x hRx i
    have hzero (a : A) : ‖a‖ = 0 := by simpa [h0] using norm_mul a (1 : A)
    simpa [hzero] using hy x hRx i
  · have : NormOneClass A := ⟨h1⟩
    have : Nontrivial A := nontrivial_of_ne (1 : A) 0 fun h ↦ by simp [h] at h1
    filter_upwards [hρ, hscale] with y hy ⟨hχz, hQ_deg, hQP⟩ x hRx i
    rw [← hQP, ← hχz x hRx, charpoly_twist_apply,
      Polynomial.norm_coeff_scaleRoots_sub_scaleRoots_eq (LinearMap.charpoly_natDegree _) hQ_deg
        (χ.norm_apply_eq_one_of_compactSpace x) i]
    exact hy x hRx i

end Normed

end TauCeti.ContinuousRep
