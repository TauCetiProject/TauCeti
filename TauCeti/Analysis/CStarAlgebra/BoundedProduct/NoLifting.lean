/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.CStarAlgebra.BoundedProduct
import Mathlib.Analysis.CStarAlgebra.Spectrum
import TauCeti.Analysis.Normed.Lp.C0Ideal.NotComplemented

/-!
# The identity of `ℓ^∞/c₀` does not lift to `ℓ^∞`

The quotient map `ℓ^∞ → ℓ^∞/c₀` of C⋆-algebras has no bounded linear right inverse, since `c₀` is
not complemented in `ℓ^∞`. Completely positive maps between C⋆-algebras are bounded, so in
particular the identity of `ℓ^∞/c₀` has no completely positive lifting. This is the example showing
that separability of the domain cannot be dropped in the Choi–Effros lifting theorem.

## Main statement

* `lp.QuotientC0.not_exists_rightInverse_mk`: the quotient map has no bounded linear right inverse.

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*,
  Encyclopaedia of Mathematical Sciences 122, Springer (2006), IV.3.2.9.
-/

public section

open scoped ENNReal

namespace lp

/-- The quotient map `ℓ^∞ → ℓ^∞/c₀` has no bounded linear right inverse. -/
theorem QuotientC0.not_exists_rightInverse_mk :
    ¬ ∃ ψ : QuotientC0 (fun _ : ℕ => ℂ) →L[ℂ] lp (fun _ : ℕ => ℂ) ∞,
      ∀ x, QuotientC0.mk (fun _ : ℕ => ℂ) (ψ x) = x := by
  rintro ⟨ψ, hψ⟩
  let m : lp (fun _ : ℕ => ℂ) ∞ →L[ℂ] QuotientC0 (fun _ : ℕ => ℂ) :=
    ⟨(QuotientC0.mk (fun _ : ℕ => ℂ)).toLinearMap,
      AddMonoidHomClass.continuous_of_bound (QuotientC0.mk fun _ : ℕ => ℂ) 1 fun a => by
        simpa using NonUnitalStarAlgHom.norm_apply_le (QuotientC0.mk fun _ : ℕ => ℂ) a⟩
  refine not_exists_projection_c0Ideal ⟨.id ℂ _ - ψ ∘L m, fun a => ?_, fun a ha => ?_⟩
  · refine QuotientC0.mk_eq_zero_iff.mp ?_
    change QuotientC0.mk _ (a - ψ (QuotientC0.mk _ a)) = 0
    rw [map_sub, hψ, sub_self]
  · change a - ψ (QuotientC0.mk _ a) = a
    rw [QuotientC0.mk_eq_zero_iff.mpr ha, map_zero, sub_zero]

end lp
