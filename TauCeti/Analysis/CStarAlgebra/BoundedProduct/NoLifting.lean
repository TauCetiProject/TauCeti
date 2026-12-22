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
not complemented in `ℓ^∞`. This is the Banach space ingredient of the example showing that
separability of the domain is needed in the Choi–Effros lifting theorem. That the identity of
`ℓ^∞/c₀` has no completely positive lifting, and that `ℓ^∞/c₀` is nuclear, are not proved here.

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
  have := NonUnitalStarAlgHom.instContinuousLinearMapClassComplex
    (F := lp (fun _ : ℕ => ℂ) ∞ →⋆ₐ[ℂ] QuotientC0 fun _ : ℕ => ℂ)
  let m : lp (fun _ : ℕ => ℂ) ∞ →L[ℂ] QuotientC0 (fun _ : ℕ => ℂ) :=
    ⟨(QuotientC0.mk fun _ : ℕ => ℂ).toLinearMap, map_continuous (QuotientC0.mk fun _ : ℕ => ℂ)⟩
  have hm (a) : m a = QuotientC0.mk _ a := rfl
  have hP (a) : (.id ℂ _ - ψ ∘L m) a = a - ψ (QuotientC0.mk _ a) := by simp [hm]
  refine not_exists_projection_c0Ideal ⟨.id ℂ _ - ψ ∘L m, fun a => ?_, fun a ha => ?_⟩
  · rw [hP, ← QuotientC0.mk_eq_zero_iff, map_sub, hψ, sub_self]
  · rw [hP, QuotientC0.mk_eq_zero_iff.mpr ha, map_zero, sub_zero]

end lp
