/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.KodairaThurston
public import TauCeti.Geometry.Symplectic.Manifold.Kahler.BettiNumber
public import TauCeti.Geometry.Symplectic.Manifold.KodairaThurston

/-!
# The Kodaira–Thurston manifold is not Kähler

The Kodaira–Thurston manifold `TauCeti.KodairaThurston`, the quotient of `ℝ⁴` by the deck group
`H(ℤ) × ℤ`, is a compact symplectic four-manifold
(`TauCeti.KodairaThurston.isSymplectic_symplecticForm`). Thurston observed that it carries no
Kähler structure: no two-form on it is Kähler for any almost complex structure
(`TauCeti.KodairaThurston.not_isKahler`). Indeed the first Betti number of a compact Kähler surface
is even (`TauCeti.SmoothTwoForm.IsKahler.even_finrank_deRhamCohomology_one`), while that of the
Kodaira–Thurston manifold is three (`TauCeti.KodairaThurston.finrank_deRhamCohomology_one`).

So `(KT, ω)` is a compact symplectic manifold that admits no Kähler structure at all, not only
none compatible with its symplectic form `ω`. Its even Betti numbers do not detect this: every
compact symplectic manifold has nonzero even-degree classes `[ω]ᵏ`.

## References

* W. P. Thurston, *Some simple examples of symplectic manifolds*, Proceedings of the American
  Mathematical Society 55 (1976), 467–468.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.KodairaThurston

/-- **The Kodaira–Thurston manifold carries no Kähler structure.** No two-form on it is Kähler for
any smooth almost complex structure, since its first Betti number, three, is odd. -/
theorem not_isKahler (σ : SmoothTwoForm 𝓘(ℝ, Cover) KodairaThurston)
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, Cover) KodairaThurston) : ¬ σ.IsKahler J := by
  intro hσ
  have h := hσ.even_finrank_deRhamCohomology_one Cover.finrank_eq
  rw [finrank_deRhamCohomology_one] at h
  exact Nat.not_even_iff_odd.2 ⟨1, rfl⟩ h

end TauCeti.KodairaThurston
