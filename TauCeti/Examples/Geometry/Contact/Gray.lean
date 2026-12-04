/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Gray.Perturbation
public import TauCeti.Geometry.Contact.Sphere
public import TauCeti.Geometry.Contact.Volume

/-!
# Examples: Gray stability for perturbations of the contact form of a sphere

Let `(E, ω)` be a symplectic vector space of dimension `2 m + 2`, for instance `ℂ² = ℝ⁴` with
`ω = 2 (dx₁ ∧ dy₁ + dx₂ ∧ dy₂)`, and let `α₀` be the contact form of its unit sphere
`S^(2m+1)` (`TauCeti.SymplecticForm.sphereContactForm`), the restriction of the radial primitive
`λ_x(v) = ω(x, v) / 2`; for `ℂ²` it is the restriction of `x₁ dy₁ - y₁ dx₁ + x₂ dy₂ - y₂ dx₂` to
`S³`. The sphere is compact, so Gray stability applies to its contact form.

Let `β` be any one-form on the sphere and `ε` a real number for which the forms
`α_t = α₀ + t ε β` satisfy the volume criterion `α_t ∧ (dα_t)^m ≠ 0` everywhere for every
`t ∈ [0, 1]`; for `S³` this reads `α_t ∧ dα_t ≠ 0`. Then a diffeotopy of the sphere carries the
family `α_t` to `α₀` up to a positive multiplier
(`TauCeti.SymplecticForm.exists_diffeotopy_mpullback_sphereContactForm_add_smul_eq_pos_smul`).
Such an `ε` exists for every `β`: every small enough `ε` will do
(`eventually_exists_diffeotopy_mpullback_sphereContactForm_add_smul_eq_pos_smul`, in the namespace
`TauCeti.SymplecticForm`).

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008,
  Theorem 2.2.2 (Gray stability) and Example 2.1.5 (the standard contact structure on `S^(2n+1)`).
-/

public section

noncomputable section

open Set Filter Metric
open scoped Manifold Topology

namespace TauCeti.SymplecticForm

open SmoothForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (ω : SymplecticForm E)

/-- **Gray stability for perturbations of the contact form of a sphere.** Let `α₀` be the contact
form of the unit sphere `S^(2m+1)` of a symplectic vector space, `β` a one-form on the sphere and
`ε` a real number such that `α_t = α₀ + t ε β` satisfies `α_t ∧ (dα_t)^m ≠ 0` everywhere for every
`t ∈ [0, 1]`. Then there are a diffeotopy `Φ` of the sphere and a positive function `g` with
`Φ_t^* α_t = g_t α₀` for every `t ∈ [0, 1]`. -/
theorem exists_diffeotopy_mpullback_sphereContactForm_add_smul_eq_pos_smul {m : ℕ}
    (hn : n = 2 * m + 1) (β : SmoothForm (𝓡 n) (sphere (0 : E) 1) ℝ 1) (ε : ℝ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (wedge (ω.sphereContactForm n + (t * ε) • β)
      ((mextDerivₗ (𝓡 n) 1 (ω.sphereContactForm n + (t * ε) • β)).wedgePow m)).val x ≠ 0) :
    ∃ Φ : Diffeotopy (𝓡 n) (⊤ : ℕ∞) (sphere (0 : E) 1), ∃ g : unitInterval → sphere (0 : E) 1 → ℝ,
      (∀ t x, 0 < g t x) ∧ ∀ (t : unitInterval) (x : sphere (0 : E) 1),
        TauCeti.mpullback (𝓡 n) (𝓡 n) (fun y ↦ Φ (t, y))
            (ω.sphereContactForm n + ((t : ℝ) * ε) • β).val x =
          g t x • (ω.sphereContactForm n).val x := by
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 2 * m + 1 := by
    rw [finrank_euclideanSpace_fin, hn]
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (ω.sphereContactForm n + t • ε • β).IsContactForm := by
    rw [smul_smul, isContactForm_iff_wedge_wedgePow_apply_ne_zero hrank]
    exact h t ht
  simpa only [smul_smul] using exists_diffeotopy_mpullback_add_smul_eq_pos_smul hc

/-- **Small perturbations of the contact form of a sphere are Gray stable.** For every one-form
`β` on the unit sphere of a symplectic vector space and every small enough `ε`, a diffeotopy `Φ`
of the sphere and a positive function `g` satisfy `Φ_t^* (α₀ + t ε β) = g_t α₀` for every
`t ∈ [0, 1]`, where `α₀` is the contact form of the sphere. -/
theorem eventually_exists_diffeotopy_mpullback_sphereContactForm_add_smul_eq_pos_smul
    (β : SmoothForm (𝓡 n) (sphere (0 : E) 1) ℝ 1) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ Φ : Diffeotopy (𝓡 n) (⊤ : ℕ∞) (sphere (0 : E) 1),
      ∃ g : unitInterval → sphere (0 : E) 1 → ℝ, (∀ t x, 0 < g t x) ∧
        ∀ (t : unitInterval) (x : sphere (0 : E) 1),
          TauCeti.mpullback (𝓡 n) (𝓡 n) (fun y ↦ Φ (t, y))
              (ω.sphereContactForm n + ((t : ℝ) * ε) • β).val x =
            g t x • (ω.sphereContactForm n).val x :=
  ω.isContactForm_sphereContactForm.eventually_exists_diffeotopy_mpullback_add_smul_eq_pos_smul β

end TauCeti.SymplecticForm
