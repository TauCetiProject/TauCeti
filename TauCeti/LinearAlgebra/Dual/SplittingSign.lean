/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Dual splitting sign identity for short exact sequences

In a short exact sequence `0 → G —i→ H —q→ F → 0` of `A`-modules, if `φ₁, φ₂ : F →ₗ[A] H` are
two splittings of `q` (`q ∘ φ_j = id_F`) and `D₁, D₂ : Module.Dual A H` are dual lifts of
`D : Module.Dual A G` (`D_j ∘ i = D`) that are orthogonal to the corresponding splittings
(`D_j ∘ φ_j = 0`), then for any `η : F` and `g : G` with `i g = φ₁ η - φ₂ η`,

`D g = -(D₁ - D₂) (φ₁ η) = -(D₁ - D₂) (φ₂ η)`.

In geometric terms, for local lifts `D(i)` of a base vector field `D` and dual splittings `φ_i`
of the relative cotangent exact sequence `0 → π^* Ω^1_{S/T} → Ω^1_{X/T} → Ω^1_{X/S} → 0`, this is
Katz's sign identity `⟨D, (φ_i - φ_j)(η)⟩ = -⟨D(i) - D(j), η⟩` ([Kat72, Proposition 1.2.1.12]).

## Main results

* `LinearMap.dual_apply_eq_neg_sub_apply_left`, `LinearMap.dual_apply_eq_neg_sub_apply_right`:
  the sign identity `D g = -(D₁ - D₂) (φ₁ η) = -(D₁ - D₂) (φ₂ η)` whenever `i g = φ₁ η - φ₂ η`.
* `LinearMap.exists_map_eq_sub_and_dual_apply`: when `range i = ker q` and `q ∘ φ₁ = q ∘ φ₂`,
  there exists `g : G` with `i g = φ₁ η - φ₂ η`, and every such `g` satisfies
  `D g = -(D₁ - D₂) (φ₁ η) = -(D₁ - D₂) (φ₂ η)`.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), Proposition 1.2.1.12.
-/

public section

namespace LinearMap

variable {A G H F N : Type*} [Semiring A]
  [AddCommGroup G] [Module A G] [AddCommGroup H] [Module A H]
  [AddCommGroup F] [Module A F] [AddCommGroup N] [Module A N]

/-- **Dual splitting sign identity (evaluated at `φ₁ η`)** ([Kat72, Proposition 1.2.1.12]):
if `D₁ ∘ i = D = D₂ ∘ i`, `D₁ ∘ φ₁ = 0`, `D₂ ∘ φ₂ = 0`, and `i g = φ₁ η - φ₂ η`, then
`D g = -(D₁ - D₂) (φ₁ η)`. -/
theorem dual_apply_eq_neg_sub_apply_left {i : G →ₗ[A] H} {φ₁ φ₂ : F →ₗ[A] H}
    {D : G →ₗ[A] N} {D₁ D₂ : H →ₗ[A] N}
    (hD₂ : D₂.comp i = D) (h₁ : D₁.comp φ₁ = 0) (h₂ : D₂.comp φ₂ = 0)
    {η : F} {g : G} (hg : i g = φ₁ η - φ₂ η) :
    D g = -(D₁ - D₂) (φ₁ η) := by
  have h1 : D₁ (φ₁ η) = 0 := LinearMap.congr_fun h₁ η
  have h2 : D₂ (φ₂ η) = 0 := LinearMap.congr_fun h₂ η
  calc D g = D₂ (i g) := (LinearMap.congr_fun hD₂ g).symm
    _ = D₂ (φ₁ η) - D₂ (φ₂ η) := by rw [hg, map_sub]
    _ = -(D₁ - D₂) (φ₁ η) := by simp [h1, h2]

/-- **Dual splitting sign identity (evaluated at `φ₂ η`)** ([Kat72, Proposition 1.2.1.12]):
if `D₁ ∘ i = D = D₂ ∘ i`, `D₁ ∘ φ₁ = 0`, `D₂ ∘ φ₂ = 0`, and `i g = φ₁ η - φ₂ η`, then
`D g = -(D₁ - D₂) (φ₂ η)`. -/
theorem dual_apply_eq_neg_sub_apply_right {i : G →ₗ[A] H} {φ₁ φ₂ : F →ₗ[A] H}
    {D : G →ₗ[A] N} {D₁ D₂ : H →ₗ[A] N}
    (hD₁ : D₁.comp i = D) (h₁ : D₁.comp φ₁ = 0) (h₂ : D₂.comp φ₂ = 0)
    {η : F} {g : G} (hg : i g = φ₁ η - φ₂ η) :
    D g = -(D₁ - D₂) (φ₂ η) := by
  have h1 : D₁ (φ₁ η) = 0 := LinearMap.congr_fun h₁ η
  have h2 : D₂ (φ₂ η) = 0 := LinearMap.congr_fun h₂ η
  calc D g = D₁ (i g) := (LinearMap.congr_fun hD₁ g).symm
    _ = D₁ (φ₁ η) - D₁ (φ₂ η) := by rw [hg, map_sub]
    _ = -(D₁ - D₂) (φ₂ η) := by simp [h1, h2]

/-- In an exact sequence `range i = ker q`, any two maps `φ₁, φ₂ : F →ₗ[A] H` with `q ∘ φ₁ = q ∘ φ₂`
(in particular, two splittings of `q`) differ by an element `i g` whose pairing with `D` equals
`-(D₁ - D₂) (φ₁ η) = -(D₁ - D₂) (φ₂ η)` for dual lifts `D₁, D₂` orthogonal to `φ₁, φ₂`. -/
theorem exists_map_eq_sub_and_dual_apply {i : G →ₗ[A] H} {q : H →ₗ[A] F}
    (hexact : LinearMap.range i = LinearMap.ker q)
    {φ₁ φ₂ : F →ₗ[A] H} (hφ : q.comp φ₁ = q.comp φ₂)
    {D : G →ₗ[A] N} {D₁ D₂ : H →ₗ[A] N}
    (hD₁ : D₁.comp i = D) (hD₂ : D₂.comp i = D)
    (h₁ : D₁.comp φ₁ = 0) (h₂ : D₂.comp φ₂ = 0) (η : F) :
    ∃ g : G, i g = φ₁ η - φ₂ η ∧
      D g = -(D₁ - D₂) (φ₁ η) ∧ D g = -(D₁ - D₂) (φ₂ η) := by
  have hker : φ₁ η - φ₂ η ∈ LinearMap.ker q := by
    rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, ← LinearMap.comp_apply, hφ, sub_self]
  rw [← hexact] at hker
  obtain ⟨g, hg⟩ := hker
  exact ⟨g, hg, dual_apply_eq_neg_sub_apply_left hD₂ h₁ h₂ hg,
    dual_apply_eq_neg_sub_apply_right hD₁ h₁ h₂ hg⟩

end LinearMap
