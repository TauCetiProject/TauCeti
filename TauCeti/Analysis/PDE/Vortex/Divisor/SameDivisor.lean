/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Divisor.UniversalSection
public import TauCeti.Topology.VectorBundle.Section.Divisor

import TauCeti.Topology.VectorBundle.Section.Basic

/-!
# Line bundles modelled on the universal vortex section

The universal section `(c, w) ↦ P_c(w)` on `ℂᵐ × ℂ` (`TauCeti.Polynomial.universalSection`) is the
local equation of the universal divisor of `Sym ℂ m × ℂ`, and the universal vortex section
`(c, w) ↦ α_{y_c}(w)` (`TauCeti.Vortex.universalVortexSection`) evaluates the framed plane vortex
with zero divisor the roots of `P_c`. They differ by a continuous factor vanishing nowhere.

So let `Y` be a space, for instance the product of a four-manifold with a parameter space of
configurations of points in the normal planes of a curve. If one line bundle over `Y` has a section
which is locally the pullback of the universal section, and another has a section which is locally
the pullback of the universal vortex section along the same continuous maps, the two sections have
the same divisor (`TauCeti.Vortex.sameDivisor_of_eventually_eq_universalVortexSection`). Points of
the configurations may collide. By `TauCeti.VectorBundle.SameDivisor.exists_continuousLinearEquiv`
the two line bundles are then isomorphic, by an isomorphism carrying one section to the other, as
soon as the zeros have empty interior.

## References

* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

open Bundle Filter Topology

namespace TauCeti.Vortex

variable {Y F F' : Type*} [TopologicalSpace Y] {E : Y → Type*} [∀ y, AddCommGroup (E y)]
  [∀ y, Module ℂ (E y)] [TopologicalSpace (TotalSpace F E)]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] {E' : Y → Type*} [∀ y, AddCommGroup (E' y)]
  [∀ y, Module ℂ (E' y)] [∀ y, TopologicalSpace (E' y)] [TopologicalSpace (TotalSpace F' E')]
  [FiberBundle F' E'] [VectorBundle ℂ F' E'] {s : ∀ y, E y} {s' : ∀ y, E' y}

/-- **The vortex map preserves divisors in families.** Let `s` and `s'` be sections of two line
bundles over `Y`. Suppose that near every point there are a map `κ` to `ℂᵐ × ℂ`, for some `m`,
continuous near the point, and local frames in which `s` reads `(c, w) ↦ P_c(w)` and `s'` reads
the universal vortex section, both composed with `κ`. Then `s` and `s'` have the same divisor. -/
theorem sameDivisor_of_eventually_eq_universalVortexSection
    (h : ∀ y₀, ∃ (m : ℕ) (κ : Y → (Fin m → ℂ) × ℂ) (σ : ∀ y, E y) (σ' : ∀ y, E' y),
      ∀ᶠ y in 𝓝 y₀, ContinuousAt κ y ∧
        (ContinuousAt (fun y ↦ TotalSpace.mk' F y (σ y)) y ∧ σ y ≠ 0 ∧
          s y = Polynomial.universalSection ℂ m (κ y) • σ y) ∧
        (ContinuousAt (fun y ↦ TotalSpace.mk' F' y (σ' y)) y ∧ σ' y ≠ 0 ∧
          s' y = universalVortexSection m (κ y) • σ' y)) :
    VectorBundle.SameDivisor ℂ F F' s s' := by
  refine VectorBundle.sameDivisor_iff.2 fun y₀ ↦ ?_
  obtain ⟨m, κ, σ, σ', hκ⟩ := h y₀
  obtain ⟨u, hu₀, hu⟩ := exists_universalVortexSection_eq_mul (m := m)
  -- The nowhere vanishing factor `u` between the two local equations is absorbed in the frame.
  refine ⟨σ, fun y ↦ u (κ y) • σ' y, fun y ↦ Polynomial.universalSection ℂ m (κ y),
    hκ.mono fun y ⟨hκy, hs, hσ', hσ'₀, hs'⟩ ↦
      ⟨hs, (u.continuous.continuousAt.comp hκy).smul_section hσ', smul_ne_zero (hu₀ _) hσ'₀, ?_⟩⟩
  rw [hs', hu, mul_apply, mul_comm, mul_smul]

end TauCeti.Vortex
