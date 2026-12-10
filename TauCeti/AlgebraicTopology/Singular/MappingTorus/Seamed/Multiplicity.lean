/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Seamed.TorusClass
public import TauCeti.Dynamics.Flow.Translation

/-!
# Torus classes of multiply covered closed seamed loops

Let `u : ℝ × ℝ → F` be continuous with the seam relation `u (s, t + 1) = φ (u (s, t))`, periodic in
`s` with a period `T > 0`, and depending on `s`. Then `u` is a periodic trajectory of the
translation flow along `(1, 0)` (`ContinuousMap.translationTrajectory`), so it has a minimal period
`T₀` in `s` and a multiplicity `m = T / T₀` (`Flow.ClosedOrbit.multiplicity`). The loop of seamed
paths traced over the period `T` runs `m` times around the simple loop traced over `T₀`, so its
torus class is `m` times the class of the simple loop. Only continuity and the seam relation are
used.

## Main results

* `TauCeti.SeamedPath.torusClassHom_eq_multiplicity_smul`: the torus class of a closed seamed loop
  is its multiplicity times the class of the underlying simple loop.
-/

public section

noncomputable section

open scoped Topology.Homotopy

namespace TauCeti.SeamedPath

variable {F : Type} [TopologicalSpace F] (φ : F ≃ₜ F)

/-- **The torus class of a multiply covered closed seamed loop.** Let `u : ℝ × ℝ → F` be continuous
with the seam relation `u (s, t + 1) = φ (u (s, t))`, periodic in `s` with period `T > 0`, and
depending on `s`, with minimal period `T₀` in `s` and multiplicity `m = T / T₀`. Let `p` be the loop
of seamed paths `u (T s, ·)` and `p₀` the loop `u (T₀ s, ·)` of the underlying simple loop, both at
`γ`. Then the torus class of `p` is `m` times that of `p₀`. -/
theorem torusClassHom_eq_multiplicity_smul [T1Space F] {γ : SeamedPath φ} {u : C(ℝ × ℝ, F)}
    (hseam : ∀ s t, u (s, t + 1) = φ (u (s, t))) {T : ℝ} (hT : 0 < T)
    (hper : ∀ s t, u (s + T, t) = u (s, t)) (hne : ∃ s t, u (s, t) ≠ u (0, t))
    {p p₀ : Ω^ (Fin 1) (SeamedPath φ) γ}
    (hp : ∀ s t : unitInterval, (p fun _ ↦ s).val t = u (T * s, t))
    (hp₀ : ∀ s t : unitInterval, (p₀ fun _ ↦ s).val t =
      u ((translationFlow ((1, 0) : ℝ × ℝ)).minimalPeriod u * s, t)) :
    torusClassHom φ γ (Additive.ofMul ⟦p⟧) =
      ((Flow.ClosedOrbit.mk (u.translationTrajectory hT hper hne)).multiplicity : ℤ) •
        torusClassHom φ γ (Additive.ofMul ⟦p₀⟧) := by
  refine torusClassHom_ofMul_mk_eq_zsmul_of_apply_add φ u.continuous hseam
    apply_add_minimalPeriod_translationFlow_fst _ hp₀ fun s t ↦ ?_
  rw [hp]
  congr 2
  have hm := (u.translationTrajectory hT hper hne).multiplicity_mul_minimalPeriod
  rw [ContinuousMap.translationTrajectory_point, ContinuousMap.translationTrajectory_period] at hm
  push_cast at hm ⊢
  linear_combination (-(s : ℝ)) * hm

end TauCeti.SeamedPath
