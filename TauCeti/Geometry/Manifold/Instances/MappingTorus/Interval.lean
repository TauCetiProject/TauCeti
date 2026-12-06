/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus
public import TauCeti.Topology.MappingTorus.Interval

/-!
# The closed-interval model of the smooth mapping torus

Let `ψ` be a `C^n` diffeomorphism of a manifold `M`. The smooth mapping torus
`Y_ψ = (ℝ × M) / ((t, x) ∼ (t + 1, ψ⁻¹ x))` (`TauCeti.SmoothMappingTorus ψ`) lists the time
first. The closed-interval mapping torus of `f = ψ⁻¹`,

`T_f = (M × [0, 1]) / ((x, 0) ∼ (f x, 1))`

(`TauCeti.IntervalMappingTorus`), lists the point of `M` first: it is the carrier on which an
`f`-seamed path `γ`, with `γ 1 = f (γ 0)`, traces the closed curve `t ↦ [γ t, t]`. The gluing of
`Y_ψ` restricted to the times `0` and `1` is `(0, x) ∼ (1, ψ⁻¹ x)`, the gluing of `T_f` with the
two coordinates exchanged, so `[x, t] ↦ [t, x]` is a homeomorphism `T_{ψ⁻¹} ≃ₜ Y_ψ`
(`TauCeti.SmoothMappingTorus.intervalHomeomorph`). Under it, the curve `t ↦ [γ t, t]` of a seamed
path becomes `t ↦ [t, γ t]`.

The homeomorphism is the composite of the homeomorphism of `T_{ψ⁻¹}` with the topological mapping
torus of `ψ⁻¹` (`TauCeti.IntervalMappingTorus.homeomorphMappingTorus`) and the inverse of the
homeomorphism of `Y_ψ` with the same topological mapping torus
(`TauCeti.SmoothMappingTorus.homeomorphMappingTorus`). It lies over the circle: the time
coordinate of `T_{ψ⁻¹}` is the projection of `Y_ψ` to `ℝ / ℤ`, since `[t, x]` lies over the class
of `t` (`TauCeti.SmoothMappingTorus.proj_mk`).

## Main definitions

* `TauCeti.SmoothMappingTorus.intervalHomeomorph ψ`: the homeomorphism `T_{ψ⁻¹} ≃ₜ Y_ψ`,
  `[x, t] ↦ [t, x]`.

## Main results

* `TauCeti.SmoothMappingTorus.intervalHomeomorph_mk`,
  `TauCeti.SmoothMappingTorus.intervalHomeomorph_symm_mk`: the homeomorphism and its inverse are
  `[x, t] ↦ [t, x]` on times in `[0, 1]`.
* `TauCeti.SmoothMappingTorus.intervalHomeomorph_symm_mk_real`: the inverse sends `[t, x]`,
  `t ∈ ℝ`, to `[ψ^⌊t⌋ x, fract t]`.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.2, for the mapping torus.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  (ψ : M ≃ₘ^n⟮I, I⟯ M)

/-- **The closed-interval model of the smooth mapping torus.** For a `C^n` diffeomorphism `ψ`,
`[x, t] ↦ [t, x]` is a homeomorphism from `(M × [0, 1]) / ((x, 0) ∼ (ψ⁻¹ x, 1))` onto the smooth
mapping torus `Y_ψ = (ℝ × M) / ((t, x) ∼ (t + 1, ψ⁻¹ x))`. -/
def intervalHomeomorph : IntervalMappingTorus ψ.toHomeomorph.symm ≃ₜ SmoothMappingTorus ψ :=
  (IntervalMappingTorus.homeomorphMappingTorus ψ.toHomeomorph.symm).trans
    (homeomorphMappingTorus ψ).symm

/-- The closed-interval model of the smooth mapping torus sends `[x, t]` to `[t, x]`. -/
@[simp]
theorem intervalHomeomorph_mk (x : M) (t : unitInterval) :
    intervalHomeomorph ψ (IntervalMappingTorus.mk _ x t) = mk ψ t x := by
  rw [intervalHomeomorph, Homeomorph.trans_apply, IntervalMappingTorus.homeomorphMappingTorus_mk,
    homeomorphMappingTorus_symm_mk]

/-- The inverse of the closed-interval model of the smooth mapping torus sends `[t, x]`, for a
time `t` in `[0, 1]`, to `[x, t]`. -/
@[simp]
theorem intervalHomeomorph_symm_mk (x : M) (t : unitInterval) :
    (intervalHomeomorph ψ).symm (mk ψ t x) = IntervalMappingTorus.mk _ x t :=
  (intervalHomeomorph ψ).symm_apply_eq.2 (intervalHomeomorph_mk ψ x t).symm

/-- The inverse of the closed-interval model of the smooth mapping torus sends `[t, x]`, for any
real time `t`, to `[ψ^⌊t⌋ x, fract t]`. -/
theorem intervalHomeomorph_symm_mk_real (x : M) (t : ℝ) :
    (intervalHomeomorph ψ).symm (mk ψ t x) =
      IntervalMappingTorus.mk _ ((ψ ^ ⌊t⌋) x)
        ⟨Int.fract t, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ := by
  rw [intervalHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
    homeomorphMappingTorus_mk, IntervalMappingTorus.homeomorphMappingTorus_symm_mk_real,
    Diffeomorph.toHomeomorph_symm_zpow_apply, neg_neg]

end SmoothMappingTorus

end TauCeti
