/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Average
public import TauCeti.RepresentationTheory.Automorphic.Bessel.Model
import TauCeti.MeasureTheory.Group.Arithmetic

/-!
# The Bessel average of a unitary representation of the indefinite unitary group

Let `G` be the unitary group of the split form of `diag(1_κ, -N)` over `ℂ`, `S` its Bessel
subgroup, `U` the unipotent Bessel group, `p : S → U(κ)` the projection and `π` a unitary
representation of `U(κ)` on `E`. Let `τ` be an isometric representation of `G` on `H` and
`c(g) = ⟪ξ, τ(g) η⟫` a matrix coefficient of it. For a right-invariant measure on `S`, take the
Bessel map `𝔟_x : H → E` (`TauCeti.besselModelMap`) for the representation
`s ↦ ψ(σ(s)) • π(p(s))` of `S` (`TauCeti.besselSRepresentation`). Where its integral diverges,
`𝔟_x` is `0` by convention, so the transformation laws below hold for every vector, and are
statements about convergent integrals on the span of the `τ(g) η` when the orbital integrals of
`c` converge absolutely (`TauCeti.integrable_besselModelMap_integrand_of_mem_span`).

## Main results

* `TauCeti.isBesselFunction_besselModelMap`: if the orbital integrals of `‖c‖` are bounded
  uniformly, then `y ↦ 𝔟_x(τ(y) η)` is a Bessel function of type `π`.
* `TauCeti.inner_besselModelMap_besselSRepresentation`: the sesquilinear form
  `(w, z) ↦ ⟪z, 𝔟_x(w)⟫` takes `(τ(s) w, π(p(s)) z)` to `ψ(σ(s))` times its value at `(w, z)`,
  for every `s ∈ S`: it transforms by the character `ψ ∘ σ` of `S`.
* `TauCeti.inner_besselModelMap_of_mem_besselU` and
  `TauCeti.inner_besselModelMap_splitInclusion`: the cases `s ∈ U` and `s ∈ ι(U(κ))`.

## References

The setting is that of `New.DiscreteSeries.besselAverage` in
`src/New/Spanning/Bessel/Average.lean` of [leanprover-community/riemann-hypothesis][rh] at
`bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC; adapted from lsernau/grh-lean at
`72fead1`). The comparison with a unitary representation is not part of that source.

[rh]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c6
-/

public section

open Matrix MeasureTheory
open scoped InnerProductSpace

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℂ}
  {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
  [MeasurableMul₂ (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
  {π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)}
  {τ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) →* (H ≃ₗᵢ[ℂ] H)}
  {ν : Measure (besselS ϱ (middleGram (κ := κ) N))} [ν.IsMulRightInvariant]
  {ξ η : H} {v : E} {x : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}

/-- If the orbital integrals of the norm of a measurable matrix coefficient `⟪ξ, τ(g) η⟫` are
bounded uniformly, then `y ↦ 𝔟_x(τ(y) η)` is a Bessel function of type `π`. -/
theorem isBesselFunction_besselModelMap [SFinite ν]
    (hc : Measurable fun g ↦ ⟪ξ, τ g η⟫_ℂ)
    (hv : AEStronglyMeasurable (fun s ↦ besselSRepresentation π s⁻¹ v) ν) {C : ℝ}
    (hC : ∀ y, ∫ s, ‖⟪ξ, τ (x⁻¹ * s.val * y) η⟫_ℂ‖ ∂ν ≤ C) :
    IsBesselFunction ϱ N π fun y ↦ besselModelMap ν (besselS ϱ (middleGram (κ := κ) N)).subtype
      τ (besselSRepresentation π) ξ v x (τ y η) := by
  simpa only [besselModelMap_apply_eq_besselAverage] using
    isBesselFunction_besselAverage hc hv hC

/-- **The transformation law of the Bessel map.** For every `s` in the Bessel subgroup, the
sesquilinear form `(w, z) ↦ ⟪z, 𝔟_x(w)⟫` takes `(τ(s) w, π(p(s)) z)` to `ψ(σ(s))` times its
value at `(w, z)`. -/
theorem inner_besselModelMap_besselSRepresentation
    (s : besselS ϱ (middleGram (κ := κ) N)) (w : H) (z : E) :
    ⟪π (besselSProj ϱ κ N s) z, besselModelMap ν (besselS ϱ (middleGram (κ := κ) N)).subtype τ
        (besselSRepresentation π) ξ v x (τ s w)⟫_ℂ =
      besselAddChar (besselSimpleRootSum s.val) *
        ⟪z, besselModelMap ν (besselS ϱ (middleGram (κ := κ) N)).subtype τ
          (besselSRepresentation π) ξ v x w⟫_ℂ := by
  rw [← Subgroup.subtype_apply, besselModelMap_map, besselSRepresentation_apply,
    inner_smul_right, LinearIsometryEquiv.inner_map_map, Subgroup.subtype_apply]

/-- On the unipotent Bessel group, the form `(w, z) ↦ ⟪z, 𝔟_x(w)⟫` transforms in `w` by the
character `ψ ∘ σ`. -/
theorem inner_besselModelMap_of_mem_besselU {s : besselS ϱ (middleGram (κ := κ) N)}
    (hs : s.val ∈ besselU ϱ (middleGram N)) (w : H) (z : E) :
    ⟪z, besselModelMap ν (besselS ϱ (middleGram (κ := κ) N)).subtype τ
        (besselSRepresentation π) ξ v x (τ s w)⟫_ℂ =
      besselAddChar (besselSimpleRootSum s.val) *
        ⟪z, besselModelMap ν (besselS ϱ (middleGram (κ := κ) N)).subtype τ
          (besselSRepresentation π) ξ v x w⟫_ℂ := by
  simpa only [besselSProj_eq_one_of_mem_besselU hs, map_one, LinearIsometryEquiv.coe_one,
    id] using inner_besselModelMap_besselSRepresentation s w z

/-- On `ι(U(κ))`, the form `(w, z) ↦ ⟪z, 𝔟_x(w)⟫` is invariant under
`(w, z) ↦ (τ(ι h) w, π(h) z)`. -/
theorem inner_besselModelMap_splitInclusion (h : unitaryGroup κ ℂ) (w : H) (z : E) :
    ⟪π h z, besselModelMap ν (besselS ϱ (middleGram (κ := κ) N)).subtype τ
        (besselSRepresentation π) ξ v x (τ (splitInclusion ϱ N h) w)⟫_ℂ =
      ⟪z, besselModelMap ν (besselS ϱ (middleGram (κ := κ) N)).subtype τ
          (besselSRepresentation π) ξ v x w⟫_ℂ := by
  have := inner_besselModelMap_besselSRepresentation (ν := ν) (τ := τ) (π := π) (ξ := ξ)
    (v := v) (x := x) ⟨splitInclusion ϱ N h, splitInclusion_mem_besselS N h⟩ w z
  rwa [besselSProj_splitInclusion,
    besselSimpleRootSum_eq_zero_of_mem_besselH (splitInclusion_mem_floorFixingSubgroup N h),
    AddChar.map_zero_eq_one, one_mul] at this

end TauCeti
