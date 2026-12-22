/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Average
public import TauCeti.RepresentationTheory.Automorphic.Bessel.Map

/-!
# The Bessel average of a unitary representation of the indefinite unitary group

Let `G` be the unitary group of the split form of `diag(1_κ, -N)` over `ℂ`, `S` its Bessel
subgroup, `U` the unipotent Bessel group, `p : S → U(κ)` the projection and `π` a unitary
representation of `U(κ)` on `E`. Let `τ` be an isometric representation of `G` on `H` and
`c(g) = ⟪ξ, τ(g) η⟫` a matrix coefficient of it. For a right-invariant measure on `S`, take the
Bessel map `𝔟_x : H → E` (`TauCeti.besselMap`) for the representation
`s ↦ ψ(σ(s)) • π(p(s))` of `S` (`TauCeti.besselSRepresentation`). Where its integral diverges,
`𝔟_x` is `0` by convention, so the transformation law below holds for every vector. It is a
statement about convergent integrals on the span of the `τ(g) η` when the integrals defining the
`𝔟_x(τ(y) η)` converge absolutely (`TauCeti.integrable_besselMap_integrand_of_mem_span`), for
instance when the orbit `s ↦ besselSRepresentation π s⁻¹ v` is a.e. strongly measurable and the
orbital integrals of `c` converge absolutely; on that span the pairing below is then sesquilinear
(`TauCeti.besselLinearMap`). Since
`𝔟_x(τ(y) η)` is the Bessel average of `c` at `y`
(`TauCeti.besselMap_map_eq_besselAverage`), `TauCeti.isBesselFunction_besselAverage` shows
that `y ↦ 𝔟_x(τ(y) η)` is a Bessel function of type `π` under its hypotheses: a σ-algebra on
`G` with measurable multiplication (`MeasurableMul₂`, which also gives the measurable
multiplication on `S` used here), `ν` right invariant and s-finite, `c` measurable (for instance
when `τ` is strongly continuous and the σ-algebra is Borel), the orbit
`s ↦ besselSRepresentation π s⁻¹ v` a.e. strongly measurable, and the orbital integrals of `‖c‖`
bounded uniformly.

## Main results

* `TauCeti.inner_besselMap_besselSRepresentation`: for a right-invariant measure on `S` with
  measurable multiplication, the pairing `(w, z) ↦ ⟪z, 𝔟_x(w)⟫` on `H × E` takes
  `(τ(s) w, π(p(s)) z)` to `ψ(σ(s))` times its value at `(w, z)`, for every `s ∈ S`: it
  transforms by the character `ψ ∘ σ` of `S`. On `U`, where `p(s) = 1`
  (`TauCeti.besselSProj_eq_one_of_mem_besselU`), it says that `w ↦ ⟪z, 𝔟_x(w)⟫` transforms by
  `ψ ∘ σ`; on `ι(U(κ))`, where `p(ι h) = h` and `ψ(σ(ι h)) = 1`, that the pairing is invariant.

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
  [MeasurableSpace (besselS ϱ (middleGram (κ := κ) N))]
  [MeasurableMul (besselS ϱ (middleGram (κ := κ) N))]
  {π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)}
  {τ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) →* (H ≃ₗᵢ[ℂ] H)}
  {ν : Measure (besselS ϱ (middleGram (κ := κ) N))} [ν.IsMulRightInvariant]
  {ξ : H} {v : E} {x : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}

/-- **The transformation law of the Bessel map.** For a right-invariant measure `ν` on the Bessel
subgroup `S`, whose multiplication is measurable, and every `s ∈ S`, the pairing
`(w, z) ↦ ⟪z, 𝔟_x(w)⟫` on `H × E` takes `(τ(s) w, π(p(s)) z)` to `ψ(σ(s))` times its value at
`(w, z)`. No integrability is assumed: where an integral diverges, both sides are `0`. -/
theorem inner_besselMap_besselSRepresentation
    (s : besselS ϱ (middleGram (κ := κ) N)) (w : H) (z : E) :
    ⟪π (besselSProj ϱ κ N s) z, besselMap ν (besselS ϱ (middleGram (κ := κ) N)).subtype τ
        (besselSRepresentation π) ξ v x (τ s w)⟫_ℂ =
      besselAddChar (besselSimpleRootSum s.val) *
        ⟪z, besselMap ν (besselS ϱ (middleGram (κ := κ) N)).subtype τ
          (besselSRepresentation π) ξ v x w⟫_ℂ := by
  rw [← Subgroup.subtype_apply, besselMap_map, besselSRepresentation_apply,
    inner_smul_right, LinearIsometryEquiv.inner_map_map, Subgroup.subtype_apply]

end TauCeti
