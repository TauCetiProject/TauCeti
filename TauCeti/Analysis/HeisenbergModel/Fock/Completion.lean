/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.EntireHilbertSpace
public import TauCeti.Analysis.HeisenbergModel.HilbertCompletion
import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.Normed.Operator.Completion

/-!
# The completion of the Fock space is the Bargmann space

Let `𝓕(ε)` be the Fock space (`TauCeti.Fock.FockSpace`) and `ℬ` the Bargmann space of entire
functions `F` on `ι → ℂ` with `∫ |F(z)|² exp (-|z|²) dμ(z) < ∞`, for `μ = π^{-|ι|} dz`
(`TauCeti.Fock.bargmannSpace`). The Bargmann map `𝔟 : 𝓕(ε) → ℬ`,
`(𝔟 v)(z) = exp (|z|² / 2) v(ζ(z))` (`TauCeti.Fock.bargmannL2`), preserves the inner product
`⟨v, w⟩ = ∫ conj (v x) * w x dμ(x)` of `𝓕(ε)` and has dense range. Since `ℬ` is complete, `𝔟`
extends to a unitary isomorphism, a linear isometric equivalence, of the completion of `𝓕(ε)` for
`⟨·, ·⟩` (`TauCeti.ReproducingModel.HilbertCompletion`) onto `ℬ`.

## Main definitions

* `TauCeti.Fock.bargmannUnitary`: the unitary isomorphism of the completion of `𝓕(ε)` for
  `⟨·, ·⟩` onto `ℬ` extending `𝔟`.

## Main results

* `TauCeti.Fock.bargmannUnitary_toHilbertCompletion`: on `𝓕(ε)` it is `𝔟`.
* `TauCeti.Fock.bargmannUnitary_symm_bargmannL2`: its inverse maps `𝔟 v` to `v`.
-/

public noncomputable section

namespace TauCeti.Fock

open ReproducingModel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ℤˣ)

/-- The Bargmann map on the pre-Hilbert space of `𝓕(ε)`, as a linear isometry into `ℬ`. -/
private def bargmannIsometry :
    PreHilbert (heisenbergDatum ε) (measure ι) (gaussian ι) →ₗᵢ[ℂ] bargmannSpace ι :=
  (bargmannL2 ε ∘ₗ toPreHilbert.symm.toLinearMap).isometryOfInner fun v w ↦ by
    obtain ⟨v, rfl⟩ := toPreHilbert.surjective v
    obtain ⟨w, rfl⟩ := toPreHilbert.surjective w
    simpa using inner_bargmannL2 v w

private theorem bargmannIsometry_toPreHilbert (v : FockSpace ε) :
    bargmannIsometry ε (toPreHilbert v) = bargmannL2 ε v := by
  simp [bargmannIsometry]

/-- The Bargmann map: the unitary isomorphism of the completion of the Fock space `𝓕(ε)` for
its inner product `⟨v, w⟩ = ∫ conj (v x) * w x dμ(x)` onto the Bargmann space `ℬ` that extends
`𝔟 : 𝓕(ε) → ℬ`, `(𝔟 v)(z) = exp (|z|² / 2) v(ζ(z))`. -/
def bargmannUnitary :
    HilbertCompletion (heisenbergDatum ε) (measure ι) (gaussian ι) ≃ₗᵢ[ℂ] bargmannSpace ι :=
  LinearIsometryEquiv.ofSurjective (bargmannIsometry ε).fromCompletion <|
    (bargmannIsometry ε).fromCompletion_surjective_of_denseRange <| by
      simpa only [DenseRange, bargmannIsometry, LinearMap.coe_isometryOfInner, LinearMap.coe_comp,
        LinearEquiv.coe_toLinearMap, toPreHilbert.symm.surjective.range_comp]
        using denseRange_bargmannL2 (ε := ε)

/-- On the Fock space, the extension of the Bargmann map to the completion is `𝔟`. -/
@[simp]
theorem bargmannUnitary_toHilbertCompletion (v : FockSpace ε) :
    bargmannUnitary ε (toHilbertCompletion v) = bargmannL2 ε v := by
  rw [toHilbertCompletion_apply, ← bargmannIsometry_toPreHilbert]
  exact (bargmannIsometry ε).fromCompletion_apply_coe _

/-- The inverse of the extension of the Bargmann map sends `𝔟 v` to `v`. -/
@[simp]
theorem bargmannUnitary_symm_bargmannL2 (v : FockSpace ε) :
    (bargmannUnitary ε).symm (bargmannL2 ε v) = toHilbertCompletion v := by
  rw [LinearIsometryEquiv.symm_apply_eq, bargmannUnitary_toHilbertCompletion]

end TauCeti.Fock
