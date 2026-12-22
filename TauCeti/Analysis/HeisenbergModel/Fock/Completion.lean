/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.HilbertBasis
public import TauCeti.Analysis.HeisenbergModel.HilbertCompletion
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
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

For a multi-index `α : ι →₀ ℕ` write `X^α` for the monomial, `α! = ∏ i, (α i)!` and `v_{X^α}`
for the polynomial vector of `X^α` in `𝓕(ε)` (`TauCeti.Fock.polyVector`). As `𝔟 v_{X^α} = X^α`
and the normalised monomials `(α!)^{-1/2} X^α` form a Hilbert basis of `ℬ`
(`TauCeti.Fock.monomialBasis`), the vectors `(α!)^{-1/2} v_{X^α}` form a Hilbert basis, that is a
complete orthonormal family, of the completion of `𝓕(ε)`.

## Main definitions

* `TauCeti.Fock.bargmannUnitary`: the unitary isomorphism of the completion of `𝓕(ε)` for
  `⟨·, ·⟩` onto `ℬ` extending `𝔟`.
* `TauCeti.Fock.completionMonomialBasis`: the Hilbert basis `α ↦ (α!)^{-1/2} v_{X^α}` of the
  completion of `𝓕(ε)`.

## Main results

* `TauCeti.Fock.bargmannUnitary_toHilbertCompletion`: on `𝓕(ε)` it is `𝔟`.
* `TauCeti.Fock.bargmannUnitary_symm_bargmannL2`: its inverse maps `𝔟 v` to `v`.
* `TauCeti.Fock.completionMonomialBasis_apply`: the basis vector of index `α` is
  `(α!)^{-1/2} v_{X^α}`.
* `TauCeti.Fock.bargmannUnitary_completionMonomialBasis`: the extension of `𝔟` maps it to the
  normalised monomial `(α!)^{-1/2} X^α`.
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

/-- **The normalised monomial vectors form a Hilbert basis of the completion of the Fock space**:
the Hilbert basis of the completion of `𝓕(ε)` for `⟨·, ·⟩` whose vector of index `α : ι →₀ ℕ` is
`(α!)^{-1/2} v_{X^α}`, for the polynomial vector `v_{X^α}` of the monomial `X^α` and
`α! = ∏ i, (α i)!` (`TauCeti.Fock.completionMonomialBasis_apply`). It is the Hilbert basis of
normalised monomials of the Bargmann space, transported by the inverse of `bargmannUnitary ε`. -/
def completionMonomialBasis :
    HilbertBasis (ι →₀ ℕ) ℂ (HilbertCompletion (heisenbergDatum ε) (measure ι) (gaussian ι)) :=
  (monomialBasis ι).mapₗᵢ (bargmannUnitary ε).symm

/-- The extension of the Bargmann map sends the basis vector of index `α` of
`completionMonomialBasis ε` to the normalised monomial `(α!)^{-1/2} X^α` of the Bargmann space. -/
theorem bargmannUnitary_completionMonomialBasis (α : ι →₀ ℕ) :
    bargmannUnitary ε (completionMonomialBasis ε α) = monomialBasis ι α := by
  simp [completionMonomialBasis]

/-- The basis vector of index `α` of `completionMonomialBasis ε` is `(α!)^{-1/2} v_{X^α}`, the
normalised polynomial vector of the monomial `X^α`, with `α! = ∏ i, (α i)!`. -/
@[simp]
theorem completionMonomialBasis_apply (α : ι →₀ ℕ) :
    completionMonomialBasis ε α = ((Real.sqrt (α.prod fun _ n ↦ (n.factorial : ℝ)))⁻¹ : ℂ) •
      toHilbertCompletion (polyVector ε (MvPolynomial.monomial α 1)) := by
  rw [← (bargmannUnitary ε).injective.eq_iff]
  simp [bargmannUnitary_completionMonomialBasis]

end TauCeti.Fock
