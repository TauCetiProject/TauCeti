/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.EulerIntegral
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Meromorphic.Conj

/-!
# The generalized hypergeometric function under complex conjugation

Conjugating all the parameters and the argument conjugates the generalized hypergeometric function:
`𝐅(conj 𝐚; conj 𝐛; conj z) = conj 𝐅(𝐚; 𝐛; z)`. For Mathlib's series this is
`Complex.regularizedHGFun_map_conj`; for the principal branch, with one more upper than lower
parameter, it follows on the cut plane `ℂ \ [1, ∞)`, which is invariant under conjugation, by
uniqueness of the principal continuation. In particular the function is real at real parameters
and real argument. No restriction on the numbers of parameters or on `z` is needed, since the junk
values are real.

The case of the Gauss function is `Complex.regularizedGaussHypergeometric_conj`.

## Main results

* `Complex.IsPrincipalContinuation.conj_conj`: if `f` is a principal continuation for the
  parameters `𝐚`, `𝐛`, then `z ↦ conj (f (conj z))` is one for the conjugate parameters.
* `Complex.regularizedGeneralizedHypergeometric_conj`, `Complex.generalizedHypergeometric_conj`:
  conjugation symmetry of `𝐅` and of `F`.
* `Complex.regularizedGeneralizedHypergeometric_ofReal_im`,
  `Complex.generalizedHypergeometric_ofReal_im`: `𝐅` and `F` are real at real parameters and real
  argument.

## References

* NIST Digital Library of Mathematical Functions, §16.2, <https://dlmf.nist.gov/16.2>.
-/

public section

open scoped ComplexConjugate

namespace Complex

/-- If `f` is a principal continuation of the hypergeometric series with parameters `a`, `b`, then
`z ↦ conj (f (conj z))` is a principal continuation of the series with the conjugate parameters. -/
theorem IsPrincipalContinuation.conj_conj {a b : Multiset ℂ} {f : ℂ → ℂ}
    (hf : IsPrincipalContinuation a b f) :
    IsPrincipalContinuation (a.map conj) (b.map conj) (conj ∘ f ∘ conj) where
  differentiableOn z hz := by
    have hz' : 1 - conj z ∈ slitPlane := by simpa using conj_mem_slitPlane (z := 1 - z) |>.2 hz
    exact (TauCeti.analyticAt_conj_conj_iff.2 <| hf.differentiableOn.analyticAt <|
      isOpen_setOf_one_sub_mem_slitPlane.mem_nhds hz').differentiableAt.differentiableWithinAt
  eqOn_ball z hz := by
    rw [Function.comp_apply, Function.comp_apply, hf.eqOn_ball (by simpa using hz),
      ← regularizedHGFun_map_conj, Complex.conj_conj]

/-- **Conjugation symmetry of the regularized generalized hypergeometric function**:
`𝐅(conj 𝐚; conj 𝐛; conj z) = conj 𝐅(𝐚; 𝐛; z)`, for all parameters and every `z`. Where `𝐅` takes
the junk value `0`, both sides are `0`. -/
theorem regularizedGeneralizedHypergeometric_conj (a b : Multiset ℂ) (z : ℂ) :
    regularizedGeneralizedHypergeometric (a.map conj) (b.map conj) (conj z) =
      conj (regularizedGeneralizedHypergeometric a b z) := by
  by_cases h : a.card = b.card + 1
  · have h' : (a.map conj).card = (b.map conj).card + 1 := by simpa using h
    have hiff : 1 - conj z ∈ slitPlane ↔ 1 - z ∈ slitPlane := by
      simpa using conj_mem_slitPlane (z := 1 - z)
    by_cases hz : 1 - z ∈ slitPlane
    · simpa using (isPrincipalContinuation_regularizedGeneralizedHypergeometric h.le).conj_conj
        |>.eqOn_regularizedGeneralizedHypergeometric h' (hiff.2 hz)
    · rw [regularizedGeneralizedHypergeometric_of_one_sub_notMem_slitPlane h hz,
        regularizedGeneralizedHypergeometric_of_one_sub_notMem_slitPlane h' (mt hiff.1 hz),
        map_zero]
  · rw [regularizedGeneralizedHypergeometric_of_card_ne h,
      regularizedGeneralizedHypergeometric_of_card_ne (by simpa using h),
      regularizedHGFun_map_conj]

/-- **Conjugation symmetry of the generalized hypergeometric function**:
`F(conj 𝐚; conj 𝐛; conj z) = conj F(𝐚; 𝐛; z)`, for all parameters and every `z`. -/
theorem generalizedHypergeometric_conj (a b : Multiset ℂ) (z : ℂ) :
    generalizedHypergeometric (a.map conj) (b.map conj) (conj z) =
      conj (generalizedHypergeometric a b z) := by
  simp only [generalizedHypergeometric_def, regularizedGeneralizedHypergeometric_conj, map_mul,
    map_multiset_prod, Multiset.map_map, Function.comp_def, Gamma_conj]

/-- `𝐅(𝐚; 𝐛; x)` is real when all the parameters and the argument `x` are real. -/
@[simp]
theorem regularizedGeneralizedHypergeometric_ofReal_im {a b : Multiset ℂ}
    (ha : ∀ x ∈ a, x.im = 0) (hb : ∀ x ∈ b, x.im = 0) (x : ℝ) :
    (regularizedGeneralizedHypergeometric a b x).im = 0 := by
  have hmap (s : Multiset ℂ) (hs : ∀ x ∈ s, x.im = 0) : s.map conj = s :=
    (Multiset.map_congr rfl fun x hx => conj_eq_iff_im.2 (hs x hx)).trans s.map_id'
  rw [← conj_eq_iff_im, ← regularizedGeneralizedHypergeometric_conj, hmap a ha, hmap b hb,
    conj_ofReal]

/-- `F(𝐚; 𝐛; x)` is real when all the parameters and the argument `x` are real. -/
@[simp]
theorem generalizedHypergeometric_ofReal_im {a b : Multiset ℂ}
    (ha : ∀ x ∈ a, x.im = 0) (hb : ∀ x ∈ b, x.im = 0) (x : ℝ) :
    (generalizedHypergeometric a b x).im = 0 := by
  have hΓ : conj (b.map Gamma).prod = (b.map Gamma).prod := by
    rw [map_multiset_prod, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun y hy => by
      rw [Function.comp_apply, ← Gamma_conj, conj_eq_iff_im.2 (hb y hy)])
  rw [← conj_eq_iff_im, generalizedHypergeometric_def, map_mul, hΓ,
    conj_eq_iff_im.2 (regularizedGeneralizedHypergeometric_ofReal_im ha hb x)]

end Complex
