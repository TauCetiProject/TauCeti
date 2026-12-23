/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.PartialMean
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Landherr

/-!
# Coefficients along the centre of a radical at self-dual lattices

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity, `V` and
`V₀` hermitian spaces over `E` with adelic frames, and `D` a rational isotropic splitting of `V`
over `V₀` along `p`. Let `f` be a continuous function on the adelic unitary group of `V` that is
left invariant under the rational points, and `f_{D,T}` its Fourier coefficient at `T ∈ M_p(E)`
along the centre of the unipotent radical of `D` (`TauCeti.IsotropicSplitting.centerCoeff`).

Let `J'` be the Gram matrix of a hermitian space with an adelic frame of signs `t`, let `μ ∈ E` and
let `k ∈ GL_p(𝔸_f)`. Suppose that the coefficients at `μ J'` vanish at all points
`n(c, b) m(q, g₀)` for which `q_f k` is a frame of `J'` at the finite places. Then the coefficient
at `μ T` vanishes at `n(c, b) m(q, g₀)` for every `T ∈ M_p(E)` that has a frame of signs `t` at the
infinite places and for which `q_f k` is a frame at the finite places. By Landherr's theorem,
`T = a* J' a` for some `a ∈ GL_p(E)`, and a rational Levi element moves `a` from the index to the
point
(`TauCeti.IsotropicSplitting.centerCoeff_conjTranspose_mul_mul_adelicUnipotent_mul_adelicLevi`).

## Main results

* `TauCeti.IsotropicSplitting.centerCoeff_smul_eq_zero_of_orthonormal`: the vanishing.

## References

Adapted from `New.Space.Splitting.centreCoeff_eq_zero_of_orthonormal` in
`src/New/Determinant/Exchange/StableSpacesStandardData.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the finite frame is `t⁻¹ q k`, with `k`
integral and `t` a fixed idele; here the finite frame is `q k` for an arbitrary
`k ∈ GL_p(𝔸_f)`, which plays the role of `t⁻¹ k`.
-/

public section

open Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  {j : Eˣ} (hj : star (j : E) = -j) {f : adelicUnitaryGroup E s → ℂ}
  (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g) (hf : Continuous f)

include hΓ hf

/-- **Vanishing at self-dual lattices.** Let `E` contain a primitive fourth and a primitive seventh
root of unity. Let `J'` be the Gram matrix of a hermitian space with an adelic frame of signs `t`,
let `μ ∈ E` and let `k ∈ GL_p(𝔸_f)`. Suppose that `f_{D, μ J'}` vanishes at `n(c, b) m(q, g₀)`
whenever the columns of `q_f k` are orthonormal for `J'`. Let `T ∈ M_p(E)` have a frame `x` of
signs `t` at the infinite places, and let the columns of `q_f k` be orthonormal for `T`. Then
`f_{D, μ T}` vanishes at `n(c, b) m(q, g₀)`. -/
theorem centerCoeff_smul_eq_zero_of_orthonormal {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {t : p → ℤˣ} (V' : FramedHermitianSpace E t) (μ : E)
    (k : GL p 𝔸ᶠ[E])
    (h_gram : ∀ c b (q : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) g₀,
      star (↑(q.2 * k) : Matrix p p 𝔸ᶠ[E]) * V'.gram.map (algebraMap E 𝔸ᶠ[E]) *
          (↑(q.2 * k) : Matrix p p 𝔸ᶠ[E]) = 1 →
        D.centerCoeff (μ • V'.gram) f (D.adelicUnipotent hj c b * D.adelicLevi (q, g₀)) = 0)
    {T : Matrix p p E} (x : GL p (InfiniteAdeleRing E))
    (hx : star (x : Matrix p p (InfiniteAdeleRing E)) * T.map (algebraMap E (InfiniteAdeleRing E)) *
      x = diagonal fun i ↦ ((t i : ℤ) : InfiniteAdeleRing E))
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    {q : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]} (g₀ : adelicUnitaryGroup E s₀)
    (hq : star (↑(q.2 * k) : Matrix p p 𝔸ᶠ[E]) * T.map (algebraMap E 𝔸ᶠ[E]) *
      (↑(q.2 * k) : Matrix p p 𝔸ᶠ[E]) = 1) :
    D.centerCoeff (μ • T) f (D.adelicUnipotent hj c b * D.adelicLevi (q, g₀)) = 0 := by
  -- `T` is the Gram matrix of a space with frame `(x, q_f k)`, so `T = a* J' a` with `a` rational
  obtain ⟨a, ha⟩ := V'.exists_star_mul_gram_mul_eq h₄ h₇
    { gram := T, frame := (x, q.2 * k), star_mul_gram_mul_fst := hx, star_mul_gram_mul_snd := hq }
  -- `ha` is about the Gram matrix of the space built from `T`, which is `T` by definition
  have hT : (a : Matrix p p E)ᴴ * V'.gram * a = T := ha
  have hμ : μ • T = (a : Matrix p p E)ᴴ * (μ • V'.gram) * a := by
    rw [← hT, Matrix.mul_smul, Matrix.smul_mul]
  rw [hμ, D.centerCoeff_conjTranspose_mul_mul_adelicUnipotent_mul_adelicLevi hj hΓ hf]
  refine h_gram _ _ _ _ ?_
  -- the columns of `a q_f k` are orthonormal for `J'`, because those of `q_f k` are for `a* J' a`
  rw [← hq, ← hT]
  simp [Matrix.map_mul, Matrix.mul_assoc, star_eq_conjTranspose, conjTranspose_mul,
    conjTranspose_map _ fun x ↦ algebraMap_star_comm x]

end TauCeti.IsotropicSplitting
