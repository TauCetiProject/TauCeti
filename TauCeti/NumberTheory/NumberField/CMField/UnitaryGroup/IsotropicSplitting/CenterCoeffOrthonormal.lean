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

Let `E` be a CM field, `V` and `V₀` hermitian spaces over `E` with adelic frames, and `D` a rational
isotropic splitting of `V` over `V₀` along `p`. Let `f` be a continuous function on the adelic
unitary group of `V` that is left invariant under the rational points, and `f_{D,T}` its Fourier
coefficient at `T ∈ M_p(E)` along the centre of the unipotent radical of `D`
(`TauCeti.IsotropicSplitting.centerCoeff`).

A rational Levi element `m(a, 1)` moves the matrix `a ∈ GL_p(E)` from the index to the point:
`f_{D, a* T a}(n(c, b) m(q, g₀)) = f_{D,T}(n(c a*, a b a*) m(a q, g₀))`. By Landherr's theorem, two
hermitian matrices with adelic frames of the same signs are related by such an `a`. So if the
coefficients at `μ J'` vanish at all points for which `q` is a frame of `J'` at the finite places,
where `J'` is the Gram matrix of one space, then they vanish for all matrices `T` with frames of the
same signs.

## Main results

* `TauCeti.IsotropicSplitting.centerCoeff_adelicUnipotent_mul_adelicLevi`: the first formula.
* `TauCeti.IsotropicSplitting.centerCoeff_smul_eq_zero_of_orthonormal`: the vanishing.

## References

Adapted from `New.Space.Splitting.centreCoeff_eq_zero_of_orthonormal` in
`src/New/Determinant/Exchange/StableSpacesStandardData.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the finite frame is `t⁻¹ q k`, with `k`
integral and `t` a fixed idele; here `t⁻¹ k` is any fixed finite matrix.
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

/-- **Moving a rational matrix from the index to the point.** For `a ∈ GL_p(E)`, the coefficient at
`a* T a` at the point `n(c, b) m(q, g₀)` is the coefficient at `T` at `n(c a*, a b a*) m(a q, g₀)`,
which is the point `m(a, 1) n(c, b) m(q, g₀)`. -/
theorem centerCoeff_adelicUnipotent_mul_adelicLevi (a : GL p E) (T : Matrix p p E)
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (q : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) (g₀ : adelicUnitaryGroup E s₀) :
    let a₁ := GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) a
    let a₂ := GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a
    D.centerCoeff ((a : Matrix p p E)ᴴ * T * a) f
        (D.adelicUnipotent hj c b * D.adelicLevi (q, g₀)) =
      D.centerCoeff T f (D.adelicUnipotent hj
        (c.1 * (a₁ : Matrix p p _)ᴴ, c.2 * (a₂ : Matrix p p _)ᴴ)
        ((a₁ : Matrix p p _) * b.1 * (a₁ : Matrix p p _)ᴴ,
          (a₂ : Matrix p p _) * b.2 * (a₂ : Matrix p p _)ᴴ) *
          D.adelicLevi ((a₁ * q.1, a₂ * q.2), g₀)) := by
  intro a₁ a₂
  have hconj := mul_inv_eq_iff_eq_mul.1
    (D.adelicLevi_mul_adelicUnipotent_mul_inv_adelicLevi hj ((a₁, a₂), 1) c b)
  have hlevi : D.adelicLevi ((a₁, a₂), 1) = V.rationalEmbedding (D.levi (a, 1)) := by
    rw [← D.adelicLevi_eq_rationalEmbedding, map_one]
  rw [← D.centerCoeff_rationalEmbedding_mul hΓ hf (D.levi_mul_k (a, 1)) T, ← hlevi, ← mul_assoc,
    hconj, mul_assoc, ← map_mul]
  simp [Prod.mul_def]

/-- **Vanishing at self-dual lattices.** Let `J'` be the Gram matrix of a hermitian space with an
adelic frame of signs `t`, let `μ ∈ E` and let `k ∈ GL_p(𝔸_f)`. Suppose that `f_{D, μ J'}` vanishes
at `n(c, b) m(q, g₀)` whenever the columns of `q_f k` are orthonormal for `J'`. Let the columns of
`q_f k` be orthonormal for `T ∈ M_p(E)`. Then `f_{D, μ T}` vanishes at `n(c, b) m(q, g₀)`, provided
it does so in the case that `T` has no frame of signs `t` at the infinite places.

If `T` has such a frame, Landherr's theorem gives `T = a* J' a` with `a` rational. The roots of
unity are a hypothesis of `TauCeti.FramedHermitianSpace.exists_star_mul_gram_mul_eq`. -/
theorem centerCoeff_smul_eq_zero_of_orthonormal {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {t : p → ℤˣ} (V' : FramedHermitianSpace E t) (μ : E)
    (k : GL p 𝔸ᶠ[E])
    (h_gram : ∀ c b (q : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) g₀,
      star (↑(q.2 * k) : Matrix p p 𝔸ᶠ[E]) * V'.gram.map (algebraMap E 𝔸ᶠ[E]) *
          (↑(q.2 * k) : Matrix p p 𝔸ᶠ[E]) = 1 →
        D.centerCoeff (μ • V'.gram) f (D.adelicUnipotent hj c b * D.adelicLevi (q, g₀)) = 0)
    {T : Matrix p p E} (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    {q : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]} (g₀ : adelicUnitaryGroup E s₀)
    (hq : star (↑(q.2 * k) : Matrix p p 𝔸ᶠ[E]) * T.map (algebraMap E 𝔸ᶠ[E]) *
      (↑(q.2 * k) : Matrix p p 𝔸ᶠ[E]) = 1)
    (h_inf : (¬∃ x : GL p (InfiniteAdeleRing E), star (x : Matrix p p (InfiniteAdeleRing E)) *
        T.map (algebraMap E (InfiniteAdeleRing E)) * x =
          diagonal fun i ↦ ((t i : ℤ) : InfiniteAdeleRing E)) →
      D.centerCoeff (μ • T) f (D.adelicUnipotent hj c b * D.adelicLevi (q, g₀)) = 0) :
    D.centerCoeff (μ • T) f (D.adelicUnipotent hj c b * D.adelicLevi (q, g₀)) = 0 := by
  by_cases h : ∃ x : GL p (InfiniteAdeleRing E), star (x : Matrix p p (InfiniteAdeleRing E)) *
      T.map (algebraMap E (InfiniteAdeleRing E)) * x =
        diagonal fun i ↦ ((t i : ℤ) : InfiniteAdeleRing E)
  swap
  · exact h_inf h
  obtain ⟨x, hx⟩ := h
  -- `T` is the Gram matrix of a space with frame `(x, q_f k)`, so `T = a* J' a` with `a` rational
  obtain ⟨a, ha⟩ := V'.exists_star_mul_gram_mul_eq h₄ h₇
    { gram := T, frame := (x, q.2 * k), star_mul_gram_mul_fst := hx, star_mul_gram_mul_snd := hq }
  -- `ha` is about the Gram matrix of the space built from `T`, which is `T` by definition
  have hT : (a : Matrix p p E)ᴴ * V'.gram * a = T := ha
  have hμ : μ • T = (a : Matrix p p E)ᴴ * (μ • V'.gram) * a := by
    rw [← hT, Matrix.mul_smul, Matrix.smul_mul]
  rw [hμ, D.centerCoeff_adelicUnipotent_mul_adelicLevi hj hΓ hf]
  refine h_gram _ _ _ _ ?_
  -- the columns of `a q_f k` are orthonormal for `J'`, because those of `q_f k` are for `a* J' a`
  rw [← hq, ← hT]
  simp [Matrix.map_mul, Matrix.mul_assoc, star_eq_conjTranspose, conjTranspose_mul,
    conjTranspose_map _ fun x ↦ algebraMap_star_comm x]

end TauCeti.IsotropicSplitting
