/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AgreesOnCut
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.PartialMean
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.SiegelBracket
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.ParabolicAction
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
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
* `TauCeti.IsotropicSplitting.centerCoeff_j_smul_eq_zero_of_agreesOnCut`: for Weil data with
  `t = j α (conj α)` and `J'` the Gram matrix of a hermitian space with an adelic frame of signs
  `t'`, if `f_{D, j J'}` vanishes at the points `n(c, b) m(q, g₀)` at which the
  lattice of `q_f κ`, `κ ∈ GL_p(Ô)`, is self-dual for `j J'`, then `f_{D, j β}` vanishes at every
  point that agrees on a set `S` of finite places stable under conjugation with a point acting on
  `k` by some `γ`, when `(j β)[γ]` is unimodular at `S`, `(j β)[1]` is unimodular off `S`, and `β`
  has a frame of signs `t'` at the infinite places: the lattice glued from `γ` at `S` and `1` off
  `S` is self-dual.

## References

Adapted from `New.Space.Splitting.centreCoeff_eq_zero_of_orthonormal` in
`src/New/Determinant/Exchange/StableSpacesStandardData.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the finite frame is `t⁻¹ q k`, with `k`
integral and `t` a fixed idele; here the finite frame is `q k` for an arbitrary
`k ∈ GL_p(𝔸_f)`, which plays the role of `t⁻¹ k`.
`centerCoeff_j_smul_eq_zero_of_agreesOnCut` is adapted from
`centreCoeff_eq_zero_of_unimodular_on_compl` in the same file, where `S` is the complement of the
ramified places of a split tame character and its conjugates and the index is normalised by an
inverse different idele; here `S` is any set stable under conjugation and the index is `j β`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum Matrix
  NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

section General

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  {j : Eˣ} (hj : star (j : E) = -j) {f : adelicUnitaryGroup E s → ℂ}
  (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g) (hf : Continuous f)

/-- A matrix `β` over `E` with `x* β x = diag(t)` over the infinite adeles, for a sign vector `t`
and some `x ∈ GL_p(E_∞)`, is hermitian and invertible. -/
private theorem isHermitian_and_isUnit_of_star_mul_map_mul_eq_diagonal {t : p → ℤˣ}
    {β : Matrix p p E} (x : GL p (InfiniteAdeleRing E))
    (hx : star (x : Matrix p p (InfiniteAdeleRing E)) *
      β.map (algebraMap E (InfiniteAdeleRing E)) * x =
        diagonal fun i ↦ ((t i : ℤ) : InfiniteAdeleRing E)) :
    β.IsHermitian ∧ IsUnit β := by
  have h : IsSelfAdjoint (star (x : Matrix p p (InfiniteAdeleRing E)) *
      β.map (algebraMap E (InfiniteAdeleRing E)) * x) := by
    rw [hx]
    exact isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by simp)
  have hu := isUnit_diagonal_intCast_units (R := InfiniteAdeleRing E) t
  rw [← hx] at hu
  exact ⟨(isHermitian_map_iff (fun r ↦ algebraMap_star_comm r)
      (algebraMap E (InfiniteAdeleRing E)).injective).1 (x.isUnit.isSelfAdjoint_conjugate_iff'.1 h),
    (Matrix.isUnit_map_iff (algebraMap E (InfiniteAdeleRing E)) β).1
      (IsUnit.mul_iff.1 (IsUnit.mul_iff.1 hu).1).2⟩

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

/-- **Vanishing at unimodular lattices.** Let `E` contain primitive fourth and seventh roots of
unity, `W` Weil data with `t = j α (conj α)`, and `J'` the Gram matrix of a hermitian space with an
adelic frame of signs `t'`. Suppose that `f_{D, j J'}` vanishes at `n(c, b) m(q, g₀)` whenever the
lattice of `q_f κ` is self-dual for `j J'`, `(j J')[q_f κ] = 1`, for some `κ ∈ GL_p(Ô)`. Let `β`
have a frame of signs `t'` at the infinite places, with `(j β)[1] = t⁻¹ j β` unimodular off a set
`S` of finite places stable under conjugation. Let `X` agree on `S` with a point acting on the
finite adelic frame `k` by `γ`, with `(j β)[γ]` unimodular at `S`. Then `f_{D, j β}(X) = 0`. -/
theorem centerCoeff_j_smul_eq_zero_of_agreesOnCut {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : conjPlace ⁻¹' S = S)
    {t : p → ℤˣ} (V' : FramedHermitianSpace E t)
    (h_van : ∀ c b (q : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) g₀ (κ : GL p 𝔸ᶠ[E]),
      (∀ i j, (κ : Matrix p p 𝔸ᶠ[E]) i j ∈ integralAdeles (𝓞 E) E) →
      (∀ i j, ((κ⁻¹ : GL p 𝔸ᶠ[E]) : Matrix p p 𝔸ᶠ[E]) i j ∈ integralAdeles (𝓞 E) E) →
      W.siegelBracket (W.j • V'.gram) ((q.2 : Matrix p p 𝔸ᶠ[E]) * (κ : Matrix p p 𝔸ᶠ[E])) = 1 →
      D.centerCoeff (W.j • V'.gram) f (D.adelicUnipotent hj c b * D.adelicLevi (q, g₀)) = 0)
    {β : Matrix p p E} (x : GL p (InfiniteAdeleRing E))
    (hx : star (x : Matrix p p (InfiniteAdeleRing E)) *
      β.map (algebraMap E (InfiniteAdeleRing E)) * x =
        diagonal fun i ↦ ((t i : ℤ) : InfiniteAdeleRing E))
    (hβ : W.siegelBracket (W.j • β) (1 : Matrix p p 𝔸ᶠ[E]) ∈ (sIntegralAdeles (𝓞 E) E S).matrix)
    (hβ' : (W.siegelBracket (W.j • β) (1 : Matrix p p 𝔸ᶠ[E]))⁻¹ ∈
      (sIntegralAdeles (𝓞 E) E S).matrix)
    {X g : adelicUnitaryGroup E s} (hX : AgreesOnCut D hS X g) {γ : Matrix p p 𝔸ᶠ[E]}
    (hγ : ((adelicUnitaryGroup.finitePart E s g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
      D.finiteSplitting.k = D.finiteSplitting.k * γ)
    (hγS : W.siegelBracket (W.j • β) γ ∈ (sIntegralAdeles (𝓞 E) E Sᶜ).matrix)
    (hγS' : (W.siegelBracket (W.j • β) γ)⁻¹ ∈ (sIntegralAdeles (𝓞 E) E Sᶜ).matrix) :
    D.centerCoeff (W.j • β) f X = 0 := by
  -- `β` is hermitian and invertible, as it has the frame `x` at the infinite places
  obtain ⟨hβh, hβu⟩ := isHermitian_and_isUnit_of_star_mul_map_mul_eq_diagonal x hx
  have hdet : (W.j • β).det ≠ 0 := by
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ W.j_ne_zero) ((isUnit_iff_isUnit_det β).1 hβu).ne_zero
  have hT : (W.j • β)ᴴ = -(W.j • β) := by
    rw [conjTranspose_smul, hβh.eq, W.star_j, neg_smul]
  -- glue `γ` at `S` with `1` off `S`: an orthonormal basis `κ` of the glued lattice
  have hγu : IsUnit γ.det := (isUnit_iff_isUnit_det _).1
    (D.finiteSplitting.isUnit_of_mul_k (g := (adelicUnitaryGroup.finitePart E s g : GL n 𝔸ᶠ[E])) hγ)
  obtain ⟨κ, hκ, hκ', hκT⟩ := W.exists_siegelBracket_mul_eq_one h₄ h₇ hS hT hdet hγu hγS hγS' hβ hβ'
  -- `X = n(c, b) m((1, Q), g₀)`, where `Q` is the glued matrix
  have hXk := hX.finitePart_mul_k hγ
  obtain ⟨Q, hQ⟩ := D.finiteSplitting.isUnit_of_mul_k
    (g := (adelicUnitaryGroup.finitePart E s X : GL n 𝔸ᶠ[E])) hXk
  have h₁ : ((adelicUnitaryGroup.infinitePart E s X : GL n (InfiniteAdeleRing E)) :
      Matrix n n (InfiniteAdeleRing E)) * D.infiniteSplitting.k =
        D.infiniteSplitting.k * ((1 : GL p (InfiniteAdeleRing E)) : Matrix p p _) := by
    simpa [adelicUnitaryGroup.coe_infinitePart] using
      ((mem_frameStabilizer_iff_smul_mul_eq D).1 hX.mem_frameStabilizer).1
  obtain ⟨c, b, g₀, rfl⟩ := D.exists_eq_adelicUnipotent_mul_adelicLevi_of_mul_k hj (a := (1, Q)) h₁
    (by rw [hQ]; exact hXk)
  -- the columns of `Q κ α⁻¹` are orthonormal for `β`
  set a : GL p 𝔸ᶠ[E] := GeneralLinearGroup.scalar p W.α⁻¹
  have ha (M : Matrix p p 𝔸ᶠ[E]) : M * (a : Matrix p p 𝔸ᶠ[E]) = (↑W.α⁻¹ : 𝔸ᶠ[E]) • M := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [a, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, mul_diagonal,
      Matrix.smul_apply, smul_eq_mul, mul_comm]
  refine D.centerCoeff_smul_eq_zero_of_orthonormal hj hΓ hf h₄ h₇ V' W.j (κ * a)
    (fun c b q g₀ hq ↦ h_van c b q g₀ κ hκ hκ' ?_) x hx c b g₀ ?_
  · rw [W.siegelBracket_j_smul, ← ha]
    simpa [Units.val_mul, Matrix.mul_assoc, star_eq_conjTranspose] using hq
  · rw [W.siegelBracket_j_smul, ← ha, ← hQ] at hκT
    simpa [Units.val_mul, Matrix.mul_assoc, star_eq_conjTranspose] using hκT

end General

end TauCeti.IsotropicSplitting
