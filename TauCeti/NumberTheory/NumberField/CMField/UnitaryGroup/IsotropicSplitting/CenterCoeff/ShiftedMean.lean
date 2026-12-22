/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AgreesOnCut
public import
  TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.CenterCoeff.Integrality

/-!
# A nonzero shifted mean bounds the Siegel bracket

Let `E` be a CM field, `D` a rational isotropic splitting of a hermitian space `V` over `V₀` along
`p`, `f` a function on `G(s)` left invariant under the rational points, and `S` a set of finite
places stable under conjugation. The shifted mean `φ⁺_X` (`TauCeti.IsotropicSplitting.shiftedMean`)
of the Fourier coefficient of `f` along the centre at `T` averages that coefficient over the line
shifts `n_u(b) n_v(a) X`.

If `φ⁺_X ≠ 0`, one of its terms does not vanish. Line shifts fix the finite adelic frame of `D`
(`TauCeti.IsotropicSplitting.finitePart_adelicLineShift_mul_k`) and preserve agreement on `S`
(`TauCeti.IsotropicSplitting.AgreesOnCut.adelicLineShift_mul`), so when `X` agrees on `S` with a
point `g` acting on the frame by `c`, the point `n_u(b) n_v(a) X` agrees on `S` with a point acting
on the frame by `c`, and the integrality of the Siegel bracket at a nonzero coefficient
(`TauCeti.IsotropicSplitting.siegelBracket_mem_matrix_sIntegralAdeles_of_centerCoeff_ne_zero`)
applies there.

## Main results

* `TauCeti.IsotropicSplitting.siegelBracket_mem_matrix_sIntegralAdeles_of_shiftedMean_ne_zero`:
  if `φ⁺_X ≠ 0` and `X` agrees on `S` with a point whose finite component acts on the finite
  adelic frame by `c`, then the Siegel bracket `T[c] = t₀⁻¹ c* T c` is integral at `S`.

## References

This adapts `New.Exchange.StraightPoint.exists_centreCoeff_ne_zero` and
`New.Exchange.StraightPoint.isIntMatrix_siegelBracket` in
`src/Lib/SiegelWeil/SingularForms/UnimodularCoefficients.lean` of
leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0), which descends from
grh-lean (https://github.com/lsernau/grh-lean). There the point is a straight point of a pair of
splittings; here it is any point that agrees on `S` with one acting on the frame.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum Matrix
  NumberField NumberField.IsCMField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  {f : adelicUnitaryGroup E s → ℂ} {S : Set (HeightOneSpectrum (𝓞 E))}
  (hS : conjPlace ⁻¹' S = S)

/-- **A nonzero shifted mean bounds the lattice by its dual.** Let `f` be left invariant under the
rational points and right invariant under the points of `K₀` supported on `S`, and let the finite
frame of `D` be integral. If the shifted mean `φ⁺_X` does not vanish and `X` agrees on `S` with a
point `g` whose finite component acts on the finite adelic frame of `D` by `c`, then the Siegel
bracket `T[c] = t₀⁻¹ c* T c` is integral at the places of `S`. -/
theorem siegelBracket_mem_matrix_sIntegralAdeles_of_shiftedMean_ne_zero {Φ : CMType E}
    (W : WeilData Φ) (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g)
    (hK : ∀ h ∈ integralAdelicUnitaryGroup E n ⊓ finiteAdelicUnitaryGroup.supportedOn E n S,
      ∀ x, f (x * adelicUnitaryGroup.ofFinite E s h) = f x)
    (hk : ∀ i j, D.finiteSplitting.k i j ∈ integralAdeles (𝓞 E) E) {j : Eˣ}
    (hj : star (j : E) = -j) (u v : Matrix n₀ Unit E) {T : Matrix p p E}
    {X g : adelicUnitaryGroup E s} (hX : AgreesOnCut D hS X g) {c : Matrix p p 𝔸ᶠ[E]}
    (hg : ((adelicUnitaryGroup.finitePart E s g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
      D.finiteSplitting.k = D.finiteSplitting.k * c)
    (h_ne : D.shiftedMean hj u v T f X ≠ 0) :
    W.siegelBracket T c ∈ (sIntegralAdeles (𝓞 E) E Sᶜ).matrix := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h_ne
  -- a nonzero mean has a nonzero term
  obtain ⟨b, hb⟩ : ∃ b, D.centerCoeff T f
      (D.adelicLineShift hj u b * (D.adelicLineShift hj v a * X)) ≠ 0 := by
    by_contra h
    push Not at h
    refine ha ?_
    rw [Pi.zero_apply, shiftedMean_def, partialMean_def, AddSubgroup.quotientMean_def]
    simp only [h, MeasureTheory.integral_zero]
  have hY := (hX.adelicLineShift_mul hj v a).adelicLineShift_mul hj u b
  refine D.siegelBracket_mem_matrix_sIntegralAdeles_of_centerCoeff_ne_zero hS W hΓ hK hk
    hY.cut_eq ?_ hb
  rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, hg, ← Matrix.mul_assoc _ D.finiteSplitting.k,
    D.finitePart_adelicLineShift_mul_k hj v a, ← Matrix.mul_assoc,
    D.finitePart_adelicLineShift_mul_k hj u b]

end TauCeti.IsotropicSplitting
