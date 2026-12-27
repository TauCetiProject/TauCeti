/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.HomLocalDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Integrable
public import TauCeti.NumberTheory.ThetaLift.StandardData.Tame
import TauCeti.NumberTheory.ThetaLift.StandardData.Frame

/-!
# Integrable terms of the standard row and column data

Let `D` be a base-adapted splitting of a framed hermitian space `V` over `V₀` along `p`, let `π`
read a set `A` of finite places disjoint from its conjugate, with values in a commutative ring `F`
with integral subring `O`, and let `L^∨` be the last block of dual rows of the adapted frame of `D`
over `O`. For a locally constant character `χ` of `O` and a Fock vector of finite moments, this file
shows that the local data of the following functions, supported on integral matrices `x`, have
integrable terms at every point of the parabolic subgroup of `D`, against weights of moderate growth
and for finite measures:

* the standard row datum `x ↦ χ⁻¹(det (L^∨; x))` of `L^∨`, read through `π`, for the pair `(V, T)`,
  where the rank of `V` is `#p` plus the rank of `T`;
* the transposed standard column datum `x ↦ χ⁻¹(det (L^∨ xᵀ))`, read through `π ∘ conj`, for a
  hermitian space `T` of rank `#p`.

The matrices `x` in the support satisfy the condition of
`TauCeti.IsotropicSplitting.hasIntegrableTerms_localDatum_adelicUnipotent_mul_adelicLevi`: the
matrix `x (K | I)` has a right inverse, where `K` and `I` are the first blocks of the adapted frame
read through the same map as `x`. In the second case already `x K` is invertible, since `L^∨` read
through `π` is the transpose of `K` read through `π ∘ conj`
(`TauCeti.IsotropicSplitting.adaptedFrame_dualL_eq_transpose`).

## Main results

* `TauCeti.IsotropicSplitting.IsBaseAdapted.hasIntegrableTerms_standardRowDatum`: the row datum.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.hasIntegrableTerms_standardColDatum`: the column datum.

## Attribution

Adapted from the integrability statements of
`New.Exchange.hasIntegrableTerms_and_centreCoeff_thetaLarge_eq_zero` and
`New.Exchange.hasIntegrableTerms_and_centreCoeff_thetaSmall_eq_zero` in
`src/New/Determinant/Exchange/LargeTriple.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). There the
character is the tame part of a split tame character of the norm-one torus; here `χ` is any locally
constant character of `O`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {n n₀ n' p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n']
  [DecidableEq n'] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ}
  {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} (W : WeilData Φ)
  (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {F : Type*} [CommRing F] [Nontrivial F] [TopologicalSpace F]
  [IsTopologicalRing F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}
  (χ : MulChar O ℂ) (hχ : IsLocallyConstant χ) {z : Matrix p n O} {j : Eˣ}
  (hj : star (j : E) = -j) (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
  (r : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
  (m : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) (g₀ : adelicUnitaryGroup E s₀)

section Row

variable {s' : n' → ℤˣ} {T : FramedHermitianSpace E s'}
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range)) [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)
  [MeasurableSpace (adelicUnitaryGroup E s')] (ν : Measure (adelicUnitaryGroup E s'))
  [IsFiniteMeasure ν] {y : adelicUnitaryGroup E s' → ℂ}

include hθ hθ₀ in
/-- **The terms of the standard row datum are integrable.** Let `D` be base-adapted, let `π` read a
set `A` of places disjoint from its conjugate, let `L^∨` be the last dual rows of the adapted frame
over `O`, and let `σ` order the columns of `V` as `p` followed by those of `T`. For a Fock vector
`v` of finite moments, the local datum of `v` and of the standard row datum of `L^∨` for a locally
constant character `χ` has integrable terms at every point `n(c, r) m(m, g₀)` of the parabolic
subgroup, against every weight of moderate growth, for every finite measure on `G(s′)`. Here `θ` is
invariant under the rational vectors of `Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)` for
a right-invariant finite measure on its core quotient, and `μ` is right-invariant. -/
theorem IsBaseAdapted.hasIntegrableTerms_standardRowDatum (hD : IsBaseAdapted V V₀ D)
    (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (hπ : ReadsAt O A π)
    (σ : p ⊕ n' ≃ n) (hz : z.map Subtype.val = (adaptedFrame hD hπ).dualL)
    (hy : T.HasModerateGrowth y)
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))}
    (hv : Fock.HasFiniteMoments v) :
    D.HasIntegrableTerms T W μ θ θ₀ a b h₄ h₇ ν
      (W.localDatum (pairSigns s' s) hc hπ
        (O.standardRowSchwartzBruhat hπ.isOpen hπ.isCompact χ hχ σ z) v)
      (D.adelicUnipotent hj c r * D.adelicLevi (m, g₀)) y := by
  refine D.hasIntegrableTerms_localDatum_adelicUnipotent_mul_adelicLevi T W μ h₄ h₇ a b hθ hθ₀ ν hy
    hc hπ _ hj c r m g₀ (fun x hx ↦ ?_) hv
  have hx_of : of (fun i j ↦ x (i, σ j)) = (of (Function.curry x)).submatrix id σ := by
    ext
    simp
  rw [Subring.standardRowSchwartzBruhat_apply, hx_of] at hx
  obtain ⟨R, hR⟩ := O.exists_mul_fromCols_mul_eq_one_of_standardRowDatum_ne_zero χ
    (adaptedFrame hD hπ) σ hz hx
  refine ⟨Rᵀ, ?_⟩
  rw [← transpose_mul, fromCols_map, ← adaptedFrame_K hD hπ, ← adaptedFrame_I hD hπ, hR,
    transpose_one]

end Row

section Col

variable {t : p → ℤˣ} {T : FramedHermitianSpace E t}
  (μ : Measure (((p × p → InfiniteAdeleRing E) × (p × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (p × p)).rationalVectors.range)) [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns t s₀) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((p × n₀ → InfiniteAdeleRing E) × (p × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)
  [MeasurableSpace (adelicUnitaryGroup E t)] (ν : Measure (adelicUnitaryGroup E t))
  [IsFiniteMeasure ν] {y : adelicUnitaryGroup E t → ℂ}

omit [IsTopologicalRing F] in
include hθ hθ₀ in
/-- **The terms of the standard column datum are integrable.** Let `D` be base-adapted, let `π` read
a set `A` of places disjoint from its conjugate, and let `L^∨` be the last dual rows of the adapted
frame over `O`. Let `T` have rank `#p`, and let `Ψ(x) = χ⁻¹(det (L^∨ xᵀ))` on integral `x` and `0`
elsewhere, the transposed standard column datum of `L^∨`. For a Fock vector `v` of finite moments,
the local datum of `v` and `Ψ`, read through `π ∘ conj` at the conjugate places, has integrable
terms at every point `n(c, r) m(m, g₀)` of the parabolic subgroup, against every weight of moderate
growth, for every finite measure on the adelic unitary group of `T`. The hypotheses on `θ`, `θ₀` and
`μ` are those of `TauCeti.IsotropicSplitting.IsBaseAdapted.hasIntegrableTerms_standardRowDatum`. -/
theorem IsBaseAdapted.hasIntegrableTerms_standardColDatum (hD : IsBaseAdapted V V₀ D)
    (hc : indicatorOne (K := E) (conjPlace ⁻¹' A) * star (indicatorOne (K := E) (conjPlace ⁻¹' A))
      = 0) (hπ : ReadsAt O A π) (hz : z.map Subtype.val = (adaptedFrame hD hπ).dualL)
    {Ψ : LocallyConstant.compactlySupported ℂ (p × n → F) ℂ}
    (hΨ : ∀ x, Ψ.val x = O.standardColDatum χ z (of fun i j ↦ x (j, i)))
    (hy : T.HasModerateGrowth y)
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))}
    (hv : Fock.HasFiniteMoments v) :
    D.HasIntegrableTerms T W μ θ θ₀ a b h₄ h₇ ν
      (W.localDatum (pairSigns t s) hc hπ.comp_star Ψ v)
      (D.adelicUnipotent hj c r * D.adelicLevi (m, g₀)) y := by
  refine D.hasIntegrableTerms_localDatum_adelicUnipotent_mul_adelicLevi T W μ h₄ h₇ a b hθ hθ₀ ν hy
    hc hπ.comp_star Ψ hj c r m g₀ (fun x hx ↦ ?_) hv
  have hx_of : of (fun i j ↦ x (j, i)) = (of (Function.curry x))ᵀ := by
    ext
    simp
  rw [hΨ, hx_of] at hx
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardColDatum_ne_zero_iff χ z).1 hx
  -- The transpose of `x K` is `L^∨ xᵀ`, an invertible matrix over `O`.
  have hK : (of (Function.curry x) * (adaptedFrame hD hπ.comp_star).K)ᵀ =
      (z * x₀).map Subtype.val := by
    rw [transpose_mul, ← adaptedFrame_dualL_eq_transpose hD hπ, ← hz, map_val_mul, hx₀]
  refine ⟨fromCols ((z * x₀)⁻¹.map Subtype.val) 0, ?_⟩
  rw [fromCols_map, ← adaptedFrame_K hD hπ.comp_star, mul_fromCols, transpose_fromCols, hK,
    fromCols_mul_fromRows, Matrix.zero_mul, add_zero, ← map_val_mul, nonsing_inv_mul _ hdet,
    Matrix.map_one _ O.coe_zero O.coe_one]

end Col

end IsotropicSplitting

end TauCeti
