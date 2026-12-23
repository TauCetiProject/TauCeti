/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.CenterCoeff.NegativeForms
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.CenterCoeff.RealSlice
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.FiniteData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Integrable.StandardData

/-!
# Vanishing central coefficients of the large and small theta integrals

Let `D` be a base-adapted splitting of a framed hermitian space `V` over `V₀` along `p`, let `S` be
a nonempty finite set of finite places disjoint from its conjugate, and let `z` be the block `L^∨`
of dual rows of the adapted frame of `D` at `S`, a matrix over `𝒪_S = ∏_{v ∈ S} 𝒪_v`. The exchange
identity (`TauCeti.WeilData.RowColExchangeIdentity`) compares two theta integrals on the standard
row and column data of `z`: `I_large` for a pair `(V, T)` with `V` of rank `#p` plus the rank of
`T`, and `I_small` for a pair `(V, T)` with `T` of rank `#p`. For a Fock vector `v` of finite
moments, this file shows that their Fourier coefficients at `j β` along the centre of the unipotent
radical of `D` vanish on the parabolic subgroup if, at some infinite place `w`, the matrix `β` is
not of the form `C* diag(t) C` for

* signs `t` such that the real slices of `v` are supported on matrices whose Gram matrices at `w`
  are of this form, for `I_large(v, ·)`;
* the signs `t` of `T`, for `I_small(v, ·)`.

In both cases the slice at `0` of the induced splitting of `Hom(V, T)` over `Hom(V₀, T)` is assumed
to be nonzero. The coefficients of `I_large(v, ·)` also vanish when `β` is not of the form
`-C* C` at `w`, for any `v`, if the character of the theta integrals has weight `e` with
`#n / 2 - #p - e_w` less than the number of positive signs of `V₀`, and `T` has at least `#p`
more negative signs than `V₀`.

## Main results

* `TauCeti.IsotropicSplitting.IsBaseAdapted.centerCoeff_thetaLarge_eq_zero`: the large integral.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.centerCoeff_thetaSmall_eq_zero`: the small integral.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.centerCoeff_thetaLarge_eq_zero_of_not_posSemidef_neg`:
  the large integral at forms that are not negative semidefinite.

## Attribution

Ported from `New.Exchange.hasIntegrableTerms_and_centreCoeff_thetaLarge_eq_zero` and
`New.Exchange.hasIntegrableTerms_and_centreCoeff_thetaSmall_eq_zero` in
`src/New/Determinant/Exchange/LargeTriple.lean`, and from the second case of
`New.Exchange.exists_centreCoeff_eq_mul_of_isPeriodIdentity` there (through
`New.Exchange.centreCoeff_eq_zero_of_not_representedBy` in
`src/New/Determinant/Exchange/NegativeIndices.lean`), of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). There the
character of the standard data is the tame part of the character of the theta integrals; here the
two are independent.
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
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) (ν : normOneAutomorphicCharacters E)
  {S : Set (HeightOneSpectrum (𝓞 E))} [Nonempty S] (hSf : S.Finite)
  (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
  (χ : MulChar (piIntegers E S) ℂ) (hχ : IsLocallyConstant χ) {z : Matrix p n (piIntegers E S)}
  (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
  (r : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
  (m : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) (g₀ : adelicUnitaryGroup E s₀)

section Large

variable {s' : n' → ℤˣ} {T : FramedHermitianSpace E s'}
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range)) [IsProbabilityMeasure μ]
  [μ.IsAddRightInvariant] {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)
  [MeasurableSpace (adelicUnitaryGroup E s')] [OpensMeasurableSpace (adelicUnitaryGroup E s')]
  (ρ : Measure (adelicUnitaryGroup E s')) [IsFiniteMeasure (T.rationalPoints.cutoffMeasure ρ)]

include hθ₀ in
/-- **Vanishing central coefficients of the large theta integral.** Let `D` be base-adapted with
nonzero slice at `0`, let `z` be the dual rows `L^∨` of its adapted frame at `S`, let `σ` order the
columns of `V` as `p` followed by those of `T`, let `χ` be a locally constant character of `𝒪_S`,
and let `t` be signs on a finite set `q`. Let `v` be a Fock vector of finite moments such that every
real matrix at which its value in the real mixed model does not vanish has, at the infinite place
`w`, a Gram matrix of the form `C* diag(t) C` for the signs `s′` of `T`. If `β ∈ M_p(E)` is not of
this form at `w`, the Fourier coefficient at `j β` along the centre of `I_large(v, row datum of z)`
vanishes at every point `n(c, r) m(m, g₀)` of the parabolic subgroup. Here `θ` is invariant under
the rational vectors of `Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)` for a
right-invariant probability measure on its core quotient, `μ` is a right-invariant probability
measure, and the measure of the theta integral on `[U(T)]` is finite. -/
theorem IsBaseAdapted.centerCoeff_thetaLarge_eq_zero (hD : IsBaseAdapted V V₀ D)
    (hT0 : (D.homSource T).slice W μ θ θ₀ 0 ≠ 0) (σ : p ⊕ n' ≃ n)
    (hz : z.map Subtype.val = (adaptedFrame hD (readsAt_restrictAt hSf)).dualL)
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))}
    (hv : Fock.HasFiniteMoments v) {q : Type*} [Fintype q] [DecidableEq q] {t : q → ℤˣ}
    {w : InfinitePlace E} (h_slice : ∀ x : InfinitePlace E × (n' × p) → ℂ,
      ((isAdapted_homSource D T hD).mixedModel W h₄ h₇
        ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀) hT0).slice x v ≠ 0 →
      ∃ C : Matrix q p ℂ, (of fun i c ↦ x (w, (i, c)))ᴴ *
          diagonal (fun i ↦ ((s' i : ℤ) : ℂ)) * (of fun i c ↦ x (w, (i, c))) =
        Cᴴ * diagonal (fun i ↦ ((t i : ℤ) : ℂ)) * C)
    {β : Matrix p p E} (hβ : ∀ C : Matrix q p ℂ,
      β.map (Φ.embedding w) ≠ Cᴴ * diagonal (fun i ↦ ((t i : ℤ) : ℂ)) * C) :
    D.centerCoeff (W.j • β) (W.thetaLarge h₄ h₇ ν hSf hS hθ ρ v
        ((piIntegers E S).standardRowSchwartzBruhat (readsAt_restrictAt hSf).isOpen
          (readsAt_restrictAt hSf).isCompact χ hχ σ z))
      (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j c r * D.adelicLevi (m, g₀)) =
        0 := by
  have hf := hD.hasIntegrableTerms_standardRowDatum W
    (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
    (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) h₄ h₇ χ hχ
    (j := Units.mk0 W.j W.j_ne_zero) W.star_j c r m g₀ μ hθ hθ₀ (T.rationalPoints.cutoffMeasure ρ)
    hS (readsAt_restrictAt hSf) σ hz (T.hasModerateGrowth_const (1 : ℂ)) hv
  rw [localDatum_def] at hf
  refine (congrArg (fun f ↦ D.centerCoeff (W.j • β) f _) (funext fun k ↦ ?_)).trans
    (hD.centerCoeff_integral_eq_zero_of_slice W μ _ _ h₄ h₇ hθ hθ₀ hT0 hf
      aestronglyMeasurable_const h_slice hβ)
  simp only [thetaLarge_apply, localDatum_def, mul_one]

end Large

section NotNegative

variable {s' : n' → ℤˣ} {T : FramedHermitianSpace E s'}
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range)) [IsProbabilityMeasure μ]
  [μ.IsAddRightInvariant] {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)
  (ρ : Measure (adelicUnitaryGroup E s')) [ρ.IsHaarMeasure]
  [IsFiniteMeasure (T.rationalPoints.cutoffMeasure ρ)]

include μ hθ₀ in
open scoped ComplexOrder in
/-- **Vanishing central coefficients of the large theta integral at forms that are not negative.**
Let `D` be base-adapted, `z` the dual rows `L^∨` of its adapted frame at `S` and `σ` order the
columns of `V` as `p` followed by those of `T`. Let the character `ν` of the theta integrals have
weight `e` (it is the weight character of `e` on the norm-one ideles with trivial finite part), let
`#n / 2 = k + #p`, and suppose that at the infinite place `w` the integer `k - e_w` is less than
the number of positive signs of `V₀`, and that `T` has at least `#p` more negative signs than
`V₀`. If `-β` is not positive semidefinite at `w`, then for every Fock vector `v` of finite moments
the Fourier coefficient at `j β` along the centre of `I_large(v, row datum of z)` vanishes at every
point `n(c, r) m(m, g₀)` of the parabolic subgroup. Here `θ` is invariant under the
rational vectors of `Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)` for a right-invariant
probability measure on its core quotient, `μ` is a right-invariant probability measure, and `ρ` is
a Haar measure whose cutoff measure on `[U(T)]` is finite. -/
theorem IsBaseAdapted.centerCoeff_thetaLarge_eq_zero_of_not_posSemidef_neg
    (hD : IsBaseAdapted V V₀ D) (σ : p ⊕ n' ≃ n)
    (hz : z.map Subtype.val = (adaptedFrame hD (readsAt_restrictAt hSf)).dualL)
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))}
    (hv : Fock.HasFiniteMoments v) {e : InfinitePlace E → ℤ}
    (hν : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 → (ν.val x : ℂ) = Φ.normOneWeightCharacter e x)
    {k : ℕ} (hk : Fintype.card n / 2 = k + Fintype.card p) {w : InfinitePlace E}
    (hw : (k : ℤ) - e w < Fintype.card {i // s₀ i = 1})
    (hcard : Fintype.card p + Fintype.card {i // s₀ i = -1} ≤ Fintype.card {i // s' i = -1})
    {β : Matrix p p E} (hβ : ¬ (-(β.map (Φ.embedding w))).PosSemidef) :
    D.centerCoeff (W.j • β) (W.thetaLarge h₄ h₇ ν hSf hS hθ ρ v
        ((piIntegers E S).standardRowSchwartzBruhat (readsAt_restrictAt hSf).isOpen
          (readsAt_restrictAt hSf).isCompact χ hχ σ z))
      (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j c r * D.adelicLevi (m, g₀)) =
        0 := by
  have hf := hD.hasIntegrableTerms_standardRowDatum W
    (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
    (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) h₄ h₇ χ hχ
    (j := Units.mk0 W.j W.j_ne_zero) W.star_j c r m g₀ μ hθ hθ₀ (T.rationalPoints.cutoffMeasure ρ)
    hS (readsAt_restrictAt hSf) σ hz (T.hasModerateGrowth_const (1 : ℂ)) hv
  rw [localDatum_def, hk, pow_add, ← mul_assoc] at hf
  refine (congrArg (fun f ↦ D.centerCoeff (W.j • β) f _) (funext fun g ↦ ?_)).trans
    (D.centerCoeff_integral_eq_zero_of_not_posSemidef_neg T W μ _ _ h₄ h₇ hθ hθ₀
      (γ := -e + (k : ℤ) • 1) (fun x hx ↦ ?_) hf hβ ?_ hcard)
  · simp only [thetaLarge_apply, localDatum_def, hk, pow_add, mul_assoc]
  swap
  · simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    omega
  -- The splitting character has weight `1` on the norm-one ideles with trivial finite part.
  have hυ : ((normOneAutomorphicRestriction W.υ).val x : ℂ) = Φ.normOneWeightCharacter 1 x := by
    rw [normOneAutomorphicRestriction_apply_eq_toUnits, Circle.toUnits_apply, Units.val_mk0,
      (W.isSplitting.hasWeightTamePart_normOneRestriction (Q := ∅)).apply_of_toFiniteIdele_eq_one
        x hx]
  rw [CMType.normOneWeightCharacter_add, CMType.normOneWeightCharacter_neg,
    CMType.normOneWeightCharacter_zsmul]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, _root_.mul_apply,
    _root_.inv_apply, _root_.pow_apply, Units.val_mul, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val, hυ, hν x hx, Circle.coe_mul, Circle.coe_inv, Circle.coe_pow,
    zpow_natCast]

end NotNegative

section Small

variable {t : p → ℤˣ} {T : FramedHermitianSpace E t}
  (μ : Measure (((p × p → InfiniteAdeleRing E) × (p × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (p × p)).rationalVectors.range)) [IsProbabilityMeasure μ]
  [μ.IsAddRightInvariant] {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
  {θ₀ : W.spaceOfData (pairSigns t s₀) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((p × n₀ → InfiniteAdeleRing E) × (p × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)
  [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)]
  (ρ : Measure (adelicUnitaryGroup E t)) [IsFiniteMeasure (T.rationalPoints.cutoffMeasure ρ)]

include hθ₀ in
/-- **Vanishing central coefficients of the small theta integral.** Let `D` be base-adapted with
nonzero slice at `0`, let `z` be the dual rows `L^∨` of its adapted frame at `S`, let `χ` be a
locally constant character of `𝒪_S`, and let `T` be a space of rank `#p` with signs `t`. If
`β ∈ M_p(E)` is not of the form `C* diag(t) C` at some infinite place, then for every Fock vector
`v` of finite moments the Fourier coefficient at `j β` along the centre of
`I_small(v, column datum of z)` vanishes at every point `n(c, r) m(m, g₀)` of the parabolic
subgroup. The hypotheses on `θ`, `θ₀` and the measures are those of
`TauCeti.IsotropicSplitting.IsBaseAdapted.centerCoeff_thetaLarge_eq_zero`. -/
theorem IsBaseAdapted.centerCoeff_thetaSmall_eq_zero (hD : IsBaseAdapted V V₀ D)
    (hT0 : (D.homSource T).slice W μ θ θ₀ 0 ≠ 0)
    (hz : z.map Subtype.val = (adaptedFrame hD (readsAt_restrictAt hSf)).dualL)
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))}
    (hv : Fock.HasFiniteMoments v) {w : InfinitePlace E} {β : Matrix p p E}
    (hβ : ∀ C : Matrix p p ℂ,
      β.map (Φ.embedding w) ≠ Cᴴ * diagonal (fun i ↦ ((t i : ℤ) : ℂ)) * C) :
    D.centerCoeff (W.j • β) (W.thetaSmall h₄ h₇ ν hSf hS hθ ρ v
        ((piIntegers E S).standardColSchwartzBruhat (readsAt_restrictAt hSf).isOpen
          (readsAt_restrictAt hSf).isCompact χ hχ z))
      (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j c r * D.adelicLevi (m, g₀)) =
        0 := by
  have hf := hD.hasIntegrableTerms_standardColDatum W
    (ν * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
    (normOneAutomorphicRestriction W.υ ^ Fintype.card p) h₄ h₇ χ
    (j := Units.mk0 W.j W.j_ne_zero) W.star_j c r m g₀ μ hθ hθ₀ (T.rationalPoints.cutoffMeasure ρ)
    (indicatorOne_preimage_conjPlace_mul_star_eq_zero hS) (readsAt_restrictAt hSf) hz
    (Ψ := LocallyConstant.compactlySupported.congrLeftₗ ℂ ℂ
      (Homeomorph.piCongrLeft (Y := fun _ ↦ ∀ w : S, w.val.adicCompletion E)
        (Equiv.prodComm n p)) ((piIntegers E S).standardColSchwartzBruhat
          (readsAt_restrictAt hSf).isOpen (readsAt_restrictAt hSf).isCompact χ hχ z))
    (fun x ↦ by
      -- Reindexing along `Equiv.prodComm` swaps the two indices of `x`.
      simp only [LocallyConstant.compactlySupported.congrLeftₗ_apply,
        Subring.standardColSchwartzBruhat_apply, Homeomorph.piCongrLeft_symm_apply,
        Equiv.prodComm_apply, Prod.swap_prod_mk]) (T.hasModerateGrowth_const (1 : ℂ)) hv
  rw [localDatum_def] at hf
  -- The Gram matrix of every real matrix is represented by the signs of `T`.
  refine (congrArg (fun f ↦ D.centerCoeff (W.j • β) f _) (funext fun k ↦ ?_)).trans
    (hD.centerCoeff_integral_eq_zero_of_slice W μ _ _ h₄ h₇ hθ hθ₀ hT0 hf
      aestronglyMeasurable_const (fun _ _ ↦ ⟨_, rfl⟩) hβ)
  simp only [thetaSmall_apply, localDatum_def, mul_one]

end Small

end IsotropicSplitting

end TauCeti
