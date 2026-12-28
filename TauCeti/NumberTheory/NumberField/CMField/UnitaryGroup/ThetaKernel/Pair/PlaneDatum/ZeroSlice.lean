/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.ConstantTerm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.PlaneDatum

/-!
# The slice at `0` of a plane datum

Let `D` be a base-adapted isotropic splitting of a framed hermitian space `S′` over `S` along a
nonempty `p`, let `T′` be a framed hermitian space on `m′`, `σ : b ⊕ m′ ≃ n′` an identification
of the coordinates of `S′`, `y` an integral `b × n` matrix and `π : 𝔸_f → F` a map reading a set
`A` of finite places, with `F` nontrivial.

This file proves `CT_0 = 0` for the plane datum and for its translates `ω(m(u, g₀), g)` by the
Levi elements of `D`, where `CT_0` is the term at `0` of the constant term along `D` of the theta
kernel (`TauCeti.IsotropicSplitting.radicalThetaTerm`). This is the vanishing hypothesis of the
unfolding of the constant term along the large space `S′`: only the nonzero isotropic matrices
contribute to the constant term of the plane datum and of its Levi translates.

The plane row datum vanishes at every `x` with `x K = 0` for the frame `K` of the adapted frame of
`D` (`TauCeti.IsotropicSplitting.planeRowDatum_apply_eq_zero_of_mul_K_eq_zero`). By the formula
for the
slices of a local datum standard in the adapted frame
(`TauCeti.IsotropicSplitting.IsBaseAdapted.apply_localDatum_homSource`), every family of slices
with the mixed law of the induced splitting of `Hom(S′, T′)` then vanishes at `0` on the plane
datum. The Levi law of the slices (`TauCeti.IsotropicSplitting.homSlice_pairWeilRep_adelicLevi`)
carries this to the Levi translates.

## Main results

* `TauCeti.IsotropicSplitting.IsBaseAdapted.apply_zero_planeDatum_eq_zero`: a family of slices
  with the mixed law of the induced splitting of `Hom(S′, T′)` vanishes at `0` on the plane datum.
* `IsBaseAdapted.radicalThetaTerm_zero_pairWeilRep_adelicLevi_planeDatum_eq_zero` (in
  `TauCeti.IsotropicSplitting`): `CT_0` vanishes at the translates `ω(m(u, g₀), g)` of the plane
  datum, for any characters `a` and `b`.

## References

Adapted from `grh/src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of
https://github.com/lsernau/grh-lean at commit `72fead1` (Apache 2.0):
* `New.Exchange.homSlice_zero_planeDatum`, stated there for a splitting along one line and the
  slice at `0` of the datum; here the splitting has any nonempty rank `p` and the slices are any
  family with the mixed law;
* the `h_zero` step of `New.Exchange.exists_planeConstantTerm_eq_integral`, for the corollary on
  the Levi translates, stated there for the character `ν υ₁^{card n / 2}`; here the characters
  are arbitrary.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {F : Type*} [CommRing F]
  [TopologicalSpace F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))}
  {π : 𝔸ᶠ[E] →+* F} {n n' p b m' : Type*} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] [Fintype p] [DecidableEq p] [Fintype b] [DecidableEq b] [Fintype m']
  [DecidableEq m'] {s : n → ℤˣ} {s' : n' → ℤˣ} {S : FramedHermitianSpace E s}
  {S' : FramedHermitianSpace E s'} {D : IsotropicSplitting S'.gram S.gram p}
  (hD : IsBaseAdapted S' S D) (h : ReadsAt O A π) (σ : b ⊕ m' ≃ n') (y : Matrix b n O)
  (χ : MulChar O ℂ) (hχ : IsLocallyConstant χ)

/-- **The slice at `0` of a plane datum vanishes.** Let `D` be base-adapted along a nonempty `p`,
`F` nontrivial and `T` a family with the mixed law of the induced splitting of `Hom(S′, T′)` over
`Hom(S, T′)`. Then `T_0` vanishes on the plane datum of every Fock vector `v`. For the zero term
of that splitting this is `CT_0 = 0` for the constant term along `D` of the theta kernel. -/
theorem IsBaseAdapted.apply_zero_planeDatum_eq_zero [Nonempty p] [Nontrivial F]
    [DecidableEq (InfinitePlace E)] {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {t' : m' → ℤˣ}
    {T' : FramedHermitianSpace E t'}
    {T : ((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t' s)}
    (hT : (D.homSource T').IsMixedLaw W T)
    (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))) :
    T 0 (W.planeDatum hD hc h σ y χ hχ v) = 0 := by
  by_cases hT0 : T 0 = 0
  · simp only [hT0, _root_.zero_apply]
  obtain ⟨c, hcv⟩ :=
    (isAdapted_homSource D T' hD).exists_apply_dataWeilRep_dataVacuum_of_isMixedLaw W h₄ h₇ hT
  have hcD := hcv 0
  rw [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at hcD
  have h_slice := hD.apply_localDatum_homSource W h₄ h₇ hT hT0 hc h hcD
    (planeRowDatum hD h σ y χ hχ) 0 0 0 0
    (fun X hX ↦ by
      rw [IntegralFrame.stdDatum_apply, Pi.zero_apply, ite_self]
      exact planeRowDatum_apply_eq_zero_of_mul_K_eq_zero hD h σ y χ hχ (hX.trans (by
        ext; simp only [Pi.zero_apply, map_zero, of_apply, Matrix.zero_apply])))
    (fun _ ↦ by simp only [ZeroMemClass.coe_zero, _root_.zero_apply, Pi.zero_apply, ite_self]) v
  simpa [WeilData.planeDatum_def, Prod.mk_zero_zero] using h_slice

open ReproducingModel WeilData GlobalNumberFields HeckeCharacter in
/-- **`CT_0` vanishes on the Levi translates of a plane datum.** Let `D` be base-adapted along a
nonempty `p`, `F` nontrivial, `θ` a lattice-invariant functional and `θ₀` a theta functional. For
all characters `a` and `b` of `U(1)`, every Levi element `m(u, g₀)` of `D`, every `g ∈ G(t′)` and
every Fock vector `v`, the term `CT_0` of the constant term along `D` of the theta kernel with
characters `a` and `b` vanishes at `ω_{a,b}(m(u, g₀), g)` of the plane datum of `v`. -/
theorem IsBaseAdapted.radicalThetaTerm_zero_pairWeilRep_adelicLevi_planeDatum_eq_zero
    [Nonempty p] [Nontrivial F]
    [DecidableEq (InfinitePlace E)] {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {t' : m' → ℤˣ}
    {T' : FramedHermitianSpace E t'}
    (μ : MeasureTheory.Measure (((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (m' × p)).rationalVectors.range))
    [μ.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (S'.hom T').rationalVectors θ)
    {ν₀ : MeasureTheory.Measure (((m' × n → InfiniteAdeleRing E) × (m' × n → 𝔸ᶠ[E])) ⧸
      (S.hom T').rationalVectors.range)}
    [MeasureTheory.IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant]
    (hθ₀ : IsThetaFunctional (S.hom T').rationalVectors ν₀ θ₀)
    (a b : normOneAutomorphicCharacters E)
    (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0)
    (u : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) (g₀ : adelicUnitaryGroup E s)
    (g : adelicUnitaryGroup E t')
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))) :
    D.radicalThetaTerm T' W μ θ θ₀ a b h₄ h₇ 0
      (W.pairWeilRep s' t' a b h₄ h₇ (D.adelicLevi (u, g₀), g)
        (W.planeDatum hD hc h σ y χ hχ v)) = 0 := by
  rw [D.radicalThetaTerm_zero T' W μ _ _ h₄ h₇ hθ hθ₀, ← homSlice_zero,
    ← div_mul_cancel a (normOneAutomorphicRestriction W.υ ^ Fintype.card p),
    D.homSlice_pairWeilRep_adelicLevi T' W μ hθ h₄ h₇ hθ₀]
  simp only [Prod.fst_zero, Prod.snd_zero, Matrix.mul_zero, Matrix.zero_mul, Prod.mk_zero_zero,
    homSlice_zero, ← slice_zero,
    hD.apply_zero_planeDatum_eq_zero h σ y χ hχ W h₄ h₇
      ((D.homSource T').isMixedLaw_slice W μ hθ hθ₀) hc,
    map_zero, smul_zero]

end IsotropicSplitting

end TauCeti
