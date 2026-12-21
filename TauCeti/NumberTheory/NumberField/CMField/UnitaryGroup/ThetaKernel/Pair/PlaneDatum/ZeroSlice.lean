/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Vacuum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.PlaneDatum

/-!
# The slice at `0` of a plane datum

Let `D` be a base-adapted isotropic splitting of a framed hermitian space `S′` over `S` along a
nonempty `p`, let `T′` be a framed hermitian space on `m′`, `σ : b ⊕ m′ ≃ n′` an identification
of the coordinates of `S′`, `y` an integral `b × n` matrix and `π : 𝔸_f → F` a map reading a set
`A` of finite places, with `F` nontrivial.

On the support of the plane row datum (`TauCeti.IsotropicSplitting.planeRowDatum`) the rows of
`y I^∨` and of `x` form a matrix in `GL_{n′}(O)`. Since `I^∨ K = 0` and `K^∨ K = 1`, such a
matrix cannot kill the frame `K` of the adapted frame of `D`, so the plane row datum vanishes at
every `x` with `x K = 0`. By the formula for the slices of a local datum standard in the adapted
frame (`TauCeti.IsotropicSplitting.IsBaseAdapted.apply_localDatum_homSource`), every family of
slices with the mixed law of the induced splitting of `Hom(S′, T′)` vanishes at `0` on the plane
datum. For the zero term of that splitting this is the vanishing of the term `CT_0` of the
constant term along `D` of the theta kernel at the plane datum
(`TauCeti.IsotropicSplitting.radicalThetaTerm_zero`), the hypothesis `CT_0 = 0` of the unfolding
of the constant term along isotropic lines.

We also record how the twisted rank `ν u^{⌊card n / 2⌋}` changes under a splitting: adding `p`
hyperbolic planes multiplies it by `u^{card p}`.

## Main results

* `TauCeti.IsotropicSplitting.mul_pow_card_div_two`: `ν u^{⌊card n / 2⌋}` is
  `ν u^{⌊card n₀ / 2⌋} u^{card p}` for an isotropic splitting along `p`.
* `TauCeti.IsotropicSplitting.planeRowDatum_eq_zero_of_mul_K_eq_zero`: the plane row datum
  vanishes at every `x` with `x K = 0`.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.apply_zero_planeDatum`: a family of slices with the
  mixed law of the induced splitting of `Hom(S′, T′)` vanishes at `0` on the plane datum.

## References

Roadmap: `ShortGRH/SiegelWeilAndRallisFormulasOnUnitaryGroups`, §6.8 (a) and the first step of
its method. Adapted from `New.Exchange.rankTwist_eq_mul_of_splitting` and
`New.Exchange.homSlice_zero_planeDatum` in `grh/src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean`
of https://github.com/lsernau/grh-lean at commit `72fead1` (Apache 2.0). There the twist is the
character `rankTwist ν n = ν υ₁^{card n / 2}` of `[U(1)]`, the splitting is along one line and the
slice is the slice at `0` of the datum; here the twist is stated in any monoid, the splitting has
any nonempty rank `p` and the slices are any family with the mixed law.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

/-- Adding the `p` hyperbolic planes of an isotropic splitting multiplies the twisted rank
`ν u^{⌊card n / 2⌋}` by `u^{card p}`. -/
theorem mul_pow_card_div_two {R : Type*} [CommRing R] [StarRing R] {n n₀ p : Type*} [Fintype n]
    [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
    {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R}
    (D : IsotropicSplitting A A₀ p) {M : Type*} [Monoid M] (ν u : M) :
    ν * u ^ (Fintype.card n / 2) = ν * u ^ (Fintype.card n₀ / 2) * u ^ Fintype.card p := by
  rw [D.card_eq, Nat.add_mul_div_left _ _ two_pos, pow_add, mul_assoc]

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {F : Type*} [CommRing F]
  [TopologicalSpace F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))}
  {π : 𝔸ᶠ[E] →+* F} {n n' p b m' : Type*} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] [Fintype p] [DecidableEq p] [Fintype b] [DecidableEq b] [Fintype m']
  [DecidableEq m'] {s : n → ℤˣ} {s' : n' → ℤˣ} {S : FramedHermitianSpace E s}
  {S' : FramedHermitianSpace E s'} {D : IsotropicSplitting S'.gram S.gram p}
  (hD : IsBaseAdapted S' S D) (h : ReadsAt O A π) (σ : b ⊕ m' ≃ n') (y : Matrix b n O)
  (χ : MulChar O ℂ) (hχ : IsLocallyConstant χ)

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`: on its support the rows of `y I^∨` and of `X` form an invertible
matrix, which cannot kill `K` since `I^∨ K = 0` and `K^∨ K = 1`. -/
theorem planeRowDatum_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F] {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    ext (i | i) j
    · simp only [map_apply, fromRows_apply_inl, coe_planeRow_apply, adaptedFrame_dualI,
        submatrix_apply, id_eq, M, fr]
    · simpa only [map_apply, fromRows_apply_inr, submatrix_apply, id_eq, of_apply, M] using
        congrFun (congrFun hx₀ i) j
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K,
      Matrix.mul_zero, hX, fromRows_zero]
    rfl
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rw [RingHom.map_det] at hmap
    exact hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    ext i j
    simpa only [Matrix.zero_apply, submatrix_apply, Equiv.apply_symm_apply, id_eq] using
      congrFun (congrFun hKσ.symm (σ.symm i)) j
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

/-- **The slice at `0` of a plane datum vanishes.** Let `D` be base-adapted along a nonempty `p`,
`F` nontrivial and `T` a family with the mixed law of the induced splitting of `Hom(S′, T′)` over
`Hom(S, T′)`. Then `T_0` vanishes on the plane datum of every Fock vector `v`. For the zero term
of that splitting this is `CT_0 = 0` for the constant term along `D` of the theta kernel. -/
theorem IsBaseAdapted.apply_zero_planeDatum [Nonempty p] [Nontrivial F]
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
      exact planeRowDatum_eq_zero_of_mul_K_eq_zero hD h σ y χ hχ (hX.trans (by
        ext; simp only [Pi.zero_apply, map_zero, of_apply, Matrix.zero_apply])))
    (fun _ ↦ by simp only [ZeroMemClass.coe_zero, _root_.zero_apply, Pi.zero_apply, ite_self]) v
  simpa [WeilData.planeDatum_def, Prod.mk_zero_zero] using h_slice

end IsotropicSplitting

end TauCeti
