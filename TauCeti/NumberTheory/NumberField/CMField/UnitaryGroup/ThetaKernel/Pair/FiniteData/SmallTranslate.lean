/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.FiniteData
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Decay.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum.WeilAction
import TauCeti.NumberTheory.NumberField.Global.Ideles.CM

/-!
# Translating the small theta integral by finite points

Let `E` be a CM field with Weil data of splitting character `υ`, `S` a finite set of finite places
containing no place together with its conjugate, `X` a hermitian space of rank `m` and `U` one of
rank `b`. The small theta integral `I_small(y, f')` (`TauCeti.WeilData.thetaSmall`) of a function
`f'` of `m × b` matrices at `S` is equivariant under the finite points `g` of `U(X)` that are
integral outside `S ∪ conj S`: translating `f'` by `g_S` is translating the integral by `g`, up to
the scalar `(υ |·|^{1/2})(det g_S)^{#b}`. Here `g_S` is the matrix equal to `g` at the places of
`S` and to `1` elsewhere.

The proof writes the translate of `f'` as the action of `(g, 1)` on the local datum of the
transpose of `f'` (`TauCeti.WeilData.pairWeilRep_ofFinite_localDatum`), and moves that action
through the theta integral (`thetaIntegral_omega`). The scalar left over is computed from
`υ(det g) = υ(det g_S)²`: the cut of `g` along `S ∪ conj S` is the product of its cuts along `S`
and `conj S`, `υ` takes the same value on their determinants as `υ(conj x) = υ(x)⁻¹`, and `υ` is
trivial on the determinant of the integral part of `g` outside `S ∪ conj S`.

## Main results

* `TauCeti.WeilData.finitePart_det_eq_sq`: `υ(det g) = υ(det g_S)²`.
* `TauCeti.WeilData.thetaSmall_compactlySupportedRep`:
  `I_small(y, g_S · f')(x) = (υ |·|^{1/2})(det g_S)^{#b} · I_small(y, f')(x g)`, where
  `(g_S · f')(z) = f'(g_S⁻¹ z)` is the translate of `f'` by `(g_S, 1)` acting through
  `kroneckerHom`.

## Attribution

`TauCeti.WeilData.thetaSmall_compactlySupportedRep` is adapted from
`New.Exchange.thetaSmall_translate_mul` in `src/New/Determinant/Exchange/EquivariantDifference.lean`
of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix Matrix.GeneralLinearGroup NumberField MeasureTheory
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing ComplexConjugate Kronecker

namespace TauCeti

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {m b : Type*} [Fintype m] [DecidableEq m] [Fintype b] [DecidableEq b] {s : m → ℤˣ}

open ReproducingModel

namespace WeilData

variable [DecidableEq (InfinitePlace E)] {Φ : CMType E} (W : WeilData Φ)

omit [DecidableEq (InfinitePlace E)] in
/-- For `g ∈ G_f` integral outside `S ∪ conj S`, `υ(det g) = υ(det g_S)²`, where `g_S` is the matrix
equal to `g` at the places of `S` and to `1` elsewhere. -/
theorem finitePart_det_eq_sq {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {g : finiteAdelicUnitaryGroup E m}
    (hg : g ∈ finiteAdelicUnitaryGroup.integralOn E m (S ∪ conjPlace ⁻¹' S)ᶜ) :
    W.υ.finitePart (GeneralLinearGroup.det (g : GL m 𝔸ᶠ[E])) =
      W.υ.finitePart (GeneralLinearGroup.det
        ((isIdempotentElem_indicatorOne S).cutGL (g : GL m 𝔸ᶠ[E]))) ^ 2 := by
  set T := S ∪ conjPlace ⁻¹' S
  have hT : conjPlace ⁻¹' T = T := Function.Involutive.preimage_union_preimage conjPlace_conjPlace S
  have hTc : conjPlace ⁻¹' Tᶜ = Tᶜ := by rw [Set.preimage_compl, hT]
  -- The cut along `T` is the product of the cuts along `S` and `conj S`.
  have hcut : (isIdempotentElem_indicatorOne T).cutGL (g : GL m 𝔸ᶠ[E]) =
      (isIdempotentElem_indicatorOne S).cutGL (g : GL m 𝔸ᶠ[E]) *
        (isIdempotentElem_indicatorOne (conjPlace ⁻¹' S)).cutGL (g : GL m 𝔸ᶠ[E]) := by
    have h0 : indicatorOne (K := E) S * indicatorOne (conjPlace ⁻¹' S) = 0 := by
      rwa [← star_indicatorOne]
    ext : 1
    rw [Units.val_mul, IsIdempotentElem.val_cutGL, IsIdempotentElem.val_cutGL,
      IsIdempotentElem.val_cutGL, indicatorOne_union_preimage_conjPlace_of_mul_star_eq_zero hS,
      star_indicatorOne]
    simp only [add_mul, mul_add, smul_mul_smul_comm, mul_sub, sub_mul, h0, mul_one, one_mul]
    module
  -- `υ` takes the same value at `det g_S` and `det g_{conj S}`, as `υ(conj x) = υ(x)⁻¹`.
  have hυ : W.υ.finitePart (GeneralLinearGroup.det
        ((isIdempotentElem_indicatorOne (conjPlace ⁻¹' S)).cutGL (g : GL m 𝔸ᶠ[E]))) =
      W.υ.finitePart (GeneralLinearGroup.det
        ((isIdempotentElem_indicatorOne S).cutGL (g : GL m 𝔸ᶠ[E]))) := by
    have h₁ : W.υ.finitePart (star (GeneralLinearGroup.det
          ((isIdempotentElem_indicatorOne (conjPlace ⁻¹' S)).cutGL (g : GL m 𝔸ᶠ[E])))) =
        (W.υ.finitePart (GeneralLinearGroup.det
          ((isIdempotentElem_indicatorOne (conjPlace ⁻¹' S)).cutGL (g : GL m 𝔸ᶠ[E]))))⁻¹ := by
      rw [finitePart_apply, finitePart_apply, ofFiniteIdele_star, ← ideleClass_smul_mk,
        W.isSplitting.apply_conj]
    rwa [finiteAdelicUnitaryGroup.star_det_cutGL_preimage_conjPlace, map_inv, _root_.inv_inj,
      eq_comm] at h₁
  -- `υ` is trivial on the determinant of the integral part of `g` outside `T`.
  have hυK : W.υ.finitePart (GeneralLinearGroup.det
      (finiteAdelicUnitaryGroup.cut E m Tᶜ hTc g : GL m 𝔸ᶠ[E])) = 1 := by
    rw [finitePart_apply]
    exact W.isSplitting.apply_ofFiniteIdele (integralAdelicUnitaryGroup.det_mem_integralUnits ⟨_,
      (finiteAdelicUnitaryGroup.cut_mem_integralAdelicUnitaryGroup_iff_mem_integralOn hTc).2 hg⟩)
  conv_lhs => rw [← finiteAdelicUnitaryGroup.cut_mul_cut_compl hT g]
  rw [Subgroup.coe_mul, map_mul, map_mul, hυK, mul_one, finiteAdelicUnitaryGroup.coe_cut, hcut,
    map_mul, map_mul, hυ, sq]

section ThetaSmall

variable {u : b → ℤˣ} {X : FramedHermitianSpace E s} {U : FramedHermitianSpace E u}
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (ν : normOneAutomorphicCharacters E) {S : Set (HeightOneSpectrum (𝓞 E))} (hSf : S.Finite)
  (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)

omit [DecidableEq (InfinitePlace E)] in
include hS in
/-- The scalar by which a point `g ∈ G_f` integral outside `S ∪ conj S` acts on the data of the
small theta integral is the inverse of `(υ |·|^{1/2})(det g_S)^{#b}`. -/
private theorem pairCharacter_mul_conj_adelicChar_mul_eq_one
    {g : finiteAdelicUnitaryGroup E m}
    (hg : g ∈ finiteAdelicUnitaryGroup.integralOn E m (S ∪ conjPlace ⁻¹' S)ᶜ) :
    (pairCharacter s u (ν * normOneAutomorphicRestriction W.υ ^ (Fintype.card m / 2))
        (normOneAutomorphicRestriction W.υ ^ Fintype.card b)
        (adelicUnitaryGroup.ofFinite E s g, adelicUnitaryGroup.ofFinite E u 1) : ℂ) *
      conj (W.adelicChar.finitePart
        (GeneralLinearGroup.det ((isIdempotentElem_indicatorOne (conjPlace ⁻¹' S)).cutGL
            ((1 : finiteAdelicUnitaryGroup E b) : GL b 𝔸ᶠ[E])) ^ Fintype.card m *
          (GeneralLinearGroup.det ((isIdempotentElem_indicatorOne (conjPlace ⁻¹' S)).cutGL
            (g : GL m 𝔸ᶠ[E])) ^ Fintype.card b)⁻¹) : ℂ) *
      (((W.υ * normPow E 2⁻¹) ^ Fintype.card b).finitePart (GeneralLinearGroup.det
        ((isIdempotentElem_indicatorOne S).cutGL (g : GL m 𝔸ᶠ[E]))) : ℂ) = 1 := by
  set d := GeneralLinearGroup.det ((isIdempotentElem_indicatorOne S).cutGL (g : GL m 𝔸ᶠ[E]))
  -- `b(det g) = υ(det g_S)^{2 #b}`.
  have hb : (normOneAutomorphicRestriction W.υ ^ Fintype.card b).val
      (adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofFinite E s g)) =
        (W.υ.finitePart d ^ 2) ^ Fintype.card b := by
    rw [← W.finitePart_det_eq_sq hS hg, finitePart_apply,
      ← finiteAdelicUnitaryGroup.coe_detNormOne, ← adelicUnitaryGroup.coe_det_ofFinite (s := s),
      ← normOneAutomorphicRestriction_apply, Subgroup.coe_pow, _root_.pow_apply]
  rw [← W.finitePart_adelicChar_star, ← Units.val_mul, ← Units.val_mul, Units.val_eq_one,
    pairCharacter_apply, hb]
  simp only [Subgroup.coe_one, map_one, one_pow, one_mul, star_inv, star_pow,
    finiteAdelicUnitaryGroup.star_det_cutGL_preimage_conjPlace, inv_pow, inv_inv, map_pow]
  -- `χ_𝔸 = υ |·|^{-1/2}`, and the two powers of the norm cancel.
  have hχ : W.adelicChar.finitePart d * (W.υ * normPow E 2⁻¹).finitePart d =
      W.υ.finitePart d ^ 2 := by
    simp only [W.adelicChar_def, map_mul, normPow_neg, map_inv, _root_.mul_apply,
      _root_.inv_apply]
    rw [mul_mul_mul_comm, inv_mul_cancel, mul_one, sq]
  rw [_root_.pow_apply, mul_assoc, ← mul_pow, hχ, inv_mul_cancel]

variable [MeasurableSpace (adelicUnitaryGroup E u)]
  [OpensMeasurableSpace (adelicUnitaryGroup E u)] {μ : Measure (adelicUnitaryGroup E u)}
  {θ : W.spaceOfData (pairSigns u s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (X.hom U).rationalVectors θ)
  (y : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns u s)))

/-- **The small theta integral is equivariant.** For a finite point `g` of `U(X)` integral outside
`S ∪ conj S`, `I_small(y, g_S · f')(x) = (υ |·|^{1/2})(det g_S)^{#b} · I_small(y, f')(x g)`, where
`g_S · f'` is the translate of `f'` by `(g_S, 1)`, that is `z ↦ f'(g_S⁻¹ z)`. -/
theorem thetaSmall_compactlySupportedRep [MeasurableMul₂ (adelicUnitaryGroup E u)]
    [Countable U.rationalPoints] [SFinite μ] [μ.IsMulRightInvariant]
    [SMulInvariantMeasure U.rationalPoints (adelicUnitaryGroup E u) μ]
    [HasOrbitCutoff (Measure.count : Measure U.rationalPoints) (adelicUnitaryGroup E u)]
    (f' : LocallyConstant.compactlySupported ℂ (m × b → ∀ w : S, w.val.adicCompletion E) ℂ)
    {g : finiteAdelicUnitaryGroup E m}
    (hg : g ∈ finiteAdelicUnitaryGroup.integralOn E m (S ∪ conjPlace ⁻¹' S)ᶜ)
    (x : adelicUnitaryGroup E s) :
    W.thetaSmall h₄ h₇ ν hSf hS hθ μ y
        (compactlySupportedRep ℂ (GL (m × b) (∀ w : S, w.val.adicCompletion E)) _ ℂ
          (kroneckerHom (GeneralLinearGroup.map (restrictAt E S) (g : GL m 𝔸ᶠ[E]), 1)) f') x =
      (((W.υ * normPow E 2⁻¹) ^ Fintype.card b).finitePart (GeneralLinearGroup.det
        ((isIdempotentElem_indicatorOne S).cutGL (g : GL m 𝔸ᶠ[E]))) : ℂ) *
        W.thetaSmall h₄ h₇ ν hSf hS hθ μ y f' (x * adelicUnitaryGroup.ofFinite E s g) := by
  have hpre : conjPlace ⁻¹' (conjPlace ⁻¹' S) = S := by
    ext v
    simp [conjPlace_conjPlace]
  have hg' : g ∈ finiteAdelicUnitaryGroup.integralOn E m
      (conjPlace ⁻¹' S ∪ conjPlace ⁻¹' (conjPlace ⁻¹' S))ᶜ := by
    rwa [hpre, Set.union_comm]
  have hc := W.pairCharacter_mul_conj_adelicChar_mul_eq_one (s := s) (u := u) ν hS hg
  have hdata := W.pairWeilRep_ofFinite_localDatum
    (ν * normOneAutomorphicRestriction W.υ ^ (Fintype.card m / 2))
    (normOneAutomorphicRestriction W.υ ^ Fintype.card b) h₄ h₇
    (indicatorOne_preimage_conjPlace_mul_star_eq_zero hS) (readsAt_restrictAt hSf).comp_star
    (s := s) (s' := u) hg' (one_mem _)
    (LocallyConstant.compactlySupported.congrLeftₗ ℂ ℂ
      (Homeomorph.piCongrLeft (Y := fun _ ↦ ∀ w : S, w.val.adicCompletion E)
        (Equiv.prodComm m b)) f') y
  -- The translate of the transpose of `f'` is the transpose of the translate of `f'`.
  have hswap : compactlySupportedRep ℂ (GL (b × m) (∀ w : S, w.val.adicCompletion E)) _ ℂ
      (kroneckerHom (GeneralLinearGroup.map
          ((restrictAt E S : 𝔸ᶠ[E] →+* _).comp (starRingEnd 𝔸ᶠ[E]))
          ((1 : finiteAdelicUnitaryGroup E b) : GL b 𝔸ᶠ[E]),
        inverseTranspose (GeneralLinearGroup.map
          ((restrictAt E S : 𝔸ᶠ[E] →+* _).comp (starRingEnd 𝔸ᶠ[E])) (g : GL m 𝔸ᶠ[E]))))
      (LocallyConstant.compactlySupported.congrLeftₗ ℂ ℂ
        (Homeomorph.piCongrLeft (Y := fun _ ↦ ∀ w : S, w.val.adicCompletion E)
          (Equiv.prodComm m b)) f') =
      LocallyConstant.compactlySupported.congrLeftₗ ℂ ℂ
        (Homeomorph.piCongrLeft (Y := fun _ ↦ ∀ w : S, w.val.adicCompletion E)
          (Equiv.prodComm m b)) (compactlySupportedRep ℂ
            (GL (m × b) (∀ w : S, w.val.adicCompletion E)) _ ℂ
            (kroneckerHom (GeneralLinearGroup.map (restrictAt E S) (g : GL m 𝔸ᶠ[E]), 1)) f') := by
    refine LocallyConstant.compactlySupported.ext fun x ↦ ?_
    rw [finiteAdelicUnitaryGroup.inverseTranspose_map_comp_star, Subgroup.coe_one, map_one,
      compactlySupportedRep_apply_coe, LocallyConstant.compactlySupported.congrLeftₗ_apply,
      LocallyConstant.compactlySupported.congrLeftₗ_apply, compactlySupportedRep_apply_coe,
      ← map_inv, ← map_inv, Prod.inv_mk, Prod.inv_mk]
    exact congrArg f'.val (kroneckerHom_smul_comp_swap _ _ x)
  rw [hswap] at hdata
  have hI := (W.pairThetaKernel (ν * normOneAutomorphicRestriction W.υ ^ (Fintype.card m / 2))
    (normOneAutomorphicRestriction W.υ ^ Fintype.card b) h₄ h₇ hθ).thetaIntegral_omega (μ := μ)
      (W.localDatum (pairSigns u s) (indicatorOne_preimage_conjPlace_mul_star_eq_zero hS)
        (readsAt_restrictAt hSf).comp_star
        (LocallyConstant.compactlySupported.congrLeftₗ ℂ ℂ
          (Homeomorph.piCongrLeft (Y := fun _ ↦ ∀ w : S, w.val.adicCompletion E)
            (Equiv.prodComm m b)) f') y) (adelicUnitaryGroup.ofFinite E s g)
      (adelicUnitaryGroup.ofFinite E u 1) x
  rw [pairThetaKernel_omega, hdata, FramedHermitianSpace.ThetaKernel.thetaIntegral_smul,
    ← W.thetaSmall_def h₄ h₇ ν hSf hS hθ μ y, ← W.thetaSmall_def h₄ h₇ ν hSf hS hθ μ y,
    Pi.smul_apply, smul_eq_mul] at hI
  rw [← hI, ← mul_assoc, mul_comm (_ : ℂ) (_ * _), hc, one_mul]

end ThetaSmall

end WeilData

end TauCeti
