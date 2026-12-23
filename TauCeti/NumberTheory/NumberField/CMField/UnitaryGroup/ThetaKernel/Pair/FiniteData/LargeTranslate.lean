/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.FiniteData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum.WeilAction

/-!
# Translating the large theta integral by finite points

Let `I_large(v, f)` be the large theta integral (`TauCeti.WeilData.thetaLarge`) of a Fock vector
`v` and a locally constant function `f` with compact support on the `r × n` matrices over
`E_S = ∏_{v ∈ S} E_v`, for a finite set `S` of finite places containing no place together with its
conjugate. Right translation by a finite point `g` of `U(X)` integral outside `S ∪ conj S` moves
`f` to `y ↦ f(y g_S)`, `g_S` the image of `g` in `GL_n(E_S)`, up to a scalar. In the statement
`y ↦ f(y g_S)` is the translate of `f` by `(1, g_S⁻ᵀ)` acting through `kroneckerHom`, where `⁻ᵀ`
is the inverse transpose.

Translation on the side of `V` leaves the integral over `[U(V)]` unchanged: for a finite point `h`
of `U(V)` integral outside `S ∪ conj S`, `I_large(v, f)` is a multiple of `I_large(v, f(h_S⁻¹ ·))`.
Both are the joint law for a pair `(g, h)`, in which `f` moves to `y ↦ f(h_S⁻¹ y g_S)`.

## Main results

* `TauCeti.WeilData.thetaLarge_mul_ofFinite_eq_mul`: `I_large(v, f)(x g) = c · I_large(v, f')(x)`
  with `f' = f(h_S⁻¹ · g_S)` for finite points `g` of `U(X)` and `h` of `U(V)`, where `c` is the
  value of the pair character at `(g, h)` times `conj χ_𝔸(det h_S^{#n} (det g_S^{#r})⁻¹)`.
* `TauCeti.WeilData.thetaLarge_mul_ofFinite`: `I_large(v, f)(x g) = c · I_large(v, f')(x)` with
  `f' = f(· g_S)` and `c = a(det g)⁻¹ · conj χ_𝔸(det g_S)^{-#r}`, where `a` is the character
  `ν⁻¹ υ₁^{⌊n/2⌋}` of the pair and `χ_𝔸` the adelic character of the Weil data.
* `TauCeti.WeilData.thetaLarge_eq_smul_compactlySupportedRep`: `I_large(v, f) = c · I_large(v, f')`
  with `f' = f(h_S⁻¹ ·)` for a finite point `h` of `U(V)`, and
  `c = a(det h) · conj χ_𝔸(det h_S)^{#n}`.

## References

`TauCeti.WeilData.thetaLarge_mul_ofFinite` is the translation law
`New.Exchange.thetaLarge_translate_mul`, and
`TauCeti.WeilData.thetaLarge_eq_smul_compactlySupportedRep` is adapted from
`New.Exchange.pairWeil_inv_localDatum` and
`New.Exchange.sameSectionChar_smul_thetaIntegral_localDatum`, in
`src/New/Determinant/Exchange/EquivariantDifference.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0; it descends from https://github.com/lsernau/grh-lean). There `g` is supported on `S ∪ conj S` and the scalar is moved onto the function;
here `g` is any finite point integral outside `S ∪ conj S` and the scalar is stated as the
Weil representation gives it (`TauCeti.WeilData.pairWeilRep_ofFinite_localDatum`). For the side
of `V` the source states the law for even `n` and points supported on `S ∪ conj S`, with the
scalar `ν(t / conj t) |t|^{n/2}` at `t = det h_S`; here `h` is any finite point integral outside
`S ∪ conj S` and the scalar is again the one of the Weil representation.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix Matrix.GeneralLinearGroup NumberField MeasureTheory
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing ComplexConjugate Kronecker

namespace TauCeti

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

open ReproducingModel

namespace WeilData

variable [DecidableEq (InfinitePlace E)] {Φ : CMType E} (W : WeilData Φ)
  {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  {s : n → ℤˣ} {t : r → ℤˣ}
  {X : FramedHermitianSpace E s} {V : FramedHermitianSpace E t}
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (ν : normOneAutomorphicCharacters E) {S : Set (HeightOneSpectrum (𝓞 E))} (hSf : S.Finite)
  (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
  [MeasurableSpace (adelicUnitaryGroup E t)]
  [OpensMeasurableSpace (adelicUnitaryGroup E t)] {μ : Measure (adelicUnitaryGroup E t)}
  {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (X.hom V).rationalVectors θ)
  (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)))

/-- **Translating the large theta integral by a pair.** For finite points `g` of `U(X)` and `h`
of `U(V)`, both integral outside `S ∪ conj S`,
`I_large(v, f)(x g) = c · I_large(v, f(h_S⁻¹ · g_S))(x)`, where `g_S`, `h_S` are the images of `g`,
`h` over `E_S`, `f(h_S⁻¹ · g_S)` is the translate of `f` by `(h_S, g_S⁻ᵀ)` acting through
`kroneckerHom` (`⁻ᵀ` the inverse transpose), and `c` is the value of the pair character at `(g, h)`
times `conj χ_𝔸(det h_S^{#n} (det g_S^{#r})⁻¹)`. -/
theorem thetaLarge_mul_ofFinite_eq_mul [MeasurableMul₂ (adelicUnitaryGroup E t)]
    [Countable V.rationalPoints] [SFinite μ] [μ.IsMulRightInvariant]
    [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E t) μ]
    [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E t)]
    (f : LocallyConstant.compactlySupported ℂ (r × n → ∀ w : S, w.val.adicCompletion E) ℂ)
    {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.integralOn E n (S ∪ conjPlace ⁻¹' S)ᶜ)
    {h : finiteAdelicUnitaryGroup E r}
    (hh : h ∈ finiteAdelicUnitaryGroup.integralOn E r (S ∪ conjPlace ⁻¹' S)ᶜ)
    (x : adelicUnitaryGroup E s) :
    W.thetaLarge h₄ h₇ ν hSf hS hθ μ v f (x * adelicUnitaryGroup.ofFinite E s g) =
      ((pairCharacter s t (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
          (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
          (adelicUnitaryGroup.ofFinite E s g, adelicUnitaryGroup.ofFinite E t h) : ℂ) *
        conj (W.adelicChar.finitePart
          (GeneralLinearGroup.det ((isIdempotentElem_indicatorOne S).cutGL (h : GL r 𝔸ᶠ[E])) ^
              Fintype.card n *
            (GeneralLinearGroup.det ((isIdempotentElem_indicatorOne S).cutGL (g : GL n 𝔸ᶠ[E])) ^
              Fintype.card r)⁻¹) : ℂ)) *
      W.thetaLarge h₄ h₇ ν hSf hS hθ μ v
        (compactlySupportedRep ℂ (GL (r × n) (∀ w : S, w.val.adicCompletion E)) _ ℂ
          (kroneckerHom (GeneralLinearGroup.map (restrictAt E S) (h : GL r 𝔸ᶠ[E]),
            inverseTranspose (GeneralLinearGroup.map (restrictAt E S) (g : GL n 𝔸ᶠ[E])))) f) x := by
  have hdata := W.pairWeilRep_ofFinite_localDatum
    (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
    (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) h₄ h₇ hS
    (readsAt_restrictAt hSf) (s := s) (s' := t) hg hh f v
  -- `(g, h)` acts on the datum by a scalar and the translate; `h` fixes the integral over `[U(V)]`.
  have hI := (W.pairThetaKernel (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
    (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) h₄ h₇ hθ).thetaIntegral_omega
      (μ := μ) (W.localDatum (pairSigns t s) hS (readsAt_restrictAt hSf) f v)
      (adelicUnitaryGroup.ofFinite E s g) (adelicUnitaryGroup.ofFinite E t h) x
  rw [pairThetaKernel_omega, hdata, FramedHermitianSpace.ThetaKernel.thetaIntegral_smul,
    ← W.thetaLarge_def h₄ h₇ ν hSf hS hθ μ v, ← W.thetaLarge_def h₄ h₇ ν hSf hS hθ μ v,
    Pi.smul_apply, smul_eq_mul] at hI
  exact hI.symm

/-- **Translating the large theta integral.** For a finite point `g` of `U(X)` integral outside
`S ∪ conj S`, `I_large(v, f)(x g) = c · I_large(v, f(· g_S))(x)`, where `g_S` is the image of `g`
in `GL_n(E_S)`, `f(· g_S)` is the translate of `f` by `(1, g_S⁻ᵀ)` (`⁻ᵀ` the inverse transpose),
and `c = ν υ₁^{-⌊n/2⌋}(det g) · conj χ_𝔸(det g_S)^{-#r}`. -/
theorem thetaLarge_mul_ofFinite [MeasurableMul₂ (adelicUnitaryGroup E t)]
    [Countable V.rationalPoints] [SFinite μ] [μ.IsMulRightInvariant]
    [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E t) μ]
    [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E t)]
    (f : LocallyConstant.compactlySupported ℂ (r × n → ∀ w : S, w.val.adicCompletion E) ℂ)
    {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.integralOn E n (S ∪ conjPlace ⁻¹' S)ᶜ)
    (x : adelicUnitaryGroup E s) :
    W.thetaLarge h₄ h₇ ν hSf hS hθ μ v f (x * adelicUnitaryGroup.ofFinite E s g) =
      ((pairCharacter s t (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
          (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
          (adelicUnitaryGroup.ofFinite E s g, 1) : ℂ) *
        conj (W.adelicChar.finitePart (GeneralLinearGroup.det
          ((isIdempotentElem_indicatorOne S).cutGL (g : GL n 𝔸ᶠ[E])) ^ Fintype.card r)⁻¹ : ℂ)) *
      W.thetaLarge h₄ h₇ ν hSf hS hθ μ v
        (compactlySupportedRep ℂ (GL (r × n) (∀ w : S, w.val.adicCompletion E)) _ ℂ
          (kroneckerHom (1, inverseTranspose
            (GeneralLinearGroup.map (restrictAt E S) (g : GL n 𝔸ᶠ[E])))) f) x := by
  simpa only [Subgroup.coe_one, map_one, one_pow, one_mul] using
    W.thetaLarge_mul_ofFinite_eq_mul h₄ h₇ ν hSf hS hθ v f hg (one_mem _) x

/-- **Translating the datum on the side of `V`.** For a finite point `h` of `U(V)` integral outside
`S ∪ conj S`, `I_large(v, f) = c · I_large(v, f(h_S⁻¹ ·))`, where `h_S` is the image of `h` in
`GL_r(E_S)`, `f(h_S⁻¹ ·)` is the translate of `f` by `(h_S, 1)` acting through `kroneckerHom`, and
`c = ν⁻¹ υ₁^{⌊n/2⌋}(det h) · conj χ_𝔸(det h_S)^{#n}`. -/
theorem thetaLarge_eq_smul_compactlySupportedRep [MeasurableMul₂ (adelicUnitaryGroup E t)]
    [Countable V.rationalPoints] [SFinite μ] [μ.IsMulRightInvariant]
    [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E t) μ]
    [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E t)]
    (f : LocallyConstant.compactlySupported ℂ (r × n → ∀ w : S, w.val.adicCompletion E) ℂ)
    {h : finiteAdelicUnitaryGroup E r}
    (hh : h ∈ finiteAdelicUnitaryGroup.integralOn E r (S ∪ conjPlace ⁻¹' S)ᶜ) :
    W.thetaLarge h₄ h₇ ν hSf hS hθ μ v f =
      ((pairCharacter s t (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
          (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
          (1, adelicUnitaryGroup.ofFinite E t h) : ℂ) *
        conj (W.adelicChar.finitePart (GeneralLinearGroup.det
          ((isIdempotentElem_indicatorOne S).cutGL (h : GL r 𝔸ᶠ[E])) ^ Fintype.card n) : ℂ)) •
      W.thetaLarge h₄ h₇ ν hSf hS hθ μ v
        (compactlySupportedRep ℂ (GL (r × n) (∀ w : S, w.val.adicCompletion E)) _ ℂ
          (kroneckerHom (GeneralLinearGroup.map (restrictAt E S) (h : GL r 𝔸ᶠ[E]), 1)) f) := by
  funext x
  simpa only [Subgroup.coe_one, map_one, one_pow, inv_one, mul_one,
    Pi.smul_apply, smul_eq_mul] using
    W.thetaLarge_mul_ofFinite_eq_mul h₄ h₇ ν hSf hS hθ v f (one_mem _) hh x

end WeilData

end TauCeti
