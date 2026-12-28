/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.ConstantTerm.StandardColDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.FiniteData

/-!
# The constant term of the small theta integral along a base-adapted splitting

Let `D` be a base-adapted isotropic splitting of a framed hermitian space `V` over `V₀` along `p`,
and `T` a second framed hermitian space. The small theta integral `I_small(y, f')` of `(V, T)` is
the theta integral of a local datum for the characters `(ν υ₁^{⌊n/2⌋}, υ₁^{n′})`, and
`⌊n/2⌋ = ⌊n₀/2⌋ + p`. So the constant term along `D` of the theta integral of a standard column
datum (`IsBaseAdapted.quotientMean_centerCoeff_zero_thetaIntegral_localDatum_eq_mul_thetaIntegral`)
computes the constant term of `I_small(y, f')` as a multiple of the small theta integral of
`(V₀, T)`.

## Main results

* `TauCeti.IsotropicSplitting.IsBaseAdapted.quotientMean_centerCoeff_zero_thetaSmall`: the
  constant term at `m(1, g₀)` along `D` of the small theta integral `I_small(y, f')` of `(V, T)`
  is `κ` times the small theta integral `I_small(y[0], f'₀)` of `(V₀, T)` at `g₀`, for `f'` and
  `f'₀` the standard column data of `r P` and `r`.

## References

The statement is that of `New.Exchange.integral_thetaSmall_lineRadical_eq_mul_thetaSmall` in
`src/New/Determinant/Exchange/RemovingPlanes.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There `D` splits off one hyperbolic plane and the datum is read at the ramified places of a split
tame character; here `D` has any rank and `S` is any nonempty finite set of places containing no
place together with its conjugate.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace GlobalNumberFields HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {n n₀ n' p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n']
  [DecidableEq n'] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ}
  {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {T : FramedHermitianSpace E s'} {Φ : CMType E}
  (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (ν : normOneAutomorphicCharacters E) {S : Set (HeightOneSpectrum (𝓞 E))} (hSf : S.Finite)
  (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)

variable [IsProbabilityMeasure μ]
  [MeasurableSpace (adelicUnitaryGroup E s')] [OpensMeasurableSpace (adelicUnitaryGroup E s')]
  (μ' : Measure (adelicUnitaryGroup E s')) [IsFiniteMeasure (T.rationalPoints.cutoffMeasure μ')]

include hθ hθ₀ hSf in
/-- **The constant term of the small theta integral.** Let `D` be base-adapted with nonzero slice
at `0`, mapping the vacuum to `κ` times the vacuum, and let `S` be a nonempty finite set of places
containing no place together with its conjugate. Let `f'` and `f'₀` be the standard column data of
`r P` and `r` on matrices over `E_S`, where `P` is the block `Iᵀ` of the adapted frame of `D` read
through `π ∘ conj`, and let the datum `y ⊗ (x ↦ f'(π(conj x)ᵀ))·vac` be target-bounded. Then the
constant term at the Levi element `m(1, g₀)` along `D` of the small theta integral `I_small(y, f')`
of `(V, T)`, the mean over `c ∈ M_{n₀ × p}(𝔸) / M_{n₀ × p}(E)` of its Fourier coefficient at `0`
along the centre at `n(x₀⁻¹ c, 0) m(1, g₀)`, is `κ I_small(y[0], f'₀)(g₀)` for `(V₀, T)`, where
`y[0]` is the value of `y` at `0` in the real mixed model of the induced splitting. -/
theorem IsBaseAdapted.quotientMean_centerCoeff_zero_thetaSmall [Nonempty S]
    (hD : IsBaseAdapted V V₀ D)
    (hT0 : (D.homSource T).slice W μ θ θ₀ 0 ≠ 0) {κ : ℂ}
    (hκ : (D.homSource T).slice W μ θ θ₀ 0 (W.dataVacuum (pairSigns s' s)) =
      κ • W.dataVacuum _)
    (χ : MulChar (piIntegers E S) ℂ) (r : Matrix n' n₀ (piIntegers E S))
    {P : Matrix n₀ n (piIntegers E S)}
    (hP : P.map Subtype.val = (adaptedFrame hD (readsAt_restrictAt hSf).comp_star).Iᵀ)
    (f' : LocallyConstant.compactlySupported ℂ (n × n' → ∀ w : S, w.val.adicCompletion E) ℂ)
    (f'₀ : LocallyConstant.compactlySupported ℂ (n₀ × n' → ∀ w : S, w.val.adicCompletion E) ℂ)
    (hf' : ∀ M : Matrix n n' (∀ w : S, w.val.adicCompletion E),
      f'.val (fun q ↦ M q.1 q.2) = (piIntegers E S).standardColDatum χ (r * P) M)
    (hf'₀ : ∀ M : Matrix n₀ n' (∀ w : S, w.val.adicCompletion E),
      f'₀.val (fun q ↦ M q.1 q.2) = (piIntegers E S).standardColDatum χ r M)
    (y : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
    (hf : (W.pairThetaKernel (ν * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
      (normOneAutomorphicRestriction W.υ ^ Fintype.card n') h₄ h₇ hθ).IsTargetBounded
        (W.localDatum (pairSigns s' s) (indicatorOne_preimage_conjPlace_mul_star_eq_zero hS)
          (readsAt_restrictAt hSf).comp_star
          (LocallyConstant.compactlySupported.congrLeftₗ ℂ ℂ
            (Homeomorph.piCongrLeft (Y := fun _ ↦ ∀ w : S, w.val.adicCompletion E)
              (Equiv.prodComm n n')) f') y))
    (g₀ : adelicUnitaryGroup E s₀) :
    (principalMatrixProdSubgroup E n₀ p).quotientMean (fun c ↦
        D.centerCoeff 0 (W.thetaSmall h₄ h₇ ν hSf hS hθ μ' y f')
          (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j
            (((V₀.frame.1⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.1,
              ((V₀.frame.2⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.2) 0 * D.adelicLevi (1, g₀))) =
      κ * W.thetaSmall h₄ h₇ ν hSf hS hθ₀.isLatticeInvariant μ'
        (((isAdapted_homSource D T hD).mixedModel W h₄ h₇
          ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀) hT0).slice 0 y) f'₀ g₀ := by
  classical
  have h_char : ν * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2) =
      (ν * normOneAutomorphicRestriction W.υ ^ (Fintype.card n₀ / 2)) *
        normOneAutomorphicRestriction W.υ ^ Fintype.card p := by
    have hcard : Fintype.card n / 2 = Fintype.card n₀ / 2 + Fintype.card p := by
      rw [D.card_eq]; omega
    rw [mul_assoc, ← pow_add, hcard]
  rw [WeilData.thetaSmall_def, WeilData.thetaSmall_def]
  rw [h_char] at hf ⊢
  exact hD.quotientMean_centerCoeff_zero_thetaIntegral_localDatum_eq_mul_thetaIntegral W T μ _ _
    h₄ h₇ hθ hθ₀ hT0 _ (readsAt_restrictAt hSf).comp_star hκ χ r hP _ _
    (fun M ↦ by
      simpa only [LocallyConstant.compactlySupported.congrLeftₗ_apply,
        Homeomorph.piCongrLeft_symm_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
        Matrix.transpose_apply] using hf' Mᵀ)
    (fun M ↦ by
      simpa only [LocallyConstant.compactlySupported.congrLeftₗ_apply,
        Homeomorph.piCongrLeft_symm_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
        Matrix.transpose_apply] using hf'₀ Mᵀ) y _ hf g₀

end TauCeti.IsotropicSplitting
