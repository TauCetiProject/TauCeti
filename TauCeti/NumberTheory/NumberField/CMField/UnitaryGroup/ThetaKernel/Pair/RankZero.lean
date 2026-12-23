/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.FiniteData

/-!
# Theta integrals of a pair with a zero space

Let `S`, `T` be framed hermitian spaces on `n`, `m` over a CM field `E` with Weil data `W`, one of
which is zero, so that `Hom(S, T) = 0`. The pair of unitary groups then acts on the space of data of
`Hom(S, T)`, the line of the vacuum `vac`, through its character: `ω_{a,b}(g, h) f` is
`a(det h) b(det g)⁻¹ f` (`TauCeti.WeilData.pairWeilRep_of_isEmpty`). The theta integral of a datum
`f` for a measure `μ` on `G(t)` is therefore

`I(f)(g) = b(det g)⁻¹ (∫ a(det h) dμ(h)) θ(f)`,

which is `b(det g)⁻¹ μ(G(t)) θ(f)` when `T = 0`. In particular the large theta integral
`I_large(v, f)` of a pair `(S, 0)` is a multiple of the volume of `[U(0)]`, with the explicit factor
`ν υ₁^{-⌊n/2⌋}(det g) v(0) f(0) θ(vac)`. For a theta functional `θ` of a probability measure,
`|θ(vac)| = 1` (`TauCeti.ReproducingModel.IsThetaFunctional.norm_apply_vacuum`), so the factor is
not zero when `v(0)` and `f(0)` are not. A descent of theta integrals along hyperbolic planes ends
at such a pair.

On the zero space the datum modulo `𝔪` of `Ψ` and a Fock vector `v` is `v(0) Ψ(0) vac`, so the
kernel modulo `𝔪` of a polynomial `P` is
`θ^{a,b}[Ψ, P](g, h) = a(det h) b(det g)⁻¹ P(0) Ψ(0) θ(vac)`.

## Main results

* `TauCeti.WeilData.thetaIntegral_pairThetaKernel_of_isEmpty`: the theta integral of a datum when
  `Hom(S, T) = 0`, and `TauCeti.WeilData.thetaIntegral_pairThetaKernel_of_isEmpty_right` when
  `T = 0`.
* `TauCeti.WeilData.thetaLarge_of_isEmpty_right`: the large theta integral of a pair `(S, 0)`.
* `TauCeti.WeilData.modDatum_of_isEmpty`, `TauCeti.WeilData.modKernel_of_isEmpty`: the datum
  modulo `𝔪` on the zero space, and the kernel modulo `𝔪` of a pair with a zero space.

## References

Adapted from `New.Exchange.pairTheta_of_isEmpty`, `New.Exchange.pairTheta_source_zero` and
`New.Exchange.thetaLarge_stdSpace_empty_vacVector_one` in
`src/New/Determinant/Exchange/VanishingDescends.lean`, and `New.Rows.modKernel_one_of_isEmpty` in
`src/New/Determinant/Exchange/ExplicitMatching.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the theta functional is normalised to be
`1` at the vacuum, and the theta integral is computed at `g = 1` for the vacuum of the real
coordinates; here `θ` is any form invariant under the rational vectors, and `g`, the Fock vector and
the measure are arbitrary; the kernel modulo `𝔪` is computed there for `Ψ = 1` and `P = 1`, here
for any `Ψ` and `P`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open MeasureTheory NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

open ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ}
  (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

variable {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E t}
  {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
  [MeasurableSpace (adelicUnitaryGroup E t)] (μ : Measure (adelicUnitaryGroup E t))

/-- When one of the two spaces is zero, the theta integral of a datum `f` for the characters `a`,
`b` is `I(f)(g) = b(det g)⁻¹ (∫ a(det h) dμ(h)) θ(f)`. -/
theorem thetaIntegral_pairThetaKernel_of_isEmpty [IsEmpty (m × n)]
    (f : W.spaceOfData (pairSigns t s)) (g : adelicUnitaryGroup E s) :
    (W.pairThetaKernel a b h₄ h₇ hθ).thetaIntegral μ f g =
      ((b.val (adelicUnitaryGroup.det E s g))⁻¹ : ℂˣ) *
        (∫ h, (a.val (adelicUnitaryGroup.det E t h) : ℂ) ∂μ) * θ f := by
  simp only [FramedHermitianSpace.ThetaKernel.thetaIntegral_def, pairThetaKernel_omega,
    pairThetaKernel_theta, pairWeilRep_of_isEmpty, map_smul, smul_eq_mul, pairCharacter_apply,
    Units.val_mul, integral_mul_const]
  ring

/-- When the target space `T` is zero, the theta integral of a datum `f` for the characters `a`, `b`
is `I(f)(g) = b(det g)⁻¹ μ(G(t)) θ(f)`. -/
theorem thetaIntegral_pairThetaKernel_of_isEmpty_right [IsEmpty m]
    (f : W.spaceOfData (pairSigns t s)) (g : adelicUnitaryGroup E s) :
    (W.pairThetaKernel a b h₄ h₇ hθ).thetaIntegral μ f g =
      ((b.val (adelicUnitaryGroup.det E s g))⁻¹ : ℂˣ) * μ.real Set.univ * θ f := by
  rw [thetaIntegral_pairThetaKernel_of_isEmpty]
  simp [Subsingleton.elim _ (1 : adelicUnitaryGroup E t)]

variable [DecidableEq (InfinitePlace E)] (ν : normOneAutomorphicCharacters E)
  {A : Set (HeightOneSpectrum (𝓞 E))} (hAf : A.Finite)
  (hA : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0)

/-- The large theta integral of a pair `(S, 0)` at `g` is the volume of `[U(0)]` times
`(ν⁻¹ υ₁^{⌊n/2⌋})(det g)⁻¹ v(0) f(0) θ(vac)`. -/
theorem thetaLarge_of_isEmpty_right [IsEmpty m]
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)))
    (f : LocallyConstant.compactlySupported ℂ (m × n → ∀ w : A, w.val.adicCompletion E) ℂ)
    (g : adelicUnitaryGroup E s) :
    W.thetaLarge h₄ h₇ ν hAf hA hθ μ v f g =
      (((ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)).val
          (adelicUnitaryGroup.det E s g))⁻¹ : ℂˣ) *
        (T.rationalPoints.cutoffMeasure μ).real Set.univ *
          (v 0 * f.val 0 * θ (W.dataVacuum (pairSigns t s))) := by
  rw [thetaLarge_def, thetaIntegral_pairThetaKernel_of_isEmpty_right, localDatum_of_isEmpty,
    map_smul, smul_eq_mul]

section ModKernel

variable {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)

/-- On the zero space the datum modulo `𝔪` of `Ψ` and `v` is `v(0) Ψ(0)` times the vacuum. -/
theorem modDatum_of_isEmpty {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι] {ε : ι → ℤˣ}
    (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum h𝔪 Ψ v = (v 0 * Ψ 0) • W.dataVacuum ε := by
  rw [modDatum_def, schrodingerOp_of_isEmpty, realIntegrated_of_isEmpty, smul_smul,
    coe_integralBoxResidueLiftRange,
    integralBoxResidueLift_of_mem _ _ _ (by simp)]
  exact congrArg (fun r ↦ (v 0 * Ψ r) • W.dataVacuum ε) (funext isEmptyElim)

omit [MeasurableSpace (adelicUnitaryGroup E t)] in
/-- **The kernel modulo `𝔪` of a pair with a zero space**: when `Hom(S, T) = 0`,
`θ^{a,b}[Ψ, P](g, h) = a(det h) b(det g)⁻¹ P(0) Ψ(0) θ(vac)`. -/
theorem modKernel_of_isEmpty [IsEmpty (m × n)]
    (Ψ : (m × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × m × n) ℂ)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E t) :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ P p = (pairCharacter s t a b p : ℂ) *
      (MvPolynomial.constantCoeff P * Ψ 0 * θ (W.dataVacuum (pairSigns t s))) := by
  rw [modKernel_apply, pairTheta_apply, pairWeilRep_of_isEmpty, modDatum_of_isEmpty, smul_smul,
    map_smul, smul_eq_mul, Fock.polyVector_apply,
    Subsingleton.elim (Fock.holomorphicCoord _ 0) 0, MvPolynomial.eval_zero, Fock.gaussian_zero,
    mul_one, mul_assoc]

end ModKernel

end TauCeti.WeilData
