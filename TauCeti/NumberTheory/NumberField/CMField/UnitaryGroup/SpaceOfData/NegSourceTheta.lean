/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.Neg
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Neg
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Neg.RationalVectors

/-!
# Theta functionals under negation of the source

Let `E` be a CM field with Weil data `(j, α, υ)`, `V` and `T` hermitian spaces with adelic frames
of signs `s` and `s′`, and `u` a unit of `Ô` with `conj u · u = -1`. Let `V⁻` be the negative of
`V` (`TauCeti.FramedHermitianSpace.neg`, with the finite frame multiplied by `u`), and `D` the
antilinear transport `𝒮(Hom(V, T)) → 𝒮(Hom(V⁻, T))` along `φ(x) = (x_∞, u⁻¹ x_f)`
(`TauCeti.WeilData.negSource`).

The rational vectors of `Hom(V⁻, T)` are those of `Hom(V, T)` with the finite part multiplied by
`u` (`TauCeti.FramedHermitianSpace.rationalVectors_neg_hom`), so `φ` carries the first lattice onto
the second. For a theta functional `θ⁻` of `Hom(V⁻, T)`, the form `f ↦ conj (θ⁻ (D f))` is
therefore a theta functional of `Hom(V, T)`
(`TauCeti.WeilData.CoordChange.isThetaFunctional_comp_map` with twist complex conjugation),
hence `c′ θ` for a theta functional `θ` of `Hom(V, T)` and some `c′` of modulus one. With
`c = c′`, this reads `θ⁻(c D f) = conj θ(f)`.

## Main results

* `TauCeti.WeilData.exists_norm_eq_one_apply_smul_negSource_map_eq_conj`: for theta
  functionals `θ` and `θ⁻` for right-invariant probability measures `ν`, `ν′` on the quotients,
  there is `c` with `‖c‖ = 1` and `θ⁻(c D f) = conj θ(f)` for every datum `f` on `Hom(V, T)`.

## Attribution

Adapted from `New.exists_theta_negSource` in `grh/src/Lib/Weil/DualPair/FiniteAction.lean` of
grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC). Here the
proof is `TauCeti.WeilData.CoordChange.isThetaFunctional_comp_map` followed by the uniqueness of
theta functionals up to a phase.
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField MeasureTheory
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti.WeilData

open ReproducingModel

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} [DecidableEq (InfinitePlace E)] {u : (FiniteAdeleRing.integralAdeles (𝓞 E) E)ˣ}
  (hu : star u * u = -1) (V : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')

/-- `φ` carries the rational vector of `γ` in `Hom(V⁻, T)` to that in `Hom(V, T)`. -/
private theorem negSource_equiv_rationalVectors_neg_hom (γ : n' × n → E) :
    (W.negSource hu (pairSigns_neg_right s' s)).equiv
        (((V.neg (coe_star_mul_self_eq_neg_one hu)).hom T).rationalVectors γ) =
      (V.hom T).rationalVectors γ := by
  have h (z : n' × n → 𝔸ᶠ[E]) : ((u : FiniteAdeleRing.integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) • z =
      u • z := by
    rw [Units.smul_def, Subalgebra.smul_def]
  rw [negSource_equiv_apply, FramedHermitianSpace.rationalVectors_neg_hom, h, inv_smul_smul]

/-- **Theta functionals under negation of the source**: for theta functionals `θ` of `Hom(V, T)`
and `θ⁻` of `Hom(V⁻, T)`, for right-invariant probability measures `ν`, `ν′` on the quotients,
where `V⁻` has the finite frame of `V` multiplied by `u`, there is `c` of modulus one with
`θ⁻(c D f) = conj θ(f)` for every datum `f` on `Hom(V, T)`, where `D` is the antilinear transport
along `x ↦ (x_∞, u⁻¹ x_f)`. -/
theorem exists_norm_eq_one_apply_smul_negSource_map_eq_conj
    {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (V.hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (V.hom T).rationalVectors ν θ)
    {ν' : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      ((V.neg (coe_star_mul_self_eq_neg_one hu)).hom T).rationalVectors.range)}
    [IsProbabilityMeasure ν'] [ν'.IsAddRightInvariant]
    {θ' : W.spaceOfData (pairSigns s' (-s)) →L[ℂ] ℂ}
    (hθ' : IsThetaFunctional ((V.neg (coe_star_mul_self_eq_neg_one hu)).hom T).rationalVectors
      ν' θ') :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ f, θ' (c • (W.negSource hu (pairSigns_neg_right s' s)).map f) = conj (θ f) := by
  set D := W.negSource hu (pairSigns_neg_right s' s)
  -- The form `f ↦ conj (θ⁻ (D f))` is a theta functional of `Hom(V, T)`.
  have hconj : IsThetaFunctional (V.hom T).rationalVectors ν
      ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap.comp (θ'.comp D.map)) :=
    D.isThetaFunctional_comp_map (fun γ ↦ ⟨γ, (D.equiv.symm_apply_eq.2
      (W.negSource_equiv_rationalVectors_neg_hom hu V T γ).symm).symm⟩) hθ' ν fun _ ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, starL_apply,
        RCLike.star_def]
  -- By uniqueness, `conj (θ⁻ (D f)) = c θ f` for some `c` of modulus one.
  obtain ⟨c, hc, hθc⟩ :=
    (hθ.isThetaFunctional_iff_exists_smul (W.isSelfDualLattice_rationalVectors _)).1 hconj
  refine ⟨c, hc, fun f ↦ ?_⟩
  have h : θ' (D.map f) = conj c * conj (θ f) := by
    simpa using congrArg conj (DFunLike.congr_fun hθc f)
  rw [map_smul, smul_eq_mul, h, ← mul_assoc, RCLike.mul_conj, hc]
  simp

end TauCeti.WeilData
