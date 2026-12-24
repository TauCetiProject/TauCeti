/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.VanishingDescents
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AdelicIwasawa
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Hom.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws

/-!
# Vanishing descents kill the zero term along hyperbolic planes

Let `D` be a base-adapted isotropic splitting of a framed hermitian space `V` of signs `s` over
`V₀` of signs `s₀` along `p`, so that `V` is `V₀` plus `|p|` hyperbolic planes, and let `T` be a
framed hermitian space of signs `s′`. The splitting induces a splitting of the space of maps
`Hom(V, T)` over `Hom(V₀, T)` (`TauCeti.IsotropicSplitting.homSource`), with zero term
`f ↦ f_k` along the isotropic frame `k`, and `θ₀` is a theta functional of `Hom(V₀, T)`.

Let `Y` be a function on `G(s′)` whose descents to `V₀`, for the characters `(a, b)` of `U(1)`,
vanish for the data that are vacua above a set `A` of finite places
(`TauCeti.WeilData.DescentsVanish`). For a vacuum `f` above `A` on `Hom(V, T)` the integral of `Y`
against the zero term of the theta kernel of `f` on `Hom(V, T)`, twisted by `a υ₁^{|p|}`,

  `∫ θ₀((ω_{a υ₁^{|p|}, b}(g, h) f)_k) Y(h) dν(h)`,

is zero for every `g ∈ G(s)`. By the Iwasawa decomposition `g κ = n(c, z) m(m, g₀)` with `κ`
in the standard compact subgroup; the unipotent element acts trivially on the zero term, the Levi
element by a scalar times `ω_{a,b}(g₀, h)`, and the zero term of the vacuum `ω(κ⁻¹, 1) f` is a
vacuum above `A` on `Hom(V₀, T)`, so the integral is a multiple of a descent of `Y` to `V₀`.

This is the first step of the vanishing of descents from `V₀` to `V₀` plus hyperbolic planes:
the zero term contributes nothing to the descent of `Y` to `V`.

## Main results

* `TauCeti.IsotropicSplitting.projOn_zeroTerm_homSource`: the zero term of a vacuum above `A` is a
  vacuum above `A`.
* `TauCeti.WeilData.DescentsVanish.integral_zeroTerm_homSource_mul_eq_zero`: vanishing descents to
  `V₀` kill the zero term of the theta kernel of `Hom(V, T)`.

## Attribution

Ported from `New.SiegelWeil.projOn_homSlice_zero` and
`New.SiegelWeil.DescentsVanish.integral_homSlice_eq_zero` in
`src/New/OneLift/FalseLifts/HyperbolicPlaneStep.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0, Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean).
There `T` is a definite space with signs `1`, `b` is trivial and the descents use the quotient
measure of `T`; here `T`, `b` and the measure `ν` are arbitrary.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s')
  {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range)) [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

include hθ h₄ h₇ hθ₀ in
/-- **The zero term of a vacuum is a vacuum**: if `D` is base-adapted and `f ∈ 𝒮(Hom(V, T))` is a
vacuum above `A`, then so is its zero term along the induced splitting of `Hom(V, T)`. -/
theorem projOn_zeroTerm_homSource (hD : IsBaseAdapted V V₀ D)
    {A : Set (HeightOneSpectrum (𝓞 E))} {f : W.spaceOfData (pairSigns s' s)}
    (hf : W.projOn (pairSigns s' s) A f = f) :
    W.projOn (pairSigns s' s₀) A ((D.homSource T).zeroTerm W μ θ θ₀ f) =
      (D.homSource T).zeroTerm W μ θ θ₀ f := by
  have h := (D.isAdapted_homSource T hD).apply_dataWeilRep_projOn_eq_ite W h₄ h₇
    ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀) A 0 f
  simpa [hf, Prod.mk_zero_zero, slice_zero] using h.symm

end IsotropicSplitting

namespace WeilData

open IsotropicSplitting ReproducingModel FramedHermitianSpace GlobalNumberFields

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s')
  {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range)) [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)
  (a b : normOneAutomorphicCharacters E)
  [MeasurableSpace (adelicUnitaryGroup E s')] {ν : Measure (adelicUnitaryGroup E s')}

include hθ h₄ h₇ hθ₀ in
/-- **Vanishing descents kill the zero term.** Let `D` be base-adapted and let `Y` on `G(s′)` have
vanishing descents to `V₀` above `A`, for the characters `(a, b)`. Then for every datum `f` of
`Hom(V, T)` that is a vacuum above `A` and every `g ∈ G(s)`, the integral of `Y` against the theta
functional `θ₀` of the zero term of `ω_{a υ₁^{|p|}, b}(g, h) f` is zero. -/
theorem DescentsVanish.integral_zeroTerm_homSource_mul_eq_zero (hD : IsBaseAdapted V V₀ D)
    {A : Set (HeightOneSpectrum (𝓞 E))} {Y : adelicUnitaryGroup E s' → ℂ}
    (hY : W.DescentsVanish a b h₄ h₇ hθ₀.isLatticeInvariant ν A Y)
    {f : W.spaceOfData (pairSigns s' s)} (hf : W.projOn (pairSigns s' s) A f = f)
    (g : adelicUnitaryGroup E s) :
    ∫ h, θ₀ ((D.homSource T).zeroTerm W μ θ θ₀ (W.pairWeilRep s s'
        (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇ (g, h) f)) * Y h ∂ν =
      0 := by
  -- Iwasawa: `g κ = n(c, z) m(m, g₀)` with `κ` in the standard compact subgroup.
  have hj : star ((Units.mk0 W.j W.j_ne_zero : Eˣ) : E) = -(Units.mk0 W.j W.j_ne_zero : Eˣ) :=
    W.star_j
  obtain ⟨κ, hκ, m, -, -, c, z, g₀, h_iw⟩ :=
    exists_mem_maxCompact_mul_eq_adelicUnipotent_mul_adelicLevi h₄ h₇ D hj (0 : p → ℕ) g
  -- The translate `f'` of `f` by `κ⁻¹` is still a vacuum above `A`.
  set f' := W.pairWeilRep s s' (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇
    (κ⁻¹, 1) f with hf'_def
  have hf' : W.projOn (pairSigns s' s) A f' = f' := by
    rw [hf'_def, ← W.pairWeilRep_projOn _ _ h₄ h₇
      (finiteAdelicUnitaryGroup.integralAdelicUnitaryGroup_le_integralOn _
        (by rw [map_inv]; exact inv_mem ((adelicUnitaryGroup.mem_maxCompact_iff κ).1 hκ).2))
      (by simp [one_mem]), hf]
  -- On the zero term, `n(c, z)` acts trivially and `m(m, g₀)` by a scalar times `ω(g₀, h)`.
  obtain ⟨C, h_term⟩ : ∃ C : ℂ, ∀ h : adelicUnitaryGroup E s',
      (D.homSource T).zeroTerm W μ θ θ₀ (W.pairWeilRep s s'
        (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇ (g, h) f) =
      C • W.pairWeilRep s₀ s' a b h₄ h₇ (g₀, h) ((D.homSource T).zeroTerm W μ θ θ₀ f') := by
    refine ⟨((ofNormOneHom b * W.υ⁻¹ ^ Fintype.card n')
          (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
            IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)) : ℂ)⁻¹ *
        (√((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)) : NNReal) : ℝ) : ℂ) ^
            Fintype.card n', fun h ↦ ?_⟩
    have hg : g = D.adelicUnipotent hj c z * D.adelicLevi (m, g₀) * κ⁻¹ :=
      eq_mul_inv_of_mul_eq h_iw
    have h_fac : ((g, h) : adelicUnitaryGroup E s × adelicUnitaryGroup E s') =
        (D.adelicUnipotent hj c z, 1) * ((D.adelicLevi (m, g₀), h) * (κ⁻¹, 1)) := by
      simp [hg, mul_assoc]
    rw [h_fac, map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp,
      zeroTerm_homSource_pairWeilRep_adelicUnipotent D T W μ hθ h₄ h₇ hθ₀,
      ← homSlice_zero, homSlice_pairWeilRep_adelicLevi D T W μ hθ h₄ h₇ hθ₀]
    simp [hf'_def, ← Prod.zero_eq_mk, homSlice_zero]
  -- The remaining integral is the descent of `Y` to `V₀` with the vacuum `f'_k` at `g₀`.
  have h_descent : ∫ h, θ₀ (W.pairWeilRep s₀ s' a b h₄ h₇ (g₀, h)
      ((D.homSource T).zeroTerm W μ θ θ₀ f')) * Y h ∂ν = 0 := by
    simpa only [ThetaKernel.lift_def, ThetaKernel.swap_omega_apply, ThetaKernel.swap_theta,
      pairThetaKernel_omega, pairThetaKernel_theta, Pi.zero_apply] using
      congrFun ((W.descentsVanish_iff _).1 hY _
        (D.projOn_zeroTerm_homSource T W μ hθ h₄ h₇ hθ₀ hD hf')) g₀
  simp only [h_term, map_smul, smul_eq_mul, mul_assoc, integral_const_mul, h_descent, mul_zero]

end WeilData

end TauCeti
