/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Character
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.CenterCoeff
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.VanishingDescents
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdeleMatrix

/-!
# Periods of functions with vanishing descents against the characters of a frame

Let `D` be a base-adapted isotropic splitting of a framed hermitian space `V` over `V₀` along `p`,
`T` a framed hermitian space of signs `s′` on `n′`, and `Y` a function on `G(s′)` that is left
invariant under `Γ_T`. A rational `n′ × p` matrix `ξ`, an adelic `m ∈ GL_p(𝔸)` and `h ∈ G(s′)` give
the moved frame `X(h) = h⁻¹ x_T⁻¹ ξ m`, where `x_T` is the adelic frame of `T`.

If the descents of `Y` vanish for the data that are vacua above `A`, then so do the Fourier
coefficients of these descents along the centre of the unipotent radical. When `ξ* J_T ξ` is
invertible, the coefficient at `j ξ* J_T ξ`, with `j` the imaginary unit of the Weil data, unfolds
to the integral over `Stab(ξ)(E) \ G(s′)` of `Y` times the term of `ξ` in the theta kernel, which is
therefore zero.

For an adelic `n′ × p` matrix `Z` that vanishes at the finite places of `A ∪ conj A`, this applies
to the translate `ϱ(Z lCoord x) vac` of the vacuum of `Hom(V, T)`, with `x` the adelic frame of `V`
(`TauCeti.IsotropicSplitting.translatedVacuum`). For `θ ≠ 0`, its term at the Levi element
`m(m, g₀)` is a nonzero constant times

  `β_{s′}(2X(h), Z) · |vac(X(h))|² · θ₀(ω_{a,b}(g₀, h) vac₀)`,

that is, the character of `Z` at the moved frame, times a Gaussian weight
(`TauCeti.WeilData.characterWeight`), times the theta kernel of `Hom(V₀, T)` at the vacuum.

## Main definitions

* `TauCeti.FramedHermitianSpace.movedFrame`: the moved frame `h⁻¹ x_T⁻¹ ξ m`.

## Main results

* `TauCeti.FramedHermitianSpace.continuous_movedFrame`: the moved frame is continuous in `h`.
* `TauCeti.WeilData.DescentsVanish.integral_thetaTerm_mul_eq_zero`: for every datum that is a vacuum
  above `A`, the integral of `Y` against the term of `ξ` over `Stab(ξ)(E) \ G(s′)` is zero.
* `TauCeti.IsotropicSplitting.exists_ne_zero_thetaTerm_adelicLevi_translatedVacuum`: the terms of
  the theta kernel at a translated vacuum and a Levi element.
* `TauCeti.WeilData.DescentsVanish.integral_characterWeight_mul_eq_zero`: the integral of `Y`
  against the characters of the moved frame is zero.

## Attribution

Adapted from `New.SiegelWeil.DescentsVanish.integral_frameChar_eq_zero` in
`src/Lib/Weil/Periods/DescentVanishing.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). The source
treats the hyperbolic space `V` over the zero space `V₀`, a definite standard space `T` and the
standard frame, for a continuous `Y`, and derives the integrability of the terms from the rapid
decay of `Y`; here the spaces and the frame `ξ` are arbitrary, `Y` is measurable, and the
integrability of the terms is a hypothesis.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n' p : Type*} [Fintype n']
  [DecidableEq n'] [Fintype p] [DecidableEq p] {s' : n' → ℤˣ}

/-- The adelic `n′ × p` matrix `h⁻¹ x_T⁻¹ ξ m`, for `h ∈ G(s′)`, a rational `n′ × p` matrix `ξ` and
`m ∈ GL_p(𝔸)`: the coordinates of the frame `ξ m` of `T` after moving by `h⁻¹`. -/
def movedFrame (T : FramedHermitianSpace E s') (ξ : Matrix n' p E)
    (m : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) (h : adelicUnitaryGroup E s') :
    Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E] :=
  ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) : Matrix n' n' _) *
      (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) *
        (m.1 : Matrix p p _),
    (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) : Matrix n' n' _) *
      (((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) *
        (m.2 : Matrix p p _))

/-- The components of the moved frame at the infinite and at the finite places. -/
theorem movedFrame_def (T : FramedHermitianSpace E s') (ξ : Matrix n' p E)
    (m : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) (h : adelicUnitaryGroup E s') :
    T.movedFrame ξ m h =
      ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) : Matrix n' n' _) *
          (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) *
            (m.1 : Matrix p p _),
        (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) : Matrix n' n' _) *
          (((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) *
            (m.2 : Matrix p p _)) :=
  (rfl)

/-- The moved frame `h⁻¹ x_T⁻¹ ξ m` depends continuously on `h`. -/
theorem continuous_movedFrame (T : FramedHermitianSpace E s') (ξ : Matrix n' p E)
    (m : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    Continuous (T.movedFrame ξ m) := by
  -- `h ↦ (h⁻¹)_∞` and `h ↦ (h⁻¹)_f` are the components of the closed embedding after inversion
  have hc := (adelicUnitaryGroup.isClosedEmbedding_toMatrixProd (E := E) s').continuous.comp
    continuous_inv
  have h₁ : Continuous fun h : adelicUnitaryGroup E s' ↦
      (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' (InfiniteAdeleRing E)) :
        Matrix n' n' (InfiniteAdeleRing E)) :=
    hc.fst.congr fun h ↦ by
      rw [Function.comp_apply, adelicUnitaryGroup.toMatrixProd_apply, InvMemClass.coe_inv,
        Prod.fst_inv]
  have h₂ : Continuous fun h : adelicUnitaryGroup E s' ↦
      (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' 𝔸ᶠ[E]) :
        Matrix n' n' 𝔸ᶠ[E]) :=
    hc.snd.congr fun h ↦ by
      rw [Function.comp_apply, adelicUnitaryGroup.toMatrixProd_apply, InvMemClass.coe_inv,
        Prod.snd_inv]
  simp only [funext (T.movedFrame_def ξ m)]
  exact ((h₁.matrix_mul continuous_const).matrix_mul continuous_const).prodMk
    ((h₂.matrix_mul continuous_const).matrix_mul continuous_const)

end FramedHermitianSpace

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace GlobalNumberFields

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

variable {ν : Measure (adelicUnitaryGroup E s')} [ν.IsHaarMeasure] {Y : adelicUnitaryGroup E s' → ℂ}

include hθ₀ in
/-- **Vanishing descents kill the terms of nondegenerate frames.** Let `Y` be measurable and left
invariant under `Γ_T`, with vanishing descents above `A`, and let `f` be a datum that is a vacuum
above `A`. If `ξ* J_T ξ` is invertible and the terms at `g` are integrable, then the term
`θ_ξ(f; g, h)` times `Y(h)` is integrable over `Stab(ξ)(E) \ G(s′)`, with integral zero. -/
theorem _root_.TauCeti.WeilData.DescentsVanish.integral_thetaTerm_mul_eq_zero
    {A : Set (HeightOneSpectrum (𝓞 E))}
    (hY : W.DescentsVanish a b h₄ h₇ hθ (T.rationalPoints.cutoffMeasure ν) A Y)
    (hY_meas : Measurable Y) (hY_inv : ∀ γ ∈ T.rationalPoints, ∀ h, Y (γ * h) = Y h)
    {f : W.spaceOfData (pairSigns s' s)} (hf : W.projOn (pairSigns s' s) A f = f)
    {g : adelicUnitaryGroup E s}
    (h_int : D.HasIntegrableTerms T W μ θ θ₀ a b h₄ h₇ (T.rationalPoints.cutoffMeasure ν) f g Y)
    {ξ : Matrix n' p E} (hξ : IsUnit (ξᴴ * T.gram * ξ)) :
    Integrable (fun h ↦ D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h * Y h)
        ((T.rationalFrameStabilizer ξ).cutoffMeasure ν) ∧
      ∫ h, D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h * Y h
        ∂(T.rationalFrameStabilizer ξ).cutoffMeasure ν = 0 := by
  obtain ⟨h_int', h_coeff⟩ := D.centerCoeff_eq_integral_rationalFrameStabilizer T W μ a b h₄ h₇ hθ
    hθ₀ h_int hY_meas hY_inv hξ
  refine ⟨h_int', h_coeff.symm.trans ?_⟩
  -- The descent of `Y` with datum `f` is zero, hence so is its Fourier coefficient.
  have h_lift : (fun k ↦ ∫ h, θ (W.pairWeilRep s s' a b h₄ h₇ (k, h) f) * Y h
      ∂T.rationalPoints.cutoffMeasure ν) = 0 := by
    funext k
    simpa only [ThetaKernel.lift_def, ThetaKernel.swap_omega_apply, ThetaKernel.swap_theta,
      pairThetaKernel_omega, pairThetaKernel_theta] using
      congrFun ((W.descentsVanish_iff hθ).1 hY f hf) k
  rw [h_lift, centerCoeff_def]
  simp

include hθ hθ₀ in
/-- **The terms of the theta kernel at a translated vacuum.** For `D` base-adapted, `θ ≠ 0` and
`m ∈ GL_p(𝔸)` there is `c ≠ 0` such that the term of the rational matrix `ξ` at the Levi element
`m(m, g₀)` and at `h` is `c · β(2X, Z) · |vac(X)|² · θ₀(ω_{a,b}(g₀, h) vac₀)`, where
`X = h⁻¹ x_T⁻¹ ξ m`. -/
theorem exists_ne_zero_thetaTerm_adelicLevi_translatedVacuum (hD : IsBaseAdapted V V₀ D)
    (h_ne : θ ≠ 0) (m : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    ∃ c ≠ (0 : ℂ), ∀ (Z : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
      (g₀ : adelicUnitaryGroup E s₀) (ξ : Matrix n' p E) (h : adelicUnitaryGroup E s'),
      D.thetaTerm T W μ θ θ₀ (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇
          (D.translatedVacuum W s' Z) (D.adelicLevi (m, g₀)) ξ h =
        c * (W.characterWeight s' Z (T.movedFrame ξ m h) *
          θ₀ (W.pairWeilRep s₀ s' a b h₄ h₇ (g₀, h) (W.dataVacuum (pairSigns s' s₀)))) := by
  obtain ⟨c, hc, h_slice⟩ :=
    D.exists_ne_zero_homSlice_translatedVacuum W T μ hθ h₄ h₇ hθ₀ hD h_ne
  let d := IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
    IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)
  have hsqrt : ((√((ideleNorm d : NNReal) : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (coe_ideleNorm_pos d)).ne'
  refine ⟨((ofNormOneHom b * W.υ⁻¹ ^ Fintype.card n') d : ℂ)⁻¹ *
    (√((ideleNorm d : NNReal) : ℝ) : ℂ) ^ Fintype.card n' * c,
    mul_ne_zero (mul_ne_zero (inv_ne_zero (Units.ne_zero _)) (pow_ne_zero _ hsqrt)) hc,
    fun Z g₀ ξ h ↦ ?_⟩
  rw [thetaTerm_def, D.homSlice_pairWeilRep_adelicLevi T W μ hθ h₄ h₇ hθ₀, ← movedFrame_def,
    h_slice]
  simp only [map_smul, smul_eq_mul, d, QuotientGroup.mk_mul]
  ring

include hθ₀ in
/-- **Periods against the characters of a frame vanish.** Let `D` be base-adapted and `θ ≠ 0`. Let
`Y` be measurable and left invariant under `Γ_T`, with vanishing descents above `A`, and let `Z`
vanish at the finite places of `A ∪ conj A`. If `ξ* J_T ξ` is invertible and the terms are
integrable, then `β(2X, Z) · |vac(X)|² · θ₀(ω(g₀, h) vac₀) · Y(h)`, with `X = h⁻¹ x_T⁻¹ ξ m`, is
integrable over `Stab(ξ)(E) \ G(s′)`, with integral zero. -/
theorem _root_.TauCeti.WeilData.DescentsVanish.integral_characterWeight_mul_eq_zero
    (hD : IsBaseAdapted V V₀ D) (h_ne : θ ≠ 0) {A : Set (HeightOneSpectrum (𝓞 E))}
    (hY : W.DescentsVanish (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇ hθ
      (T.rationalPoints.cutoffMeasure ν) A Y)
    (hY_meas : Measurable Y) (hY_inv : ∀ γ ∈ T.rationalPoints, ∀ h, Y (γ * h) = Y h)
    (m : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) (g₀ : adelicUnitaryGroup E s₀)
    {Z : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]}
    (hZ : projectPlaces (A ∪ conjPlace ⁻¹' A) (adelicUncurry E n' p Z).2 = 0)
    (h_int : D.HasIntegrableTerms T W μ θ θ₀
      (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇
      (T.rationalPoints.cutoffMeasure ν) (D.translatedVacuum W s' Z) (D.adelicLevi (m, g₀)) Y)
    {ξ : Matrix n' p E} (hξ : IsUnit (ξᴴ * T.gram * ξ)) :
    let F (h : adelicUnitaryGroup E s') : ℂ :=
      W.characterWeight s' Z (T.movedFrame ξ m h) *
        θ₀ (W.pairWeilRep s₀ s' a b h₄ h₇ (g₀, h) (W.dataVacuum (pairSigns s' s₀))) * Y h
    Integrable F ((T.rationalFrameStabilizer ξ).cutoffMeasure ν) ∧
      ∫ h, F h ∂(T.rationalFrameStabilizer ξ).cutoffMeasure ν = 0 := by
  intro F
  obtain ⟨c, hc, h_term⟩ := D.exists_ne_zero_thetaTerm_adelicLevi_translatedVacuum T W μ a b h₄ h₇
    hθ hθ₀ hD h_ne m
  obtain ⟨h_int', h_zero⟩ := hY.integral_thetaTerm_mul_eq_zero D T W μ _ b h₄ h₇ hθ hθ₀ hY_meas
    hY_inv (D.projOn_translatedVacuum W hZ) h_int hξ
  have h_eq (h : adelicUnitaryGroup E s') :
      D.thetaTerm T W μ θ θ₀ (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇
        (D.translatedVacuum W s' Z) (D.adelicLevi (m, g₀)) ξ h * Y h = c * F h := by
    rw [h_term, mul_assoc]
  simp only [h_eq] at h_int' h_zero
  rw [integral_const_mul] at h_zero
  exact ⟨(integrable_const_mul_iff hc.isUnit _).1 h_int', (mul_eq_zero.1 h_zero).resolve_left hc⟩

end IsotropicSplitting

end TauCeti
