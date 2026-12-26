/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.Flip.ThetaFunctional
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Integral
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.OrbitCutoff
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.MovedFrame
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Neg
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar

/-!
# Theta kernels under the flip of a dual pair

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity, with Weil
data `(j, α, υ)`, `V` and `T` hermitian spaces with adelic frames of signs `s` and `s′` on `n` and
`n′`, and `c` a unit of `Ô` with `conj c · c = -1`. Let `V^♭` be the flipped space of `V`
(`TauCeti.WeilData.pairFlipSpace`) and `D` the transport of data from `Hom(V, T)` to `Hom(T, V^♭)`
along the flip (`TauCeti.WeilData.pairFlip`).

The flip exchanges the two members of the pair: up to a phase, the theta kernel of `D f` for
`(T, V^♭)` at `(h, g⁻)` is the theta kernel of `f` for `(V, T)` at `(g, h)`, where `g⁻ ∈ G(-s)` has
the matrices of `g`. The characters `(a, b)` become `(b⁻¹ υ₁^{|n′|}, a⁻¹ υ₁^{|n|})`, where `υ₁` is
the restriction of `υ` to the norm-one ideles. If `V′` is another space with `V′ · l = V^♭` for some
`l ∈ G(-s)`, the same holds for `(T, V′)` at `(h, l g⁻)`, with the further factor
`(b⁻¹ υ₁^{|n′|})(det l)`; so for fixed `b` the total phase does not depend on `a`.

Since `g ↦ g⁻` carries the rational points of `V` onto those of `V^♭`
(`TauCeti.WeilData.negEquiv_mem_rationalPoints_pairFlipSpace_iff`), it identifies the quotients
`[U(V)]` and `[U(V^♭)]`, so the theta integrals of `f` and `D f` over them agree up to a nonzero
constant as well.

## Main results

* `TauCeti.WeilData.exists_norm_eq_one_pairTheta_pairFlip_map`:
  `θ^♭_{b⁻¹ υ₁^{|n′|}, a⁻¹ υ₁^{|n|}}(D f; h, g⁻) = z θ_{a,b}(f; g, h)`, with `‖z‖ = 1`.
* `TauCeti.WeilData.exists_norm_eq_one_pairTheta_pairFlip_map_of_smul_eq`:
  `θ′_{b⁻¹ υ₁^{|n′|}, a⁻¹ υ₁^{|n|}}(D f; h, l g⁻) = z (b⁻¹ υ₁^{|n′|})(det l) θ_{a,b}(f; g, h)`, with
  `‖z‖ = 1`, for a space `V′` with `V′ · l = V^♭`.
* `TauCeti.WeilData.exists_thetaIntegral_pairFlip_map_eq_mul`: the theta integral over `[V^♭]` of
  `D f` for the characters `b⁻¹ υ₁^{|n′|}`, `a⁻¹ υ₁^{|n|}` is `d` times the theta integral over
  `[V]` of `f` for the characters `a`, `b`, with `d ≠ 0` independent of the characters and of `f`
  (in the statement, `V` and `T` are `U` and `X`, on `b` and `n`).

## Attribution

Adapted from `New.exists_pairTheta_flip` in `src/Lib/Weil/DualPair/Flip.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the theta functionals are
those fixed by the spaces; here they are arbitrary, for any right-invariant probability measures.
The theta integrals under the flip are adapted from
`New.Exchange.exists_mul_thetaSmall_adjointDatum_eq_mul_integral` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of the same repository and commit, where
the datum is the adjoint datum of the exchange identity; here it is any datum.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter MeasureTheory
open MulOpposite (op)
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

open ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} [DecidableEq (InfinitePlace E)] {c : (integralAdeles (𝓞 E) E)ˣ}
  (hc : star c * c = -1) (V : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **Theta kernels under the flip**: let `E` contain a primitive fourth and a primitive seventh
root of unity. For theta functionals `θ` of `Hom(V, T)` and `θ^♭` of `Hom(T, V^♭)`, for
right-invariant probability measures `ν`, `ν′` on the quotients, there is `z` of modulus one with
`θ^♭_{b⁻¹ υ₁^{|n′|}, a⁻¹ υ₁^{|n|}}(D f; h, g⁻) = z θ_{a,b}(f; g, h)` for all `a`, `b`, data `f` on
`Hom(V, T)`, `g ∈ G(s)` and `h ∈ G(s′)`, where `D` is the transport along the flip and
`g⁻ ∈ G(-s)` has the matrices of `g`. -/
theorem exists_norm_eq_one_pairTheta_pairFlip_map
    {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (V.hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (V.hom T).rationalVectors ν θ)
    {ν' : Measure (((n × n' → InfiniteAdeleRing E) × (n × n' → 𝔸ᶠ[E])) ⧸
      (T.hom (W.pairFlipSpace hc V)).rationalVectors.range)}
    [IsProbabilityMeasure ν'] [ν'.IsAddRightInvariant]
    {θ' : W.spaceOfData (pairSigns (-s) s') →L[ℂ] ℂ}
    (hθ' : IsThetaFunctional (T.hom (W.pairFlipSpace hc V)).rationalVectors ν' θ') :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ (a b : normOneAutomorphicCharacters E)
      (f : W.spaceOfData (pairSigns s' s)) (g : adelicUnitaryGroup E s)
      (h : adelicUnitaryGroup E s'),
        W.pairTheta (b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n')
            (a⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n) h₄ h₇ θ'
            ((W.pairFlip hc s s').map f) (h, adelicUnitaryGroup.negEquiv E s g) =
          z * W.pairTheta a b h₄ h₇ θ f (g, h) := by
  obtain ⟨z, hz, hθz⟩ := W.exists_norm_eq_one_apply_pairFlip_map hc V T hθ hθ'
  refine ⟨z, hz, fun a b f g h ↦ ?_⟩
  rw [pairTheta_apply, pairTheta_apply, pairWeilRep_pairFlip, hθz]

/-- **Theta kernels under the flip, for a moved frame**: let `E` contain a primitive fourth and a
primitive seventh root of unity. Let `V′` be a space of signs `-s` and `l ∈ G(-s)` with
`V′ · l = V^♭`: the Gram matrix of `V′` is that of `V^♭`, and `x_{V′} l = x_{V^♭}`. For theta
functionals `θ` of `Hom(V, T)` and `θ′` of `Hom(T, V′)`, for right-invariant probability measures
`ν`, `ν′` on the quotients, there is `z` of modulus one with
`θ′_{b⁻¹ υ₁^{|n′|}, a⁻¹ υ₁^{|n|}}(D f; h, l g⁻) = z (b⁻¹ υ₁^{|n′|})(det l) θ_{a,b}(f; g, h)` for all
`a`, `b`, data `f` on `Hom(V, T)`, `g ∈ G(s)` and `h ∈ G(s′)`, where `D` is the transport along the
flip and `g⁻ ∈ G(-s)` has the matrices of `g`. The factor `(b⁻¹ υ₁^{|n′|})(det l)` has modulus one,
so for fixed `b` the phase does not depend on `a`. -/
theorem exists_norm_eq_one_pairTheta_pairFlip_map_of_smul_eq
    {V' : FramedHermitianSpace E (-s)} {l : adelicUnitaryGroup E (-s)}
    (hl : op l • V' = W.pairFlipSpace hc V)
    {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (V.hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (V.hom T).rationalVectors ν θ)
    {ν' : Measure (((n × n' → InfiniteAdeleRing E) × (n × n' → 𝔸ᶠ[E])) ⧸
      (T.hom V').rationalVectors.range)}
    [IsProbabilityMeasure ν'] [ν'.IsAddRightInvariant]
    {θ' : W.spaceOfData (pairSigns (-s) s') →L[ℂ] ℂ}
    (hθ' : IsThetaFunctional (T.hom V').rationalVectors ν' θ') :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ (a b : normOneAutomorphicCharacters E)
      (f : W.spaceOfData (pairSigns s' s)) (g : adelicUnitaryGroup E s)
      (h : adelicUnitaryGroup E s'),
        W.pairTheta (b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n')
            (a⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n) h₄ h₇ θ'
            ((W.pairFlip hc s s').map f) (h, l * adelicUnitaryGroup.negEquiv E s g) =
          z * (((b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n').val
            (adelicUnitaryGroup.det E (-s) l) : ℂ) * W.pairTheta a b h₄ h₇ θ f (g, h)) := by
  -- `θ′ ∘ ω(1, l)` is a theta functional of `Hom(T, V^♭)`.
  have h_moved := W.isThetaFunctional_comp_dataWeilRep h₄ h₇ (T.hom V') hθ'
    (adelicUnitaryGroup.onHom E s' (-s) (1, l))
  rw [FramedHermitianSpace.smul_onHom_hom, MulOpposite.op_one, one_smul, hl] at h_moved
  obtain ⟨ν₁, -, _, _, -⟩ := W.exists_isProbabilityMeasure_isThetaFunctional
    (T.hom (W.pairFlipSpace hc V))
  obtain ⟨z, hz, h_flip⟩ :=
    W.exists_norm_eq_one_pairTheta_pairFlip_map hc V T h₄ h₇ hθ (h_moved ν₁)
  -- Moving the frame by `(1, l)` costs the character of the pair at `(1, l)`, which is
  -- `(b⁻¹ υ₁^{|n′|})(det l)`.
  refine ⟨z, hz, fun a b f g h ↦ ?_⟩
  have h_eq := h_flip a b f g h
  rw [pairTheta_comp_dataWeilRep, inv_mul_eq_iff_eq_mul₀ (Units.ne_zero _), Prod.mk_mul_mk,
    one_mul] at h_eq
  rw [h_eq, mul_left_comm]
  simp only [pairCharacter_apply, map_one, inv_one, mul_one]

/-! ### Theta integrals under the flip -/

section ThetaIntegral

variable {b : Type*} [Fintype b] [DecidableEq b] {u : b → ℤˣ}

/-- **The flip of the theta integral** (community
`New.Exchange.exists_mul_thetaSmall_adjointDatum_eq_mul_integral`): let `E` contain a primitive
fourth and a primitive seventh root of unity. For theta functionals `θ` of `Hom(U, X)` and `θ^♭` of
`Hom(X, U^♭)`, for any measures on the quotients, there is `d ≠ 0` such that, for all characters
`a₁`, `a₂` and data `f` on `Hom(U, X)`, the theta integral over `[U(U^♭)]` of `D f` for the
characters `a₂⁻¹ υ₁^{|n|}`, `a₁⁻¹ υ₁^{|b|}` is `d` times the theta integral over `[U(U)]` of `f` for
the characters `a₁`, `a₂`. Here `U^♭ = W.pairFlipSpace hc U`, `D` is the transport along the flip,
and the integral over `[U(U^♭)]` is for the image of the Haar measure `μU` under `g ↦ g⁻`. -/
theorem exists_thetaIntegral_pairFlip_map_eq_mul (U : FramedHermitianSpace E u)
    {X : FramedHermitianSpace E s}
    {ν : Measure (((n × b → InfiniteAdeleRing E) × (n × b → 𝔸ᶠ[E])) ⧸
      (U.hom X).rationalVectors.range)}
    {θ : W.spaceOfData (pairSigns s u) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (U.hom X).rationalVectors ν θ)
    {ν' : Measure (((b × n → InfiniteAdeleRing E) × (b × n → 𝔸ᶠ[E])) ⧸
      (X.hom (W.pairFlipSpace hc U)).rationalVectors.range)}
    {θ' : W.spaceOfData (pairSigns (-u) s) →L[ℂ] ℂ}
    (hθ' : IsThetaFunctional (X.hom (W.pairFlipSpace hc U)).rationalVectors ν' θ')
    (μU : Measure (adelicUnitaryGroup E u)) [μU.IsHaarMeasure] :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ (a₁ a₂ : normOneAutomorphicCharacters E)
      (f : W.spaceOfData (pairSigns s u)) (g : adelicUnitaryGroup E s),
      (W.pairThetaKernel (a₂⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n)
          (a₁⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card b) h₄ h₇
          hθ'.isLatticeInvariant).thetaIntegral
          ((W.pairFlipSpace hc U).rationalPoints.cutoffMeasure
            (μU.map (adelicUnitaryGroup.negEquiv E u))) ((W.pairFlip hc u s).map f) g =
        d * (W.pairThetaKernel a₁ a₂ h₄ h₇ hθ.isLatticeInvariant).swap.thetaIntegral
          (U.rationalPoints.cutoffMeasure μU) f g := by
  obtain ⟨d, hd, h_flip⟩ := W.exists_ne_zero_apply_pairFlip_map hc U X hθ hθ'
  refine ⟨d, hd, fun a₁ a₂ f g ↦ ?_⟩
  set Θ := W.pairThetaKernel (a₂⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n)
    (a₁⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card b) h₄ h₇ hθ'.isLatticeInvariant
  have h_int := (FramedHermitianSpace.identDistrib_cutoffMeasure_comp_negEquiv
    (W.negEquiv_mem_rationalPoints_pairFlipSpace_iff hc U) (μ := μU)
    (F := fun k ↦ Θ.swap.θ (Θ.swap.ω (k, g) ((W.pairFlip hc u s).map f)))
    (Θ.swap.isAutomorphicFunction_theta_omega _ g).continuous.measurable
    fun γ hγ k ↦ Θ.swap.theta_omega_rationalPoints_mul hγ k g _).integral_eq
  simp only [Function.comp_def, FramedHermitianSpace.ThetaKernel.swap_omega_apply,
    FramedHermitianSpace.ThetaKernel.swap_theta] at h_int
  rw [FramedHermitianSpace.ThetaKernel.thetaIntegral_def,
    FramedHermitianSpace.ThetaKernel.thetaIntegral_def, ← integral_const_mul, ← h_int]
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  simp only [Θ, FramedHermitianSpace.ThetaKernel.swap_omega_apply,
    FramedHermitianSpace.ThetaKernel.swap_theta, pairThetaKernel_omega, pairThetaKernel_theta]
  rw [pairWeilRep_pairFlip, h_flip]

end ThetaIntegral

end TauCeti.WeilData
