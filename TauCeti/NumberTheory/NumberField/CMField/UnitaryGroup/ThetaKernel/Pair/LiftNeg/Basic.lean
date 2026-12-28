/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Lift
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Neg
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic

/-!
# The adjoint of a theta lift is a lift to the negated source

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity, `V` and
`T` hermitian spaces over `E` with adelic frames, of signs `s` and `s′` on `n` and `n′`, and `u` a
unit of `Ô` with `conj u · u = -1`. Let `V⁻` be the negative of `V`, and let `θ` and `θ⁻` be theta
functionals of `Hom(V, T)` and `Hom(V⁻, T)`. The Petersson adjoint of the
theta lift `L_f` from `V` to `T` is the descent `x ↦ conj (L^t_f (conj x))`
(`TauCeti.FramedHermitianSpace.ThetaKernel.petersson_lift`). Conjugating the kernel replaces `V`
by `V⁻`, so the descent is itself a theta lift, without conjugations: up to a constant of modulus
one it is the lift from `T` to `V⁻` with datum `D f`, read on `G(s)` through the identification
`g ↦ g⁻` with `G(-s)`. Here `D` is the antilinear transport along `x ↦ (x_∞, u⁻¹ x_f)`
(`TauCeti.WeilData.negSource`), and the characters `a`, `b` become `a⁻¹ υ₁^{|n|}` and
`b⁻¹ υ₁^{|n′|}`, with `υ₁` the restriction of `υ` to the norm-one ideles.

## Main results

* `TauCeti.WeilData.exists_norm_eq_one_conj_swap_lift_conj_eq_mul_swap_lift_neg`:
  `conj (L^t_f (conj x)) (g) = c · L^{-,t}_{D f} x (g⁻)`, with `‖c‖ = 1`.
* `TauCeti.WeilData.exists_norm_eq_one_petersson_lift_eq_mul_petersson_swap_lift_neg`:
  `⟨x, L_f y⟩ = c · ⟨g ↦ L^{-,t}_{D f} x (g⁻), y⟩`, with `‖c‖ = 1`, for finite measures on `G(s)`
  and `G(s′)` and almost everywhere strongly measurable `x` and `y` of rapid decay.

## Attribution

Adapted from `New.Exchange.IsEdgeFamily.exists_inner_modLift_eq_inner_modTransposedLift` in
`src/New/Determinant/Chain/TriangleLifts.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended
from https://github.com/lsernau/grh-lean). There the statement is for forms of the types of an edge
family and data modulo an ideal, and the constant is absorbed in the datum; here it is for all
data and all almost everywhere strongly measurable functions of rapid decay, and the finite
measures on the groups and the theta functionals are parameters.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter MeasureTheory
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti.WeilData

open ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} [DecidableEq (InfinitePlace E)] {u : (integralAdeles (𝓞 E) E)ˣ}
  (hu : star u * u = -1) (V : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
    (V.hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  (hθ : IsThetaFunctional (V.hom T).rationalVectors ν θ)
  {ν' : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
    ((V.neg (coe_star_mul_self_eq_neg_one hu)).hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν'] [ν'.IsAddRightInvariant]
  {θ' : W.spaceOfData (pairSigns s' (-s)) →L[ℂ] ℂ}
  (hθ' : IsThetaFunctional ((V.neg (coe_star_mul_self_eq_neg_one hu)).hom T).rationalVectors ν' θ')
  [MeasurableSpace (adelicUnitaryGroup E s')]

/-- **The descent is a lift to the negated source.** Let `E` contain a primitive fourth and a
primitive seventh root of unity. There is `c` of modulus one with
`conj (L^t_f (conj x)) (g) = c · L^{-,t}_{D f} x (g⁻)` for all characters `a`, `b`, measures `μ'`
on `G(s′)`, data `f`, functions `x` on `G(s′)` and `g ∈ G(s)`. Here `L^t` is the lift from `T` to
`V` for `θ` and `(a, b)`, and `L^{-,t}` is the lift from `T` to `V⁻` for `θ⁻` and
`(a⁻¹ υ₁^{|n|}, b⁻¹ υ₁^{|n′|})`. -/
theorem exists_norm_eq_one_conj_swap_lift_conj_eq_mul_swap_lift_neg :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (a b : normOneAutomorphicCharacters E)
      (μ' : Measure (adelicUnitaryGroup E s')) (f : W.spaceOfData (pairSigns s' s))
      (x : adelicUnitaryGroup E s' → ℂ) (g : adelicUnitaryGroup E s),
        conj ((W.pairThetaKernel a b h₄ h₇ hθ.isLatticeInvariant).swap.lift μ' f
            (fun h ↦ conj (x h)) g) =
          c * (W.pairThetaKernel (a⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n)
            (b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n') h₄ h₇
            hθ'.isLatticeInvariant).swap.lift μ'
              ((W.negSource hu (pairSigns_neg_right s' s)).map f) x
              (adelicUnitaryGroup.negEquiv E s g) := by
  obtain ⟨c, hc, hθc⟩ :=
    W.exists_norm_eq_one_conj_pairTheta_eq_mul_pairTheta_neg hu V T h₄ h₇ hθ hθ'
  refine ⟨c, hc, fun a b μ' f x g ↦ ?_⟩
  rw [FramedHermitianSpace.ThetaKernel.lift_def, FramedHermitianSpace.ThetaKernel.lift_def,
    ← integral_conj, ← integral_const_mul]
  -- Conjugate the kernel under the integral over `G(s′)`.
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  have hgh := hθc a b f g h
  rw [pairTheta_apply, pairTheta_apply] at hgh
  simp only [FramedHermitianSpace.ThetaKernel.swap_omega_apply,
    FramedHermitianSpace.ThetaKernel.swap_theta, pairThetaKernel_omega, pairThetaKernel_theta,
    map_mul, Complex.conj_conj]
  rw [hgh, mul_assoc]

/-- **The adjoint of a theta lift is a lift to the negated source.** Let `E` contain a primitive
fourth and a primitive seventh root of unity. There is `c` of modulus one with
`⟨x, L_f y⟩ = c · ⟨g ↦ L^{-,t}_{D f} x (g⁻), y⟩` for all characters `a`, `b`, finite measures `μ` on
`G(s)` and `μ'` on `G(s′)`, data `f`, and almost everywhere strongly measurable `y` on `G(s)` and
`x` on `G(s′)` of rapid decay. Here `L` is the lift from `V` to `T` for `θ` and `(a, b)`, and
`L^{-,t}` is the lift from `T` to `V⁻` for `θ⁻` and `(a⁻¹ υ₁^{|n|}, b⁻¹ υ₁^{|n′|})`. -/
theorem exists_norm_eq_one_petersson_lift_eq_mul_petersson_swap_lift_neg
    [OpensMeasurableSpace (adelicUnitaryGroup E s')] [MeasurableSpace (adelicUnitaryGroup E s)]
    [OpensMeasurableSpace (adelicUnitaryGroup E s)] :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (a b : normOneAutomorphicCharacters E)
      (μ : Measure (adelicUnitaryGroup E s)) [IsFiniteMeasure μ]
      (μ' : Measure (adelicUnitaryGroup E s')) [IsFiniteMeasure μ']
      (f : W.spaceOfData (pairSigns s' s)) {y : adelicUnitaryGroup E s → ℂ}
      {x : adelicUnitaryGroup E s' → ℂ}, V.HasRapidDecay y → AEStronglyMeasurable y μ →
      T.HasRapidDecay x → AEStronglyMeasurable x μ' →
        adelicUnitaryGroup.petersson μ' x
            ((W.pairThetaKernel a b h₄ h₇ hθ.isLatticeInvariant).lift μ f y) =
          c * adelicUnitaryGroup.petersson μ
            (fun g ↦ (W.pairThetaKernel
              (a⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n)
              (b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n') h₄ h₇
              hθ'.isLatticeInvariant).swap.lift μ'
                ((W.negSource hu (pairSigns_neg_right s' s)).map f) x
                (adelicUnitaryGroup.negEquiv E s g)) y := by
  obtain ⟨c, hc, hdescent⟩ :=
    W.exists_norm_eq_one_conj_swap_lift_conj_eq_mul_swap_lift_neg hu V T h₄ h₇ hθ hθ'
  refine ⟨conj c, (Complex.norm_conj c).trans hc, fun a b μ _ μ' _ f y x hy hym hx hxm ↦ ?_⟩
  -- The adjoint is the descent, which is `c` times the lift to `V⁻`; the product is antilinear in
  -- its first argument.
  rw [FramedHermitianSpace.ThetaKernel.petersson_lift _ μ μ' hy hym hx hxm f,
    ← adelicUnitaryGroup.petersson_smul_left]
  simp only [hdescent, Pi.smul_def, smul_eq_mul]

end TauCeti.WeilData
