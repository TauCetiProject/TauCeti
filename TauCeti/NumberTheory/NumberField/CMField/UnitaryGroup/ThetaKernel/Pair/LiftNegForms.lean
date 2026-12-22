/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Neg
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Neg
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Arrow
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.LiftNeg

/-!
# The adjoint of a lift of forms is a lift to the negated source

Let `V` and `T` be framed hermitian spaces over a CM field and `V⁻` the negative of `V`. If a datum
`f` is an arrow for the lift `L_f` from `V` to `T`, and its transport `D f` is an arrow for the lift
`L^{-,t}_{D f}` from `T` to `V⁻`, then `⟨x, L_f y⟩ = c · ⟨L^{-,t}_{D f} x, y⁻⟩` for forms `y` on `V`
and `x` on `T`, where `y⁻(g⁻) = y(g)` and `c` has modulus one. The product on the right is over the
quotient of `G(-s)` by the rational points of `V⁻`.

## Main results

* `TauCeti.WeilData.exists_norm_eq_one_petersson_formLift_eq_mul_petersson_formLift_neg`: the
  formula above.

## Attribution

Adapted from `New.Exchange.IsEdgeFamily.exists_inner_modLift_eq_inner_modTransposedLift` in
`src/New/Determinant/Chain/TriangleLifts.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended
from https://github.com/lsernau/grh-lean). There the arrows come from an edge family; here they are
hypotheses.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter MeasureTheory
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

open ReproducingModel FramedHermitianSpace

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

/-- **The adjoint of a lift of forms is a lift to the negated source.** There is `c` of modulus one
with `⟨x, L_f y⟩ = c · ⟨L^{-,t}_{D f} x, y⁻⟩` for all characters `a`, `b`, invariant measures `μ` on
`G(s)` with a quotient of finite volume, finite measures `μ'` on `G(s′)`, and data `f` such that `f`
is an arrow from `V` to `T` for `θ` and `(a, b)`, and `D f` is an arrow from `T` to `V⁻` for `θ⁻`
and `(a⁻¹ υ₁^{|n|}, b⁻¹ υ₁^{|n′|})`. -/
theorem exists_norm_eq_one_petersson_formLift_eq_mul_petersson_formLift_neg
    [BorelSpace (adelicUnitaryGroup E s')]
    [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
    [MeasurableSpace (adelicUnitaryGroup E (-s))] [BorelSpace (adelicUnitaryGroup E (-s))]
    [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [MeasurableSpace (infiniteAdelicUnitaryGroup E (-s))]
    [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E (-s))]
    [MeasurableSpace (infiniteAdelicUnitaryGroup E s')]
    [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s')]
    {μs : Measure (infiniteAdelicUnitaryGroup E s)}
    {μn : Measure (infiniteAdelicUnitaryGroup E (-s))}
    {μt : Measure (infiniteAdelicUnitaryGroup E s')}
    {e : infiniteAdelicUnitaryGroup E s → ℂ} {ε : infiniteAdelicUnitaryGroup E (-s) → ℂ}
    {e' : infiniteAdelicUnitaryGroup E s' → ℂ} :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (a b : normOneAutomorphicCharacters E)
      (μ : Measure (adelicUnitaryGroup E s)) [SFinite μ]
      [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E s) μ]
      [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s)]
      [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)]
      (μ' : Measure (adelicUnitaryGroup E s')) [IsFiniteMeasure μ']
      (f : W.spaceOfData (pairSigns s' s))
      (hf : (W.pairThetaKernel a b h₄ h₇ hθ.isLatticeInvariant).IsArrow
        (V.rationalPoints.cutoffMeasure μ) μs μt e e' f)
      (hf' : (W.pairThetaKernel (a⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n)
        (b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n') h₄ h₇
        hθ'.isLatticeInvariant).swap.IsArrow μ' μt μn e' ε
          ((W.negSource hu (pairSigns_neg_right s' s)).map f))
      (y : (V.formsOfType μs e).toSubmodule) (x : (T.formsOfType μt e').toSubmodule),
        adelicUnitaryGroup.petersson μ' x.val (hf.formLift y).val =
          c * adelicUnitaryGroup.petersson
            ((V.neg (coe_star_mul_self_eq_neg_one hu)).rationalPoints.cutoffMeasure
              (μ.map (adelicUnitaryGroup.negEquiv E s)))
            (hf'.formLift x).val
            (BoundedAutomorphicFunction.negEquiv
              (V.negEquiv_mem_rationalPoints_neg_iff (coe_star_mul_self_eq_neg_one hu)) y.val) := by
  obtain ⟨c, hc, hadj⟩ :=
    W.exists_norm_eq_one_petersson_lift_eq_mul_petersson_swap_lift_neg hu V T h₄ h₇ hθ hθ'
  refine ⟨c, hc, fun a b μ _ _ _ _ μ' _ f hf hf' y x ↦ ?_⟩
  set N := BoundedAutomorphicFunction.negEquiv
    (V.negEquiv_mem_rationalPoints_neg_iff (coe_star_mul_self_eq_neg_one hu))
  -- Read the lift to `V⁻` on `G(s)`, where the formula for functions applies.
  rw [← N.apply_symm_apply (hf'.formLift x).val, petersson_cutoffMeasure_negEquiv,
    BoundedAutomorphicFunction.coe_negEquiv_symm, hf'.coe_formLift, hf.coe_formLift,
    hadj a b _ μ' f (hf.hasRapidDecay y) y.val.continuous.aestronglyMeasurable (hf'.hasRapidDecay x)
      x.val.continuous.aestronglyMeasurable]
  rfl

end TauCeti.WeilData
