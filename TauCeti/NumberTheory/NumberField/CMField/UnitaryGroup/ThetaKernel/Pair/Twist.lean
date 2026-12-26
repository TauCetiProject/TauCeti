/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Integral
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic

/-!
# Theta integrals of a pair for twisted characters

Let `S` and `T` be hermitian spaces over a CM field with adelic unitary groups `G(s)` and `G(s′)`.
The theta kernel of the pair with automorphic characters `a`, `b` of `U(1)` contains the factor
`a(det h) b(det g)⁻¹` at `(g, h) ∈ G(s) × G(s′)`. So in the theta integral over `h`, a function of
`g`, a twist of `b` by `μ` is the factor `μ(det g)⁻¹`, and in the theta integral over `g`, a
function of `h`, a twist of `a` by `μ` is the factor `μ(det h)`.

Now let `T` and `V` be two hermitian spaces that both form a pair with `S`, and compare the theta
integral over `G(s′)` for the pair `(S, T)` with characters `(γ, α)` and the theta integral over
`G(t)` for the pair `(V, S)` with characters `(α′, γ′)`. Both are functions on `G(s)`. An identity
`I = c I′` between them depends on `α` and `α′` only through the product `α α′`
(`TauCeti.WeilData.thetaIntegral_pairThetaKernel_eq_smul_iff_of_mul_eq`).

## Main results

* `TauCeti.WeilData.thetaIntegral_pairThetaKernel_twist_right`: the theta integral over `G(s′)` for
  the characters `a`, `b μ` is `μ(det g)⁻¹` times the one for `a`, `b`.
* `TauCeti.WeilData.thetaIntegral_swap_pairThetaKernel_twist_left`: the theta integral over `G(s)`
  for the characters `a μ`, `b` is `μ(det h)` times the one for `a`, `b`.
* `TauCeti.WeilData.mul_thetaIntegral_pairThetaKernel_eq_mul_iff_of_mul_eq`: an identity
  `c I(g) = c′ I′(g)` between theta integrals over two spaces, at one point `g`, is the same for
  all characters with the same product.
* `TauCeti.WeilData.thetaIntegral_pairThetaKernel_eq_smul_iff_of_mul_eq`: an identity between
  theta integrals over two spaces is the same for all characters with the same product.

## References

Adapted from `New.Exchange.thetaIntegral_eq_inv_mul` and from the last step of
`New.Exchange.exchange_identity` in `src/New/Determinant/Exchange/TheoremForPartners.lean` of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There one side has the characters `γ`, `1` and
the other `γ`, `γ`; here any two pairs of characters with the same product are compared.
-/

public section

open MeasureTheory NumberField TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.WeilData

open ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E s'}
  (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)

/-- **Twisting the character of the first group.** The theta integral over `G(s′)` for the
characters `a`, `b μ` is, at `g ∈ G(s)`, `μ(det g)⁻¹` times the theta integral for `a`, `b`. -/
theorem thetaIntegral_pairThetaKernel_twist_right [MeasurableSpace (adelicUnitaryGroup E s')]
    (ν : Measure (adelicUnitaryGroup E s')) (μ : normOneAutomorphicCharacters E)
    (f : W.spaceOfData (pairSigns s' s)) (g : adelicUnitaryGroup E s) :
    (W.pairThetaKernel a (b * μ) h₄ h₇ hθ).thetaIntegral ν f g =
      ((μ.val (adelicUnitaryGroup.det E s g))⁻¹ : ℂˣ) *
        (W.pairThetaKernel a b h₄ h₇ hθ).thetaIntegral ν f g := by
  rw [FramedHermitianSpace.ThetaKernel.thetaIntegral_def,
    FramedHermitianSpace.ThetaKernel.thetaIntegral_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  simpa using congrArg θ (W.pairWeilRep_twist a b h₄ h₇ 1 μ (g, h) f)

/-- **Twisting the character of the second group.** The theta integral over `G(s)` for the
characters `a μ`, `b` is, at `h ∈ G(s′)`, `μ(det h)` times the theta integral for `a`, `b`. -/
theorem thetaIntegral_swap_pairThetaKernel_twist_left [MeasurableSpace (adelicUnitaryGroup E s)]
    (ν : Measure (adelicUnitaryGroup E s)) (μ : normOneAutomorphicCharacters E)
    (f : W.spaceOfData (pairSigns s' s)) (h : adelicUnitaryGroup E s') :
    (W.pairThetaKernel (a * μ) b h₄ h₇ hθ).swap.thetaIntegral ν f h =
      (μ.val (adelicUnitaryGroup.det E s' h) : ℂ) *
        (W.pairThetaKernel a b h₄ h₇ hθ).swap.thetaIntegral ν f h := by
  rw [FramedHermitianSpace.ThetaKernel.thetaIntegral_def,
    FramedHermitianSpace.ThetaKernel.thetaIntegral_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  simpa using congrArg θ (W.pairWeilRep_twist a b h₄ h₇ μ 1 (g, h) f)

variable {m : Type*} [Fintype m] [DecidableEq m] {t : m → ℤˣ} {V : FramedHermitianSpace E t}
  {θ' : W.spaceOfData (pairSigns s t) →L[ℂ] ℂ}
  (hθ' : IsLatticeInvariant (V.hom S).rationalVectors θ')

/-- **An identity of theta integrals at a point depends only on the product of the characters.**
Let `T` and `V` be hermitian spaces that both form a pair with `S`, and let `α α′ = β β′`. At a
point `g` of the group of `S`, `c` times the theta integral over `T` for the pair `(S, T)` with
characters `γ`, `α` equals `c′` times the theta integral over `V` for the pair `(V, S)` with
characters `α′`, `γ′` exactly when the same holds with `β`, `β′` in place of `α`, `α′`: both sides
change by the same factor `(α β⁻¹)(det g)⁻¹`. -/
theorem mul_thetaIntegral_pairThetaKernel_eq_mul_iff_of_mul_eq
    [MeasurableSpace (adelicUnitaryGroup E s')] (ν : Measure (adelicUnitaryGroup E s'))
    [MeasurableSpace (adelicUnitaryGroup E t)] (ν' : Measure (adelicUnitaryGroup E t))
    {γ γ' α α' β β' : normOneAutomorphicCharacters E} (hαβ : α * α' = β * β')
    (f : W.spaceOfData (pairSigns s' s)) (f' : W.spaceOfData (pairSigns s t)) (c c' : ℂ)
    (g : adelicUnitaryGroup E s) :
    c * (W.pairThetaKernel γ α h₄ h₇ hθ).thetaIntegral ν f g =
        c' * (W.pairThetaKernel α' γ' h₄ h₇ hθ').swap.thetaIntegral ν' f' g ↔
      c * (W.pairThetaKernel γ β h₄ h₇ hθ).thetaIntegral ν f g =
        c' * (W.pairThetaKernel β' γ' h₄ h₇ hθ').swap.thetaIntegral ν' f' g := by
  obtain ⟨δ, rfl⟩ : ∃ δ, α = β * δ := ⟨β⁻¹ * α, (mul_inv_cancel_left β α).symm⟩
  obtain rfl : α' = β' * δ⁻¹ := by
    rw [mul_assoc, mul_right_inj] at hαβ
    rw [← hαβ, mul_inv_cancel_comm]
  rw [thetaIntegral_pairThetaKernel_twist_right, thetaIntegral_swap_pairThetaKernel_twist_left]
  -- both sides have the factor `δ(det g)⁻¹`
  rw [Subgroup.coe_inv, inv_apply, mul_left_comm c, mul_left_comm c',
    mul_right_inj' (Units.ne_zero _)]

/-- **An identity of theta integrals depends only on the product of the characters.** Let `T` and
`V` be hermitian spaces that both form a pair with `S`, and let `α α′ = β β′`. The theta integral
over `T` for the pair `(S, T)` with characters `γ`, `α` is `c` times the theta integral over `V`
for the pair `(V, S)` with characters `α′`, `γ′`, as functions on the group of `S`, exactly when
the same holds with `β`, `β′` in place of `α`, `α′`. -/
theorem thetaIntegral_pairThetaKernel_eq_smul_iff_of_mul_eq
    [MeasurableSpace (adelicUnitaryGroup E s')] (ν : Measure (adelicUnitaryGroup E s'))
    [MeasurableSpace (adelicUnitaryGroup E t)] (ν' : Measure (adelicUnitaryGroup E t))
    {γ γ' α α' β β' : normOneAutomorphicCharacters E} (hαβ : α * α' = β * β')
    (f : W.spaceOfData (pairSigns s' s)) (f' : W.spaceOfData (pairSigns s t)) (c : ℂ) :
    (W.pairThetaKernel γ α h₄ h₇ hθ).thetaIntegral ν f =
        c • (W.pairThetaKernel α' γ' h₄ h₇ hθ').swap.thetaIntegral ν' f' ↔
      (W.pairThetaKernel γ β h₄ h₇ hθ).thetaIntegral ν f =
        c • (W.pairThetaKernel β' γ' h₄ h₇ hθ').swap.thetaIntegral ν' f' := by
  simp only [funext_iff, Pi.smul_apply, smul_eq_mul]
  exact forall_congr' fun g ↦ by
    simpa only [one_mul] using
      W.mul_thetaIntegral_pairThetaKernel_eq_mul_iff_of_mul_eq h₄ h₇ hθ hθ' ν ν' hαβ f f' 1 c g

end TauCeti.WeilData
