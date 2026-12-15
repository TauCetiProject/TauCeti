/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.RationalInvariance
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant.Rational

/-!
# Rational points and the theta kernel of a pair

Let `E` be a CM field with a CM type `Φ` and Weil data `W`, containing a primitive fourth and a
primitive seventh root of unity, `S`, `T` hermitian spaces with adelic frames of signs `s`, `s′`,
`a`, `b` automorphic characters of `U(1)`, and `ω_{a,b}` the Weil representation of
`G(s) × G(s′)` on the space of data of `Hom(S, T)` (`TauCeti.WeilData.pairWeilRep`). Let `θ` be a
bounded form on the space of data invariant under the rational vectors of `Hom(S, T)`, for
instance a theta functional of `Hom(S, T)`.

For rational points `γ ∈ Γ_S` and `γ′ ∈ Γ_T`, the character `a(det γ′) b(det γ)⁻¹` of the pair is
trivial, as determinants of rational points are principal, and `x ↦ γ′ x γ⁻¹` is a rational point
of `Hom(S, T)`. As `θ` is invariant under the rational points of `Hom(S, T)`
(`TauCeti.ReproducingModel.IsLatticeInvariant.apply_dataWeilRep_of_mem_rationalPoints`), this
gives

* `θ(ω_{a,b}(γ g, γ′ h) f) = θ(ω_{a,b}(g, h) f)`, so `(ω_{a,b}, θ)` is a theta kernel of `S` and
  `T` (`TauCeti.FramedHermitianSpace.ThetaKernel`);
* rational points act on the function `x ↦ θ(ϱ(x) f)` attached to `f` by substitution:
  `θ(ϱ(x) ω_{a,b}(γ, γ′) f) = θ(ϱ(γ′⁻¹ x γ) f)`.

## Main definitions

* `TauCeti.WeilData.pairThetaKernel`: the theta kernel `(ω_{a,b}, θ)` of `S` and `T`.

## Main results

* `TauCeti.WeilData.pairCharacter_eq_one_of_mem_rationalPoints`: the character of the pair is
  trivial on rational points.
* `TauCeti.WeilData.pairWeilRep_mul_of_mem_rationalPoints`: `ω_{a,b}(γ g, γ′ h)` is the Weil
  operator of `x ↦ γ′ x γ⁻¹` after `ω_{a,b}(g, h)`.
* `TauCeti.WeilData.apply_pairWeilRep_mul_of_mem_rationalPoints`:
  `θ(ω_{a,b}(γ g, γ′ h) f) = θ(ω_{a,b}(g, h) f)`.
* `TauCeti.WeilData.apply_dataHeisenbergRep_pairWeilRep_of_mem_rationalPoints`:
  `θ(ϱ(x) ω_{a,b}(γ, γ′) f) = θ(ϱ(γ′⁻¹ x γ) f)`.
* `TauCeti.WeilData.pairThetaKernel_omega`, `TauCeti.WeilData.pairThetaKernel_theta`: the
  representation and the form of `pairThetaKernel`.

## Attribution

Ported from `New.pairWeil_of_mem_Gamma` and `New.pairThetaKer` in
`src/Lib/Weil/DualPair/WeilAction.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There `θ` is the theta functional of
`Hom(S, T)`; here it is any bounded form invariant under the rational vectors.
-/

public section
noncomputable section

open NumberField TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E s'}
  (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- The **character of the pair is trivial on rational points**: `a(det γ′) b(det γ)⁻¹ = 1` for
`γ ∈ Γ_S` and `γ′ ∈ Γ_T`, as their determinants are principal ideles. -/
theorem pairCharacter_eq_one_of_mem_rationalPoints {γ : adelicUnitaryGroup E s}
    {γ' : adelicUnitaryGroup E s'} (hγ : γ ∈ S.rationalPoints) (hγ' : γ' ∈ T.rationalPoints) :
    pairCharacter s s' a b (γ, γ') = 1 := by
  rw [pairCharacter_apply,
    mem_normOneAutomorphicCharacters_iff.1 a.property _
      (adelicUnitaryGroup.det_mem_principalSubgroup_of_mem_rationalPoints hγ'),
    mem_normOneAutomorphicCharacters_iff.1 b.property _
      (adelicUnitaryGroup.det_mem_principalSubgroup_of_mem_rationalPoints hγ), inv_one, mul_one]

/-- For rational points `γ ∈ Γ_S` and `γ′ ∈ Γ_T`, `ω_{a,b}(γ g, γ′ h)` is the Weil operator of
`x ↦ γ′ x γ⁻¹` after `ω_{a,b}(g, h)`. -/
theorem pairWeilRep_mul_of_mem_rationalPoints {γ : adelicUnitaryGroup E s}
    {γ' : adelicUnitaryGroup E s'} (hγ : γ ∈ S.rationalPoints) (hγ' : γ' ∈ T.rationalPoints)
    (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s')
    (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ (γ * g, γ' * h) f =
      W.dataWeilRep (pairSigns s' s) h₄ h₇ (adelicUnitaryGroup.onHom E s s' (γ, γ'))
        (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) := by
  rw [← Prod.mk_mul_mk, pairWeilRep_apply, pairWeilRep_apply, map_mul,
    pairCharacter_eq_one_of_mem_rationalPoints a b hγ hγ', one_mul, map_mul, map_mul,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_smul]

variable {a b h₄ h₇} {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)

include hθ in
/-- **Rational points fix the theta kernel**: for a bounded form `θ` invariant under the rational
vectors of `Hom(S, T)` and rational points `γ ∈ Γ_S`, `γ′ ∈ Γ_T`,
`θ(ω_{a,b}(γ g, γ′ h) f) = θ(ω_{a,b}(g, h) f)`. -/
theorem apply_pairWeilRep_mul_of_mem_rationalPoints {γ : adelicUnitaryGroup E s}
    {γ' : adelicUnitaryGroup E s'} (hγ : γ ∈ S.rationalPoints) (hγ' : γ' ∈ T.rationalPoints)
    (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s')
    (f : W.spaceOfData (pairSigns s' s)) :
    θ (W.pairWeilRep s s' a b h₄ h₇ (γ * g, γ' * h) f) =
      θ (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) := by
  rw [pairWeilRep_mul_of_mem_rationalPoints W a b h₄ h₇ hγ hγ',
    hθ.apply_dataWeilRep_of_mem_rationalPoints W h₄ h₇
      (FramedHermitianSpace.onHom_mem_rationalPoints_hom S T hγ hγ')]

include hθ in
/-- **Rational points act by substitution**: for a bounded form `θ` invariant under the rational
vectors of `Hom(S, T)` and rational points `γ ∈ Γ_S`, `γ′ ∈ Γ_T`, the function `x ↦ θ(ϱ(x) f)`
attached to a datum `f` satisfies `θ(ϱ(x) ω_{a,b}(γ, γ′) f) = θ(ϱ(γ′⁻¹ x γ) f)`, where
`γ′⁻¹ x γ` is the action of `(γ, γ′)⁻¹` on `Hom(S, T)`. -/
theorem apply_dataHeisenbergRep_pairWeilRep_of_mem_rationalPoints {γ : adelicUnitaryGroup E s}
    {γ' : adelicUnitaryGroup E s'} (hγ : γ ∈ S.rationalPoints) (hγ' : γ' ∈ T.rationalPoints)
    (x : (n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) (f : W.spaceOfData (pairSigns s' s)) :
    θ (W.dataHeisenbergRep (pairSigns s' s) x (W.pairWeilRep s s' a b h₄ h₇ (γ, γ') f)) =
      θ (W.dataHeisenbergRep (pairSigns s' s)
        ((adelicUnitaryGroup.onHom E s s' (γ, γ'))⁻¹ • x) f) := by
  rw [pairWeilRep_apply, pairCharacter_eq_one_of_mem_rationalPoints a b hγ hγ', Units.val_one,
    one_smul, hθ.apply_dataHeisenbergRep_dataWeilRep_of_mem_rationalPoints W h₄ h₇
      (FramedHermitianSpace.onHom_mem_rationalPoints_hom S T hγ hγ')]

variable (a b h₄ h₇)

/-- The **theta kernel of the pair** `(ω_{a,b}, θ)` of `S` and `T`, for a bounded form `θ` on the
space of data invariant under the rational vectors of `Hom(S, T)`, for instance a theta
functional of `Hom(S, T)`. -/
def pairThetaKernel : FramedHermitianSpace.ThetaKernel S T (W.spaceOfData (pairSigns s' s)) where
  ω := W.pairWeilRep s s' a b h₄ h₇
  θ := θ
  theta_rationalPoints_mul _ hγ _ hγ' g h f :=
    W.apply_pairWeilRep_mul_of_mem_rationalPoints hθ hγ hγ' g h f

/-- The representation of the theta kernel of the pair is `ω_{a,b}`. -/
@[simp]
theorem pairThetaKernel_omega : (W.pairThetaKernel a b h₄ h₇ hθ).ω = W.pairWeilRep s s' a b h₄ h₇ :=
  (rfl)

/-- The linear form of the theta kernel of the pair is `θ`. -/
@[simp]
theorem pairThetaKernel_theta : (W.pairThetaKernel a b h₄ h₇ hθ).θ = θ :=
  (rfl)

end WeilData

end TauCeti
