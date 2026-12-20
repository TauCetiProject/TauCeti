/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Multiplier.Neg
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVacuum.Haar
public import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Negation of the source of a pair

Let `E` be a CM field with Weil data `(j, α, υ)`, `s`, `s′` signs on `n`, `n′`, and `u` a unit of
the integral finite adeles `Ô` with `conj u · u = -1` (one exists when `E` contains a primitive
fourth and a primitive seventh root of unity, `TauCeti.exists_star_mul_self_eq_neg_one`). The
change of coordinates `x ↦ (x_∞, u⁻¹ x_f)` from `n′ × n` matrices of the signs
`(i, j) ↦ -s′_i s_j` to those of the signs `(i, j) ↦ s′_i s_j` conjugates the Fock datum and the
finite datum and keeps the vacuum (`TauCeti.WeilData.negSource`), so it transports data
antilinearly, `D f = conj ∘ f ∘ φ`.

The transport intertwines the Weil representations of the pairs `G(s) × G(s′)` and
`G(-s) × G(s′)`: with `g⁻ ∈ G(-s)` the element with the matrices of `g`
(`TauCeti.adelicUnitaryGroup.negEquiv`) and `υ₁` the restriction of `υ` to the norm-one ideles,
`ω_{a⁻¹ υ₁^{|n|}, b⁻¹ υ₁^{|n′|}}(g⁻, h) D(f) = D(ω_{a,b}(g, h) f)`. The scalar map `φ` commutes
with `x ↦ h x g⁻¹`, the multipliers of `k = onHom (g, h)` and `k⁻ = onHom (g⁻, h)` are related by
`conj Δ(k) = υ(det k⁻) Δ(k⁻)` (`TauCeti.WeilData.conj_weilMultiplier_of_eq_neg`), and
`det k⁻ = (det h)^{|n|} (det g)^{-|n′|}` (`TauCeti.adelicUnitaryGroup.det_onHom`) turns the factor
`υ(det k⁻)` into the powers of `υ₁` in the characters.

## Main definitions

* `TauCeti.WeilData.negSource`: the change of coordinates `x ↦ (x_∞, u⁻¹ x_f)`, with twist complex
  conjugation.

## Main results

* `TauCeti.WeilData.negSource_equiv`: `φ(x) = (x_∞, u⁻¹ x_f)`.
* `TauCeti.WeilData.pairWeilRep_negSource`:
  `ω_{a⁻¹ υ₁^{|n|}, b⁻¹ υ₁^{|n′|}}(g⁻, h) D(f) = D(ω_{a,b}(g, h) f)`.

## Attribution

Adapted from `New.negSource` and `New.pairWeil_negSource` in
`grh/src/Lib/Weil/DualPair/FiniteAction.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {u : (integralAdeles (𝓞 E) E)ˣ}
  {ι : Type*}

section InvMul

variable (hu : star u * u = -1)

variable (u) in
/-- The multiplication `z ↦ u⁻¹ z` of finite adelic vectors by the inverse of the unit `u` of
`Ô`. -/
private def invMul : (ι → 𝔸ᶠ[E]) ≃ₜ+ (ι → 𝔸ᶠ[E]) :=
  ContinuousAddEquiv.mulLeft
    (MulEquiv.piUnits.symm fun _ ↦ Units.map (integralAdeles (𝓞 E) E).subtype.toMonoidHom u⁻¹)

omit [IsCMField E] in
/-- `invMul u` is the action of `u⁻¹`. -/
private theorem invMul_apply (z : ι → 𝔸ᶠ[E]) : invMul u z = u⁻¹ • z := by
  funext i
  simp only [invMul, ContinuousAddEquiv.mulLeft_apply, Pi.mul_apply, Pi.smul_apply,
    MulEquiv.val_piUnits_symm_apply, Units.coe_map, Units.smul_def, Subalgebra.smul_def,
    smul_eq_mul]
  exact congrArg (· * z i) (Subalgebra.val_apply _ _)

include hu in
/-- `u⁻¹ z = -conj u · z`, as `conj u · u = -1`. -/
private theorem invMul_apply_eq_neg_star_smul (z : ι → 𝔸ᶠ[E]) :
    invMul u z = -star ((u : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) • z := by
  have h : u⁻¹ = -star u := inv_eq_of_mul_eq_one_left (by rw [neg_mul, hu, neg_neg])
  funext i
  simp only [invMul_apply, Pi.smul_apply, Units.smul_def, Subalgebra.smul_def, smul_eq_mul, h,
    Units.val_neg, Units.coe_star, NegMemClass.coe_neg, coe_star_integralAdeles]

include hu in
/-- `(u⁻¹ y)* (u⁻¹ x) = -y* x`. -/
private theorem star_invMul_dotProduct_invMul [Fintype ι] (x y : ι → 𝔸ᶠ[E]) :
    star (invMul u y) ⬝ᵥ invMul u x = -(star y ⬝ᵥ x) := by
  rw [invMul_apply_eq_neg_star_smul hu, invMul_apply_eq_neg_star_smul hu,
    Matrix.star_smul_dotProduct_smul, star_neg, star_star, neg_mul_neg,
    coe_star_mul_self_eq_neg_one hu, neg_one_mul]

end InvMul

variable {Φ : CMType E} (W : WeilData Φ) {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} [DecidableEq (InfinitePlace E)]
  (hu : star u * u = -1)

variable (s s')

include hu in
/-- **Negation of the source**: for a unit `u` of `Ô` with `conj u · u = -1`, the change of
coordinates `x ↦ (x_∞, u⁻¹ x_f)` from `n′ × n` matrices of the signs `(i, j) ↦ -s′_i s_j` to those
of the signs `(i, j) ↦ s′_i s_j`, with twist complex conjugation. It conjugates the Fock datum,
since negating the signs conjugates it, and the finite datum, since `(u⁻¹ y)* (u⁻¹ x) = -y* x`, and
it keeps the vacuum. -/
def negSource : W.CoordChange (pairSigns s' (-s)) (pairSigns s' s) (starRingEnd ℂ) where
  realEquiv := ContinuousAddEquiv.refl _
  finEquiv := invMul u
  map_heisenbergDatum_realEquiv x y := by
    rw [ContinuousAddEquiv.refl_apply, ContinuousAddEquiv.refl_apply, Fock.conj_heisenbergDatum,
      pairSigns_neg_right, Fock.blockSign_neg]
  gaussian_realEquiv x := by rw [ContinuousAddEquiv.refl_apply]
  map_finiteDatum_finEquiv x y := by
    rw [finiteDatum_apply, finiteDatum_apply, star_invMul_dotProduct_invMul hu, mul_neg,
      AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.conj_conj]
  finiteVacuum_finEquiv :=
    W.finiteVacuum_apply_eq_of_star_dotProduct_eq_neg _
      (fun x ↦ star_invMul_dotProduct_invMul hu x x)
      (fun x ↦ by rw [invMul_apply]; exact units_smul_mem_piIntegralAdeles_iff u⁻¹ x)

variable {s s'}

/-- The isomorphism of the negation of the source is `φ(x) = (x_∞, u⁻¹ x_f)`. -/
theorem negSource_equiv (x : (n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) :
    (W.negSource s s' hu).equiv x = (x.1, u⁻¹ • x.2) := by
  obtain ⟨⟨y, z⟩, rfl⟩ := W.coordEquiv.surjective x
  rw [CoordChange.equiv_coordEquiv]
  simp only [negSource, invMul_apply, ContinuousAddEquiv.refl_apply, coordEquiv_apply,
    finCoord_apply, smul_comm u⁻¹ W.α]

variable (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **The pair representation under negation of the source**: for `g ∈ G(s)` and `g⁻ ∈ G(-s)` with
the matrices of `g`, the antilinear transport `D` along `x ↦ (x_∞, u⁻¹ x_f)` carries `ω_{a,b}(g, h)`
to `ω_{a⁻¹ υ₁^{|n|}, b⁻¹ υ₁^{|n′|}}(g⁻, h)`, where `υ₁` is the restriction of the splitting
character `υ` to the norm-one ideles:
`ω_{a⁻¹ υ₁^{|n|}, b⁻¹ υ₁^{|n′|}}(g⁻, h) D(f) = D(ω_{a,b}(g, h) f)`. -/
theorem pairWeilRep_negSource (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s')
    (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep (-s) s' (a⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n)
        (b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n') h₄ h₇
        (adelicUnitaryGroup.negEquiv E s g, h) ((W.negSource s s' hu).map f) =
      (W.negSource s s' hu).map (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) := by
  -- `x ↦ h x g⁻¹` has the same matrices for `g` and `g⁻`.
  have hg : (adelicUnitaryGroup.onHom E s s' (g, h) :
      GL (n' × n) (InfiniteAdeleRing E) × GL (n' × n) 𝔸ᶠ[E]) =
        adelicUnitaryGroup.onHom E (-s) s' (adelicUnitaryGroup.negEquiv E s g, h) := by
    rw [adelicUnitaryGroup.coe_onHom, adelicUnitaryGroup.coe_onHom,
      adelicUnitaryGroup.coe_negEquiv]
  -- The scalar map `φ` commutes with `x ↦ h x g⁻¹`, and the multipliers differ by `υ(det)`.
  have hω := CoordChange.map_dataWeilRep W h₄ h₇ (W.negSource s s' hu)
    (fun x ↦ by
      rw [negSource_equiv, negSource_equiv, adelicUnitaryGroup.smul_eq_mulVec,
        adelicUnitaryGroup.smul_eq_mulVec]
      simp only [hg, mulVec_smul])
    (W.conj_weilMultiplier_of_eq_neg (by rw [pairSigns_neg_right, neg_neg]) hg) f
  -- `det(x ↦ h x g⁻¹) = (det h)^{|n|} (det g)^{-|n′|}`, and conjugation inverts the values of `a`
  -- and `b`, which have modulus one.
  have h_char : (pairCharacter (-s) s' (a⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n)
      (b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n')
        (adelicUnitaryGroup.negEquiv E s g, h) : ℂ) =
      conj (pairCharacter s s' a b (g, h) : ℂ) * (W.υ (adelicUnitaryGroup.det E (pairSigns s' (-s))
        (adelicUnitaryGroup.onHom E (-s) s' (adelicUnitaryGroup.negEquiv E s g, h)) :
          IdeleGroup (𝓞 E) E) : ℂ) := by
    simp only [pairCharacter_apply, adelicUnitaryGroup.det_onHom,
      adelicUnitaryGroup.det_negEquiv, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv,
      map_inv₀, conj_val_apply_normOneAutomorphicCharacters, Subgroup.coe_mul,
      InvMemClass.coe_inv, SubgroupClass.coe_pow, _root_.mul_apply, _root_.inv_apply,
      _root_.pow_apply, normOneAutomorphicRestriction_apply, QuotientGroup.mk_mul,
      QuotientGroup.mk_pow, QuotientGroup.mk_inv, map_pow, Units.val_pow_eq_pow_val]
    ring
  rw [pairWeilRep_apply, pairWeilRep_apply, map_smulₛₗ, hω, smul_smul, h_char]

end WeilData

end TauCeti
