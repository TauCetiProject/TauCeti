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
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Negation of the source of a pair

Let `E` be a CM field with Weil data `(j, α, υ)`, `s` signs on `ι`, and `u` a unit of the integral
finite adeles `Ô` with `conj u · u = -1` (one exists when `E` contains a primitive fourth and a
primitive seventh root of unity, `NumberField.IsCMField.exists_star_mul_self_eq_neg_one`). The
change of coordinates `x ↦ (x_∞, u⁻¹ x_f)` from the signs `-s` to the signs `s` conjugates the Fock
datum and the finite datum and keeps the vacuum (`TauCeti.WeilData.negSource`), so it transports
data antilinearly, `D f = conj ∘ f ∘ φ`. For a pair, `s` is the sign vector `(i, j) ↦ s′_i s_j` of
`n′ × n` matrices, and `-s` is that of `(i, j) ↦ -s′_i s_j` (`TauCeti.pairSigns_neg_right`).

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

* `TauCeti.WeilData.negSource_realEquiv_apply`, `TauCeti.WeilData.negSource_finEquiv_apply`,
  `TauCeti.WeilData.negSource_equiv_apply`: `φ(x) = (x_∞, u⁻¹ x_f)`.
* `TauCeti.WeilData.negSource_equiv_symm_apply`: `φ⁻¹(y) = (y_∞, u y_f)`.
* `TauCeti.WeilData.negSource_realMap_polyVector`: `D_∞ v_P = v_{conj P}`, where `D_∞` is the
  transport of Fock vectors and `conj P` has the conjugate coefficients.
* `TauCeti.WeilData.pairWeilRep_negSource`:
  `ω_{a⁻¹ υ₁^{|n|}, b⁻¹ υ₁^{|n′|}}(g⁻, h) D(f) = D(ω_{a,b}(g, h) f)`.

## Attribution

Adapted from `New.negSource` and `New.pairWeil_negSource` in
`grh/src/Lib/Weil/DualPair/FiniteAction.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
Copyright 2026 Anthropic, PBC). `negSource_realMap_polyVector` is adapted from the step `h_real` of
`New.map_negSource_modDatum` in `grh/src/Lib/Weil/DualPair/KernelLaws.lean` of the same revision.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti

namespace WeilData

section NegSource

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {u : (integralAdeles (𝓞 E) E)ˣ}
  {ι : Type*} (hu : star u * u = -1)

include hu in
/-- `u⁻¹ z = -conj u · z`, as `conj u · u = -1`. -/
private theorem inv_smul_eq_neg_star_smul (z : ι → 𝔸ᶠ[E]) :
    u⁻¹ • z = -star ((u : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) • z := by
  have h : u⁻¹ = -star u := inv_eq_of_mul_eq_one_left (by rw [neg_mul, hu, neg_neg])
  funext i
  simp only [Pi.smul_apply, Units.smul_def, Subalgebra.smul_def, smul_eq_mul, h,
    Units.val_neg, Units.coe_star, NegMemClass.coe_neg, coe_star_integralAdeles]

include hu in
/-- `(u⁻¹ y)* (u⁻¹ x) = -y* x`. -/
private theorem star_inv_smul_dotProduct_inv_smul [Fintype ι] (x y : ι → 𝔸ᶠ[E]) :
    star (u⁻¹ • y) ⬝ᵥ u⁻¹ • x = -(star y ⬝ᵥ x) := by
  rw [inv_smul_eq_neg_star_smul hu, inv_smul_eq_neg_star_smul hu,
    Matrix.star_smul_dotProduct_smul, star_neg, star_star, neg_mul_neg,
    coe_star_mul_self_eq_neg_one hu, neg_one_mul]

variable {Φ : CMType E} (W : WeilData Φ) [Fintype ι] [DecidableEq ι] {s t : ι → ℤˣ}
  [DecidableEq (InfinitePlace E)]

include hu in
/-- **Negation of the source**: for a unit `u` of `Ô` with `conj u · u = -1` and signs `t = -s`,
the change of coordinates `x ↦ (x_∞, u⁻¹ x_f)` from the signs `t` to the signs `s`, with twist
complex conjugation. It conjugates the Fock datum, since negating the signs conjugates it, and the
finite datum, since `(u⁻¹ y)* (u⁻¹ x) = -y* x`, and it keeps the vacuum. -/
def negSource (ht : t = -s) : W.CoordChange t s (starRingEnd ℂ) where
  realEquiv := ContinuousAddEquiv.refl _
  finEquiv := (ContinuousLinearEquiv.smulLeft (R₁ := ℤ) u⁻¹).toContinuousAddEquiv
  map_heisenbergDatum_realEquiv x y := by
    subst ht
    rw [ContinuousAddEquiv.refl_apply, ContinuousAddEquiv.refl_apply, Fock.conj_heisenbergDatum,
      Fock.blockSign_neg]
  gaussian_realEquiv x := by rw [ContinuousAddEquiv.refl_apply]
  map_finiteDatum_finEquiv x y := by
    rw [ContinuousLinearEquiv.toContinuousAddEquiv_coe, ContinuousLinearEquiv.smulLeft_apply_apply,
      ContinuousLinearEquiv.smulLeft_apply_apply, finiteDatum_apply, finiteDatum_apply,
      star_inv_smul_dotProduct_inv_smul hu, mul_neg, AddChar.map_neg_eq_inv,
      Circle.coe_inv_eq_conj, Complex.conj_conj]
  finiteVacuum_finEquiv :=
    W.finiteVacuum_apply_eq_of_star_dotProduct_eq_neg _
      (fun x ↦ star_inv_smul_dotProduct_inv_smul hu x x)
      (fun x ↦ (u⁻¹).smul_mem_piIntegralAdeles_iff x)

variable (ht : t = -s)

/-- The negation of the source is the identity on the real coordinates. -/
@[simp]
theorem negSource_realEquiv_apply (y : InfinitePlace E × ι → ℂ) :
    (W.negSource hu ht).realEquiv y = y :=
  ContinuousAddEquiv.refl_apply _ y

/-- The negation of the source multiplies the finite coordinates by `u⁻¹`. -/
@[simp]
theorem negSource_finEquiv_apply (z : ι → 𝔸ᶠ[E]) : (W.negSource hu ht).finEquiv z = u⁻¹ • z :=
  ContinuousLinearEquiv.smulLeft_apply_apply (R₁ := ℤ) u⁻¹ z

/-- The isomorphism of the negation of the source is `φ(x) = (x_∞, u⁻¹ x_f)`. -/
@[simp]
theorem negSource_equiv_apply (x : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    (W.negSource hu ht).equiv x = (x.1, u⁻¹ • x.2) := by
  obtain ⟨⟨y, z⟩, rfl⟩ := W.coordEquiv.surjective x
  rw [CoordChange.equiv_coordEquiv]
  simp only [negSource_realEquiv_apply, negSource_finEquiv_apply, coordEquiv_apply, finCoord_apply,
    smul_comm u⁻¹ W.α]

/-- The inverse of the isomorphism of the negation of the source is `φ⁻¹(y) = (y_∞, u y_f)`. -/
@[simp]
theorem negSource_equiv_symm_apply (y : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    (W.negSource hu ht).equiv.symm y = (y.1, u • y.2) := by
  rw [ContinuousAddEquiv.symm_apply_eq, negSource_equiv_apply, inv_smul_smul]

/-- The real part of the negation of the source carries the polynomial vector `v_P` of the signs
`s` to the polynomial vector `v_{conj P}` of the signs `t = -s`, where `conj P` has the conjugate
coefficients. -/
@[simp]
theorem negSource_realMap_polyVector (P : MvPolynomial (InfinitePlace E × ι) ℂ) :
    (W.negSource hu ht).realMap (Fock.polyVector _ P) =
      Fock.polyVector _ (MvPolynomial.map (starRingEnd ℂ) P) := by
  refine ReproducingModel.ext fun y ↦ ?_
  rw [CoordChange.realMap_apply, negSource_realEquiv_apply, Fock.conj_polyVector_apply, ht,
    Fock.blockSign_neg]

end NegSource

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {u : (integralAdeles (𝓞 E) E)ˣ}
  {Φ : CMType E} (W : WeilData Φ) {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} [DecidableEq (InfinitePlace E)]
  (hu : star u * u = -1)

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
        (adelicUnitaryGroup.negEquiv E s g, h)
          ((W.negSource hu (pairSigns_neg_right s' s)).map f) =
      (W.negSource hu (pairSigns_neg_right s' s)).map
        (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) := by
  -- `x ↦ h x g⁻¹` has the same matrices for `g` and `g⁻`.
  have hg : (adelicUnitaryGroup.onHom E s s' (g, h) :
      GL (n' × n) (InfiniteAdeleRing E) × GL (n' × n) 𝔸ᶠ[E]) =
        adelicUnitaryGroup.onHom E (-s) s' (adelicUnitaryGroup.negEquiv E s g, h) := by
    rw [adelicUnitaryGroup.coe_onHom, adelicUnitaryGroup.coe_onHom,
      adelicUnitaryGroup.coe_negEquiv]
  -- The scalar map `φ` commutes with `x ↦ h x g⁻¹`, and the multipliers differ by `υ(det)`.
  have hω := CoordChange.map_dataWeilRep W h₄ h₇ (W.negSource hu (pairSigns_neg_right s' s))
    (fun x ↦ by
      rw [negSource_equiv_apply, negSource_equiv_apply, adelicUnitaryGroup.smul_eq_mulVec,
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
    have h_pc : pairCharacter (-s) s' a b (adelicUnitaryGroup.negEquiv E s g, h) =
        pairCharacter s s' a b (g, h) := by
      simp only [pairCharacter_apply, adelicUnitaryGroup.det_negEquiv]
    rw [coe_pairCharacter_inv_mul_pow, h_pc, Complex.inv_eq_conj (norm_pairCharacter a b _)]
  rw [pairWeilRep_apply, pairWeilRep_apply, map_smulₛₗ, hω, smul_smul, h_char]

end WeilData

end TauCeti
