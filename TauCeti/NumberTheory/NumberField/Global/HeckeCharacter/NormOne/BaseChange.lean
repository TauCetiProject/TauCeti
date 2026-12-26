/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Invariance
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Descent

/-!
# Base change from the CM norm-one torus

Let `E` be a CM field with maximal real subfield `E⁺`. A Hecke character `ξ` of `E` is a base
change `y ↦ ν(y / conj y)` of an automorphic character `ν` of the norm-one torus `U(1)` of `E / E⁺`
exactly when `ξ` is trivial on the ideles fixed by conjugation. The character descends along the
division map `ideleDivConj`, which is a quotient map (`isQuotientMap_ideleDivConj`); the
descended character kills the principal norm-one ideles by Hilbert's Theorem 90
(`exists_ideleDivConj_unitEmbedding_eq`).

Automorphic characters of `U(1)` are unitary: writing a norm-one idele as `y / conj y`, the base
change takes the values `ν(x)` at `y` and `ν(x)⁻¹` at `conj y`, which have the same module since
`y` and `conj y` have the same idele norm.

## Main definitions

* `TauCeti.GlobalNumberFields.HeckeCharacter.normOneAutomorphicCharacters`: the subgroup of
  continuous characters of the norm-one ideles trivial on the principal ones.
* `TauCeti.GlobalNumberFields.HeckeCharacter.circleNormOneAutomorphicCharacter`: a circle-valued
  character of `U(1)` trivial on the principal ideles, as an automorphic character of `U(1)`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.ofNormOneHom`: `ofNormOne` as an injective
  homomorphism from that subgroup to the Hecke characters.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.exists_ofNormOne_eq_iff`: a Hecke character is a
  base change from `U(1)` iff it is trivial on the ideles fixed by conjugation.
* `TauCeti.GlobalNumberFields.HeckeCharacter.mem_range_ofNormOneHom_iff`: the same for the bundled
  map `ofNormOneHom`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.norm_val_apply_normOneAutomorphicCharacters`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.conj_val_apply_normOneAutomorphicCharacters`:
  automorphic characters of `U(1)` are unitary, so conjugation inverts their values.
* `TauCeti.GlobalNumberFields.HeckeCharacter.circleNormOneAutomorphicCharacter_mul`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.circleNormOneAutomorphicCharacter_inv`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.circleNormOneAutomorphicCharacter_pow`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.circleNormOneAutomorphicCharacter_zpow`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.circleNormOneAutomorphicCharacter_one`:
  `circleNormOneAutomorphicCharacter` is a homomorphism.
* `TauCeti.GlobalNumberFields.HeckeCharacter.shift_ofNormOne`: the base change of an automorphic
  character of `U(1)` is unitary (`shift = 0`).
* `TauCeti.GlobalNumberFields.HeckeCharacter.ofNormOneHom_mul_cpow_one_sub_mul_tsum_eq_of_poisson`:
  under Poisson's formula `|x| ∑_{ξ ∈ Eˣ} F(ξ x) = ∑_{ξ ∈ Eˣ} G(ξ (conj x)⁻¹)`, the integrand
  `ν_E(x) |x|^(1 - s) ∑_{ξ ∈ Eˣ} F(ξ x)` of Tate's integral is that of `G` at `s` and `(conj x)⁻¹`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `grh/src/Lib/ClassField/HeckeCharacter/SplittingCharacters.lean`:
`New.HeckeChar.exists_baseChange_eq` and `New.HeckeChar.exists_baseChange_iff`. The unitarity of
automorphic characters of `U(1)`, built into the circle-valued characters of
`src/Lib/Weil/DualPair/Defs.lean` in the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0),
is proved here for `ℂˣ`-valued characters. `circleNormOneAutomorphicCharacter` reads such a
circle-valued character as a `ℂˣ`-valued one, as `New.Exchange.finTateIntegrand` does in
`src/Lib/SiegelWeil/Tower/FiniteTateIntegral.lean` of the same repository and commit.
`ofNormOneHom_mul_cpow_one_sub_mul_tsum_eq_of_poisson` is adapted from the computation in
`New.Exchange.zetaIntegrand_eq_tsum` in `src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of the
same repository and commit.

## References

* M. Harris, S. S. Kudla and W. J. Sweet, *Theta dichotomy for unitary groups*, J. Amer. Math. Soc.
  9 (1996), §1.
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped AdeleGaloisAction

namespace TauCeti.GlobalNumberFields

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

namespace HeckeCharacter

variable (E) in
/-- The automorphic characters of the CM norm-one torus `U(1)`: continuous characters of the
norm-one ideles that are trivial on the principal norm-one ideles. -/
def normOneAutomorphicCharacters :
    Subgroup (normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ) where
  carrier := {ν | ∀ x : normOneIdeles (maximalRealSubfield E) E,
    x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1}
  mul_mem' {ν ν'} hν hν' x hx := by
    rw [mul_apply, hν x hx, hν' x hx, mul_one]
  one_mem' _ _ := rfl
  inv_mem' {ν} hν x hx := by simp [hν x hx]

omit [IsCMField E] in
/-- Membership in the automorphic characters of `U(1)` is triviality on principal ideles. -/
@[simp] theorem mem_normOneAutomorphicCharacters_iff
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ} :
    ν ∈ normOneAutomorphicCharacters E ↔ ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1 :=
  Iff.rfl

/-- A circle-valued character of the norm-one ideles that is trivial on the principal norm-one
ideles, read as an automorphic character of `U(1)` with values in `ℂˣ`. -/
def circleNormOneAutomorphicCharacter (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle)
    (hν : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1) :
    normOneAutomorphicCharacters E :=
  ⟨{ toMonoidHom := Circle.toUnits.comp ν.toMonoidHom
     continuous_toFun := Circle.continuous_toUnits.comp ν.continuous },
    mem_normOneAutomorphicCharacters_iff.2 fun x hx ↦ by simp [hν x hx]⟩

omit [IsCMField E] in
/-- The automorphic character `circleNormOneAutomorphicCharacter ν hν` takes the values of `ν`,
read as units of `ℂ`. -/
@[simp]
theorem circleNormOneAutomorphicCharacter_apply
    (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle) (hν)
    (x : normOneIdeles (maximalRealSubfield E) E) :
    (circleNormOneAutomorphicCharacter ν hν).val x = Circle.toUnits (ν x) :=
  (rfl)

omit [IsCMField E] in
/-- The automorphic character `circleNormOneAutomorphicCharacter ν hν` takes the values of `ν`. -/
theorem coe_circleNormOneAutomorphicCharacter_apply
    (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle) (hν)
    (x : normOneIdeles (maximalRealSubfield E) E) :
    ((circleNormOneAutomorphicCharacter ν hν).val x : ℂ) = ν x := by
  rw [circleNormOneAutomorphicCharacter_apply, Circle.toUnits_apply, Units.val_mk0]

omit [IsCMField E] in
/-- `circleNormOneAutomorphicCharacter` is multiplicative. -/
theorem circleNormOneAutomorphicCharacter_mul
    {ν ν' : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}
    (hν : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    (hν' : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν' x = 1)
    (hνν' : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → (ν * ν') x = 1) :
    circleNormOneAutomorphicCharacter (ν * ν') hνν' =
      circleNormOneAutomorphicCharacter ν hν * circleNormOneAutomorphicCharacter ν' hν' :=
  Subtype.ext <| ContinuousMonoidHom.ext fun x ↦ Units.ext <| by
    simp

omit [IsCMField E] in
/-- `circleNormOneAutomorphicCharacter` commutes with inverses. -/
theorem circleNormOneAutomorphicCharacter_inv
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}
    (hν : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    (hν' : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν⁻¹ x = 1) :
    circleNormOneAutomorphicCharacter ν⁻¹ hν' = (circleNormOneAutomorphicCharacter ν hν)⁻¹ :=
  Subtype.ext <| ContinuousMonoidHom.ext fun x ↦ Units.ext <| by
    simp

omit [IsCMField E] in
/-- `circleNormOneAutomorphicCharacter` commutes with powers. -/
theorem circleNormOneAutomorphicCharacter_pow
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}
    (hν : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1) (k : ℕ)
    (hν' : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → (ν ^ k) x = 1) :
    circleNormOneAutomorphicCharacter (ν ^ k) hν' = circleNormOneAutomorphicCharacter ν hν ^ k :=
  Subtype.ext <| ContinuousMonoidHom.ext fun x ↦ Units.ext <| by
    simp

omit [IsCMField E] in
/-- `circleNormOneAutomorphicCharacter` commutes with integer powers. -/
theorem circleNormOneAutomorphicCharacter_zpow
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}
    (hν : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1) (k : ℤ)
    (hν' : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → (ν ^ k) x = 1) :
    circleNormOneAutomorphicCharacter (ν ^ k) hν' = circleNormOneAutomorphicCharacter ν hν ^ k :=
  Subtype.ext <| ContinuousMonoidHom.ext fun x ↦ Units.ext <| by
    simp

omit [IsCMField E] in
/-- `circleNormOneAutomorphicCharacter` sends the trivial character to the trivial character. -/
@[simp]
theorem circleNormOneAutomorphicCharacter_one
    (h : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
        (1 : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle) x = 1) :
    circleNormOneAutomorphicCharacter 1 h = 1 :=
  Subtype.ext <| ContinuousMonoidHom.ext fun x ↦ Units.ext <| by
    simp

/-- Base change from `U(1)`, `ν ↦ ν(· / conj ·)`, as a homomorphism from the automorphic
characters of the norm-one torus to the Hecke characters. -/
def ofNormOneHom : normOneAutomorphicCharacters E →* HeckeCharacter E where
  toFun ν := ofNormOne ν.val (mem_normOneAutomorphicCharacters_iff.mp ν.property)
  map_one' := ContinuousMonoidHom.ext fun c ↦ QuotientGroup.induction_on c fun x ↦ by simp
  map_mul' ν ν' := ContinuousMonoidHom.ext fun c ↦ QuotientGroup.induction_on c fun x ↦ by simp

/-- `ofNormOneHom ν` is `ofNormOne` of the underlying character of `ν`. -/
theorem ofNormOneHom_apply (ν : normOneAutomorphicCharacters E) :
    ofNormOneHom ν = ofNormOne ν.val (mem_normOneAutomorphicCharacters_iff.mp ν.property) :=
  (rfl)

/-- On an idele representative, `ofNormOneHom ν` evaluates `ν` at the quotient by the
conjugate. -/
@[simp] theorem ofNormOneHom_apply_mk (ν : normOneAutomorphicCharacters E)
    (x : IdeleGroup (𝓞 E) E) :
    ofNormOneHom ν (QuotientGroup.mk x) = ν.val (ideleDivConj x) :=
  ofNormOne_apply_mk _ _ x

/-- Base change from `U(1)` is injective, since `ideleDivConj` is onto the norm-one ideles. -/
theorem ofNormOneHom_injective : Function.Injective (ofNormOneHom (E := E)) := by
  intro ν ν' h
  refine Subtype.ext (injective_comp_ideleDivConj (ContinuousMonoidHom.ext fun x ↦ ?_))
  simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply]
  rw [← ofNormOneHom_apply_mk, ← ofNormOneHom_apply_mk, h]

/-- **Base change from `U(1)`.** A Hecke character `ξ` of a CM field is of the form
`y ↦ ν(y / conj y)` for an automorphic character `ν` of the norm-one torus if and only if `ξ` is
trivial on the ideles fixed by conjugation. -/
theorem exists_ofNormOne_eq_iff {ξ : HeckeCharacter E} :
    (∃ ν hν, ofNormOne ν hν = ξ) ↔
      ∀ x : IdeleGroup (𝓞 E) E, complexConj E • x = x → ξ (QuotientGroup.mk x) = 1 := by
  have hdiv {x : IdeleGroup (𝓞 E) E} : ideleDivConj x = 1 ↔ complexConj E • x = x := by
    rw [← Subtype.coe_inj, coe_ideleDivConj_apply, OneMemClass.coe_one, div_eq_one, eq_comm]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨ν, hν, rfl⟩ x hx
    rw [ofNormOne_apply_mk, hdiv.mpr hx, map_one]
  let q : IdeleGroup (𝓞 E) E →ₜ* IdeleClassGroup (𝓞 E) E := QuotientTopGroup.mk _
  let ν := ContinuousMonoidHom.liftOfIsQuotientMap ideleDivConj isQuotientMap_ideleDivConj
    (ξ.comp q) fun x hx ↦ h x (hdiv.mp hx)
  have hν (x : IdeleGroup (𝓞 E) E) : ν (ideleDivConj x) = ξ (QuotientGroup.mk x) :=
    ContinuousMonoidHom.liftOfIsQuotientMap_comp_apply _ _ _ _ x
  refine ⟨ν, fun u hu ↦ ?_, ContinuousMonoidHom.ext fun c ↦ QuotientGroup.induction_on c fun x ↦
    (ofNormOne_apply_mk _ _ x).trans (hν x)⟩
  obtain ⟨b, rfl⟩ := exists_ideleDivConj_unitEmbedding_eq u hu
  rw [hν, (QuotientGroup.eq_one_iff (N := IdeleGroup.principalSubgroup (𝓞 E) E) _).mpr
    ⟨b, rfl⟩, map_one]

/-- **Base change from `U(1)`**, for the bundled map: a Hecke character of a CM field lies in the
range of `ofNormOneHom` if and only if it is trivial on the ideles fixed by conjugation. -/
theorem mem_range_ofNormOneHom_iff {ξ : HeckeCharacter E} :
    ξ ∈ Set.range ofNormOneHom ↔
      ∀ x : IdeleGroup (𝓞 E) E, complexConj E • x = x → ξ (QuotientGroup.mk x) = 1 :=
  Iff.trans ⟨fun ⟨ν, hν⟩ ↦ ⟨ν.val, _, hν⟩, fun ⟨ν, hν, h⟩ ↦ ⟨⟨ν, hν⟩, h⟩⟩ exists_ofNormOne_eq_iff

/-- **Automorphic characters of `U(1)` are unitary**: `|ν(x)| = 1` for every norm-one idele `x`.
Writing `x = y / conj y`, the base change of `ν` takes the values `ν(x)` at `y` and `ν(x)⁻¹` at
`conj y`, which have the same module. -/
@[simp]
theorem norm_val_apply_normOneAutomorphicCharacters (ν : normOneAutomorphicCharacters E)
    (x : normOneIdeles (maximalRealSubfield E) E) : ‖((ν.val x : ℂˣ) : ℂ)‖ = 1 := by
  obtain ⟨y, rfl⟩ := ideleDivConj_surjective x
  have h₁ := (ofNormOneHom ν).norm_apply_eq_rpow_shift (QuotientGroup.mk y)
  have h₂ := (ofNormOneHom ν).norm_apply_eq_rpow_shift (QuotientGroup.mk (complexConj E • y))
  rw [ofNormOneHom_apply_mk, ideleClassNorm_mk] at h₁ h₂
  -- The shift at `y` gives `‖ν(x)‖ = ‖y‖^σ`. The shift at `conj y`, where the base change takes the
  -- value `ν(conj y / y) = ν(x)⁻¹` and `‖conj y‖ = ‖y‖`, gives `‖ν(x)‖⁻¹ = ‖y‖^σ`.
  have h : ‖((ν.val (ideleDivConj y) : ℂˣ) : ℂ)‖⁻¹ = ‖((ν.val (ideleDivConj y) : ℂˣ) : ℂ)‖ := by
    rwa [IdeleGroup.ideleDivConj_complexConj_smul, map_inv, Units.val_inv_eq_inv_val, norm_inv,
      ideleNorm_smul, ← h₁] at h₂
  -- A positive real `t` with `t⁻¹ = t` satisfies `t * t = 1`, hence `t = 1`.
  have hpos : 0 < ‖((ν.val (ideleDivConj y) : ℂˣ) : ℂ)‖ := norm_pos_iff.2 (Units.ne_zero _)
  have hsq := inv_mul_cancel₀ hpos.ne'
  rw [h] at hsq
  exact (mul_self_eq_one_iff.1 hsq).resolve_right (neg_one_lt_zero.trans hpos).ne'

open scoped ComplexConjugate in
/-- The values of an automorphic character of `U(1)` have modulus one, so their complex conjugates
are their inverses. -/
@[simp]
theorem conj_val_apply_normOneAutomorphicCharacters (ν : normOneAutomorphicCharacters E)
    (x : normOneIdeles (maximalRealSubfield E) E) :
    conj ((ν.val x : ℂˣ) : ℂ) = ((ν.val x : ℂˣ) : ℂ)⁻¹ :=
  (Complex.inv_eq_conj (norm_val_apply_normOneAutomorphicCharacters ν x)).symm

/-- **The base change of an automorphic character of `U(1)` is unitary**, so its shift vanishes. -/
@[simp]
theorem shift_ofNormOne {χ : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ}
    (hχ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1) :
    (ofNormOne χ hχ).shift = 0 := by
  refine (shift_eq_zero_iff _).mpr fun c ↦ QuotientGroup.induction_on c fun y ↦ ?_
  rw [ofNormOne_apply_mk]
  exact norm_val_apply_normOneAutomorphicCharacters
    ⟨χ, mem_normOneAutomorphicCharacters_iff.mpr hχ⟩ (ideleDivConj y)

open scoped NNReal in
/-- **Poisson's formula in Tate's integrand.** If `|x| ∑_{ξ ∈ Eˣ} F(ξ x) = ∑_{ξ ∈ Eˣ} G(ξ x')` at
an idele `x`, where `x' = (conj x)⁻¹`, then `ν_E(x) |x|^(1 - s) ∑_{ξ ∈ Eˣ} F(ξ x)` is
`ν_E(x') |x'|^s ∑_{ξ ∈ Eˣ} G(ξ x')`, for the base change `ν_E` of an automorphic character `ν`
of `U(1)`. -/
theorem ofNormOneHom_mul_cpow_one_sub_mul_tsum_eq_of_poisson (ν : normOneAutomorphicCharacters E)
    {F G : IdeleGroup (𝓞 E) E → ℂ} {x : IdeleGroup (𝓞 E) E}
    (hFG : (((ideleNorm x : ℝ≥0) : ℝ) : ℂ) *
        ∑' ξ : Eˣ, F (IdeleGroup.unitEmbedding (𝓞 E) E ξ * x) =
      ∑' ξ : Eˣ, G (IdeleGroup.unitEmbedding (𝓞 E) E ξ * (complexConj E • x)⁻¹))
    (s : ℂ) :
    (ofNormOneHom ν (QuotientGroup.mk x) : ℂ) * (((ideleNorm x : ℝ≥0) : ℝ) : ℂ) ^ (1 - s) *
        ∑' ξ : Eˣ, F (IdeleGroup.unitEmbedding (𝓞 E) E ξ * x) =
      (ofNormOneHom ν (QuotientGroup.mk (complexConj E • x)⁻¹) : ℂ) *
        (((ideleNorm (complexConj E • x)⁻¹ : ℝ≥0) : ℝ) : ℂ) ^ s *
        ∑' ξ : Eˣ, G (IdeleGroup.unitEmbedding (𝓞 E) E ξ * (complexConj E • x)⁻¹) := by
  have hx := coe_ideleNorm_pos x
  have h_arg : (((ideleNorm x : ℝ≥0) : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx.le]
    exact Real.pi_ne_zero.symm
  rw [← hFG]
  simp only [ofNormOneHom_apply_mk, map_inv, IdeleGroup.ideleDivConj_complexConj_smul,
    inv_inv, ideleNorm_smul, Units.val_inv_eq_inv_val, NNReal.coe_inv, Complex.ofReal_inv,
    Complex.inv_cpow _ _ h_arg, Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.2 hx.ne'),
    Complex.cpow_one]
  ring

end HeckeCharacter

end TauCeti.GlobalNumberFields
