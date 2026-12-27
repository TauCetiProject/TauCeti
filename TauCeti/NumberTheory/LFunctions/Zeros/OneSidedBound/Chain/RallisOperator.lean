/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Descent.Pair
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Good.Forms
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.TranslateSeries
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Coefficient

import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Field
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TameModulus
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# The Rallis series operator on principal and good forms of admissible data

For admissible data `D`, Weil data `W` on its host field `E = P.hostField (22 * D.e)`, a twist
`ξ` at level `p₀ p₁ N`, and a lift index `j`, the **Rallis series operator** `Ral_{j, ξ}` acts on
the forms of principal level `J_M` on a framed hermitian space `V` of rank `|ι|` (with
`2 |ι| < r + t`, where `r = 3 ^ D.e'` and `t = 5 r`) by summing the right translates of a form
over the cosets of the finite points integral off the chosen auxiliary places, the modulus of `ξ`,
and their conjugates, weighted by the vacuum coefficients of rank `r + t` for the character
`(D.descentPair ξ W j).charV W` of the target space `V_j`.

Because `E` contains primitive third and fourth roots of unity (as `5040 ∣ P.q₁ (22 * D.e)`) and
`2 |ι| < r + t`, the moduli of the vacuum coefficients are summable, so the series converges
absolutely and uniformly, preserves the forms of principal level, and pairs termwise under the
Petersson product. Moreover, right translation by integral points commutes with the series, so
`Ral_{j, ξ}` commutes with the action of `G₀ = ∏_w GL(𝔽_w)` and restricts to an endomorphism
`D.rallisOnGood` of the good forms `D.goodForms V μ e T`. For an `m`-fold twist `ϑ` (`m = 2 ^ D.e`),
`D.rallisProduct` is the ordered product of the `m` operators `D.rallisOnGood` at `ϑ ^ (i + 1)`
and index `i + 1`, whose determinant enters the Gram determinant factorization of the theta-lift
chain.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.rallisPlaces`: the places off the auxiliary places, the
  modulus of `ξ`, and their conjugates.
* `TauCeti.OneSidedBound.AdmissibleData.rallisCharacter`: `(D.descentPair ξ W j).charV W`
  packaged as an automorphic character of `U(1)`.
* `TauCeti.OneSidedBound.AdmissibleData.rallisOperator`: the Rallis series operator `Ral_{j, ξ}` on
  the forms of principal level on `V`.
* `TauCeti.OneSidedBound.AdmissibleData.rallisOnGood`: the restriction of `Ral_{j, ξ}` to the good
  forms `D.goodForms V μ e T`.
* `TauCeti.OneSidedBound.AdmissibleData.rallisProduct`: the ordered product of `rallisOnGood` for
  `j = 1, …, m` at `ϑ ^ j`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.coe_rallisOperator_apply`: `rallisOperator` acts by
  `rallisSeries`.
* `TauCeti.OneSidedBound.AdmissibleData.hasSum_petersson_rallisOperator`: termwise Petersson
  product of `rallisOperator`.
* `TauCeti.OneSidedBound.AdmissibleData.commute_rallisOperator_principalRep`: `rallisOperator`
  commutes with the residue-group action `principalRep`.
* `TauCeti.OneSidedBound.AdmissibleData.rallisOperator_apply_mem_goodForms`: `rallisOperator`
  preserves `D.goodForms V μ e T`.
* `TauCeti.OneSidedBound.AdmissibleData.rallisProduct_def`: unfolding lemma for `rallisProduct`.

## Attribution

Adapted from `New.Data.rallisOperator`, `New.Data.coe_rallisOperator_apply` and
`New.Data.hasSum_inner_rallisOperator` in `src/New/Determinant/Norms/AdjointThetaLift.lean`,
`New.Data.rallisOnGood` in `src/New/Spanning/Multiplicities/EqualMultiplicities.lean`, and
`New.Data.rallisProduct` in `src/New/Determinant/Chain/NormOfChain.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
at commit `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean)). Here the archimedean type `(μ, e)`, the
framed hermitian space `V`, and its index type `ι` (with `2 |ι| < r + t`) are parameters.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing MeasureTheory NumberField
  TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

/-- The set of finite places away from the chosen auxiliary places of `D`, the modulus of `ξ`,
and their conjugates. -/
def rallisPlaces [IsCMField E] {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    Set (HeightOneSpectrum (𝓞 E)) :=
  ((D.auxiliaryPrimePlaces ∪ ξ.modulus : Set (HeightOneSpectrum (𝓞 E))) ∪
    conjPlace ⁻¹' (D.auxiliaryPrimePlaces ∪ ξ.modulus : Set (HeightOneSpectrum (𝓞 E))))ᶜ

/-- The defining formula of `rallisPlaces`. -/
theorem rallisPlaces_def [IsCMField E] {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    D.rallisPlaces ξ =
      ((D.auxiliaryPrimePlaces ∪ ξ.modulus : Set (HeightOneSpectrum (𝓞 E))) ∪
        conjPlace ⁻¹' (D.auxiliaryPrimePlaces ∪ ξ.modulus : Set (HeightOneSpectrum (𝓞 E))))ᶜ :=
  (rfl)

/-- A finite place lies in `D.rallisPlaces ξ` exactly when neither it nor its conjugate lies in
`D.auxiliaryPrimePlaces` or `ξ.modulus`. -/
@[simp]
theorem mem_rallisPlaces_iff [IsCMField E] {m : ℕ} {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {v : HeightOneSpectrum (𝓞 E)} :
    v ∈ D.rallisPlaces ξ ↔ v ∉ D.auxiliaryPrimePlaces ∧ v ∉ ξ.modulus ∧
      v.conjPlace ∉ D.auxiliaryPrimePlaces ∧ v.conjPlace ∉ ξ.modulus := by
  simp only [rallisPlaces_def, Set.mem_compl_iff, Set.mem_union, Set.mem_preimage,
    Finset.mem_coe, not_or, and_assoc]

/-- `rallisPlaces ξ` is stable under complex conjugation. -/
private theorem rallisPlaces_union_preimage [IsCMField E] {m : ℕ}
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    D.rallisPlaces ξ ∪ conjPlace ⁻¹' D.rallisPlaces ξ = D.rallisPlaces ξ := by
  have hS : conjPlace ⁻¹' ((D.auxiliaryPrimePlaces ∪ ξ.modulus : Set (HeightOneSpectrum (𝓞 E))) ∪
      conjPlace ⁻¹' (D.auxiliaryPrimePlaces ∪ ξ.modulus : Set (HeightOneSpectrum (𝓞 E)))) =
      (D.auxiliaryPrimePlaces ∪ ξ.modulus : Set (HeightOneSpectrum (𝓞 E))) ∪
        conjPlace ⁻¹' (D.auxiliaryPrimePlaces ∪ ξ.modulus : Set (HeightOneSpectrum (𝓞 E))) :=
    Function.Involutive.preimage_union_preimage conjPlace_conjPlace _
  rw [rallisPlaces_def, Set.preimage_compl, hS, Set.union_self]

/-- The ring of integers of `P.hostField (22 * D.e)` contains roots `ω` of `X² + X + 1` and `i` of
`X² + 1`, since `12 ∣ 5040 ∣ P.q₁ (22 * D.e)`. -/
private theorem exists_roots_three_four :
    ∃ (ω i : 𝓞 E), ω ^ 2 + ω + 1 = 0 ∧ i ^ 2 + 1 = 0 := by
  obtain ⟨ζ₃, hζ₃⟩ := P.exists_isPrimitiveRoot_hostField (22 * D.e)
    ((by decide : 3 ∣ 5040).trans (P.five_thousand_forty_dvd_q₁ _))
  obtain ⟨ζ₄, hζ₄⟩ := P.exists_isPrimitiveRoot_hostField (22 * D.e)
    ((by decide : 4 ∣ 5040).trans (P.five_thousand_forty_dvd_q₁ _))
  have hω_int : IsIntegral ℤ ζ₃ := hζ₃.isIntegral (by decide)
  have hi_int : IsIntegral ℤ ζ₄ := hζ₄.isIntegral (by decide)
  refine ⟨⟨ζ₃, hω_int⟩, ⟨ζ₄, hi_int⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · have hmul : (ζ₃ - 1) * (ζ₃ ^ 2 + ζ₃ + 1) = 0 := by
      have := hζ₃.pow_eq_one
      linear_combination this
    have hne : ζ₃ - 1 ≠ 0 := sub_ne_zero.2 (hζ₃.ne_one (by decide))
    exact (mul_eq_zero.1 hmul).resolve_left hne
  · have hmul : (ζ₄ ^ 2 - 1) * (ζ₄ ^ 2 + 1) = 0 := by
      have := hζ₄.pow_eq_one
      linear_combination this
    have hne : ζ₄ ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (hζ₄.pow_ne_one_of_pos_of_lt (by decide) (by decide))
    exact (mul_eq_zero.1 hmul).resolve_left hne

variable [IsCMField (P.hostField (22 * D.e))]

/-- The character `(D.descentPair ξ W j).charV W` of the target space `V_j` of the `j`-th descent
pair, packaged as an automorphic character of `U(1)`. -/
def rallisCharacter {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) :
    normOneAutomorphicCharacters E :=
  circleNormOneAutomorphicCharacter ((D.descentPair ξ W j).charV W) fun y hy ↦ by
    rw [ThetaLift.DescentPair.charV_apply,
      (D.descentPair ξ W j).apply_principal (normOneIdelesEquivKer (maximalRealSubfield E) E y)
        (by rwa [coe_normOneIdelesEquivKer_apply]),
      W.υ.normOneRestriction_apply_of_mem_principalSubgroup y hy, one_pow, mul_one]

/-- The value of `D.rallisCharacter` is that of `(D.descentPair ξ W j).charV W`. -/
@[simp]
theorem rallisCharacter_apply {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ)
    (y : normOneIdeles (maximalRealSubfield E) E) :
    ((D.rallisCharacter ξ W j).val y : ℂ) = ((D.descentPair ξ W j).charV W y : ℂ) := by
  simp [rallisCharacter]

/-- On an integral finite unitary matrix supported on `D.rallisPlaces ξ`, `D.rallisCharacter`
evaluates to `1` on the determinant. -/
private theorem rallisCharacter_detNormOneIdele_eq_one {m : ℕ}
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {a : finiteAdelicUnitaryGroup E ι}
    (ha : a ∈ integralAdelicUnitaryGroup E ι ⊓
      finiteAdelicUnitaryGroup.supportedOn E ι
        (D.rallisPlaces ξ ∪ conjPlace ⁻¹' D.rallisPlaces ξ)) :
    (D.rallisCharacter ξ W j).val (finiteAdelicUnitaryGroup.detNormOneIdele E a) = 1 := by
  rw [Units.ext_iff, Units.val_one, rallisCharacter_apply, ThetaLift.DescentPair.charV_apply]
  have hdet : normOneIdelesEquivKer (maximalRealSubfield E) E
      (finiteAdelicUnitaryGroup.detNormOneIdele E a) =
      finiteAdelicUnitaryGroup.detNormOne E ι (⟨a, ha.1⟩ : integralAdelicUnitaryGroup E ι) := by
    ext1
    rw [coe_normOneIdelesEquivKer_apply, finiteAdelicUnitaryGroup.coe_detNormOneIdele]
  have hchar : (D.descentPair ξ W j).character
      (normOneIdelesEquivKer (maximalRealSubfield E) E
        (finiteAdelicUnitaryGroup.detNormOneIdele E a)) = 1 := by
    rw [hdet, (D.descentPair ξ W j).hasWeightTamePart.apply_detNormOne ⟨a, ha.1⟩]
    refine Finset.prod_eq_one fun v _ ↦ ?_
    have hv : v.val ∉ D.rallisPlaces ξ ∪ conjPlace ⁻¹' D.rallisPlaces ξ := by
      rw [D.rallisPlaces_union_preimage ξ, rallisPlaces_def, Set.mem_compl_iff, not_not]
      exact Or.inl (Finset.mem_disjUnion.mp v.property)
    rw [integralAdelicUnitaryGroup.residueProj_eq_one_of_mem_supportedOn (g := ⟨a, ha.1⟩) ha.2 hv,
      map_one, map_one]
  have hυ : W.υ.normOneRestriction (finiteAdelicUnitaryGroup.detNormOneIdele E a) = 1 := by
    have h1 := W.isSplitting.normOneAutomorphicRestriction_detNormOne ha.1
    rw [HeckeCharacter.normOneAutomorphicRestriction_apply] at h1
    exact Circle.ext (by
      rw [HeckeCharacter.coe_normOneRestriction_apply, finiteAdelicUnitaryGroup.coe_detNormOneIdele,
        Circle.coe_one]
      exact (congrArg Units.val h1).trans Units.val_one)
  rw [hchar, hυ, one_pow, mul_one, Circle.coe_one]

/-- The moduli of the vacuum coefficients for `D.rallisCharacter` are summable over the cosets of
`integralOn (D.rallisPlaces ξ)` whenever `2 |ι| < r + t`. -/
private theorem summable_norm_vacuumCoeff_rallisCharacter {m : ℕ}
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 2 * Fintype.card ι < 3 ^ D.e' + 5 * 3 ^ D.e') :
    Summable fun q : finiteAdelicUnitaryGroup E ι ⧸
        finiteAdelicUnitaryGroup.integralOn E ι (D.rallisPlaces ξ) ↦
      ‖W.vacuumCoeff (3 ^ D.e' + 5 * 3 ^ D.e') (D.rallisCharacter ξ W j)
        (finiteAdelicUnitaryGroup.cosetRep q)‖ := by
  obtain ⟨ω, i, hω, hi⟩ := D.exists_roots_three_four
  exact (finiteAdelicUnitaryGroup.summable_vacuumCoeffNorm_cosetRep hω hi
    (by rwa [Nat.card_eq_fintype_card]) (D.rallisPlaces ξ)).congr fun q ↦
      (W.norm_vacuumCoeff (3 ^ D.e' + 5 * 3 ^ D.e') (D.rallisCharacter ξ W j) _).symm

/-- The principal level at the auxiliary places contains the integral points supported on
`D.rallisPlaces ξ`. -/
private theorem inf_supportedOn_rallisPlaces_le_principalLevel {m : ℕ}
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    integralAdelicUnitaryGroup E ι ⊓
        finiteAdelicUnitaryGroup.supportedOn E ι
          (D.rallisPlaces ξ ∪ conjPlace ⁻¹' D.rallisPlaces ξ) ≤
      residueLevel E ι (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥ := by
  refine (inf_le_inf_left _ (finiteAdelicUnitaryGroup.supportedOn_mono ?_)).trans
    inf_supportedOn_compl_le_residueLevel
  intro v hv
  rw [D.rallisPlaces_union_preimage ξ, rallisPlaces_def, Set.mem_compl_iff] at hv
  rintro ⟨w, rfl⟩
  exact hv (Or.inl (Or.inl w.property))

/-- The principal level at the auxiliary places is contained in `integralOn (D.rallisPlaces ξ)`. -/
private theorem principalLevel_le_integralOn_rallisPlaces {m : ℕ}
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    residueLevel E ι (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥ ≤
      finiteAdelicUnitaryGroup.integralOn E ι (D.rallisPlaces ξ) :=
  (residueLevel_le_integralAdelicUnitaryGroup E ι _ _).trans
    (finiteAdelicUnitaryGroup.integralAdelicUnitaryGroup_le_integralOn _)

section Operator

variable {m : ℕ} (ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) m)
  (W : WeilData (P.hostCMType (22 * D.e)))
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}
  (V : FramedHermitianSpace (P.hostField (22 * D.e)) s)
  [MeasurableSpace (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s)]
  (μ : Measure (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s))
  (e : infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s → ℂ) (j : ℕ)
  (hι : 2 * Fintype.card ι < 3 ^ D.e' + 5 * 3 ^ D.e')

/-- The **Rallis series operator** `Ral_{j, ξ}` on the forms of principal level `J_M` on `V`: it
sends a form `y` to the series `∑_γ mc_j(γ) · y(· γ)` over the cosets of the finite points integral
away from the auxiliary places, the modulus of `ξ`, and their conjugates, where `mc_j` is the
vacuum coefficient of rank `r + t` for the character `(D.descentPair ξ W j).charV W`. -/
def rallisOperator :
    Module.End ℂ (V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :=
  (V.principalFormsEquiv μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)).symm.toLinearMap ∘ₗ
    V.rallisSeriesEnd
      (D.summable_norm_vacuumCoeff_rallisCharacter ξ W j hι)
      (fun _ ha _ _ ↦ W.vacuumCoeff_mul_left_of_mem _ _ ha.1
        (D.rallisCharacter_detNormOneIdele_eq_one ξ W j ha))
      (fun _ _ _ ha ↦ W.vacuumCoeff_mul_right_of_mem _ _ ha.1
        (D.rallisCharacter_detNormOneIdele_eq_one ξ W j ha))
      μ e (residueLevel E ι (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥)
      (D.inf_supportedOn_rallisPlaces_le_principalLevel ξ ι)
      (D.principalLevel_le_integralOn_rallisPlaces ξ ι) ∘ₗ
    (V.principalFormsEquiv μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)).toLinearMap

/-- `D.rallisOperator` sends a form `y` of principal level to its `rallisSeries`. -/
theorem coe_rallisOperator_apply
    (y : V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :
    ⇑((D.rallisOperator ξ W V μ e j hι y : (V.formsOfType μ e).toSubmodule) :
        V.BoundedAutomorphicFunction) =
      finiteAdelicUnitaryGroup.rallisSeries
        (W.vacuumCoeff (3 ^ D.e' + 5 * 3 ^ D.e') (D.rallisCharacter ξ W j))
        (D.rallisPlaces ξ)
        ((y : (V.formsOfType μ e).toSubmodule) : V.BoundedAutomorphicFunction) := by
  have h1 := congrArg (fun F : V.BoundedAutomorphicFunction ↦ (F : adelicUnitaryGroup E s → ℂ))
    (FramedHermitianSpace.coe_principalFormsEquiv_symm_apply
      (V.rallisSeriesEnd
        (D.summable_norm_vacuumCoeff_rallisCharacter ξ W j hι)
        (fun _ ha _ _ ↦ W.vacuumCoeff_mul_left_of_mem _ _ ha.1
          (D.rallisCharacter_detNormOneIdele_eq_one ξ W j ha))
        (fun _ _ _ ha ↦ W.vacuumCoeff_mul_right_of_mem _ _ ha.1
          (D.rallisCharacter_detNormOneIdele_eq_one ξ W j ha))
        μ e (residueLevel E ι (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥)
        (D.inf_supportedOn_rallisPlaces_le_principalLevel ξ ι)
        (D.principalLevel_le_integralOn_rallisPlaces ξ ι)
        (V.principalFormsEquiv μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val) y)))
  have h2 := V.coe_rallisSeriesEnd_apply
    (D.summable_norm_vacuumCoeff_rallisCharacter ξ W j hι)
    (fun _ ha _ _ ↦ W.vacuumCoeff_mul_left_of_mem _ _ ha.1
      (D.rallisCharacter_detNormOneIdele_eq_one ξ W j ha))
    (fun _ _ _ ha ↦ W.vacuumCoeff_mul_right_of_mem _ _ ha.1
      (D.rallisCharacter_detNormOneIdele_eq_one ξ W j ha))
    μ e (residueLevel E ι (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥)
    (D.inf_supportedOn_rallisPlaces_le_principalLevel ξ ι)
    (D.principalLevel_le_integralOn_rallisPlaces ξ ι)
    (V.principalFormsEquiv μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val) y)
  have h3 := congrArg (fun F : V.BoundedAutomorphicFunction ↦ (F : adelicUnitaryGroup E s → ℂ))
    (FramedHermitianSpace.coe_principalFormsEquiv_apply y)
  exact h1.trans (h2.trans (congrArg _ h3))

/-- **Termwise Petersson product of `D.rallisOperator`.** For any measure `ν` on `G(s)` and
integrable `f`, `⟨f, Ral_{j, ξ} y⟩ = ∑_q mc_j(r(q)) ⟨f, y(· (1, r(q)))⟩`. -/
theorem hasSum_petersson_rallisOperator
    [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
    [MeasurableMul (adelicUnitaryGroup E s)]
    {ν : Measure (adelicUnitaryGroup E s)} {f : adelicUnitaryGroup E s → ℂ} (hf : Integrable f ν)
    (y : V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :
    HasSum (fun q : finiteAdelicUnitaryGroup E ι ⧸
          finiteAdelicUnitaryGroup.integralOn E ι (D.rallisPlaces ξ) ↦
        W.vacuumCoeff (3 ^ D.e' + 5 * 3 ^ D.e') (D.rallisCharacter ξ W j)
            (finiteAdelicUnitaryGroup.cosetRep q) *
          adelicUnitaryGroup.petersson ν f fun g ↦
            ((y : (V.formsOfType μ e).toSubmodule) : V.BoundedAutomorphicFunction)
              (g * adelicUnitaryGroup.ofFinite E s (finiteAdelicUnitaryGroup.cosetRep q)))
      (adelicUnitaryGroup.petersson ν f
        ((D.rallisOperator ξ W V μ e j hι y : (V.formsOfType μ e).toSubmodule) :
          V.BoundedAutomorphicFunction)) := by
  rw [D.coe_rallisOperator_apply]
  simpa only [mul_one] using finiteAdelicUnitaryGroup.hasSum_petersson_rallisSeries
    (D.summable_norm_vacuumCoeff_rallisCharacter ξ W j hι)
    ((y : (V.formsOfType μ e).toSubmodule) : V.BoundedAutomorphicFunction).val.norm_coe_le_norm
    ((y : (V.formsOfType μ e).toSubmodule) : V.BoundedAutomorphicFunction).continuous.measurable
    hf (1 : adelicUnitaryGroup E s)

/-- `D.rallisOperator` commutes with the action of `G₀ = ∏_w GL(𝔽_w)` on forms of principal level:
right translation by integral lifts commutes with the Rallis series. -/
theorem commute_rallisOperator_principalRep
    (g : ∀ w : D.auxiliaryPrimePlaces, GL ι (ResidueField (w.val.adicCompletionIntegers E))) :
    Commute (D.rallisOperator ξ W V μ e j hι)
      (V.principalRep μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι) g) := by
  obtain ⟨k, rfl⟩ := D.residuePi_auxiliaryPrimePlaces_surjective ι g
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  apply Subtype.ext
  apply FramedHermitianSpace.BoundedAutomorphicFunction.ext
  intro x
  rw [mul_apply_eq_comp, mul_apply_eq_comp, D.coe_rallisOperator_apply,
    FramedHermitianSpace.coe_principalRep_apply_residuePi,
    FramedHermitianSpace.coe_principalRep_apply_residuePi]
  have hrep : ∀ F : (V.formsOfType μ e).toSubmodule,
      (((V.formsOfType μ e).toRepresentation k F : (V.formsOfType μ e).toSubmodule) :
          V.BoundedAutomorphicFunction) =
        V.boundedAutomorphicRepresentation k F.val :=
    fun _ ↦ rfl
  have hy_fix : ∀ a ∈ integralAdelicUnitaryGroup E ι ⊓
      finiteAdelicUnitaryGroup.supportedOn E ι
        (D.rallisPlaces ξ ∪ conjPlace ⁻¹' D.rallisPlaces ξ),
      ∀ z, ((y : (V.formsOfType μ e).toSubmodule) : V.BoundedAutomorphicFunction)
          (z * adelicUnitaryGroup.ofFinite E s a) =
        ((y : (V.formsOfType μ e).toSubmodule) : V.BoundedAutomorphicFunction) z := by
    intro a ha
    exact (V.mem_boundedAutomorphicFunctionsOfLevel_iff _ _).1
      ((FramedHermitianSpace.mem_principalForms_iff y.val).1 y.property) a
      (D.inf_supportedOn_rallisPlaces_le_principalLevel ξ ι ha)
  rw [hrep, hrep, FramedHermitianSpace.coe_boundedAutomorphicRepresentation_apply,
    FramedHermitianSpace.coe_boundedAutomorphicRepresentation_apply,
    BoundedContinuousFunction.rightRegular_apply, D.coe_rallisOperator_apply]
  have hlhs : (⇑(BoundedContinuousFunction.rightRegular ℂ ℂ (adelicUnitaryGroup E s)
        (adelicUnitaryGroup.ofFinite E s k) y.val.val.val) : adelicUnitaryGroup E s → ℂ) =
      fun z ↦ ((y : (V.formsOfType μ e).toSubmodule) : V.BoundedAutomorphicFunction)
        (z * adelicUnitaryGroup.ofFinite E s k) := by
    funext z
    exact BoundedContinuousFunction.rightRegular_apply _ _ z
  rw [hlhs]
  exact finiteAdelicUnitaryGroup.rallisSeries_mul_ofFinite_comm
    (fun _ ha _ _ ↦ W.vacuumCoeff_mul_left_of_mem _ _ ha.1
      (D.rallisCharacter_detNormOneIdele_eq_one ξ W j ha))
    (fun _ _ _ ha ↦ W.vacuumCoeff_mul_right_of_mem _ _ ha.1
      (D.rallisCharacter_detNormOneIdele_eq_one ξ W j ha))
    hy_fix (finiteAdelicUnitaryGroup.integralAdelicUnitaryGroup_le_integralOn _ k.property) x

/-- `D.rallisOperator` preserves the good forms `D.goodForms V μ e T`. -/
theorem rallisOperator_apply_mem_goodForms
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    {y : V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)}
    (hy : y ∈ D.goodForms V μ e T) :
    D.rallisOperator ξ W V μ e j hι y ∈ D.goodForms V μ e T := by
  rw [D.goodForms_def] at hy ⊢
  obtain ⟨z, rfl⟩ := hy
  have hcomm : Commute (D.rallisOperator ξ W V μ e j hι)
      ((V.principalRep μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι)).asAlgebraHom
        (D.goodIdempotent T ι)) :=
    Representation.commute_asAlgebraHom_of_forall_commute _
      (D.commute_rallisOperator_principalRep ξ W V μ e j hι) _
  exact ⟨D.rallisOperator ξ W V μ e j hι z, by
    simpa [mul_apply_eq_comp] using (LinearMap.congr_fun hcomm z).symm⟩

/-- The restriction of `D.rallisOperator` to the good forms `D.goodForms V μ e T`. -/
def rallisOnGood
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ) :
    Module.End ℂ (D.goodForms V μ e T) :=
  (D.rallisOperator ξ W V μ e j hι).restrict
    (fun _ hy ↦ D.rallisOperator_apply_mem_goodForms ξ W V μ e j hι T hy)

/-- `D.rallisOnGood` agrees with `D.rallisOperator` on good forms. -/
@[simp]
theorem coe_rallisOnGood_apply
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    (y : D.goodForms V μ e T) :
    (D.rallisOnGood ξ W V μ e j hι T y :
        V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)) =
      D.rallisOperator ξ W V μ e j hι y :=
  (rfl)

end Operator

/-- The ordered product of the `m = 2 ^ D.e` operators `D.rallisOnGood` at the twists `ϑ ^ (i + 1)`
and indices `i + 1` (`0 ≤ i < m`). -/
def rallisProduct (ϑ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (W : WeilData (P.hostCMType (22 * D.e)))
    {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}
    (V : FramedHermitianSpace E s)
    [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    (μ : Measure (infiniteAdelicUnitaryGroup E s))
    (e : infiniteAdelicUnitaryGroup E s → ℂ)
    (hι : 2 * Fintype.card ι < 3 ^ D.e' + 5 * 3 ^ D.e')
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ) :
    Module.End ℂ (D.goodForms V μ e T) :=
  (List.ofFn fun i : Fin (2 ^ D.e) ↦
    D.rallisOnGood (ϑ.pow (k := 1) (i.val + 1) (Nat.succ_pos _) (by simp)) W V μ e
      (i.val + 1) hι T).prod

/-- The defining formula of `D.rallisProduct`. -/
theorem rallisProduct_def (ϑ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (W : WeilData (P.hostCMType (22 * D.e)))
    {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}
    (V : FramedHermitianSpace E s)
    [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    (μ : Measure (infiniteAdelicUnitaryGroup E s))
    (e : infiniteAdelicUnitaryGroup E s → ℂ)
    (hι : 2 * Fintype.card ι < 3 ^ D.e' + 5 * 3 ^ D.e')
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ) :
    D.rallisProduct ϑ W V μ e hι T =
      (List.ofFn fun i : Fin (2 ^ D.e) ↦
        D.rallisOnGood (ϑ.pow (k := 1) (i.val + 1) (Nat.succ_pos _) (by simp))
          W V μ e (i.val + 1) hι T).prod :=
  (rfl)

end TauCeti.OneSidedBound.AdmissibleData
