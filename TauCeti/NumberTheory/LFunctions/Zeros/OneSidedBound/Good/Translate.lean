/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Good.Forms
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TargetLattice
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GoodForms.Translate
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Good.Projection
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Level.ClassCount
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ReductionOrder
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Passage to good forms by the good projection for admissible data

For admissible data `D`, the good-projected translate `D.goodProjTranslate V μ e T g` maps forms
of principal level at the auxiliary places of `D` to `D.goodForms V μ e T` by
`F ↦ |G| · e₀ (g · F)`, where `G = ∏_w GL_ι(𝔽_w)` is the product of residue general linear groups
at the chosen auxiliary places of `D` and `e₀ = D.goodIdempotent T ι` is the good idempotent.

This file defines `TauCeti.OneSidedBound.AdmissibleData.goodProjTranslate` and establishes the
three passage properties for any lift intertwining `principalRep` with right translations:

1. the finite-sum value formula (`lift_goodProjTranslate_apply`);
2. preservation of gauge-based integrality (`lift_goodProjTranslate_mem_integralFormsOfLevel`);
3. the archimedean class-sum size bound `exp (x ^ 99 + B)` at the trivial-twist chain level
   `D.chainLevel blocks 1` on a standard definite space
   (`doubleCosetClassSum_norm_sq_lift_goodProjTranslate_le`), discharging both the class-count
   bound `≤ exp (x ^ 30)` and the residue-size identity `∏_w |𝔽_w| = (p₀ * p₁) ^ f`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.goodProjTranslate`: the linear map `F ↦ |G| · e₀ (g · F)`
  into `D.goodForms V μ e T`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.coe_goodProjTranslate_apply`,
  `TauCeti.OneSidedBound.AdmissibleData.coe_goodProjTranslate_apply_eq_principalRep`,
  `TauCeti.OneSidedBound.AdmissibleData.surjective_goodProjTranslate_one`: characteristic API.
* `TauCeti.OneSidedBound.AdmissibleData.lift_goodProjTranslate_apply`: value formula for an
  equivariant lift.
* `TauCeti.OneSidedBound.AdmissibleData.lift_goodProjTranslate_mem_integralFormsOfLevel`:
  preservation of gauge-based integrality.
* `TauCeti.OneSidedBound.AdmissibleData.natCard_doubleCosetQuotient_chainLevel_one_le_exp`:
  at the trivial twist, the chain level on a standard definite space of rank at most twice the
  final definite rank has at most `exp (x ^ 30)` classes.
* `TauCeti.OneSidedBound.AdmissibleData.doubleCosetClassSum_norm_sq_lift_goodProjTranslate_le`:
  the class-sum archimedean bound `exp (x ^ 99 + B)` for an equivariant lift of `goodProjTranslate`.

## Attribution

Adapted from `New.Data.goodProjTranslate` in `src/New/Spanning/Unfolding/FillingAdmissible.lean`,
and `New.Data.lowerChain_goodProjTranslate_apply`, `New.Data.goodProjTranslate_mem_integralForms`,
and `New.Data.normSqAt_goodProjTranslate_le` in `src/New/UpperBound/Size/ArchimedeanSize.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC). There the
lift is the lower chain on `Y₀`; here the equivariant lift is a parameter so the passage applies
directly once the lower chain is supplied.
-/

public section
noncomputable section

open IsDedekindDomain IsLocalRing MeasureTheory NumberField Real
open TauCeti.DualWeylModule TauCeti.finiteAdelicUnitaryGroup TauCeti.integralAdelicUnitaryGroup
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

/-- At the trivial twist, the chain level `D.chainLevel blocks 1` on the standard definite space
of rank at most twice the final definite rank has at most `exp (x ^ 30)` classes. -/
theorem natCard_doubleCosetQuotient_chainLevel_one_le_exp
    {ι : Type*} [Fintype ι] [DecidableEq ι] (blocks : ι → ℕ)
    (hn : let r := (3 : ℕ) ^ D.e'
          let m := (2 : ℕ) ^ D.e
          Fintype.card ι ≤ 2 * (r + 1 - m + m * (5 * r + 1))) :
    (Nat.card (DoubleCoset.Quotient
      ((FramedHermitianSpace.standard E ι).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E ι))
      (D.chainLevel blocks 1 : Set (finiteAdelicUnitaryGroup E ι))) : ℝ) ≤
      exp ((x : ℝ) ^ 30) :=
  (D.finite_and_natCard_doubleCosetQuotient_standard_le_exp_of_principalUnitaryLevel_le hn
    (D.principalUnitaryLevel_le_chainLevel_one blocks)).2

section GoodForms

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}
  (V : FramedHermitianSpace (P.hostField (22 * D.e)) s)
  [MeasurableSpace (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s)]
  (μ : Measure (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s))
  (e : infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s → ℂ)

/-- For `g ∈ G = ∏_w GL_ι(𝔽_w)` over the chosen auxiliary places of `D`, the **good-projected
translate** on forms of principal level on `V`: translate by `g`, apply `D.goodIdempotent T ι`,
and scale by `|G|`. -/
def goodProjTranslate
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    (g : ∀ w : D.auxiliaryPrimePlaces, GL ι (ResidueField (w.val.adicCompletionIntegers E))) :
    V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val) →ₗ[ℂ] D.goodForms V μ e T :=
  (Nat.card (∀ w : D.auxiliaryPrimePlaces,
      GL ι (ResidueField (w.val.adicCompletionIntegers E))) : ℂ) •
    LinearMap.codRestrict (D.goodForms V μ e T)
      ((V.principalRep μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι)).asAlgebraHom
          (D.goodIdempotent T ι) ∘ₗ
        V.principalRep μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι) g)
      (fun F ↦ by
        rw [D.goodForms_def V μ e T]
        exact LinearMap.mem_range_self _ _)

/-- In `principalForms`, `D.goodProjTranslate V μ e T g F` is `|G| • e₀ (g · F)`. -/
@[simp]
theorem coe_goodProjTranslate_apply
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    (g : ∀ w : D.auxiliaryPrimePlaces, GL ι (ResidueField (w.val.adicCompletionIntegers E)))
    (F : V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :
    (D.goodProjTranslate V μ e T g F :
        V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)) =
      (Nat.card (∀ w : D.auxiliaryPrimePlaces,
          GL ι (ResidueField (w.val.adicCompletionIntegers E))) : ℂ) •
        (V.principalRep μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι)).asAlgebraHom
          (D.goodIdempotent T ι)
          (V.principalRep μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι) g F) :=
  (rfl)

private theorem coe_goodProjTranslate_eq_framed
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    (g : ∀ w : D.auxiliaryPrimePlaces, GL ι (ResidueField (w.val.adicCompletionIntegers E)))
    (F : V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :
    (D.goodProjTranslate V μ e T g F :
        V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)) =
      (V.goodProjTranslate μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι) T
        (fun w ↦ w.val.asIdeal.under ℤ) (P.q₂ (22 * D.e)) g F :
          V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)) := by
  rw [coe_goodProjTranslate_apply, FramedHermitianSpace.coe_goodProjTranslate_apply,
    D.goodIdempotent_def]

/-- The good-projected translate at `g` is `principalRep g` applied to the good-projected
translate at `1`. -/
theorem coe_goodProjTranslate_apply_eq_principalRep
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    (g : ∀ w : D.auxiliaryPrimePlaces, GL ι (ResidueField (w.val.adicCompletionIntegers E)))
    (F : V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :
    (D.goodProjTranslate V μ e T g F :
        V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)) =
      V.principalRep μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι) g
        (D.goodProjTranslate V μ e T 1 F) := by
  rw [coe_goodProjTranslate_eq_framed, coe_goodProjTranslate_eq_framed]
  exact V.coe_goodProjTranslate_apply_eq_principalRep μ e
    (D.residuePi_auxiliaryPrimePlaces_surjective ι) T
    (fun w ↦ w.val.asIdeal.under ℤ) (P.q₂ (22 * D.e)) g F

/-- For characters injective on the relevant roots of unity, `D.goodProjTranslate` at `1` is
surjective onto `D.goodForms V μ e T`. -/
theorem surjective_goodProjTranslate_one
    {T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ}
    (hT : ∀ w (Q : Polynomial (ResidueField (w.val.adicCompletionIntegers E))), Irreducible Q →
      Q.natDegree ≤ Fintype.card ι →
        Set.InjOn (T w) {y | y ^ (Nat.card (ResidueField (w.val.adicCompletionIntegers E)) ^
          Q.natDegree - 1) = 1}) :
    Function.Surjective (D.goodProjTranslate V μ e T 1) := by
  have he : IsIdempotentElem (SecondMoment.goodIdempotent
      (k := fun w : D.auxiliaryPrimePlaces ↦ ResidueField (w.val.adicCompletionIntegers E))
      T ι (fun w ↦ w.val.asIdeal.under ℤ) (P.q₂ (22 * D.e))) :=
    D.goodIdempotent_def T ι ▸ D.isIdempotentElem_goodIdempotent hT
  intro y
  have hy : (y : V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)) ∈
      V.goodForms μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι) T
        (fun w ↦ w.val.asIdeal.under ℤ) (P.q₂ (22 * D.e)) := by
    rw [V.goodForms_def, ← D.goodIdempotent_def, ← D.goodForms_def]
    exact y.property
  obtain ⟨x, hx⟩ := V.surjective_goodProjTranslate_one μ e
    (D.residuePi_auxiliaryPrimePlaces_surjective ι) he ⟨y, hy⟩
  refine ⟨x, Subtype.ext ?_⟩
  rw [coe_goodProjTranslate_eq_framed]
  exact congrArg Subtype.val hx

/-- **Value formula for an equivariant lift on `D.goodProjTranslate`.** If `lift` intertwines
`principalRep` with right translation by `γ`, then its value on `D.goodProjTranslate V μ e T g z`
is the sum over `t ∈ G` of `|G| · e₀(t)` times `lift z (y * γ (t * g))`. -/
theorem lift_goodProjTranslate_apply {G' W : Type*} [Mul G'] [AddCommMonoid W] [Module ℂ W]
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    (lift : V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val) →ₗ[ℂ] G' → W)
    {γ : (∀ w : D.auxiliaryPrimePlaces, GL ι (ResidueField (w.val.adicCompletionIntegers E))) → G'}
    (g : ∀ w : D.auxiliaryPrimePlaces, GL ι (ResidueField (w.val.adicCompletionIntegers E)))
    (z : V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val))
    (hlift : ∀ t y,
      lift (V.principalRep μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι) t z) y =
        lift z (y * γ t)) (y : G') :
    letI : Fintype (∀ w : D.auxiliaryPrimePlaces,
      GL ι (ResidueField (w.val.adicCompletionIntegers E))) := Fintype.ofFinite _
    lift (D.goodProjTranslate V μ e T g z).val y =
      ∑ t, ((Nat.card (∀ w : D.auxiliaryPrimePlaces,
          GL ι (ResidueField (w.val.adicCompletionIntegers E))) : ℂ) *
        (D.goodIdempotent T ι).coeff t) • lift z (y * γ (t * g)) := by
  let : ∀ w : D.auxiliaryPrimePlaces,
      Algebra (ResidueField (w.val.adicCompletionIntegers E))
        (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) :=
    fun _ ↦ AlgebraicClosure.instAlgebra _
  rw [coe_goodProjTranslate_eq_framed, D.goodIdempotent_def]
  exact V.lift_goodProjTranslate_apply μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι)
    T (fun w ↦ w.val.asIdeal.under ℤ) (P.q₂ (22 * D.e)) lift g z hlift y

/-- **Gauge-based integrality preservation for `D.goodProjTranslate`.** If `lift` maps into
algebraic modular forms on the standard definite space and intertwines `principalRep` with right
translations integral at the primes induced by `j ∘ conj ∘ Φ`, then `D.goodProjTranslate` keeps
membership in `Φ.integralFormsOfLevel`. -/
theorem lift_goodProjTranslate_mem_integralFormsOfLevel [DecidableEq (InfinitePlace E)]
    (Φ : CMType E) {n : ℕ} (μ' : InfinitePlace E → YoungDiagram) (e' : InfinitePlace E → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT n (μ' τ))]
    {F : Type*} [NormedField F] [IsUltrametricDist F] (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F)
    {L : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {χ : L →* ℂ}
    {T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ}
    (hT : ∀ w (Q : Polynomial (ResidueField (w.val.adicCompletionIntegers E))), Irreducible Q →
      Q.natDegree ≤ Fintype.card ι →
        Set.InjOn (T w) {y | y ^ (Nat.card (ResidueField (w.val.adicCompletionIntegers E)) ^
          Q.natDegree - 1) = 1})
    (lift : V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val) →ₗ[ℂ]
      (FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevel
        (Φ.schurWeightRep n μ' e') L χ)
    {γ : (∀ w : D.auxiliaryPrimePlaces, GL ι (ResidueField (w.val.adicCompletionIntegers E))) →
      finiteAdelicUnitaryGroup E (Fin n)}
    (hγ : ∀ t, γ t ∈ integralOn E (Fin n) (Set.range fun τ : InfinitePlace E ↦
      RingHom.padicPrime (j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))) p))
    {z : V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)}
    (hlift : ∀ t y,
      (lift (V.principalRep μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι) t z)).val.val y =
        (lift z).val.val (y * γ t))
    (hz : lift z ∈ Φ.integralFormsOfLevel μ' e' p j L χ)
    (g : ∀ w : D.auxiliaryPrimePlaces, GL ι (ResidueField (w.val.adicCompletionIntegers E))) :
    lift (D.goodProjTranslate V μ e T g z).val ∈ Φ.integralFormsOfLevel μ' e' p j L χ := by
  let : ∀ w : D.auxiliaryPrimePlaces,
      Algebra (ResidueField (w.val.adicCompletionIntegers E))
        (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) :=
    fun _ ↦ AlgebraicClosure.instAlgebra _
  have he : IsIdempotentElem (SecondMoment.goodIdempotent
      (k := fun w : D.auxiliaryPrimePlaces ↦ ResidueField (w.val.adicCompletionIntegers E))
      T ι (fun w ↦ w.val.asIdeal.under ℤ) (P.q₂ (22 * D.e))) :=
    D.goodIdempotent_def T ι ▸ D.isIdempotentElem_goodIdempotent hT
  rw [coe_goodProjTranslate_eq_framed]
  exact V.lift_goodProjTranslate_mem_integralFormsOfLevel μ e
    (D.residuePi_auxiliaryPrimePlaces_surjective ι) Φ μ' e' p j he lift hγ hlift hz g

/-- **Archimedean size of a lift on `D.goodProjTranslate`.** Let `V` have rank `3 ^ D.e'` and let
`lift` map forms of principal level on `V` to functions on the standard definite unitary group of
rank at most twice the final definite rank, intertwining `principalRep` with right translation by
`γ`. If the `σ`-conjugated values of `lift z` have squared norm at most `exp B`, then the weighted
class sum at the trivial-twist chain level `D.chainLevel blocks 1` of the squared norms of the
`σ`-conjugated values of `lift (D.goodProjTranslate V μ e T g z)` is at most `exp (x ^ 99 + B)`. -/
theorem doubleCosetClassSum_norm_sq_lift_goodProjTranslate_le
    {ι' M W : Type*} [Fintype ι'] [DecidableEq ι'] [AddCommMonoid M] [Module ℂ M]
    [SeminormedAddCommGroup W] [Module ℂ W] [IsBoundedSMul ℂ W]
    (hι : Fintype.card ι = 3 ^ D.e')
    (blocks : ι' → ℕ)
    (hn : let r := (3 : ℕ) ^ D.e'
          let m := (2 : ℕ) ^ D.e
          Fintype.card ι' ≤ 2 * (r + 1 - m + m * (5 * r + 1)))
    {T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ}
    (hT : ∀ w (Q : Polynomial (ResidueField (w.val.adicCompletionIntegers E))), Irreducible Q →
      Q.natDegree ≤ Fintype.card ι →
        Set.InjOn (T w) {y | y ^ (Nat.card (ResidueField (w.val.adicCompletionIntegers E)) ^
          Q.natDegree - 1) = 1})
    (lift : V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val) →ₗ[ℂ]
      finiteAdelicUnitaryGroup E ι' → M)
    {γ : (∀ w : D.auxiliaryPrimePlaces, GL ι (ResidueField (w.val.adicCompletionIntegers E))) →
      finiteAdelicUnitaryGroup E ι'}
    {σ : ℂ ≃+* ℂ} (c : M →ₛₗ[σ.toRingHom] W)
    (g : ∀ w : D.auxiliaryPrimePlaces, GL ι (ResidueField (w.val.adicCompletionIntegers E)))
    (z : V.principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)) {B : ℝ}
    (hlift : ∀ t y,
      lift (V.principalRep μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι) t z) y =
        lift z (y * γ t))
    (hB : ∀ y, ‖c (lift z y)‖ ^ 2 ≤ exp B) :
    doubleCosetClassSum (FramedHermitianSpace.standard E ι').finiteRationalPoints
      (D.chainLevel blocks 1)
      (fun y ↦ ‖c (lift (D.goodProjTranslate V μ e T g z).val y)‖ ^ 2) ≤
      exp ((x : ℝ) ^ 99 + B) := by
  let R (w : D.auxiliaryPrimePlaces) := ResidueField (w.val.adicCompletionIntegers E)
  let : Fintype (∀ w : D.auxiliaryPrimePlaces, GL ι (R w)) := Fintype.ofFinite _
  have hclass :=
    D.finite_and_natCard_doubleCosetQuotient_standard_le_exp_of_principalUnitaryLevel_le hn
      (D.principalUnitaryLevel_le_chainLevel_one blocks)
  have : Finite (DoubleCoset.Quotient
      ((FramedHermitianSpace.standard E ι').finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E ι'))
      (D.chainLevel blocks 1 : Set (finiteAdelicUnitaryGroup E ι'))) := hclass.1
  let eι : ι ≃ Fin (3 ^ D.e') := Fintype.equivFinOfCardEq hι
  let equiv : (∀ w : D.auxiliaryPrimePlaces, GL ι (R w)) ≃
      ∀ w : D.auxiliaryPrimePlaces, GL (Fin (3 ^ D.e')) (R w) :=
    Equiv.piCongrRight fun _ ↦ (Matrix.GeneralLinearGroup.reindex _ eι).toEquiv
  have hc : D.goodIdempotent T ι ∈ Subring.center _ :=
    Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp (D.goodIdempotent_mem_center T ι))
  have h := D.doubleCosetClassSum_norm_sq_lift_card_nsmul_asAlgebraHom_apply_le R hclass.2
    D.prod_natCard_auxiliaryResidueField_eq.le equiv
    (V.principalRep μ e (D.residuePi_auxiliaryPrimePlaces_surjective ι)) lift (γ := γ)
    (D.isIdempotentElem_goodIdempotent hT) hc c g z hlift hB
  simpa only [coe_goodProjTranslate_apply, Nat.card_eq_fintype_card,
    Nat.cast_smul_eq_nsmul ℂ] using h

end GoodForms

end TauCeti.OneSidedBound.AdmissibleData
