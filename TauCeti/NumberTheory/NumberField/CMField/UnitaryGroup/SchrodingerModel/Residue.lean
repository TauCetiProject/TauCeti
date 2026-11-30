/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Data.Fintype.Pi
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SchrodingerModel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Residue
import Mathlib.Analysis.Normed.Ring.Finite

/-!
# Residue expansion of a Schrödinger vacuum

A finite Schrödinger modulation of the integral box is a sum of its residue indicators.
If the modulating vector has denominator dividing the modulus on the selected places,
the coefficients are roots of unity, so they cost nothing in a nonarchimedean norm.
This is the finite-place step of the indicator expansion used in
`New.Data.exists_norm_le_norm_indicatorDatum` in
`grh/src/New/Derivatives/Sharpness/BoundAttained.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n]

local notation "O" => integralAdeles (𝓞 E) E
local notation "A" => 𝔸ᶠ[E]
local notation "Q(" δ ")" => O ⧸ completedIdeal E (Ideal.span {δ})
local notation "red(" δ ")" => Ideal.Quotient.mk (completedIdeal E (Ideal.span {δ}))

/-- The character on integral vectors defined by `u` is constant on residue classes
modulo `δ` when each `δ * u i` is integral. -/
private theorem phase_eq_of_reduction_eq (δ : 𝓞 E) {u : n → A}
    (hu : ∀ i, algebraMap (𝓞 E) A δ * u i ∈ O) {x y : n → O}
    (heq : ∀ i, red(δ) (x i) = red(δ) (y i)) :
    W.selfDualAddChar (u ⬝ᵥ fun i ↦ (x i : A)) =
      W.selfDualAddChar (u ⬝ᵥ fun i ↦ (y i : A)) := by
  have hmem (i : n) : x i - y i ∈ Ideal.span {algebraMap (𝓞 E) O δ} := by
    simpa only [completedIdeal_def, Ideal.map_span, Set.image_singleton] using
      Ideal.Quotient.eq.mp (heq i)
  have hdiff : (u ⬝ᵥ fun i ↦ (x i : A)) - (u ⬝ᵥ fun i ↦ (y i : A)) ∈ O := by
    rw [← dotProduct_sub]
    refine Subalgebra.sum_mem _ fun i _ ↦ ?_
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (hmem i)
    have hai := congrArg (fun z : O ↦ (z : A)) ha
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_algebraMap] at hai
    rw [Pi.sub_apply, hai, ← mul_assoc, mul_comm (u i)]
    exact mul_mem (hu i) a.property
  rw [← sub_add_cancel (u ⬝ᵥ fun i ↦ (x i : A)) (u ⬝ᵥ fun i ↦ (y i : A)),
    AddChar.map_add_eq_mul, W.selfDualAddChar_eq_one_of_mem hdiff, one_mul]

/-- The phase of a modulation of denominator `δ`, as an additive character of the vector
residue group. -/
private def residuePhase (δ : 𝓞 E) (u : n → A)
    (hu : ∀ i, algebraMap (𝓞 E) A δ * u i ∈ O) : AddChar (n → Q(δ)) Circle := by
  let r : Q(δ) → O := Function.surjInv Ideal.Quotient.mk_surjective
  have hr : Function.RightInverse r (red(δ)) := Function.rightInverse_surjInv _
  refine ⟨fun a ↦ W.selfDualAddChar (u ⬝ᵥ fun i ↦ (r (a i) : A)), ?_, ?_⟩
  · have hzero (i : n) : red(δ) (r ((0 : n → Q(δ)) i)) = red(δ) ((0 : n → O) i) := by
      rw [Pi.zero_apply, Pi.zero_apply, hr 0, map_zero]
    rw [W.phase_eq_of_reduction_eq δ hu hzero]
    simp
  · intro a b
    have hadd (i : n) : red(δ) (r ((a + b) i)) = red(δ) (r (a i) + r (b i)) := by
      rw [hr _, map_add, hr _, hr _, Pi.add_apply]
    rw [W.phase_eq_of_reduction_eq δ hu hadd, ← AddChar.map_add_eq_mul, ← dotProduct_add]
    simp only [Subalgebra.coe_add]
    rfl

/-- The descended phase evaluates to the original phase on every integral lift. -/
private theorem residuePhase_reduce (δ : 𝓞 E) (u : n → A)
    (hu : ∀ i, algebraMap (𝓞 E) A δ * u i ∈ O) (z : n → O) :
    W.residuePhase δ u hu (fun i ↦ red(δ) (z i)) =
      W.selfDualAddChar (u ⬝ᵥ fun i ↦ (z i : A)) := by
  refine W.phase_eq_of_reduction_eq δ hu fun i ↦ ?_
  exact Function.rightInverse_surjInv Ideal.Quotient.mk_surjective _

/-- In the Schrödinger model above `S`, a conjugate-side shift of the integral box is a
sum of residue indicators. If `δ` clears the phase denominators at `S`, all coefficients
have order dividing the cardinality of the scalar residue ring. -/
theorem exists_schrodingerAct_star_smul_integralBox_eq_sum
    (S : Set (HeightOneSpectrum (𝓞 E))) (δ : 𝓞 E) [Fintype (Q(δ))] [DecidableEq n]
    (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (y : n → A) (hy : ∀ i, algebraMap (𝓞 E) A δ * (star y i * indicatorOne S) ∈ O) :
    ∃ c : (n → Q(δ)) → ℂ, (∀ a, c a ^ Fintype.card (Q(δ)) = 1) ∧
      W.schrodingerAct (indicatorOne (K := E) S) (star (indicatorOne (K := E) S) • y)
        (((integralBox (K := E) (ι := n) S : Set (n → A))).indicator 1) =
        ∑ a, c a • integralBoxResidueIndicator (K := E) S (Ideal.span {δ}) a := by
  classical
  let u : n → A := fun i ↦ star y i * indicatorOne S
  have hproj (x : n → A) : u ⬝ᵥ x = star y ⬝ᵥ (indicatorOne (K := E) S • x) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, u, mul_assoc]
  let χ := W.residuePhase δ u hy
  have hpow (a : n → Q(δ)) : χ a ^ Fintype.card (Q(δ)) = 1 := by
    rw [← χ.map_nsmul_eq_pow]
    have h : Fintype.card (Q(δ)) • a = 0 := funext fun i ↦ card_nsmul_eq_zero (x := a i)
    rw [h, AddChar.map_zero_eq_one]
  refine ⟨fun a ↦ χ a, fun a ↦ by rw [← Circle.coe_pow, hpow a, Circle.coe_one], ?_⟩
  rw [W.schrodingerAct_star_smul hS (fun x ↦ ?_) y]
  · funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ integralBox (K := E) S
    · rw [Set.indicator_of_mem hx, Pi.one_apply, ← hproj]
      simp only [integralBoxResidueIndicator_of_mem S _ _ hx, Set.indicator_apply,
        Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, χ, W.residuePhase_reduce]
      congr 1
      rw [projectPlaces_eq_smul]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, u]
      have he := (isIdempotentElem_indicatorOne (K := E) S).eq
      apply congrArg W.selfDualAddChar
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_assoc, mul_assoc, ← mul_assoc (indicatorOne (K := E) S), he]
    · rw [Set.indicator_of_notMem hx, mul_zero]
      simp [integralBoxResidueIndicator_of_notMem S _ _ hx]
  · simp only [Set.indicator_apply, SetLike.mem_coe, projectPlaces_mem_integralBox, Pi.one_apply]

/-- The value of a linear functional on a finite modulation of the box is no larger, in
any ultrametric realization of the scalars, than its value on some residue indicator. -/
theorem exists_norm_map_schrodingerAct_star_smul_integralBox_le
    (S : Set (HeightOneSpectrum (𝓞 E))) (δ : 𝓞 E) [Finite (Q(δ))]
    (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (y : n → A) (hy : ∀ i, algebraMap (𝓞 E) A δ * (star y i * indicatorOne S) ∈ O)
    (L : ((n → A) → ℂ) →ₗ[ℂ] ℂ) {F : Type*} [NormedField F] [IsUltrametricDist F]
    (σ : ℂ →+* F) :
    ∃ a : n → Q(δ),
      ‖σ (L (W.schrodingerAct (indicatorOne (K := E) S) (star (indicatorOne (K := E) S) • y)
        ((integralBox (K := E) (ι := n) S : Set (n → A)).indicator 1)))‖ ≤
        ‖σ (L (integralBoxResidueIndicator (K := E) S (Ideal.span {δ}) a))‖ := by
  classical
  let := Fintype.ofFinite (Q(δ))
  obtain ⟨c, hc, heq⟩ := W.exists_schrodingerAct_star_smul_integralBox_eq_sum S δ hS y hy
  obtain ⟨a, ha⟩ := Finite.exists_max fun b : n → Q(δ) ↦
    ‖σ (L (integralBoxResidueIndicator (K := E) S (Ideal.span {δ}) b))‖
  refine ⟨a, ?_⟩
  simp only [heq, map_sum, map_smul, smul_eq_mul, map_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun b _ ↦ ?_
  have hb : ‖σ (c b)‖ = 1 :=
    (σ.isOfFinOrder (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Fintype.card_pos, hc b⟩)).norm_eq_one
  simpa only [norm_mul, hb, one_mul] using ha b

end TauCeti.WeilData
