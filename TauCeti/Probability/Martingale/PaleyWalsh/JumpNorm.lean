/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
public import TauCeti.Probability.Process.Filtration.Comp
import Mathlib.MeasureTheory.Function.FactorsThrough
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Martingale.Basic

/-!
# Predictable jump norms on finite fair-bit filtrations

A finite fair-bit filtration reveals one independent fair bit at each positive time until
its last split, and then stays flat. Its levels may agree with the bit-prefix sigma-algebras
only up to null sets. Such a filtration can live on a finite probability space, which cannot
carry an infinite independent fair-bit sequence.

`TauCeti.BinaryFiltrationThrough` describes this situation through an integer horizon.
Every martingale on it has predictable jump norms through that horizon: on a splitting step
the two children carry opposite differences, and on a flat step the difference vanishes.
This supplies the predictable majorant for maximal transform estimates on finite binary tests.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§3.1 and 3.5, in particular Lemma 3.5.15.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace TauCeti

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A filtration reveals finitely many independent fair bits, one per positive time, and
stays flat after the last split, through time `b`. Its levels agree with the corresponding
prefix sigma-algebras up to null sets. Bits after the last split are unrestricted.
The number of splits is at most `b.toNat`, so negative horizons have no splits. -/
def BinaryFiltrationThrough (μ : Measure Ω) (F : Filtration ℤ m) (b : ℤ) : Prop :=
  ∃ (N : ℕ) (r : ℕ → Ω → Bool), N ≤ b.toNat ∧ (∀ i, Measurable (r i)) ∧
    iIndepFun (fun i : Fin N ↦ r i) μ ∧
    (∀ i < N, ∀ e, μ (r i ⁻¹' {e}) = 2⁻¹) ∧
    ∀ j ≤ b,
      (∀ s, MeasurableSet[F j] s → ∃ A, MeasurableSet[MeasurableSpace.comap
        (bitPrefix r (min j.toNat N)) inferInstance] A ∧ s =ᵐ[μ] A) ∧
      (∀ s, MeasurableSet[MeasurableSpace.comap
        (bitPrefix r (min j.toNat N)) inferInstance] s →
        ∃ A, MeasurableSet[F j] A ∧ s =ᵐ[μ] A)

/-- A finite binary filtration is characterized by finite independence and fairness, and
agreement up to null sets with the bit-prefix sigma-algebras, in both directions. -/
theorem binaryFiltrationThrough_iff {F : Filtration ℤ m} {b : ℤ} :
    BinaryFiltrationThrough μ F b ↔
      ∃ (N : ℕ) (r : ℕ → Ω → Bool), N ≤ b.toNat ∧ (∀ i, Measurable (r i)) ∧
        iIndepFun (fun i : Fin N ↦ r i) μ ∧
        (∀ i < N, ∀ e, μ (r i ⁻¹' {e}) = 2⁻¹) ∧ ∀ j ≤ b,
          (∀ s, MeasurableSet[F j] s → ∃ A, MeasurableSet[MeasurableSpace.comap
            (bitPrefix r (min j.toNat N)) inferInstance] A ∧ s =ᵐ[μ] A) ∧
          (∀ s, MeasurableSet[MeasurableSpace.comap
            (bitPrefix r (min j.toNat N)) inferInstance] s →
            ∃ A, MeasurableSet[F j] A ∧ s =ᵐ[μ] A) := Iff.rfl

/-- Stopping a finite independent fair-bit filtration at its last split gives a finite
binary filtration. No independence or fairness is required of the later bits. -/
theorem binaryFiltrationThrough_comp_min {r : ℕ → Ω → Bool}
    (hr : ∀ i, Measurable (r i)) {N : ℕ} {b : ℤ} (hb : N ≤ b.toNat)
    (hind : iIndepFun (fun i : Fin N ↦ r i) μ)
    (hfair : ∀ i < N, ∀ e, μ (r i ⁻¹' {e}) = 2⁻¹) :
    BinaryFiltrationThrough μ
      ((binaryFiltration hr).comp (τ := fun j : ℤ ↦ min j N)
        (monotone_id.min monotone_const))
      b := by
  refine ⟨N, r, hb, hr, hind, hfair, fun j _ ↦ ?_⟩
  have hmin : (min j (N : ℤ)).toNat = min j.toNat N := by omega
  have hspace : ((binaryFiltration hr).comp (τ := fun j : ℤ ↦ min j N)
      (monotone_id.min monotone_const)) j =
      MeasurableSpace.comap (bitPrefix r (min j.toNat N)) inferInstance := by
    rw [Filtration.comp_apply, binaryFiltration_apply, hmin]
  rw [hspace]
  exact ⟨fun s hs ↦ ⟨s, hs, .rfl⟩, fun s hs ↦ ⟨s, hs, .rfl⟩⟩

/-- A difference determined by a finite bit prefix, with conditional mean zero before
the last independent fair bit is revealed, has a norm measurable before that revelation.
The measurability and mean-zero conditions may hold only almost everywhere. -/
theorem aestronglyMeasurable_norm_of_condExp_eq_zero_fair_bit
    [IsProbabilityMeasure μ] {r : ℕ → Ω → Bool} (n : ℕ)
    (hr : Measurable (bitPrefix r n)) (hn : Measurable (r n))
    (hind : IndepFun (bitPrefix r n) (r n) μ)
    (hfair : ∀ e, μ (r n ⁻¹' {e}) = 2⁻¹) {d : Ω → E}
    (hd : AEStronglyMeasurable[MeasurableSpace.comap (bitPrefix r (n + 1))
      inferInstance] d μ)
    (hzero : μ[d | MeasurableSpace.comap (bitPrefix r n) inferInstance] =ᵐ[μ] 0) :
    AEStronglyMeasurable[MeasurableSpace.comap (bitPrefix r n) inferInstance]
      (fun ω ↦ ‖d ω‖) μ := by
  obtain ⟨φ, -, hφ⟩ := hd.stronglyMeasurable_mk.exists_eq_measurable_comp
  have hdφ : d =ᵐ[μ] φ ∘ bitPrefix r (n + 1) := hd.ae_eq_mk.trans (.of_forall fun ω ↦ congrFun hφ ω)
  have hmean := condExp_comap_bitPrefix_succ_ae_eq n hr hn hind hfair φ
  have hsum : ∀ᵐ ω ∂μ, φ (Fin.snoc (bitPrefix r n ω) true) +
      φ (Fin.snoc (bitPrefix r n ω) false) = 0 := by
    filter_upwards [hmean, (condExp_congr_ae hdφ).symm.trans hzero] with ω h₁ h₂
    have h := h₁.symm.trans h₂
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  refine (StronglyMeasurable.of_discrete.comp_measurable (comap_measurable _)
    (f := fun e ↦ ‖φ (Fin.snoc e true)‖)).aestronglyMeasurable.congr ?_
  filter_upwards [hdφ, hsum] with ω hdω hs
  simp only [Function.comp_apply, bitPrefix_succ] at hdω
  simp only [Function.comp_apply]
  rw [hdω]
  cases r n ω
  · rw [eq_neg_of_add_eq_zero_right hs, norm_neg]
  · rfl

namespace BinaryFiltrationThrough

variable {F : Filtration ℤ m} {b : ℤ}

/-- Finite independence in a binary filtration includes normalization of the measure,
also when there are no splits. -/
theorem isProbabilityMeasure (hF : BinaryFiltrationThrough μ F b) : IsProbabilityMeasure μ := by
  obtain ⟨_, _, _, _, hind, _, _⟩ := binaryFiltrationThrough_iff.mp hF
  exact hind.isProbabilityMeasure

/-- Every jump through the horizon of a finite binary filtration has a predictable norm,
including after its last split and at nonpositive times. The underlying probability space
may be finite, and the level sigma-algebras need only agree with the bit prefixes up to
null sets. -/
theorem aestronglyMeasurable_norm_sub
    (hF : BinaryFiltrationThrough μ F b) {f : ℤ → Ω → E} (hf : Martingale f F μ)
    {j : ℤ} (hj : j ≤ b) :
    AEStronglyMeasurable[F (j - 1)] (fun ω ↦ ‖f j ω - f (j - 1) ω‖) μ := by
  obtain ⟨N, r, -, hr, hind, hfair, hlevel⟩ := hF
  have := hind.isProbabilityMeasure
  have hj' : j - 1 ≤ b := by omega
  have hcond (i : ℤ) (hi : i ≤ b) (u : Ω → E) :=
    MeasureTheory.condExp_ae_eq_condExp_of_forall_exists_ae_eq (f := u) (F.le i)
      (measurable_bitPrefix (fun k ↦ hr k)).comap_le (hlevel i hi).1 (hlevel i hi).2
  let d : Ω → E := f j - f (j - 1)
  have hdint : Integrable d μ := (hf.integrable j).sub (hf.integrable (j - 1))
  have hdzero : μ[d | F (j - 1)] =ᵐ[μ] 0 := by
    simpa only [sub_self] using hf.condExp_sub_ae_eq le_rfl (show j - 1 ≤ j by omega)
  have hdm : AEStronglyMeasurable[MeasurableSpace.comap
      (bitPrefix r (min j.toNat N)) inferInstance] d μ := by
    have hfix := condExp_of_stronglyMeasurable (F.le j)
      ((hf.stronglyAdapted j).sub ((hf.stronglyAdapted (j - 1)).mono (F.mono (by omega)))) hdint
    exact stronglyMeasurable_condExp.aestronglyMeasurable.congr
      ((hcond j hj d).symm.trans (.of_forall fun ω ↦ congrFun hfix ω))
  by_cases hsplit : 0 < j ∧ j ≤ N
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j - 1 by omega)
    have hnN : n < N := by omega
    have hcur : min j.toNat N = n + 1 := by omega
    have hprev : min (j - 1).toNat N = n := by omega
    rw [hcur] at hdm
    have hzero := (hcond (j - 1) hj' d).symm.trans hdzero
    rw [hprev] at hzero
    have hm := aestronglyMeasurable_norm_of_condExp_eq_zero_fair_bit n
      (measurable_bitPrefix (fun i ↦ hr i)) (hr n)
      (indepFun_bitPrefix (fun i ↦ hr i) hind ⟨n, hnN⟩) (hfair n hnN) hdm hzero
    have hnormint := hdint.norm
    have hnormcond := MeasureTheory.condExp_ae_eq_condExp_of_forall_exists_ae_eq
      (f := fun ω ↦ ‖d ω‖) (F.le (j - 1))
      (measurable_bitPrefix (fun k ↦ hr k)).comap_le (hlevel (j - 1) hj').1 (hlevel (j - 1) hj').2
    rw [hprev] at hnormcond
    exact stronglyMeasurable_condExp.aestronglyMeasurable.congr
      (hnormcond.trans (condExp_of_aestronglyMeasurable'
        (measurable_bitPrefix (fun i ↦ hr i)).comap_le hm hnormint))
  · have hflat : min j.toNat N = min (j - 1).toNat N := by omega
    rw [hflat] at hdm
    have hzero := (hcond (j - 1) hj' d).symm.trans hdzero
    have hdz : d =ᵐ[μ] 0 :=
      (condExp_of_aestronglyMeasurable' (measurable_bitPrefix (fun i ↦ hr i)).comap_le
        hdm hdint).symm.trans hzero
    exact (stronglyMeasurable_const (b := (0 : ℝ))).aestronglyMeasurable.congr
      (hdz.mono fun ω hω ↦ by simp only [d, Pi.sub_apply, Pi.zero_apply] at hω; simp [hω])

end BinaryFiltrationThrough

end TauCeti
