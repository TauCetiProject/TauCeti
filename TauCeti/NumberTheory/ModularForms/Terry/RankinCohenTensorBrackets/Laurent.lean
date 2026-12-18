/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.RankinCohenTensorBrackets.Growth

/-!
# Laurent expansions of Rankin–Cohen tensor brackets

This file proves the actual normally convergent paired expansion, carried coefficient formula, and
explicit lower cutoff for the all-order bracket.
-/

@[expose] public noncomputable section

open Asymptotics Complex Filter Function Matrix.SpecialLinearGroup ModularForm UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm TensorProduct Topology

namespace HasSum

variable {𝕜 V W T : Type*} [NontriviallyNormedField 𝕜]

/-! ## Infinite sums under continuous bilinear maps -/

/-- A continuous bilinear map takes two independent vector-valued sums to their genuine double
series.  Tensor coordinates below are an instance of this general result; formulating the analytic
lemma this way avoids imposing a second, non-definitional module structure on the native algebraic
tensor product. -/
theorem map₂_of_summable
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [NormedAddCommGroup T] [NormedSpace 𝕜 T]
    {ι κ : Type*} {f : ι → V} {g : κ → W} {x : V} {y : W}
    (B : V →L[𝕜] W →L[𝕜] T)
    (hf : HasSum f x) (hg : HasSum g y)
    (hfg : Summable (fun z : ι × κ ↦ B (f z.1) (g z.2))) :
    HasSum (fun z : ι × κ ↦ B (f z.1) (g z.2)) (B x y) := by
  have houter : HasSum (fun i ↦ B (f i) y) (B x y) :=
    (ContinuousLinearMap.apply 𝕜 T y).hasSum (B.hasSum hf)
  have hinner : ∀ i, HasSum (fun j ↦ B (f i) (g j)) (B (f i) y) :=
    fun i ↦ (B (f i)).hasSum hg
  have hall := hfg.hasSum
  have hfiber : HasSum (fun i ↦ B (f i) y)
      (∑' z : ι × κ, B (f z.1) (g z.2)) := by
    apply HasSum.prod_fiberwise hall
    exact hinner
  have hsum : B x y = ∑' z : ι × κ, B (f z.1) (g z.2) := houter.unique hfiber
  rw [← hsum] at hall
  exact hall

/-- Two genuine sums with summable norms can be paired continuously without completeness
of the target space. Finite rectangular sums converge to the paired input limits. -/
theorem map₂_of_summable_norm
    {ι κ : Type*}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [NormedAddCommGroup T] [NormedSpace 𝕜 T]
    {f : ι → V} {g : κ → W} {x : V} {y : W}
    (B : V →L[𝕜] W →L[𝕜] T)
    (hf : HasSum f x) (hg : HasSum g y)
    (hnf : Summable (fun i ↦ ‖f i‖)) (hng : Summable (fun j ↦ ‖g j‖)) :
    HasSum (fun z : ι × κ ↦ B (f z.1) (g z.2)) (B x y) := by
  classical
  have hmajor : Summable (fun z : ι × κ ↦ ‖B‖ * ‖f z.1‖ * ‖g z.2‖) :=
    by simpa only [mul_assoc] using
      (hnf.mul_of_nonneg hng (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_left ‖B‖
  have hnorm : Summable (fun z : ι × κ ↦ ‖B (f z.1) (g z.2)‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun z ↦ B.le_opNorm₂ (f z.1) (g z.2)) hmajor
  apply hasSum_of_subseq_of_summable hnorm tendsto_finsetProd_atTop
  rw [← prod_atTop_atTop_eq]
  have hprod := Tendsto.prodMap hf hg
  rw [← nhds_prod_eq] at hprod
  convert! B.continuous₂.continuousAt.tendsto.comp hprod using 1
  ext p
  simpa [Function.uncurry, Finset.sum_product] using
    (Finset.sum_comm (s := p.1) (t := p.2) (f := fun i j ↦ B (f i) (g j)))

end HasSum

namespace TauCeti.RankinCohen

variable {V W V' W' T : Type*}

/-! ## Shifted Laurent coefficients with a rational shift denominator -/

/-- A rational shift representative whose half-open range condition implies that its integral
denominator is positive. -/
structure RationalShift (h : ℕ) where
  /-- The integral numerator of the shift. -/
  val : ℕ
  /-- The representative lies in `[0,h)`. -/
  isLt : val < h

/-- The integer carry produced when two shift representatives are added and renormalised. -/
def shiftCarry {h : ℕ} (a b : RationalShift h) : ℕ := (a.val + b.val) / h

/-- The renormalised representative of the sum of two shifts. -/
def addShift {h : ℕ} (a b : RationalShift h) : RationalShift h where
  val := (a.val + b.val) % h
  isLt := Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)

/-- Adding two shifted exponents produces the renormalised shift together with an explicit
integer carry. -/
theorem shiftCarry_add_addShift {h : ℕ} (a b : RationalShift h) :
    shiftCarry a b * h + (addShift a b).val = a.val + b.val := by
  simpa [shiftCarry, addShift, Nat.mul_comm] using Nat.div_add_mod (a.val + b.val) h

/-- The frequency multiplying a Laurent coefficient after one ordinary normalised derivative. -/
def shiftedFrequency (h : ℕ) (a : RationalShift h) (m : ℤ) : ℂ :=
  (m : ℂ) + (a.val : ℂ) / (h : ℂ)

/-- Shift renormalisation preserves the sum of frequencies, with the carry translated into the
integer coefficient index. -/
theorem shiftedFrequency_add {h : ℕ} (a b : RationalShift h) (m q : ℤ) :
    shiftedFrequency h a m + shiftedFrequency h b q =
      shiftedFrequency h (addShift a b) (m + q + shiftCarry a b) := by
  have hh : 0 < h := lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  have hhℂ : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hcarry := congrArg (fun x : ℕ ↦ (x : ℂ)) (shiftCarry_add_addShift a b)
  push_cast at hcarry
  rw [shiftedFrequency, shiftedFrequency, shiftedFrequency]
  push_cast
  field_simp [hhℂ]
  linear_combination -hcarry

/-- Ordinary normalized frequency in the strict-width cusp coordinate. -/
def cuspFrequency (w h : ℕ) (a : RationalShift h) (m : ℤ) : ℂ :=
  shiftedFrequency h a m / (w : ℂ)

/-- Shift carry is unchanged by passing to the strict-width coordinate. -/
theorem cuspFrequency_add (w : ℕ) {h : ℕ} (a b : RationalShift h) (m q : ℤ) :
    cuspFrequency w h a m + cuspFrequency w h b q =
      cuspFrequency w h (addShift a b) (m + q + shiftCarry a b) := by
  simp only [cuspFrequency, ← add_div, shiftedFrequency_add]

/-- The exponential monomial with strict-width frequency `(m+a/h)/w`. -/
def shiftedLaurentTerm [NormedAddCommGroup V] [NormedSpace ℂ V]
    (w : ℕ) {h : ℕ} (a : RationalShift h) (A : ℤ → V) (m : ℤ) : ℍ → V :=
  fun τ ↦ Complex.exp (2 * (Real.pi : ℂ) * I * cuspFrequency w h a m * (τ : ℂ)) • A m

/-- Independently supplied shifted Laurent data, including genuine normal convergence on every
compact subset and the termwise formula for every ordinary jet. Actual cusp applications use
positive strict width `w`; the statements also admit the totalized-division extension `w = 0`.
The shift denominator is positive because its representative lies in `[0,h)`. -/
structure HasNormallyConvergentShiftedLaurentExpansion
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (w h : ℕ) (a : RationalShift h) (n₀ : ℤ) (A : ℤ → V) (F : ℍ → V) : Prop where
  /-- Coefficients vanish below the independently supplied lower cutoff. -/
  coeff_eq_zero_of_lt : ∀ m < n₀, A m = 0
  /-- Every ordinary jet is represented by the frequency-weighted shifted series. -/
  hasSum_jet : ∀ (r : ℕ) (τ : ℍ), HasSum
    (fun m : ℤ ↦ cuspFrequency w h a m ^ r • shiftedLaurentTerm w a A m τ) (jet r F τ)
  /-- The jet series is normally convergent on every nonempty compact subset. -/
  normal_summable : ∀ (r : ℕ) (K : Set ℍ), K.Nonempty → IsCompact K → Summable
    (fun m : ℤ ↦ sSup ((fun τ : ℍ ↦
      ‖cuspFrequency w h a m ^ r • shiftedLaurentTerm w a A m τ‖) '' K))

/-- Normal convergence on compact sets gives absolute summability at each individual point. -/
theorem HasNormallyConvergentShiftedLaurentExpansion.summable_norm_jetTerm
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {w h : ℕ} {a : RationalShift h} {n₀ : ℤ} {A : ℤ → V} {F : ℍ → V}
    (H : HasNormallyConvergentShiftedLaurentExpansion w h a n₀ A F)
    (r : ℕ) (τ : ℍ) : Summable (fun m : ℤ ↦
      ‖cuspFrequency w h a m ^ r • shiftedLaurentTerm w a A m τ‖) := by
  simpa using H.normal_summable r {τ} (Set.singleton_nonempty τ) isCompact_singleton

/-- Two independently supplied normally convergent jet expansions stay absolutely summable after
any continuous bilinear pairing.  Applying this to tensor-basis coordinate pairings gives the
native tensor coefficient formula without choosing a second module structure on the tensor. -/
theorem HasNormallyConvergentShiftedLaurentExpansion.summable_map₂_jetTerm
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    {w h : ℕ} {a b : RationalShift h} {nF nG : ℤ}
    {A : ℤ → V} {B : ℤ → W} {F : ℍ → V} {G : ℍ → W}
    (HF : HasNormallyConvergentShiftedLaurentExpansion w h a nF A F)
    (HG : HasNormallyConvergentShiftedLaurentExpansion w h b nG B G)
    (B₂ : V →L[ℂ] W →L[ℂ] T) (r s : ℕ) (τ : ℍ) : Summable (fun z : ℤ × ℤ ↦
      B₂ (cuspFrequency w h a z.1 ^ r • shiftedLaurentTerm w a A z.1 τ)
        (cuspFrequency w h b z.2 ^ s • shiftedLaurentTerm w b B z.2 τ)) := by
  exact (HasSum.map₂_of_summable_norm B₂ (HF.hasSum_jet r τ) (HG.hasSum_jet s τ)
    (HF.summable_norm_jetTerm r τ) (HG.summable_norm_jetTerm s τ)).summable

/-- On every nonempty compact set, the paired jet terms admit a summable uniform majorant
constructed from the two input normal-convergence majorants. -/
theorem HasNormallyConvergentShiftedLaurentExpansion.exists_compactMajorant_map₂_jetTerm
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    {w h : ℕ} {a b : RationalShift h} {nF nG : ℤ}
    {A : ℤ → V} {B : ℤ → W} {F : ℍ → V} {G : ℍ → W}
    (HF : HasNormallyConvergentShiftedLaurentExpansion w h a nF A F)
    (HG : HasNormallyConvergentShiftedLaurentExpansion w h b nG B G)
    (B₂ : V →L[ℂ] W →L[ℂ] T) (r s : ℕ) (K : Set ℍ)
    (hKne : K.Nonempty) (hK : IsCompact K) :
    ∃ M : ℤ × ℤ → ℝ, Summable M ∧ ∀ z : ℤ × ℤ, ∀ τ ∈ K,
      ‖B₂ (cuspFrequency w h a z.1 ^ r • shiftedLaurentTerm w a A z.1 τ)
        (cuspFrequency w h b z.2 ^ s • shiftedLaurentTerm w b B z.2 τ)‖ ≤ M z := by
  let MF : ℤ → ℝ := fun m ↦ sSup ((fun τ : ℍ ↦
    ‖cuspFrequency w h a m ^ r • shiftedLaurentTerm w a A m τ‖) '' K)
  let MG : ℤ → ℝ := fun q ↦ sSup ((fun τ : ℍ ↦
    ‖cuspFrequency w h b q ^ s • shiftedLaurentTerm w b B q τ‖) '' K)
  let M : ℤ × ℤ → ℝ := fun z ↦ ‖B₂‖ * MF z.1 * MG z.2
  have hMFcont (m : ℤ) : Continuous (fun τ : ℍ ↦
      ‖cuspFrequency w h a m ^ r • shiftedLaurentTerm w a A m τ‖) := by
    simp only [shiftedLaurentTerm, norm_smul]
    fun_prop
  have hMGcont (q : ℤ) : Continuous (fun τ : ℍ ↦
      ‖cuspFrequency w h b q ^ s • shiftedLaurentTerm w b B q τ‖) := by
    simp only [shiftedLaurentTerm, norm_smul]
    fun_prop
  have hMF_nonneg (m : ℤ) : 0 ≤ MF m := by
    obtain ⟨τ, hτ⟩ := hKne
    exact (norm_nonneg _).trans (le_csSup
      (hK.image (hMFcont m)).bddAbove ⟨τ, hτ, rfl⟩)
  have hMG_nonneg (q : ℤ) : 0 ≤ MG q := by
    obtain ⟨τ, hτ⟩ := hKne
    exact (norm_nonneg _).trans (le_csSup
      (hK.image (hMGcont q)).bddAbove ⟨τ, hτ, rfl⟩)
  refine ⟨M, ?_, fun z τ hτ ↦ ?_⟩
  · simpa only [M, MF, MG, mul_assoc] using
      ((HF.normal_summable r K hKne hK).mul_of_nonneg
        (HG.normal_summable s K hKne hK) hMF_nonneg hMG_nonneg).mul_left ‖B₂‖
  · have hFle : ‖cuspFrequency w h a z.1 ^ r • shiftedLaurentTerm w a A z.1 τ‖ ≤
        MF z.1 := le_csSup (hK.image (hMFcont z.1)).bddAbove ⟨τ, hτ, rfl⟩
    have hGle : ‖cuspFrequency w h b z.2 ^ s • shiftedLaurentTerm w b B z.2 τ‖ ≤
        MG z.2 := le_csSup (hK.image (hMGcont z.2)).bddAbove ⟨τ, hτ, rfl⟩
    calc
      _ ≤ ‖B₂‖ * ‖cuspFrequency w h a z.1 ^ r • shiftedLaurentTerm w a A z.1 τ‖ *
          ‖cuspFrequency w h b z.2 ^ s • shiftedLaurentTerm w b B z.2 τ‖ :=
        B₂.le_opNorm₂ _ _
      _ ≤ ‖B₂‖ * MF z.1 *
          ‖cuspFrequency w h b z.2 ^ s • shiftedLaurentTerm w b B z.2 τ‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hFle (norm_nonneg B₂)) (norm_nonneg _)
      _ ≤ ‖B₂‖ * MF z.1 * MG z.2 := by
        exact mul_le_mul_of_nonneg_left hGle (mul_nonneg (norm_nonneg B₂) (hMF_nonneg z.1))
      _ = M z := rfl

/-- The unnormalised lower cutoff adds before the shift carry is introduced. -/
theorem add_lowerCutoff {nF nG mF mG : ℤ} (hF : nF ≤ mF) (hG : nG ≤ mG) :
    nF + nG ≤ mF + mG := by
  omega

/-- After shift renormalisation, the output cutoff is translated by the same explicit carry. -/
theorem add_lowerCutoff_withCarry {h : ℕ} (a b : RationalShift h) {nF nG mF mG : ℤ}
    (hF : nF ≤ mF) (hG : nG ≤ mG) :
    nF + nG + shiftCarry a b ≤ mF + mG + shiftCarry a b := by
  omega

/-- The contribution of input index `m` to output index `p` in the shifted Laurent coefficient
of the order-`n` bracket.  The second input index contains the integer carry explicitly. -/
def shiftedLaurentSummand [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (w : ℕ) {h : ℕ} (a b : RationalShift h) (k l n : ℕ) (A : ℤ → V) (B : ℤ → W)
    (p m : ℤ) : V ⊗[ℂ] W :=
  ∑ r ∈ Finset.range (n + 1),
    (coefficient k l n r * cuspFrequency w h a m ^ r *
      cuspFrequency w h b (p - shiftCarry a b - m) ^ (n - r)) •
      (A m ⊗ₜ[ℂ] B (p - shiftCarry a b - m))

/-- The value of a shifted Laurent summand under an arbitrary algebraic bilinear pairing. -/
def shiftedLaurentPairedSummand
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [AddCommMonoid T] [Module ℂ T]
    (w : ℕ) {h : ℕ} (a b : RationalShift h) (k l n : ℕ) (A : ℤ → V) (B : ℤ → W)
    (B₂ : V →ₗ[ℂ] W →ₗ[ℂ] T) (p m : ℤ) : T :=
  ∑ r ∈ Finset.range (n + 1),
    (coefficient k l n r * cuspFrequency w h a m ^ r *
      cuspFrequency w h b (p - shiftCarry a b - m) ^ (n - r)) •
      B₂ (A m) (B (p - shiftCarry a b - m))

/-- Applying any algebraic bilinear pairing to a native tensor summand gives the corresponding
scalar-weighted paired summand.  In particular, tensor-basis coordinates can be computed without
putting a second module or topology on the algebraic tensor product. -/
theorem lift_shiftedLaurentSummand
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [AddCommMonoid T] [Module ℂ T]
    {w h : ℕ} (a b : RationalShift h) (k l n : ℕ) (A : ℤ → V) (B : ℤ → W)
    (B₂ : V →ₗ[ℂ] W →ₗ[ℂ] T) (p m : ℤ) :
    TensorProduct.lift B₂ (shiftedLaurentSummand w a b k l n A B p m) =
      shiftedLaurentPairedSummand w a b k l n A B B₂ p m := by
  simp [shiftedLaurentSummand, shiftedLaurentPairedSummand]

/-- The coefficient convolution of two lower-truncated shifted Laurent expansions.  For a fixed
output index `p`, both input cutoffs force the first input index into the finite interval
`[nF, p - carry - nG]`; hence this native algebraic tensor coefficient needs no auxiliary
topology or completion. -/
def shiftedLaurentCoefficient [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (w : ℕ) {h : ℕ} (a b : RationalShift h) (k l n : ℕ) (A : ℤ → V) (B : ℤ → W)
    (nF nG p : ℤ) : V ⊗[ℂ] W :=
  ∑ m ∈ Finset.Icc nF (p - shiftCarry a b - nG),
    shiftedLaurentSummand w a b k l n A B p m

/-- The paired value of a fixed output coefficient, written as the cutoff-forced finite
convolution. -/
def shiftedLaurentPairedCoefficient
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [AddCommMonoid T] [Module ℂ T]
    (w : ℕ) {h : ℕ} (a b : RationalShift h) (k l n : ℕ) (A : ℤ → V) (B : ℤ → W)
    (B₂ : V →ₗ[ℂ] W →ₗ[ℂ] T) (nF nG p : ℤ) : T :=
  ∑ m ∈ Finset.Icc nF (p - shiftCarry a b - nG),
    shiftedLaurentPairedSummand w a b k l n A B B₂ p m

/-- Every algebraic bilinear pairing evaluates the native coefficient by the same finite
cutoff convolution. -/
theorem lift_shiftedLaurentCoefficient
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [AddCommMonoid T] [Module ℂ T]
    {w h : ℕ} (a b : RationalShift h) (k l n : ℕ) (A : ℤ → V) (B : ℤ → W)
    (B₂ : V →ₗ[ℂ] W →ₗ[ℂ] T) (nF nG p : ℤ) :
    TensorProduct.lift B₂ (shiftedLaurentCoefficient w a b k l n A B nF nG p) =
      shiftedLaurentPairedCoefficient w a b k l n A B B₂ nF nG p := by
  simp [shiftedLaurentCoefficient, shiftedLaurentPairedCoefficient,
    lift_shiftedLaurentSummand]

/-- A paired summand outside the cutoff-forced finite interval vanishes. -/
theorem shiftedLaurentPairedSummand_eq_zero_of_not_mem
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [AddCommMonoid T] [Module ℂ T]
    {w h : ℕ} (a b : RationalShift h) (k l n : ℕ) (A : ℤ → V) (B : ℤ → W)
    (B₂ : V →ₗ[ℂ] W →ₗ[ℂ] T) {nF nG p m : ℤ}
    (hA : ∀ i < nF, A i = 0) (hB : ∀ i < nG, B i = 0)
    (hm : m ∉ Finset.Icc nF (p - shiftCarry a b - nG)) :
    shiftedLaurentPairedSummand w a b k l n A B B₂ p m = 0 := by
  rw [shiftedLaurentPairedSummand]
  apply Finset.sum_eq_zero
  intro r _hr
  by_cases hmF : nF ≤ m
  · have hm' : ¬(nF ≤ m ∧ m ≤ p - shiftCarry a b - nG) := by
      simpa only [Finset.mem_Icc] using hm
    rw [hB (p - shiftCarry a b - m) (by omega)]
    simp
  · rw [hA m (by omega)]
    simp

/-- The genuinely all-index paired convolution equals the cutoff-forced finite coefficient.
This equality is independent of a summation order because all but finitely many terms vanish. -/
theorem tsum_shiftedLaurentPairedSummand_eq_coefficient
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [AddCommMonoid T] [Module ℂ T] [TopologicalSpace T]
    {w h : ℕ} (a b : RationalShift h) (k l n : ℕ) (A : ℤ → V) (B : ℤ → W)
    (B₂ : V →ₗ[ℂ] W →ₗ[ℂ] T) (nF nG p : ℤ)
    (hA : ∀ i < nF, A i = 0) (hB : ∀ i < nG, B i = 0) :
    ∑' m : ℤ, shiftedLaurentPairedSummand w a b k l n A B B₂ p m =
      shiftedLaurentPairedCoefficient w a b k l n A B B₂ nF nG p := by
  rw [shiftedLaurentPairedCoefficient]
  exact tsum_eq_sum fun m hm ↦
    shiftedLaurentPairedSummand_eq_zero_of_not_mem a b k l n A B B₂ hA hB hm

/-- The all-index summand is zero outside the finite interval forced by the two coefficient
cutoffs.  This is the bridge from absolutely summable coordinate pairings to the native finite
algebraic-tensor coefficient. -/
theorem shiftedLaurentSummand_eq_zero_of_not_mem
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {w h : ℕ} (a b : RationalShift h) (k l n : ℕ) (A : ℤ → V) (B : ℤ → W)
    {nF nG p m : ℤ} (hA : ∀ i < nF, A i = 0) (hB : ∀ i < nG, B i = 0)
    (hm : m ∉ Finset.Icc nF (p - shiftCarry a b - nG)) :
    shiftedLaurentSummand w a b k l n A B p m = 0 := by
  rw [shiftedLaurentSummand]
  apply Finset.sum_eq_zero
  intro r _hr
  by_cases hmF : nF ≤ m
  · have hm' : ¬(nF ≤ m ∧ m ≤ p - shiftCarry a b - nG) := by
      simpa only [Finset.mem_Icc] using hm
    rw [hB (p - shiftCarry a b - m) (by omega)]
    simp
  · rw [hA m (by omega)]
    simp

/-! ## The actual bracket expansion -/

/-- Reindex a pair of input coefficients by its carried output index and its first input index. -/
def carriedPairEquiv (c : ℤ) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun z := (z.1 + z.2 + c, z.1)
  invFun z := (z.2, z.1 - c - z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

/-- Forget continuity in both variables of a continuous bilinear map. -/
def continuousBilinearToLinear
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    (B₂ : V →L[ℂ] W →L[ℂ] T) : V →ₗ[ℂ] W →ₗ[ℂ] T where
  toFun v := (B₂ v).toLinearMap
  map_add' x y := by ext z; simp
  map_smul' c x := by ext z; simp

/-- The double input series whose sum is an actual continuous bilinear coordinate of the
Rankin–Cohen bracket. -/
def shiftedLaurentPairedDoubleTerm
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    (w : ℕ) {h : ℕ} (a b : RationalShift h) (k l n : ℕ) (A : ℤ → V) (B : ℤ → W)
    (B₂ : V →L[ℂ] W →L[ℂ] T) (z : ℤ × ℤ) (τ : ℍ) : T :=
  ∑ r ∈ Finset.range (n + 1), coefficient k l n r •
    B₂ (cuspFrequency w h a z.1 ^ r • shiftedLaurentTerm w a A z.1 τ)
      (cuspFrequency w h b z.2 ^ (n - r) • shiftedLaurentTerm w b B z.2 τ)

/-- The actual double series defining a continuous coordinate of the bracket is normally
convergent on every nonempty compact set.  Its majorant is built, term by term, from `HF` and
`HG`; no convergence property of the output is assumed. -/
theorem exists_compactMajorant_shiftedLaurentPairedDoubleTerm
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    {w h : ℕ} {a b : RationalShift h} {nF nG : ℤ}
    {A : ℤ → V} {B : ℤ → W} {F : ℍ → V} {G : ℍ → W}
    (HF : HasNormallyConvergentShiftedLaurentExpansion w h a nF A F)
    (HG : HasNormallyConvergentShiftedLaurentExpansion w h b nG B G)
    (B₂ : V →L[ℂ] W →L[ℂ] T) (k l n : ℕ) (K : Set ℍ)
    (hKne : K.Nonempty) (hK : IsCompact K) :
    ∃ M : ℤ × ℤ → ℝ, Summable M ∧ ∀ z : ℤ × ℤ, ∀ τ ∈ K,
      ‖shiftedLaurentPairedDoubleTerm w a b k l n A B B₂ z τ‖ ≤ M z := by
  choose Mr hMr hMr_bound using fun r ↦
    HF.exists_compactMajorant_map₂_jetTerm HG B₂ r (n - r) K hKne hK
  let M : ℤ × ℤ → ℝ := fun z ↦
    ∑ r ∈ Finset.range (n + 1), ‖coefficient k l n r‖ * Mr r z
  refine ⟨M, ?_, fun z τ hτ ↦ ?_⟩
  · let S := Finset.range (n + 1)
    change Summable (fun z ↦ ∑ r ∈ S, ‖coefficient k l n r‖ * Mr r z)
    induction S using Finset.induction_on with
    | empty => simp
    | @insert r S hr ih =>
      simp only [Finset.sum_insert hr]
      exact ((hMr r).mul_left ‖coefficient k l n r‖).add ih
  · rw [shiftedLaurentPairedDoubleTerm]
    calc
      ‖∑ r ∈ Finset.range (n + 1), coefficient k l n r •
          B₂ (cuspFrequency w h a z.1 ^ r • shiftedLaurentTerm w a A z.1 τ)
            (cuspFrequency w h b z.2 ^ (n - r) • shiftedLaurentTerm w b B z.2 τ)‖
          ≤ ∑ r ∈ Finset.range (n + 1), ‖coefficient k l n r •
            B₂ (cuspFrequency w h a z.1 ^ r • shiftedLaurentTerm w a A z.1 τ)
              (cuspFrequency w h b z.2 ^ (n - r) •
                shiftedLaurentTerm w b B z.2 τ)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.range (n + 1), ‖coefficient k l n r‖ * Mr r z := by
        apply Finset.sum_le_sum
        intro r _hr
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hMr_bound r z τ hτ) (norm_nonneg _)
      _ = M z := rfl

/-- Normal convergence is preserved by the exact carry reindexing `(m,q) ↦ (m+q+c,m)` used
to form output coefficients.  Thus the carried `(output index, input index)` series has a
summable compact-uniform majorant before its finite fibers are collected. -/
theorem exists_compactMajorant_shiftedLaurentPairedCarriedTerm
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    {w h : ℕ} {a b : RationalShift h} {nF nG : ℤ}
    {A : ℤ → V} {B : ℤ → W} {F : ℍ → V} {G : ℍ → W}
    (HF : HasNormallyConvergentShiftedLaurentExpansion w h a nF A F)
    (HG : HasNormallyConvergentShiftedLaurentExpansion w h b nG B G)
    (B₂ : V →L[ℂ] W →L[ℂ] T) (k l n : ℕ) (K : Set ℍ)
    (hKne : K.Nonempty) (hK : IsCompact K) :
    ∃ M : ℤ × ℤ → ℝ, Summable M ∧ ∀ p m : ℤ, ∀ τ ∈ K,
      ‖shiftedLaurentPairedDoubleTerm w a b k l n A B B₂
        (m, p - shiftCarry a b - m) τ‖ ≤ M (p, m) := by
  obtain ⟨M, hM, hM_bound⟩ :=
    exists_compactMajorant_shiftedLaurentPairedDoubleTerm HF HG B₂ k l n K hKne hK
  refine ⟨fun z ↦ M ((carriedPairEquiv (shiftCarry a b)).symm z), ?_, ?_⟩
  · exact (carriedPairEquiv (shiftCarry a b)).symm.summable_iff.mpr hM
  · intro p m τ hτ
    exact hM_bound (m, p - shiftCarry a b - m) τ hτ

/-- The carried output-series term formed from the finite native coefficient convolution. -/
def shiftedLaurentPairedOutputTerm
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    (w : ℕ) {h : ℕ} (a b : RationalShift h) (k l n : ℕ) (A : ℤ → V) (B : ℤ → W)
    (B₂ : V →L[ℂ] W →L[ℂ] T) (nF nG p : ℤ) (τ : ℍ) : T :=
  shiftedLaurentTerm w (addShift a b)
    (shiftedLaurentPairedCoefficient w a b k l n A B
      (continuousBilinearToLinear B₂) nF nG) p τ

/-- At fixed output and first-input indices, the reindexed double series is exactly the carried
shifted Laurent monomial multiplying the paired convolution summand. -/
theorem shiftedLaurentPairedDoubleTerm_reindex
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    {w h : ℕ} (a b : RationalShift h) (k l n : ℕ) (A : ℤ → V) (B : ℤ → W)
    (B₂ : V →L[ℂ] W →L[ℂ] T) (p m : ℤ) (τ : ℍ) :
    shiftedLaurentPairedDoubleTerm w a b k l n A B B₂
        (m, p - shiftCarry a b - m) τ =
      shiftedLaurentTerm w (addShift a b)
        (fun q ↦ shiftedLaurentPairedSummand w a b k l n A B
          (continuousBilinearToLinear B₂) q m) p τ := by
  have hfreq := cuspFrequency_add w a b m (p - shiftCarry a b - m)
  have hindex : m + (p - shiftCarry a b - m) + shiftCarry a b = p := by ring
  rw [hindex] at hfreq
  have hexp :
      Complex.exp (2 * (Real.pi : ℂ) * I * cuspFrequency w h a m * (τ : ℂ)) *
        Complex.exp (2 * (Real.pi : ℂ) * I *
          cuspFrequency w h b (p - shiftCarry a b - m) * (τ : ℂ)) =
        Complex.exp (2 * (Real.pi : ℂ) * I *
          cuspFrequency w h (addShift a b) p * (τ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [← hfreq]
    ring
  simp only [shiftedLaurentPairedDoubleTerm, shiftedLaurentTerm,
    shiftedLaurentPairedSummand, continuousBilinearToLinear, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _hr
  simp only [ContinuousLinearMap.map_smul, smul_smul, ← hexp]
  ring_nf
  simp
  module

/-- The genuine double series from the two independently supplied jet expansions sums to the
actual continuous bilinear coordinate of the native bracket. -/
theorem hasSum_shiftedLaurentPairedDoubleTerm
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    {w h : ℕ} {a b : RationalShift h} {nF nG : ℤ}
    {A : ℤ → V} {B : ℤ → W} {F : ℍ → V} {G : ℍ → W}
    (HF : HasNormallyConvergentShiftedLaurentExpansion w h a nF A F)
    (HG : HasNormallyConvergentShiftedLaurentExpansion w h b nG B G)
    (B₂ : V →L[ℂ] W →L[ℂ] T) (k l n : ℕ) (τ : ℍ) :
    HasSum (fun z : ℤ × ℤ ↦ shiftedLaurentPairedDoubleTerm w a b k l n A B B₂ z τ)
      (TensorProduct.lift (continuousBilinearToLinear B₂) (bracket k l n F G τ)) := by
  have hr : ∀ r ∈ Finset.range (n + 1), HasSum
      (fun z : ℤ × ℤ ↦ coefficient k l n r •
        B₂ (cuspFrequency w h a z.1 ^ r • shiftedLaurentTerm w a A z.1 τ)
          (cuspFrequency w h b z.2 ^ (n - r) • shiftedLaurentTerm w b B z.2 τ))
      (coefficient k l n r • B₂ (jet r F τ) (jet (n - r) G τ)) := by
    intro r _hr
    exact (HasSum.map₂_of_summable B₂ (HF.hasSum_jet r τ) (HG.hasSum_jet (n - r) τ)
      (HF.summable_map₂_jetTerm HG B₂ r (n - r) τ)).const_smul _
  simpa [shiftedLaurentPairedDoubleTerm, bracket, continuousBilinearToLinear] using
    hasSum_sum hr

/-- The carried coefficient series is an actual expansion of every continuous bilinear
coordinate of the native Rankin–Cohen bracket.  No coefficient identity is assumed. -/
theorem hasSum_shiftedLaurentPairedOutputTerm
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    {w h : ℕ} {a b : RationalShift h} {nF nG : ℤ}
    {A : ℤ → V} {B : ℤ → W} {F : ℍ → V} {G : ℍ → W}
    (HF : HasNormallyConvergentShiftedLaurentExpansion w h a nF A F)
    (HG : HasNormallyConvergentShiftedLaurentExpansion w h b nG B G)
    (B₂ : V →L[ℂ] W →L[ℂ] T) (k l n : ℕ) (τ : ℍ) :
    HasSum (fun p : ℤ ↦ shiftedLaurentPairedOutputTerm w a b k l n A B B₂ nF nG p τ)
      (TensorProduct.lift (continuousBilinearToLinear B₂) (bracket k l n F G τ)) := by
  have hall := hasSum_shiftedLaurentPairedDoubleTerm HF HG B₂ k l n τ
  have hreindexed : HasSum (fun z : ℤ × ℤ ↦
      shiftedLaurentPairedDoubleTerm w a b k l n A B B₂
        (z.2, z.1 - shiftCarry a b - z.2) τ)
      (TensorProduct.lift (continuousBilinearToLinear B₂) (bracket k l n F G τ)) := by
    change HasSum ((fun z : ℤ × ℤ ↦
      shiftedLaurentPairedDoubleTerm w a b k l n A B B₂ z τ) ∘
        (carriedPairEquiv (shiftCarry a b)).symm)
      (TensorProduct.lift (continuousBilinearToLinear B₂) (bracket k l n F G τ))
    exact (carriedPairEquiv (shiftCarry a b)).symm.hasSum_iff.mpr hall
  apply hreindexed.prod_fiberwise
  intro p
  have hfiber : HasSum (fun m : ℤ ↦ shiftedLaurentTerm w (addShift a b)
      (fun q ↦ shiftedLaurentPairedSummand w a b k l n A B
        (continuousBilinearToLinear B₂) q m) p τ)
      (∑ m ∈ Finset.Icc nF (p - shiftCarry a b - nG),
        shiftedLaurentTerm w (addShift a b)
          (fun q ↦ shiftedLaurentPairedSummand w a b k l n A B
            (continuousBilinearToLinear B₂) q m) p τ) :=
    hasSum_sum_of_ne_finset_zero fun m hm ↦ by
      rw [shiftedLaurentTerm,
        shiftedLaurentPairedSummand_eq_zero_of_not_mem a b k l n A B
          (continuousBilinearToLinear B₂) HF.coeff_eq_zero_of_lt
          HG.coeff_eq_zero_of_lt hm]
      simp
  rw [show shiftedLaurentPairedOutputTerm w a b k l n A B B₂ nF nG p τ =
      ∑ m ∈ Finset.Icc nF (p - shiftCarry a b - nG),
        shiftedLaurentTerm w (addShift a b)
          (fun q ↦ shiftedLaurentPairedSummand w a b k l n A B
            (continuousBilinearToLinear B₂) q m) p τ by
    simp [shiftedLaurentPairedOutputTerm, shiftedLaurentTerm,
      shiftedLaurentPairedCoefficient, Finset.smul_sum]]
  exact HasSum.congr_fun hfiber fun m ↦
    shiftedLaurentPairedDoubleTerm_reindex a b k l n A B B₂ p m τ

/-- The collected carried coefficient series itself is normally convergent on compact sets.
This is obtained by summing the nonnegative carried double-series majorant along each finite
coefficient fiber. -/
theorem exists_compactMajorant_shiftedLaurentPairedOutputTerm
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    {w h : ℕ} {a b : RationalShift h} {nF nG : ℤ}
    {A : ℤ → V} {B : ℤ → W} {F : ℍ → V} {G : ℍ → W}
    (HF : HasNormallyConvergentShiftedLaurentExpansion w h a nF A F)
    (HG : HasNormallyConvergentShiftedLaurentExpansion w h b nG B G)
    (B₂ : V →L[ℂ] W →L[ℂ] T) (k l n : ℕ) (K : Set ℍ)
    (hKne : K.Nonempty) (hK : IsCompact K) :
    ∃ N : ℤ → ℝ, Summable N ∧ ∀ p : ℤ, ∀ τ ∈ K,
      ‖shiftedLaurentPairedOutputTerm w a b k l n A B B₂ nF nG p τ‖ ≤ N p := by
  obtain ⟨M, hM, hM_bound⟩ :=
    exists_compactMajorant_shiftedLaurentPairedCarriedTerm HF HG B₂ k l n K hKne hK
  have hM_nonneg (z : ℤ × ℤ) : 0 ≤ M z := by
    obtain ⟨τ, hτ⟩ := hKne
    exact (norm_nonneg _).trans (hM_bound z.1 z.2 τ hτ)
  have hM_fiber (p : ℤ) : Summable (fun m : ℤ ↦ M (p, m)) :=
    hM.comp_injective fun m q hmq ↦ congrArg Prod.snd hmq
  let N : ℤ → ℝ := fun p ↦ ∑' m : ℤ, M (p, m)
  have hN_hasSum : HasSum N (∑' z : ℤ × ℤ, M z) := by
    apply hM.hasSum.prod_fiberwise
    intro p
    exact (hM_fiber p).hasSum
  refine ⟨N, hN_hasSum.summable, fun p τ hτ ↦ ?_⟩
  have hout : shiftedLaurentPairedOutputTerm w a b k l n A B B₂ nF nG p τ =
      ∑ m ∈ Finset.Icc nF (p - shiftCarry a b - nG),
        shiftedLaurentPairedDoubleTerm w a b k l n A B B₂
          (m, p - shiftCarry a b - m) τ := by
    rw [show shiftedLaurentPairedOutputTerm w a b k l n A B B₂ nF nG p τ =
        ∑ m ∈ Finset.Icc nF (p - shiftCarry a b - nG),
          shiftedLaurentTerm w (addShift a b)
            (fun q ↦ shiftedLaurentPairedSummand w a b k l n A B
              (continuousBilinearToLinear B₂) q m) p τ by
      simp [shiftedLaurentPairedOutputTerm, shiftedLaurentTerm,
        shiftedLaurentPairedCoefficient, Finset.smul_sum]]
    apply Finset.sum_congr rfl
    intro m _hm
    exact (shiftedLaurentPairedDoubleTerm_reindex
      a b k l n A B B₂ p m τ).symm
  rw [hout]
  calc
    _ ≤ ∑ m ∈ Finset.Icc nF (p - shiftCarry a b - nG),
        ‖shiftedLaurentPairedDoubleTerm w a b k l n A B B₂
          (m, p - shiftCarry a b - m) τ‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Icc nF (p - shiftCarry a b - nG), M (p, m) := by
      apply Finset.sum_le_sum
      intro m _hm
      exact hM_bound p m τ hτ
    _ ≤ ∑' m : ℤ, M (p, m) :=
      (hM_fiber p).sum_le_tsum _ fun m _hm ↦ hM_nonneg (p, m)
    _ = N p := rfl

/-- The convolution has the explicit unnormalised lower cutoff `n₀,F+n₀,G`; after
renormalising the shift, the same formula acquires the integer carry. -/
theorem shiftedLaurentCoefficient_eq_zero_of_lt_cutoff
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {w h : ℕ} (a b : RationalShift h) (k l n : ℕ) (A : ℤ → V) (B : ℤ → W)
    {nF nG p : ℤ} (hp : p < nF + nG + shiftCarry a b) :
    shiftedLaurentCoefficient w a b k l n A B nF nG p = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  have hm' := Finset.mem_Icc.mp hm
  omega

/-! ## Strict cusp width and rational shift denominator

The shift denominator `h` and the strict cusp width `w` are independent. In the coordinate
`q_w = exp (2 π i τ / w)`, a mode with exponent `m + a.val / h` has ordinary normalized
frequency `(m + a.val / h) / w`. The formulas below keep the same carried integer index and
finite principal-part cutoffs, and insert the width factor in every derivative order.
-/

/-- Every actual Laurent term is holomorphic, including its totalized-width value at zero. -/
theorem mdifferentiable_shiftedLaurentTerm
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (w h : ℕ) (a : RationalShift h) (A : ℤ → V) (m : ℤ) :
    MDiff (shiftedLaurentTerm w a A m) := by
  apply mdifferentiable_vector_iff.mpr
  have hM : DifferentiableOn ℂ
      (fun z : ℂ ↦ Complex.exp (2 * (Real.pi : ℂ) * I * cuspFrequency w h a m * z) • A m)
      upperHalfPlaneSet := by fun_prop
  refine hM.congr ?_
  intro z hz
  simp only [shiftedLaurentTerm, Function.comp_apply, ofComplex_apply_of_im_pos hz]

/-- On the actual upper half-plane, one ordinary normalized derivative of a scalar Laurent
term with coefficient one multiplies it by the strict-width frequency. -/
theorem normalizedDerivOfComplex_shiftedLaurentTerm_one
    (w h : ℕ) (a : RationalShift h) (m : ℤ) :
    Derivative.normalizedDerivOfComplex (shiftedLaurentTerm w a (fun _ ↦ (1 : ℂ)) m) =
      fun τ : ℍ ↦ cuspFrequency w h a m * shiftedLaurentTerm w a (fun _ ↦ (1 : ℂ)) m τ := by
  funext τ
  let f : ℂ → ℂ := fun z ↦ Complex.exp (2 * (Real.pi : ℂ) * I * cuspFrequency w h a m * z)
  have hcomp : (shiftedLaurentTerm w a (fun _ ↦ (1 : ℂ)) m ∘ ofComplex)
      =ᶠ[𝓝 (τ : ℂ)] f := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simp only [shiftedLaurentTerm, Function.comp_apply, ofComplex_apply_of_im_pos hz,
      smul_eq_mul, mul_one, f]
  have hd : HasDerivAt f
      ((2 * (Real.pi : ℂ) * I * cuspFrequency w h a m) * f τ) (τ : ℂ) := by
    simpa only [f, id_eq, mul_one, one_mul, mul_comm] using
      ((hasDerivAt_id (τ : ℂ)).const_mul
        (2 * (Real.pi : ℂ) * I * cuspFrequency w h a m)).cexp
  have hc : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  simp only [Derivative.normalizedDerivOfComplex,
    (hd.congr_of_eventuallyEq hcomp).deriv, shiftedLaurentTerm, smul_eq_mul, mul_one, f]
  simp only [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Every ordinary jet of the actual scalar Laurent term with coefficient one carries the
corresponding power of its strict-width frequency. -/
theorem jet_shiftedLaurentTerm_one (w h : ℕ) (a : RationalShift h) (m : ℤ) (r : ℕ) :
    jet r (shiftedLaurentTerm w a (fun _ ↦ (1 : ℂ)) m) =
      fun τ : ℍ ↦ cuspFrequency w h a m ^ r * shiftedLaurentTerm w a (fun _ ↦ (1 : ℂ)) m τ := by
  have hF := mdifferentiable_shiftedLaurentTerm w h a (fun _ ↦ (1 : ℂ)) m
  induction r with
  | zero => simp
  | succ r ih =>
      rw [jet_succ, ih]
      change normalizedDeriv (cuspFrequency w h a m ^ r •
        shiftedLaurentTerm w a (fun _ ↦ (1 : ℂ)) m) = _
      rw [normalizedDeriv_complex,
        Derivative.normalizedDerivOfComplex_smul _ _ hF,
        normalizedDerivOfComplex_shiftedLaurentTerm_one]
      funext τ
      simp only [Pi.smul_apply, smul_eq_mul, pow_succ, mul_assoc]

/-- Every actual vector-valued Laurent term has the frequency-weighted ordinary jets used by
normal-convergence suppliers. No completeness of its target space is needed. -/
theorem jet_shiftedLaurentTerm [NormedAddCommGroup V] [NormedSpace ℂ V]
    (w h : ℕ) (a : RationalShift h) (A : ℤ → V) (m : ℤ) (r : ℕ) :
    jet r (shiftedLaurentTerm w a A m) =
      fun τ : ℍ ↦ cuspFrequency w h a m ^ r • shiftedLaurentTerm w a A m τ := by
  let L : ℂ →L[ℂ] V := (ContinuousLinearMap.id ℂ ℂ).smulRight (A m)
  have hF := mdifferentiable_shiftedLaurentTerm w h a (fun _ ↦ (1 : ℂ)) m
  have hterm : shiftedLaurentTerm w a A m =
      fun τ ↦ L (shiftedLaurentTerm w a (fun _ ↦ (1 : ℂ)) m τ) := by
    funext τ
    simp [L, shiftedLaurentTerm]
  rw [hterm, jet_comp_continuousLinearMap L (mdifferentiable_vector_iff.mp hF) r,
    jet_shiftedLaurentTerm_one]
  funext τ
  simp [L, shiftedLaurentTerm, smul_smul]

/-- Every summand of an order-`n` bracket has the same strict-width factor `w⁻ⁿ`. -/
theorem cuspFrequency_weight (w h k l n r : ℕ) (a b : RationalShift h)
    (m q : ℤ) (hr : r ≤ n) :
    coefficient k l n r * cuspFrequency w h a m ^ r *
      cuspFrequency w h b q ^ (n - r) =
      (w : ℂ)⁻¹ ^ n *
        (coefficient k l n r * shiftedFrequency h a m ^ r *
          shiftedFrequency h b q ^ (n - r)) := by
  simp only [cuspFrequency, div_eq_mul_inv, mul_pow]
  have hp : (w : ℂ)⁻¹ ^ r * (w : ℂ)⁻¹ ^ (n - r) = (w : ℂ)⁻¹ ^ n := by
    rw [← pow_add, show r + (n - r) = n by omega]
  calc
    _ = ((w : ℂ)⁻¹ ^ r * (w : ℂ)⁻¹ ^ (n - r)) *
        (coefficient k l n r * shiftedFrequency h a m ^ r *
          shiftedFrequency h b q ^ (n - r)) := by ring
    _ = _ := by rw [hp]

/-- The order-`n` strict-width paired summand is the width-one summand with factor `w⁻ⁿ`. -/
theorem shiftedLaurentPairedSummand_width_eq_smul
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [AddCommMonoid T] [Module ℂ T]
    {h : ℕ} (w : ℕ) (a b : RationalShift h) (k l n : ℕ) (A : ℤ → V) (B : ℤ → W)
    (B₂ : V →ₗ[ℂ] W →ₗ[ℂ] T) (p m : ℤ) :
    shiftedLaurentPairedSummand w a b k l n A B B₂ p m =
      (w : ℂ)⁻¹ ^ n • shiftedLaurentPairedSummand 1 a b k l n A B B₂ p m := by
  simp only [shiftedLaurentPairedSummand, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [cuspFrequency_weight w h k l n r a b m
    (p - shiftCarry a b - m) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), mul_smul]
  simp only [cuspFrequency, Nat.cast_one, div_one]

/-- The strict-width coefficient has the same finite cutoff convolution and factor `w⁻ⁿ`. -/
theorem shiftedLaurentPairedCoefficient_width_eq_smul
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [AddCommMonoid T] [Module ℂ T]
    {h : ℕ} (w : ℕ) (a b : RationalShift h) (k l n : ℕ) (A : ℤ → V) (B : ℤ → W)
    (B₂ : V →ₗ[ℂ] W →ₗ[ℂ] T) (nF nG p : ℤ) :
    shiftedLaurentPairedCoefficient w a b k l n A B B₂ nF nG p =
      (w : ℂ)⁻¹ ^ n • shiftedLaurentPairedCoefficient 1 a b k l n A B B₂ nF nG p := by
  simp only [shiftedLaurentPairedCoefficient, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m _hm
  exact shiftedLaurentPairedSummand_width_eq_smul w a b k l n A B B₂ p m

end TauCeti.RankinCohen
