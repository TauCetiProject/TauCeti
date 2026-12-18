/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
public import Mathlib.Algebra.Star.Orthogonal
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import TauCeti.Analysis.CStarAlgebra.Projection.Orthogonal

/-!
# Block compressions by orthogonal projections on Schatten classes

Let `Pᵢ`, `i ∈ s`, be pairwise orthogonal projections on a Hilbert space `H` and `Qⱼ`, `j ∈ t`,
pairwise orthogonal projections on a Hilbert space `K`. An operator `A : K → H` has blocks
`Pᵢ A Qⱼ`. This file bounds the extended Schatten gauge `‖·‖_p` (`TauCeti.schattenGauge`) of
operators assembled from these blocks.

* **Phase contraction.** Multiplying the blocks of `∑ᵢ ∑ⱼ wᵢⱼ Pᵢ A Qⱼ` by `cᵢ dⱼ` with
  `‖cᵢ‖, ‖dⱼ‖ ≤ 1` does not increase its gauge
  (`TauCeti.schattenGauge_sum_sum_mul_smul_comp_comp_le`): the new operator is
  `(∑ᵢ cᵢ Pᵢ) (∑ᵢ ∑ⱼ wᵢⱼ Pᵢ A Qⱼ) (∑ⱼ dⱼ Qⱼ)`, and both outer factors are contractions
  (`norm_sum_smul_le_of_isStarProjection`). With unimodular phases `cᵢ = e(aᵢ y)` and
  `dⱼ = e(-bⱼ y)` this says that the two-sided action of the unitary groups with spectral values
  `aᵢ` and `bⱼ` preserves the gauge.
* **Pinching.** Keeping only the blocks whose labels agree is a contraction:
  `‖∑_{a i = b j} Pᵢ A Qⱼ‖_p ≤ ‖A‖_p` for arbitrary labels `a : ι → γ` and `b : κ → γ`
  (`TauCeti.schattenGauge_sum_sum_ite_comp_comp_le`). The kept part is the average, over all
  sign functions `σ` on the finitely many labels, of `(∑ᵢ σ(aᵢ) Pᵢ) A (∑ⱼ σ(bⱼ) Qⱼ)`, since the
  signs average to `σ(v) σ(w) ↦ [v = w]`. With `a = b = id` this is the classical pinching
  inequality `‖∑ᵢ Pᵢ A Qᵢ‖_p ≤ ‖A‖_p`.
* **Deleting the matching blocks.** The complementary part `∑_{a i ≠ b j} Pᵢ A Qⱼ` is the
  compression `(∑ᵢ Pᵢ) A (∑ⱼ Qⱼ)` minus the pinching, so its gauge is at most `2 ‖A‖_p`
  (`TauCeti.schattenGauge_sum_sum_ite_zero_comp_comp_le`).

These are the estimates that control the diagonal of a spectral Schur multiplier: transferring a
Fourier multiplier to the operators `A ↦ ∑ m(aᵢ - bⱼ) Pᵢ A Qⱼ` uses the phase contraction, and
deleting the blocks with matching spectral values uses the pinching.

## References

* I. C. Gohberg, M. G. Krein, *Introduction to the Theory of Linear Nonselfadjoint Operators*,
  Translations of Mathematical Monographs 18, AMS, 1969, Chapter III (pinching in symmetrically
  normed ideals).
* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 2.
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped ENNReal Function StarRing

namespace TauCeti

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι κ H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {P : ι → H →L[ℂ] H} {Q : κ → K →L[ℂ] K} {s : Finset ι} {t : Finset κ}

variable (hP : ∀ i ∈ s, IsStarProjection (P i)) (hPo : (s : Set ι).Pairwise ((· ⋆⟂ ·) on P))
  (hQ : ∀ j ∈ t, IsStarProjection (Q j)) (hQo : (t : Set κ).Pairwise ((· ⋆⟂ ·) on Q))
include hP hPo hQ hQo

/-- **Phase contraction.** Multiplying the blocks `wᵢⱼ Pᵢ A Qⱼ` by `cᵢ dⱼ`, with `‖cᵢ‖ ≤ 1` and
`‖dⱼ‖ ≤ 1`, does not increase the extended Schatten gauge. -/
theorem schattenGauge_sum_sum_mul_smul_comp_comp_le {c : ι → ℂ} {d : κ → ℂ}
    (hc : ∀ i ∈ s, ‖c i‖ ≤ 1) (hd : ∀ j ∈ t, ‖d j‖ ≤ 1) (w : ι → κ → ℂ) (A : K →L[ℂ] H) :
    schattenGauge p (∑ i ∈ s, ∑ j ∈ t, (c i * d j * w i j) • P i ∘L A ∘L Q j) ≤
      schattenGauge p (∑ i ∈ s, ∑ j ∈ t, w i j • P i ∘L A ∘L Q j) := by
  have hU : ‖∑ i ∈ s, c i • P i‖ ≤ 1 :=
    norm_sum_smul_le_of_isStarProjection hP hPo zero_le_one hc
  have hW : ‖∑ j ∈ t, d j • Q j‖ ≤ 1 :=
    norm_sum_smul_le_of_isStarProjection hQ hQo zero_le_one hd
  have hl (i : ι) (hi : i ∈ s) : (∑ k ∈ s, c k • P k) ∘L P i = c i • P i :=
    sum_smul_mul_eq_smul_of_isStarProjection hP hPo c hi
  have hr (j : κ) (hj : j ∈ t) : Q j ∘L (∑ l ∈ t, d l • Q l) = d j • Q j :=
    mul_sum_smul_eq_smul_of_isStarProjection hQ hQo d hj
  generalize (∑ k ∈ s, c k • P k) = U at hU hl
  generalize (∑ l ∈ t, d l • Q l) = W at hW hr
  -- The outer factors multiply the block `Pᵢ A Qⱼ` by `cᵢ dⱼ`.
  have hid : U ∘L (∑ i ∈ s, ∑ j ∈ t, w i j • P i ∘L A ∘L Q j) ∘L W =
      ∑ i ∈ s, ∑ j ∈ t, (c i * d j * w i j) • P i ∘L A ∘L Q j := by
    simp only [finsetSum_comp, comp_finsetSum, smul_comp, comp_smul]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [comp_assoc]
    rw [hr j hj, ← comp_assoc U, hl i hi]
    simp only [smul_comp, comp_smul, smul_smul]
    ring_nf
  rw [← hid]
  exact schattenGauge_comp_comp_le_of_norm_le_one p hU hW _

/-- Compressing `A` by combinations of the projections with coefficients of norm at most one does
not increase its gauge: `‖∑ᵢ ∑ⱼ cᵢ dⱼ Pᵢ A Qⱼ‖_p ≤ ‖A‖_p`. -/
private theorem schattenGauge_sum_sum_mul_smul_comp_comp_le_self {c : ι → ℂ} {d : κ → ℂ}
    (hc : ∀ i ∈ s, ‖c i‖ ≤ 1) (hd : ∀ j ∈ t, ‖d j‖ ≤ 1) (A : K →L[ℂ] H) :
    schattenGauge p (∑ i ∈ s, ∑ j ∈ t, (c i * d j) • P i ∘L A ∘L Q j) ≤ schattenGauge p A := by
  -- The double sum is `(∑ᵢ cᵢ Pᵢ) A (∑ⱼ dⱼ Qⱼ)`.
  have hexp : (∑ i ∈ s, c i • P i) ∘L A ∘L (∑ j ∈ t, d j • Q j) =
      ∑ i ∈ s, ∑ j ∈ t, (c i * d j) • P i ∘L A ∘L Q j := by
    simp only [finsetSum_comp, comp_finsetSum, smul_comp, comp_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
  rw [← hexp]
  exact schattenGauge_comp_comp_le_of_norm_le_one p
    (norm_sum_smul_le_of_isStarProjection hP hPo zero_le_one hc)
    (norm_sum_smul_le_of_isStarProjection hQ hQo zero_le_one hd) A

omit [Fact (1 ≤ p)] [CompleteSpace H] [CompleteSpace K] hP hPo hQ hQo in
/-- Orthogonality of sign characters: summed over all sign functions `σ : U → ℤˣ`, the product
`σ v σ w` is the number of sign functions when `v = w` and vanishes otherwise. -/
private theorem sum_sign_mul_sign {γ : Type*} [DecidableEq γ] (U : Finset γ) {v w : γ}
    (hv : v ∈ U) (hw : w ∈ U) :
    ∑ σ : U → ℤˣ, (((σ ⟨v, hv⟩ : ℤ) : ℂ) * ((σ ⟨w, hw⟩ : ℤ) : ℂ)) =
      if v = w then (Fintype.card (U → ℤˣ) : ℂ) else 0 := by
  classical
  -- `σ ↦ σ v σ w` is a character of the finite group of sign functions.
  let f : (U → ℤˣ) →* ℂ := ((Int.castRingHom ℂ : ℤ →* ℂ).comp (Units.coeHom ℤ)).comp
    (Pi.evalMonoidHom (fun _ ↦ ℤˣ) ⟨v, hv⟩ * Pi.evalMonoidHom (fun _ ↦ ℤˣ) ⟨w, hw⟩)
  have hf (σ : U → ℤˣ) : f σ = ((σ ⟨v, hv⟩ : ℤ) : ℂ) * ((σ ⟨w, hw⟩ : ℤ) : ℂ) := by simp [f]
  have hf1 : f = 1 ↔ v = w := by
    refine ⟨fun h1 ↦ by_contra fun hvw ↦ ?_, fun hvw ↦ ?_⟩
    · have hne : (⟨w, hw⟩ : U) ≠ ⟨v, hv⟩ := fun h ↦ hvw (congrArg Subtype.val h).symm
      have := DFunLike.congr_fun h1 (Pi.mulSingle ⟨v, hv⟩ (-1))
      norm_num [hf, Pi.mulSingle_eq_of_ne hne] at this
    · subst hvw
      ext σ
      simp [hf, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp_rw [← hf]
  rw [sum_hom_units f]
  simp only [hf1]
  split_ifs <;> simp

/-- **Pinching.** For arbitrary labels `a : ι → γ` and `b : κ → γ`, keeping only the blocks
`Pᵢ A Qⱼ` whose labels agree does not increase the extended Schatten gauge:
`‖∑_{a i = b j} Pᵢ A Qⱼ‖_p ≤ ‖A‖_p`. -/
theorem schattenGauge_sum_sum_ite_comp_comp_le {γ : Type*} [DecidableEq γ] (a : ι → γ)
    (b : κ → γ) (A : K →L[ℂ] H) :
    schattenGauge p (∑ i ∈ s, ∑ j ∈ t, if a i = b j then P i ∘L A ∘L Q j else 0) ≤
      schattenGauge p A := by
  classical
  let U : Finset γ := s.image a ∪ t.image b
  have haU (i : ι) (hi : i ∈ s) : a i ∈ U :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem a hi)
  have hbU (j : κ) (hj : j ∈ t) : b j ∈ U :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem b hj)
  -- The sign of a label under a sign function on `U`, and zero off `U`.
  let sg : (U → ℤˣ) → γ → ℂ := fun σ v ↦ if hv : v ∈ U then ((σ ⟨v, hv⟩ : ℤ) : ℂ) else 0
  have hsg (σ : U → ℤˣ) (v : γ) : ‖sg σ v‖ ≤ 1 := by
    by_cases hv : v ∈ U
    · rcases Int.units_eq_one_or (σ ⟨v, hv⟩) with h | h <;> simp [sg, hv, h]
    · simp [sg, hv]
  set N : ℕ := Fintype.card (U → ℤˣ) with hN
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by simp [hN]
  -- Averaging the signed compressions over all sign functions keeps the matching blocks.
  have havg : (N : ℂ) • (∑ i ∈ s, ∑ j ∈ t, if a i = b j then P i ∘L A ∘L Q j else 0) =
      ∑ σ : U → ℤˣ, ∑ i ∈ s, ∑ j ∈ t, (sg σ (a i) * sg σ (b j)) • P i ∘L A ∘L Q j := by
    symm
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_smul]
    simp only [sg, haU i hi, hbU j hj, ↓reduceDIte]
    rw [sum_sign_mul_sign U (haU i hi) (hbU j hj)]
    split_ifs <;> simp [hN]
  have hle := Finset.le_sum_of_subadditive (schattenGauge p) (by simp)
    (schattenGauge_add_le p) Finset.univ
    (fun σ : U → ℤˣ ↦ ∑ i ∈ s, ∑ j ∈ t, (sg σ (a i) * sg σ (b j)) • P i ∘L A ∘L Q j)
  have hNe : ‖(N : ℂ)‖ₑ = N := by
    rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
  rw [← havg, schattenGauge_smul, hNe] at hle
  refine (ENNReal.mul_le_mul_iff_right hN0 (by simp)).1 (hle.trans ?_)
  calc ∑ σ : U → ℤˣ, schattenGauge p
          (∑ i ∈ s, ∑ j ∈ t, (sg σ (a i) * sg σ (b j)) • P i ∘L A ∘L Q j)
      ≤ ∑ _σ : U → ℤˣ, schattenGauge p A := Finset.sum_le_sum fun σ _ ↦
        schattenGauge_sum_sum_mul_smul_comp_comp_le_self p hP hPo hQ hQo
          (fun i _ ↦ hsg σ (a i)) (fun j _ ↦ hsg σ (b j)) A
    _ = N * schattenGauge p A := by simp [hN]

/-- **Deleting the matching blocks.** Removing from `A` the blocks `Pᵢ A Qⱼ` whose labels agree
costs at most a factor two: `‖∑_{a i ≠ b j} Pᵢ A Qⱼ‖_p ≤ 2 ‖A‖_p`. -/
theorem schattenGauge_sum_sum_ite_zero_comp_comp_le {γ : Type*} [DecidableEq γ] (a : ι → γ)
    (b : κ → γ) (A : K →L[ℂ] H) :
    schattenGauge p (∑ i ∈ s, ∑ j ∈ t, if a i = b j then 0 else P i ∘L A ∘L Q j) ≤
      2 * schattenGauge p A := by
  -- The off-diagonal part is all blocks minus the pinching.
  have hsplit : (∑ i ∈ s, ∑ j ∈ t, if a i = b j then 0 else P i ∘L A ∘L Q j) =
      (∑ i ∈ s, ∑ j ∈ t, if (() : Unit) = () then P i ∘L A ∘L Q j else 0) -
        ∑ i ∈ s, ∑ j ∈ t, if a i = b j then P i ∘L A ∘L Q j else 0 := by
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  have hneg (X : K →L[ℂ] H) : schattenGauge p (-X) = schattenGauge p X := by
    rw [← neg_one_smul ℂ X, schattenGauge_smul]
    simp
  rw [hsplit, sub_eq_add_neg, two_mul]
  refine (schattenGauge_add_le p _ _).trans (add_le_add ?_ ?_)
  · exact schattenGauge_sum_sum_ite_comp_comp_le p hP hPo hQ hQo (fun _ ↦ ()) (fun _ ↦ ()) A
  · rw [hneg]
    exact schattenGauge_sum_sum_ite_comp_comp_le p hP hPo hQ hQo a b A

end TauCeti
