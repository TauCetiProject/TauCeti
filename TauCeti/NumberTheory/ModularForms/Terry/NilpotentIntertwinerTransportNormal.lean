/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guujincheng
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.NilpotentIntertwinerTransport
/-!
# Normal convergence for nilpotent-block coefficient transport
-/

public section

open scoped BigOperators Matrix
namespace TauCeti.NilpotentIntertwinerTransport

/-! ### Normal convergence under finite block transport -/
/-- A summable norm majorant uniform over a set. -/
def HasNormalMajorantOn {X : Type*} (u : ℤ → X → ℂ) (s : Set X) : Prop :=
  ∃ bound : ℤ → ℝ, (∀ n, 0 ≤ bound n) ∧ Summable bound ∧
    ∀ n z, z ∈ s → ‖u n z‖ ≤ bound n

namespace HasNormalMajorantOn

theorem zero {X : Type*} (s : Set X) :
    HasNormalMajorantOn (fun _ _ ↦ 0) s := by
  exact ⟨0, fun _ ↦ le_rfl, summable_zero, by simp⟩
theorem add {X : Type*} {u v : ℤ → X → ℂ} {s : Set X}
    (hu : HasNormalMajorantOn u s) (hv : HasNormalMajorantOn v s) :
    HasNormalMajorantOn (fun n z ↦ u n z + v n z) s := by
  obtain ⟨bu, hbu, hsumu, hule⟩ := hu
  obtain ⟨bv, hbv, hsumv, hvle⟩ := hv
  refine ⟨fun n ↦ bu n + bv n, fun n ↦ add_nonneg (hbu n) (hbv n), hsumu.add hsumv, ?_⟩
  intro n z hz
  exact (norm_add_le _ _).trans (add_le_add (hule n z hz) (hvle n z hz))

theorem const_mul {X : Type*} {u : ℤ → X → ℂ} {s : Set X}
    (hu : HasNormalMajorantOn u s) (c : ℂ) :
    HasNormalMajorantOn (fun n z ↦ c * u n z) s := by
  obtain ⟨b, hb, hsumb, hle⟩ := hu
  refine ⟨fun n ↦ ‖c‖ * b n, fun n ↦ mul_nonneg (norm_nonneg _) (hb n),
    hsumb.mul_left ‖c‖, ?_⟩
  intro n z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hle n z hz) (norm_nonneg c)

/-- Multiplication by a uniformly bounded function preserves a normal majorant. -/
theorem mul_bounded {X : Type*} {u : ℤ → X → ℂ} {s : Set X}
    (hu : HasNormalMajorantOn u s) (g : X → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ z ∈ s, ‖g z‖ ≤ C) :
    HasNormalMajorantOn (fun n z ↦ g z * u n z) s := by
  obtain ⟨b, hb, hsumb, hle⟩ := hu
  refine ⟨fun n ↦ C * b n, fun n ↦ mul_nonneg hC (hb n), hsumb.mul_left C, ?_⟩
  intro n z hz
  rw [norm_mul]
  exact mul_le_mul (hg z hz) (hle n z hz) (norm_nonneg _) hC
/-- Restricting the set preserves a normal majorant. -/
theorem mono {X : Type*} {u : ℤ → X → ℂ} {s t : Set X}
    (hu : HasNormalMajorantOn u s) (hts : t ⊆ s) : HasNormalMajorantOn u t := by
  obtain ⟨b, hb, hsumb, hle⟩ := hu
  exact ⟨b, hb, hsumb, fun n z hz ↦ hle n z (hts hz)⟩

theorem congr {X : Type*} {u v : ℤ → X → ℂ} {s : Set X}
    (hu : HasNormalMajorantOn u s) (h : ∀ n z, u n z = v n z) :
    HasNormalMajorantOn v s := by
  obtain ⟨b, hb, hsumb, hle⟩ := hu
  exact ⟨b, hb, hsumb, fun n z hz ↦ by rw [← h n z]; exact hle n z hz⟩

/-- Integer reindexing preserves a normal majorant when the corresponding power
of the parameter is uniformly bounded. -/
theorem shift_zpow {X : Type*} {a : ℤ → X → ℂ} {q : X → ℂ} {s : Set X}
    (h : HasNormalMajorantOn (fun n z ↦ a n z * q z ^ n) s)
    (m : ℤ) (C : ℝ) (hC : 0 ≤ C)
    (hq : ∀ z ∈ s, q z ≠ 0) (hbound : ∀ z ∈ s, ‖q z ^ m‖ ≤ C) :
    HasNormalMajorantOn (fun n z ↦ a (n - m) z * q z ^ n) s := by
  obtain ⟨b, hb, hsumb, hle⟩ := h
  have hsumShift : Summable (fun n : ℤ ↦ b (n - m)) := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      (Equiv.addRight (-m)).summable_iff.mpr hsumb
  refine ⟨fun n ↦ C * b (n - m), fun n ↦ mul_nonneg hC (hb _),
    hsumShift.mul_left C, ?_⟩
  intro n z hz
  have hterm :
      a (n - m) z * q z ^ n =
        q z ^ m * (a (n - m) z * q z ^ (n - m)) := by
    rw [show n = m + (n - m) by ring, zpow_add₀ (hq z hz)]
    ring_nf
  change ‖a (n - m) z * q z ^ n‖ ≤ C * b (n - m)
  rw [hterm, norm_mul]
  exact mul_le_mul (hbound z hz) (hle (n - m) z hz) (norm_nonneg _) hC

/-- On a compact set, continuity and nonvanishing supply the bound needed for
integer reindexing. -/
theorem shift_zpow_on_compact {X : Type*} [TopologicalSpace X]
    {a : ℤ → X → ℂ} {q : X → ℂ} {s : Set X}
    (h : HasNormalMajorantOn (fun n z ↦ a n z * q z ^ n) s)
    (m : ℤ) (hs : IsCompact s) (hqcont : ContinuousOn q s)
    (hq : ∀ z ∈ s, q z ≠ 0) :
    HasNormalMajorantOn (fun n z ↦ a (n - m) z * q z ^ n) s := by
  have hpowcont : ContinuousOn (fun z ↦ ‖q z ^ m‖) s :=
    (hqcont.zpow₀ m fun z hz ↦ Or.inl (hq z hz)).norm
  obtain ⟨C, hC⟩ := bddAbove_def.mp (hs.bddAbove_image hpowcont)
  apply h.shift_zpow m (max C 0) (le_max_right _ _) hq
  intro z hz
  exact (hC _ (Set.mem_image_of_mem _ hz)).trans (le_max_left _ _)

theorem finset_sum {X A : Type*} {s : Set X} (t : Finset A)
    (u : A → ℤ → X → ℂ) (h : ∀ i ∈ t, HasNormalMajorantOn (u i) s) :
    HasNormalMajorantOn (fun n z ↦ ∑ i ∈ t, u i n z) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero s
  | @insert i t hi ih =>
      simpa [Finset.sum_insert, hi] using (h i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end HasNormalMajorantOn
/-- Normal convergence is preserved by one rectangular block. -/
theorem blockCoefficientContribution_hasNormalMajorantOn {X : Type*}
    [Fintype ι]
    (P : Matrix κ ι ℂ) (a : LowerTruncatedCoefficients ι) (m : ℤ)
    (qpow : ℤ → X → ℂ) (s : Set X)
    (h : ∀ y, HasNormalMajorantOn (fun n z ↦ a.coeff (n - m) y * qpow n z) s)
    (x : κ) :
    HasNormalMajorantOn
      (fun n z ↦ blockCoefficientContribution P a m n x * qpow n z) s := by
  classical
  have hfinite := HasNormalMajorantOn.finset_sum Finset.univ
    (fun y n z ↦ P x y * (a.coeff (n - m) y * qpow n z))
    (fun y _ ↦ (h y).const_mul (P x y))
  refine hfinite.congr fun n z ↦ ?_
  simp [blockCoefficientContribution, Finset.sum_mul, mul_assoc]

/-- Normal convergence is preserved by a finite dependent family of rectangular blocks. -/
theorem transportBlockCoefficients_hasNormalMajorantOn {X J L : Type*}
    [Fintype J] {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)]
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (m : L → J → ℤ)
    (a : ∀ j, LowerTruncatedCoefficients (ι j)) (qpow : ℤ → X → ℂ)
    (s : Set X) (l : L)
    (h : ∀ j y, HasNormalMajorantOn
      (fun n z ↦ (a j).coeff (n - m l j) y * qpow n z) s)
    (x : κ l) :
    HasNormalMajorantOn
      (fun n z ↦ (transportBlockCoefficients P m a l).coeff n x * qpow n z) s := by
  classical
  have hfinite := HasNormalMajorantOn.finset_sum Finset.univ
    (fun j n z ↦ blockCoefficientContribution (P l j) (a j) (m l j) n x * qpow n z)
    (fun j _ ↦ blockCoefficientContribution_hasNormalMajorantOn
      (P l j) (a j) (m l j) qpow s (h j) x)
  refine hfinite.congr fun n z ↦ ?_
  simp [transportBlockCoefficients, Finset.sum_mul]

/-- Normal convergence for coefficient transport using the canonically recovered lifts. -/
theorem classifiedTransportBlockCoefficients_hasNormalMajorantOn {X J L : Type*}
    [Fintype J] [Fintype L] {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (hP : BlockMonodromyIntertwines source target P)
    (a : ∀ j, LowerTruncatedCoefficients (ι j)) (qpow : ℤ → X → ℂ)
    (s : Set X) (l : L)
    (h : ∀ j y, P l j ≠ 0 → HasNormalMajorantOn
      (fun n z ↦ (a j).coeff
        (n - exponentLift (source.exponent j) (target.exponent l)) y * qpow n z) s)
    (x : κ l) :
    HasNormalMajorantOn
      (fun n z ↦
    (classifiedTransportBlockCoefficients source target P a l).coeff n x * qpow n z) s := by
  classical
  have hfinite := HasNormalMajorantOn.finset_sum Finset.univ
    (fun j n z ↦ blockCoefficientContribution (P l j) (a j)
      (exponentLift (source.exponent j) (target.exponent l)) n x * qpow n z)
    (fun j _ ↦ by
      rcases hP.classify_blocks_exponentLift source target P l j with hzero | _hcompatible
      · simpa [hzero, blockCoefficientContribution] using HasNormalMajorantOn.zero s
      · by_cases hzero : P l j = 0
        · simpa [hzero, blockCoefficientContribution] using HasNormalMajorantOn.zero s
        · exact blockCoefficientContribution_hasNormalMajorantOn
            (P l j) (a j) (exponentLift (source.exponent j) (target.exponent l))
            qpow s (fun y ↦ h j y hzero) x)
  refine hfinite.congr fun n z ↦ ?_
  simp [classifiedTransportBlockCoefficients, transportBlockCoefficients, Finset.sum_mul]

/-- Canonical coefficient transport derives every shifted normal majorant from
the original, unshifted expansions on a compact set. -/
theorem classifiedTransportBlockCoefficients_hasNormalMajorantOn_zpow
    {X J L : Type*} [TopologicalSpace X] [Fintype J] [Fintype L]
    {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (hP : BlockMonodromyIntertwines source target P)
    (a : ∀ j, LowerTruncatedCoefficients (ι j)) (q : X → ℂ)
    (s : Set X) (hs : IsCompact s) (hqcont : ContinuousOn q s)
    (hq : ∀ z ∈ s, q z ≠ 0) (l : L)
    (h : ∀ j y, HasNormalMajorantOn
      (fun n z ↦ (a j).coeff n y * q z ^ n) s)
    (x : κ l) :
    HasNormalMajorantOn
      (fun n z ↦
        (classifiedTransportBlockCoefficients source target P a l).coeff n x *
          q z ^ n) s := by
  apply classifiedTransportBlockCoefficients_hasNormalMajorantOn
    source target P hP a (fun n z ↦ q z ^ n) s l
  intro j y _hPzero
  exact (h j y).shift_zpow_on_compact
    (exponentLift (source.exponent j) (target.exponent l)) hs hqcont hq


end TauCeti.NilpotentIntertwinerTransport
