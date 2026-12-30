/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
import TauCeti.Algebra.BigOperators.Expect

/-!
# Splicing Paley–Walsh trees

Two finite Paley–Walsh paths can be attached to the children of a new binary split even when
their deterministic transform coefficients differ. Run the first path during one time block
and the second during the next, setting the amplitudes on the inactive branch to zero.
The resulting coefficients are still deterministic, and the terminal payoff averages the two
branch payoffs. This is the tree-splicing operation used to establish midpoint concavity of
Burkholder envelopes.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, proof of Theorem 4.5.6, pp. 332–336.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω Ω' E : Type*}

/-- Bits for a new first split, followed by `n` bits from the first source and then bits from
the second source. The sources occupy separate time blocks, independently of the first bit. -/
def paleyWalshSpliceBits (n : ℕ) (r : ℕ → Ω → Bool) (s : ℕ → Ω' → Bool) :
    ℕ → Bool × Ω × Ω' → Bool
  | 0, ω => ω.1
  | k + 1, ω => if k < n then r k ω.2.1 else s (k - n) ω.2.2

@[simp]
theorem paleyWalshSpliceBits_zero (n : ℕ) (r : ℕ → Ω → Bool) (s : ℕ → Ω' → Bool)
    (ω : Bool × Ω × Ω') : paleyWalshSpliceBits n r s 0 ω = ω.1 := (rfl)

/-- Formula for the bits after the new first split. -/
@[simp]
theorem paleyWalshSpliceBits_succ (n : ℕ) (r : ℕ → Ω → Bool) (s : ℕ → Ω' → Bool)
    (k : ℕ) (ω : Bool × Ω × Ω') :
    paleyWalshSpliceBits n r s (k + 1) ω =
      if k < n then r k ω.2.1 else s (k - n) ω.2.2 := (rfl)

/-- Amplitudes after a first increment `z`: the true branch runs `v` for `n` steps, then
freezes; the false branch waits `n` steps, then runs `w`. Each amplitude sees only past bits. -/
def paleyWalshSpliceAmplitudes [Zero E] (n : ℕ) (z : E)
    (v w : (k : ℕ) → (Fin k → Bool) → E) : (k : ℕ) → (Fin k → Bool) → E
  | 0, _ => z
  | k + 1, e => if k < n then (if e 0 then v k (Fin.tail e) else 0)
      else if e 0 then 0 else w (k - n) (fun i ↦ e ⟨n + i + 1, by omega⟩)

@[simp]
theorem paleyWalshSpliceAmplitudes_zero [Zero E] (n : ℕ) (z : E)
    (v w : (k : ℕ) → (Fin k → Bool) → E) (e : Fin 0 → Bool) :
    paleyWalshSpliceAmplitudes n z v w 0 e = z := (rfl)

/-- Formula for the amplitudes after the first split, including both inactive branches. -/
@[simp]
theorem paleyWalshSpliceAmplitudes_succ [Zero E] (n : ℕ) (z : E)
    (v w : (k : ℕ) → (Fin k → Bool) → E) (k : ℕ) (e : Fin (k + 1) → Bool) :
    paleyWalshSpliceAmplitudes n z v w (k + 1) e =
      if k < n then (if e 0 then v k (Fin.tail e) else 0)
      else if e 0 then 0 else w (k - n) (fun i ↦ e ⟨n + i + 1, by omega⟩) := (rfl)

/-- Deterministic coefficients for a first split and two successive time blocks. -/
def paleyWalshSpliceCoefficients {α : Type*} (n : ℕ) (c : α) (a b : ℕ → α) : ℕ → α
  | 0 => c
  | k + 1 => if k < n then a k else b (k - n)

@[simp]
theorem paleyWalshSpliceCoefficients_zero {α : Type*} (n : ℕ) (c : α) (a b : ℕ → α) :
    paleyWalshSpliceCoefficients n c a b 0 = c := (rfl)

@[simp]
theorem paleyWalshSpliceCoefficients_succ {α : Type*} (n : ℕ) (c : α) (a b : ℕ → α)
    (k : ℕ) : paleyWalshSpliceCoefficients n c a b (k + 1) =
      if k < n then a k else b (k - n) := (rfl)

section Laws

variable [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Measurable source bits give measurable spliced bits on the product space. -/
@[fun_prop]
theorem measurable_paleyWalshSpliceBits (n : ℕ) {r : ℕ → Ω → Bool} {s : ℕ → Ω' → Bool}
    (hr : ∀ k, Measurable (r k)) (hs : ∀ k, Measurable (s k)) (k : ℕ) :
    Measurable (paleyWalshSpliceBits n r s k) := by
  cases k with
  | zero => exact measurable_fst
  | succ k =>
    by_cases h : k < n
    · convert (hr k).comp (measurable_fst.comp measurable_snd) using 1
      funext ω
      simp [h]
    · convert (hs (k - n)).comp (measurable_snd.comp measurable_snd) using 1
      funext ω
      simp [h]

omit [MeasurableSpace Ω] [MeasurableSpace Ω'] in
private theorem splice_prefix_preimage (n m : ℕ) (r : ℕ → Ω → Bool) (s : ℕ → Ω' → Bool)
    (e : Fin (n + m + 1) → Bool) :
    bitPrefix (paleyWalshSpliceBits n r s) (n + m + 1) ⁻¹' {e} =
      {e 0} ×ˢ ((bitPrefix r n ⁻¹' {fun i : Fin n ↦ e ⟨i + 1, by omega⟩}) ×ˢ
        (bitPrefix s m ⁻¹' {fun i : Fin m ↦ e ⟨n + i + 1, by omega⟩})) := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using congrFun h 0
    · funext i
      simpa using congrFun h ⟨i + 1, by omega⟩
    · funext i
      simpa using congrFun h ⟨n + i + 1, by omega⟩
  · rintro ⟨h₀, hr, hs⟩
    funext i
    rcases i with ⟨k, hk⟩
    cases k with
    | zero => simpa using h₀
    | succ k =>
      by_cases h : k < n
      · simpa [paleyWalshSpliceBits, h] using congrFun hr ⟨k, h⟩
      · simpa [paleyWalshSpliceBits, h, Nat.add_sub_of_le (Nat.le_of_not_gt h)] using
          congrFun hs ⟨k - n, by omega⟩

/-- Independent fair finite prefixes remain a fair prefix after splicing. Only the prefix
laws at the two branch horizons are needed; later source bits are unrestricted. -/
theorem map_bitPrefix_paleyWalshSpliceBits_eq_uniformOn (n m : ℕ)
    {r : ℕ → Ω → Bool} {s : ℕ → Ω' → Bool} (hr : ∀ k, Measurable (r k))
    (hs : ∀ k, Measurable (s k)) (μ : Measure Ω) (ν : Measure Ω')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrlaw : ∀ e : Fin n → Bool, μ (bitPrefix r n ⁻¹' {e}) = 2⁻¹ ^ n)
    (hslaw : ∀ e : Fin m → Bool, ν (bitPrefix s m ⁻¹' {e}) = 2⁻¹ ^ m) :
    ((uniformOn Set.univ : Measure Bool).prod (μ.prod ν)).map
      (bitPrefix (paleyWalshSpliceBits n r s) (n + m + 1)) = uniformOn Set.univ := by
  refine map_bitPrefix_eq_uniformOn_of_measure_preimage_singleton
    (fun i ↦ (measurable_paleyWalshSpliceBits n hr hs i).aemeasurable) fun e ↦ ?_
  rw [splice_prefix_preimage, Measure.prod_prod, Measure.prod_prod, hrlaw, hslaw]
  rw [uniformOn_univ]
  simp [pow_add, pow_succ, div_eq_mul_inv, mul_comm]

end Laws

section Algebra

variable [AddCommGroup E] (n : ℕ) (r : ℕ → Ω → Bool) (s : ℕ → Ω' → Bool)
  (z : E) (v w : (k : ℕ) → (Fin k → Bool) → E)

private theorem splice_increment_left {k : ℕ} (hk : k < n) (ω : Bool × Ω × Ω') :
    paleyWalshIncrement (paleyWalshSpliceBits n r s)
      (paleyWalshSpliceAmplitudes n z v w) (k + 1) ω =
      if ω.1 then paleyWalshIncrement r v k ω.2.1 else 0 := by
  have hprefix : Fin.tail (bitPrefix (paleyWalshSpliceBits n r s) (k + 1) ω) =
      bitPrefix r k ω.2.1 := by
    ext i
    simp [Fin.tail_def, paleyWalshSpliceBits, (i.isLt.trans hk)]
  simp only [paleyWalshIncrement_apply, paleyWalshSpliceAmplitudes_succ, hk, ↓reduceIte,
    bitPrefix_apply, Fin.val_zero, paleyWalshSpliceBits_zero, hprefix,
    paleyWalshSpliceBits_succ]
  cases ω.1 <;> cases r k ω.2.1 <;> simp

private theorem splice_increment_right (k : ℕ) (ω : Bool × Ω × Ω') :
    paleyWalshIncrement (paleyWalshSpliceBits n r s)
      (paleyWalshSpliceAmplitudes n z v w) (n + k + 1) ω =
      if ω.1 then 0 else paleyWalshIncrement s w k ω.2.2 := by
  -- Normalize the dependent prefix before identifying its length with the branch time.
  have hprefix (l : ℕ) : (fun i : Fin l ↦ s i ω.2.2) = bitPrefix s l ω.2.2 := by
    ext i
    simp
  simp only [paleyWalshIncrement_apply, paleyWalshSpliceAmplitudes_succ,
    add_lt_iff_neg_left, not_lt_zero, ↓reduceIte,
    bitPrefix_apply, Fin.val_zero, paleyWalshSpliceBits_zero,
    paleyWalshSpliceBits_succ, Nat.add_sub_cancel_left]
  cases ω.1 <;> cases s k ω.2.2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, neg_inj, neg_zero, hprefix]
  all_goals
    exact congrArg (fun l ↦ w l (bitPrefix s l ω.2.2)) (Nat.add_sub_cancel_left n k)

/-- The terminal value of the spliced tree is the selected branch terminal value.
The branch lengths `n` and `m` may differ, and either may be zero. -/
theorem paleyWalshProcess_splice (x : E) (m : ℕ) (ω : Bool × Ω × Ω') :
    paleyWalshProcess (paleyWalshSpliceBits n r s) x
      (paleyWalshSpliceAmplitudes n z v w) (↑(n + m + 1)) ω =
      if ω.1 then paleyWalshProcess r (x + z) v n ω.2.1
      else paleyWalshProcess s (x - z) w m ω.2.2 := by
  rw [paleyWalshProcess_apply, Int.toNat_natCast, Finset.sum_range_succ',
    Finset.sum_range_add]
  have hleft := Finset.sum_congr rfl fun k (hk : k ∈ Finset.range n) ↦
    splice_increment_left n r s z v w (Finset.mem_range.mp hk) ω
  have hright := Finset.sum_congr rfl fun k (_ : k ∈ Finset.range m) ↦
    splice_increment_right n r s z v w k ω
  rw [hleft, hright]
  cases h : ω.1 <;>
    simp [paleyWalshIncrement_apply, paleyWalshSpliceBits, h, paleyWalshProcess_apply,
      sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

end Algebra

section Transform

variable {𝕜 : Type*} [Zero E] [SMulZeroClass 𝕜 E]

/-- Transforming the spliced amplitudes is the same as splicing the transformed amplitudes.
The two branch coefficient sequences need not agree. -/
theorem paleyWalshSpliceAmplitudes_smul (n : ℕ) (z : E)
    (v w : (k : ℕ) → (Fin k → Bool) → E) (c : 𝕜) (a b : ℕ → 𝕜) :
    paleyWalshSpliceAmplitudes n (c • z) (fun k e ↦ a k • v k e)
      (fun k e ↦ b k • w k e) =
      fun k e ↦ paleyWalshSpliceCoefficients n c a b k •
        paleyWalshSpliceAmplitudes n z v w k e := by
  funext k e
  cases k with
  | zero => simp
  | succ k =>
    simp only [paleyWalshSpliceAmplitudes_succ, paleyWalshSpliceCoefficients_succ]
    split_ifs <;> simp_all

end Transform

section Phase

variable {𝕜 : Type*} [Norm 𝕜]

/-- Unimodularity is preserved through the combined horizon, requiring only the coefficients
used before the two branch horizons to be unimodular. -/
theorem norm_paleyWalshSpliceCoefficients (n m : ℕ) (c : 𝕜) (a b : ℕ → 𝕜)
    (hc : ‖c‖ = 1) (ha : ∀ k < n, ‖a k‖ = 1) (hb : ∀ k < m, ‖b k‖ = 1)
    {k : ℕ} (hk : k < n + m + 1) : ‖paleyWalshSpliceCoefficients n c a b k‖ = 1 := by
  cases k with
  | zero => exact hc
  | succ k =>
    rw [paleyWalshSpliceCoefficients_succ]
    split_ifs with h
    · exact ha k h
    · exact hb (k - n) (by omega)

end Phase

section TransformTerminal

variable {𝕜 : Type*} [AddCommGroup E] [SMulZeroClass 𝕜 E]

/-- The transformed terminal value of the spliced tree uses the selected branch's own
coefficient sequence, after the common first transformed increment. -/
theorem paleyWalshProcess_transform_splice (n m : ℕ) (r : ℕ → Ω → Bool)
    (s : ℕ → Ω' → Bool) (y z : E) (v w : (k : ℕ) → (Fin k → Bool) → E)
    (c : 𝕜) (a b : ℕ → 𝕜) (ω : Bool × Ω × Ω') :
    paleyWalshProcess (paleyWalshSpliceBits n r s) y
      (fun k e ↦ paleyWalshSpliceCoefficients n c a b k •
        paleyWalshSpliceAmplitudes n z v w k e) (↑(n + m + 1)) ω =
      if ω.1 then paleyWalshProcess r (y + c • z) (fun k e ↦ a k • v k e) n ω.2.1
      else paleyWalshProcess s (y - c • z) (fun k e ↦ b k • w k e) m ω.2.2 := by
  rw [← paleyWalshSpliceAmplitudes_smul]
  exact paleyWalshProcess_splice n r s (c • z) _ _ y m ω

/-- The expected terminal payoff of a spliced tree is the average of the two expected branch
payoffs. The sources are sampled independently and uniformly; no regularity of `U` is needed.
Together with preservation of fair finite prefixes, this identity splices admissible tests
with distinct deterministic phase sequences. -/
theorem expect_paleyWalshProcess_splice [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω']
    (n m : ℕ) (r : ℕ → Ω → Bool) (s : ℕ → Ω' → Bool) (x y z : E)
    (v w : (k : ℕ) → (Fin k → Bool) → E) (c : 𝕜) (a b : ℕ → 𝕜) (U : E → E → ℝ) :
    (𝔼 ω : Bool × Ω × Ω', U
      (paleyWalshProcess (paleyWalshSpliceBits n r s) x
        (paleyWalshSpliceAmplitudes n z v w) (↑(n + m + 1)) ω)
      (paleyWalshProcess (paleyWalshSpliceBits n r s) y
        (fun k e ↦ paleyWalshSpliceCoefficients n c a b k •
          paleyWalshSpliceAmplitudes n z v w k e) (↑(n + m + 1)) ω)) =
      ((𝔼 ω, U (paleyWalshProcess r (x + z) v n ω)
        (paleyWalshProcess r (y + c • z) (fun k e ↦ a k • v k e) n ω)) +
      (𝔼 ω, U (paleyWalshProcess s (x - z) w m ω)
        (paleyWalshProcess s (y - c • z) (fun k e ↦ b k • w k e) m ω))) / 2 := by
  simp only [expect_prod_type, paleyWalshProcess_splice, paleyWalshProcess_transform_splice]
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  simp

end TransformTerminal

end TauCeti
