/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Cube
public import TauCeti.MeasureTheory.Function.LpSeminorm.Rademacher
import TauCeti.Probability.Independence.FairBits

/-!
# Absorbing the initial value of a Paley–Walsh process

An independent first sign turns a Paley–Walsh process with initial value `x` into a
zero-start process. Its first amplitude is `x`; subsequent amplitudes multiply the
original amplitudes by the first sign. The resulting terminal value is the original
terminal value, evaluated on the remaining bits, times the first sign.

For a sequence of independent fair bits, this operation preserves every terminal Lᵖ
seminorm, comparing the symmetrized path at time `n + 1` with the original at time `n`,
including after deterministic scalar multiplication of the initial value and the differences.
More generally, norm preservation only needs a.e. measurability of the length-`n + 1` prefix
and identical laws for the original and shifted length-`n` prefixes. Consequently a common
bound by `C` times the untransformed terminal Lᵖ seminorm for transforms on zero-start
paths also holds for transforms that include the initial value, with exactly the same `C`.
The deterministic coefficients may lie in any fixed set, including the unit sphere or closed
unit disk, and the bound equivalence only requires shift-invariance of the finite prefix laws.

On uniform finite cubes the same symmetrization preserves both the terminal seminorm and
the randomized seminorm, when the original initial value is randomized as a separate term.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, §4.2, pp. 281–285.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {Ω E : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {r : ℕ → Ω → Bool}

section Amplitudes

variable {F : Type*} [Neg F]

/-- Amplitudes of the zero-start path obtained by inserting a first sign before a path
with initial value `x`. The later amplitudes are multiplied by that first sign. -/
def paleyWalshSymmetrizedAmplitudes (x : F) (v : (n : ℕ) → (Fin n → Bool) → F) :
    (n : ℕ) → (Fin n → Bool) → F
  | 0, _ => x
  | n + 1, e => if e 0 then v n (Fin.tail e) else -v n (Fin.tail e)

/-- The first symmetrized amplitude is the original initial value. -/
@[simp]
theorem paleyWalshSymmetrizedAmplitudes_zero (x : F)
    (v : (n : ℕ) → (Fin n → Bool) → F) (e : Fin 0 → Bool) :
    paleyWalshSymmetrizedAmplitudes x v 0 e = x := (rfl)

/-- Each later symmetrized amplitude uses the tail bits and takes its sign from the first
bit. -/
@[simp]
theorem paleyWalshSymmetrizedAmplitudes_succ (x : F)
    (v : (n : ℕ) → (Fin n → Bool) → F) (n : ℕ) (e : Fin (n + 1) → Bool) :
    paleyWalshSymmetrizedAmplitudes x v (n + 1) e =
      if e 0 then v n (Fin.tail e) else -v n (Fin.tail e) := (rfl)

end Amplitudes

omit [MeasurableSpace Ω] in
/-- After the inserted first increment, each increment is the corresponding tail increment
multiplied by the first sign. -/
@[simp high]
theorem paleyWalshIncrement_symmetrized_succ [InvolutiveNeg E] (x : E)
    (v : (n : ℕ) → (Fin n → Bool) → E) (n : ℕ) (ω : Ω) :
    paleyWalshIncrement r (paleyWalshSymmetrizedAmplitudes x v) (n + 1) ω =
      if r 0 ω then paleyWalshIncrement (fun k ↦ r (k + 1)) v n ω
        else -paleyWalshIncrement (fun k ↦ r (k + 1)) v n ω := by
  simp only [paleyWalshIncrement_apply, paleyWalshSymmetrizedAmplitudes_succ, tail_bitPrefix,
    bitPrefix_apply, Fin.val_zero]
  cases r 0 ω <;> cases r (n + 1) ω <;> simp

omit [MeasurableSpace Ω] in
/-- The symmetrized zero-start path at time `n + 1` is the tail path at time `n`,
multiplied by the first sign. -/
@[simp high]
theorem paleyWalshProcess_symmetrized [AddCommGroup E] (x : E)
    (v : (n : ℕ) → (Fin n → Bool) → E) (n : ℕ) (ω : Ω) :
    paleyWalshProcess r 0 (paleyWalshSymmetrizedAmplitudes x v) (n + 1) ω =
      if r 0 ω then paleyWalshProcess (fun k ↦ r (k + 1)) x v n ω
        else -paleyWalshProcess (fun k ↦ r (k + 1)) x v n ω := by
  simp only [paleyWalshProcess_apply,
    Int.toNat_natCast_add_one, Int.toNat_natCast, Finset.sum_range_succ',
    paleyWalshIncrement_symmetrized_succ]
  cases h : r 0 ω <;> simp [paleyWalshIncrement_apply, h, Finset.sum_neg_distrib, add_comm]

/-- Inserting the first sign and absorbing the initial value preserves the terminal
Lᵖ seminorm when the length-`n + 1` prefix is a.e. measurable and its shifted length-`n`
prefix has the same law as the original prefix, possibly on a different measure space.
In particular this holds for independent fair bits, comparing the symmetrized process at
time `n + 1` with the original at time `n`. -/
theorem eLpNorm_paleyWalshProcess_symmetrized [SeminormedAddCommGroup E]
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {s : ℕ → Ω' → Bool}
    (x : E) (v : (n : ℕ) → (Fin n → Bool) → E) (n : ℕ) (p : ℝ≥0∞)
    (hr : AEMeasurable (bitPrefix r (n + 1)) μ)
    (hlaw : IdentDistrib (bitPrefix (fun k ↦ r (k + 1)) n) (bitPrefix s n) μ ν) :
    eLpNorm (paleyWalshProcess r 0 (paleyWalshSymmetrizedAmplitudes x v)
      (n + 1)) p μ =
      eLpNorm (paleyWalshProcess s x v n) p ν := by
  have hmeas := aestronglyMeasurable_paleyWalshProcess_of_aemeasurable_bitPrefix
    0 (paleyWalshSymmetrizedAmplitudes x v) (n + 1) (by simpa using hr)
  have htail := aestronglyMeasurable_paleyWalshProcess_of_aemeasurable_bitPrefix
    x v n (by simpa using hlaw.aemeasurable_fst)
  calc
    _ = eLpNorm (paleyWalshProcess (fun k ↦ r (k + 1)) x v n) p μ :=
      eLpNorm_congr_eNorm_ae hmeas htail
        (ae_of_all μ fun ω ↦ by rw [paleyWalshProcess_symmetrized]; split <;> simp)
    _ = _ := eLpNorm_paleyWalshProcess_eq_of_identDistrib_bitPrefix x v n p (by simpa using hlaw)

/-- Predictable coefficients after inserting a first sign: the new first coefficient is
`c₀`, and later coefficients use the tail bits, ignoring the inserted sign. -/
def paleyWalshPrependCoeff {𝕂 : Type*} (c₀ : 𝕂)
    (c : (k : ℕ) → (Fin k → Bool) → 𝕂) : (k : ℕ) → (Fin k → Bool) → 𝕂
  | 0, _ => c₀
  | k + 1, e => c k (Fin.tail e)

/-- The first prepended coefficient is the coefficient of the initial value. -/
@[simp]
theorem paleyWalshPrependCoeff_zero {𝕂 : Type*} (c₀ : 𝕂)
    (c : (k : ℕ) → (Fin k → Bool) → 𝕂) (e : Fin 0 → Bool) :
    paleyWalshPrependCoeff c₀ c 0 e = c₀ := (rfl)

/-- Later prepended coefficients use the original coefficients on the tail bits. -/
@[simp]
theorem paleyWalshPrependCoeff_succ {𝕂 : Type*} (c₀ : 𝕂)
    (c : (k : ℕ) → (Fin k → Bool) → 𝕂) (k : ℕ) (e : Fin (k + 1) → Bool) :
    paleyWalshPrependCoeff c₀ c (k + 1) e = c k (Fin.tail e) := (rfl)

/-- Prepending a coefficient preserves a common norm bound through the new terminal depth. -/
theorem norm_paleyWalshPrependCoeff_le {𝕂 : Type*} [Norm 𝕂] {c₀ : 𝕂}
    {c : (k : ℕ) → (Fin k → Bool) → 𝕂} {n : ℕ} {R : ℝ}
    (hc₀ : ‖c₀‖ ≤ R) (hc : ∀ k < n, ∀ e, ‖c k e‖ ≤ R) :
    ∀ k < n + 1, ∀ e, ‖paleyWalshPrependCoeff c₀ c k e‖ ≤ R := by
  intro k hk e
  cases k with
  | zero => simpa only [paleyWalshPrependCoeff_zero] using hc₀
  | succ k => simpa only [paleyWalshPrependCoeff_succ] using hc k (by omega) (Fin.tail e)

/-- Absorbing the initial value preserves the terminal seminorm on finite uniform cubes,
including at zero and infinite exponents. -/
@[simp]
theorem eLpNorm_paleyWalshCube_symmetrized [SeminormedAddCommGroup E]
    (x : E) (v : (n : ℕ) → (Fin n → Bool) → E) (n : ℕ) (p : ℝ≥0∞) :
    eLpNorm (paleyWalshCube 0 (paleyWalshSymmetrizedAmplitudes x v) (n + 1)) p
        (uniformOn Set.univ) =
      eLpNorm (paleyWalshCube x v n) p (uniformOn Set.univ) := by
  obtain ⟨Ω, m, μ, r, hr, hind, hfair, _⟩ := exists_independent_fair_bits ℕ
  have h := eLpNorm_paleyWalshProcess_symmetrized (μ := μ) x v n p
    (measurable_bitPrefix (fun k ↦ hr k)).aemeasurable
    (IdentDistrib.refl (measurable_bitPrefix (fun k ↦ hr (k + 1))).aemeasurable)
  rw [← Nat.cast_add_one] at h
  rwa [eLpNorm_paleyWalshProcess_eq_cube_of_independent hr hind hfair,
    eLpNorm_paleyWalshProcess_eq_cube_of_independent (fun k ↦ hr (k + 1))
      (hind.precomp Nat.succ_injective) (fun k ↦ hfair (k + 1))] at h

/-- Absorbing the initial value commutes with applying scalar coefficients, with the
initial coefficient occupying the new first position. Later predictable coefficients
use the tail bits, so they ignore the inserted first sign. -/
theorem paleyWalshSymmetrizedAmplitudes_smul {𝕂 F : Type*} [AddGroup F]
    [DistribSMul 𝕂 F] (x : F)
    (v : (n : ℕ) → (Fin n → Bool) → F) (c₀ : 𝕂)
    (c : (k : ℕ) → (Fin k → Bool) → 𝕂) :
    paleyWalshSymmetrizedAmplitudes (c₀ • x) (fun k e ↦ c k e • v k e) =
      fun k e ↦ paleyWalshPrependCoeff c₀ c k e • paleyWalshSymmetrizedAmplitudes x v k e := by
  funext k e
  cases k <;> simp only [paleyWalshSymmetrizedAmplitudes_zero,
    paleyWalshSymmetrizedAmplitudes_succ, paleyWalshPrependCoeff_zero,
    paleyWalshPrependCoeff_succ]
  split <;> simp

/-- Randomizing all increments of the symmetrized path has the same seminorm as
independently randomizing the original initial value and all its increments. -/
@[simp]
theorem rademacherELpNorm_paleyWalsh_symmetrized [SeminormedAddCommGroup E]
    (x : E) (v : (k : ℕ) → (Fin k → Bool) → E) (n : ℕ) (p : ℝ≥0∞) :
    rademacherELpNorm
        (fun i : Fin (n + 1) ↦ paleyWalshIncrement (finiteWordBits (n + 1))
          (paleyWalshSymmetrizedAmplitudes x v) i) p (uniformOn Set.univ) =
      rademacherELpNorm
        (Fin.cons (fun _ : Fin n → Bool ↦ x)
          (fun i : Fin n ↦ paleyWalshIncrement (finiteWordBits n) v i)) p
        (uniformOn Set.univ) := by
  rw [rademacherELpNorm_def, rademacherELpNorm_def]
  apply congrArg (fun f ↦ eLpNorm f p (uniformOn Set.univ))
  funext ε
  let c (k : ℕ) : ℤˣ := if hk : k < n + 1 then ε ⟨k, hk⟩ else 1
  have hc (i : Fin (n + 1)) : c i = ε i := dite_eq_left i.isLt
  have hleft : (fun ω ↦ ∑ i : Fin (n + 1), ε i •
      paleyWalshIncrement (finiteWordBits (n + 1))
        (paleyWalshSymmetrizedAmplitudes x v) i ω) =
      paleyWalshCube 0
        (fun k a ↦ c k • paleyWalshSymmetrizedAmplitudes x v k a) (n + 1) := by
    rw [paleyWalshCube_zero_smul_eq_sum]
    simp only [hc]
  have hright : (fun ω : Fin n → Bool ↦ ∑ i : Fin (n + 1), ε i •
      (Fin.cons (α := fun _ : Fin (n + 1) ↦ (Fin n → Bool) → E)
        (fun _ ↦ x) (fun i : Fin n ↦ paleyWalshIncrement (finiteWordBits n) v i) i) ω) =
      paleyWalshCube (c 0 • x) (fun k a ↦ c (k + 1) • v k a) n := by
    have hcube : paleyWalshCube (c 0 • x) (fun k a ↦ c (k + 1) • v k a) n =
        (fun ω ↦ c 0 • x + paleyWalshCube 0 (fun k a ↦ c (k + 1) • v k a) n ω) := by
      ext ω
      simp only [paleyWalshCube_apply, zero_add]
    rw [hcube, paleyWalshCube_zero_smul_eq_sum]
    funext ω
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hc0 : c 0 = ε 0 := by simpa only [Fin.val_zero] using hc 0
    have hcs (i : Fin n) : c (i + 1) = ε i.succ := by
      simpa only [Fin.val_succ] using hc i.succ
    simp only [hc0, hcs]
  have hsmul : (fun k a ↦ c k • paleyWalshSymmetrizedAmplitudes x v k a) =
      paleyWalshSymmetrizedAmplitudes (c 0 • x) (fun k a ↦ c (k + 1) • v k a) := by
    rw [paleyWalshSymmetrizedAmplitudes_smul x v (c 0) fun k _ ↦ c (k + 1)]
    funext k e
    cases k <;> rfl
  rw [hleft, hright, hsmul]
  exact eLpNorm_paleyWalshCube_symmetrized _ _ _ _

section Scalar

variable [SeminormedAddCommGroup E] {𝕂 : Type*} [DistribSMul 𝕂 E]

/-- The transform estimate on a symmetrized zero-start path is exactly the estimate
including the original initial value. Later coefficients may depend on the preceding bits
but ignore the inserted first sign. Only the tested finite prefix laws are needed, and the
original path may live on a different measure space. -/
theorem paleyWalshProcess_transform_bound_symmetrized_iff
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {s : ℕ → Ω' → Bool}
    (x : E) (v : (k : ℕ) → (Fin k → Bool) → E) (n : ℕ) (p C : ℝ≥0∞)
    (c₀ : 𝕂) (c : (k : ℕ) → (Fin k → Bool) → 𝕂)
    (hr : AEMeasurable (bitPrefix r (n + 1)) μ)
    (hlaw : IdentDistrib (bitPrefix (fun k ↦ r (k + 1)) n) (bitPrefix s n) μ ν) :
    (eLpNorm (paleyWalshProcess r 0 (fun k e ↦ paleyWalshPrependCoeff c₀ c k e •
        paleyWalshSymmetrizedAmplitudes x v k e) (n + 1 : ℕ)) p μ ≤
      C * eLpNorm (paleyWalshProcess r 0 (paleyWalshSymmetrizedAmplitudes x v)
        (n + 1 : ℕ)) p μ) ↔
    (eLpNorm (paleyWalshProcess s (c₀ • x) (fun k e ↦ c k e • v k e) n) p ν ≤
      C * eLpNorm (paleyWalshProcess s x v n) p ν) := by
  rw [← paleyWalshSymmetrizedAmplitudes_smul, Nat.cast_add_one,
    eLpNorm_paleyWalshProcess_symmetrized _ _ n p hr hlaw,
    eLpNorm_paleyWalshProcess_symmetrized _ _ n p hr hlaw]

/-- If finite prefix laws are shift-invariant, the transformed terminal Lᵖ seminorm is at
most `C` times the untransformed terminal Lᵖ seminorm for all zero-start Paley–Walsh paths
if and only if the same bound holds for transforms that also act on the initial value.
The deterministic coefficients lie in a fixed set `S`, which may be the unit sphere or
closed unit disk. The comparison uses the symmetrized path at time `n + 1` and the original
at time `n`. The coefficient of the initial value is `c 0`, and the coefficient of
difference `k` is `c (k + 1)`. -/
theorem paleyWalshProcess_transform_bound_zero_start_iff_with_initial_value
    (hlaw : ∀ n, IdentDistrib (bitPrefix (fun k ↦ r (k + 1)) n) (bitPrefix r n) μ μ)
    (S : Set 𝕂)
    (p : ℝ≥0∞) (C : ℝ≥0∞) :
    (∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → 𝕂),
      (∀ k, c k ∈ S) →
      eLpNorm (paleyWalshProcess r 0 (fun k e ↦ c k • v k e) n) p μ ≤
        C * eLpNorm (paleyWalshProcess r 0 v n) p μ) ↔
    (∀ (n : ℕ) (x : E) (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → 𝕂),
      (∀ k, c k ∈ S) →
      eLpNorm (paleyWalshProcess r (c 0 • x) (fun k e ↦ c (k + 1) • v k e) n) p μ ≤
        C * eLpNorm (paleyWalshProcess r x v n) p μ) := by
  constructor
  · intro h n x v c hc
    have htest := h (n + 1) (paleyWalshSymmetrizedAmplitudes x v) c hc
    apply (paleyWalshProcess_transform_bound_symmetrized_iff x v n p C
      (c 0) (fun k _ ↦ c (k + 1)) (hlaw (n + 1)).aemeasurable_snd (hlaw n)).mp
    have hcoeff : paleyWalshPrependCoeff (c 0) (fun k _ ↦ c (k + 1)) =
        (fun k _ ↦ c k) := by
      funext k e
      cases k <;> simp
    simpa only [hcoeff] using htest
  · intro h n v c hc
    have htest := h n 0 v (fun k ↦ c (k - 1)) (fun k ↦ hc (k - 1))
    simpa using htest

end Scalar

end TauCeti
