/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Basic
public import TauCeti.QuantumGroups.QuantumInteger.CommutatorString

/-!
# Locally nilpotent actions of the generators

Let `A` be a `K`-algebra acting on `M`, and let `z, w ∈ A`. If a `q`-commutator string
`qCommString q a z w N` vanishes and `[N]_q! ≠ 0`, then `w` maps vectors killed by a power of `z`
to vectors killed by a power of `z` (`exists_pow_smul_smul_eq_zero_of_qCommString_eq_zero`). The
proof is a descending induction on the length `r` of the strings `sᵣ`, using the raising identity
`z sᵣ = q^(a + 2r) sᵣ z + [r + 1]_q sᵣ₊₁` (`mul_qCommString_sub`), and for each `r` an induction
on the power of `z` killing the vector.

In `U = QuantizedEnvelopingAlgebra D q`, the quantum Serre relations say that the strings of
length `1 - aᵢⱼ` of `Fⱼ` over `Fᵢ` and of `Eⱼ` over `Eᵢ` vanish. So in any `U`-module, when
`[1 - aᵢⱼ]_(qᵢ)! ≠ 0`, every `Fⱼ` preserves the vectors killed by a power of `Fᵢ`
(`exists_f_pow_smul_f_smul_eq_zero`), and every `Eⱼ` the vectors killed by a power of `Eᵢ`
(`exists_e_pow_smul_e_smul_eq_zero`). The generators `K_y` and `Eⱼ` also preserve the vectors
killed by a power of `Fᵢ`: `K_y` and `Fᵢ` commute up to a scalar, `Eⱼ` commutes with `Fᵢ` for
`j ≠ i`, and `Eᵢ Fᵢⁿ⁺¹ - Fᵢⁿ⁺¹ Eᵢ` is `Fᵢⁿ` times a combination of `Kᵢ^(±1)`
(`e_mul_f_pow_succ_sub`). So these vectors form a `U`-submodule (`fLocallyNilpotent`).

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.fLocallyNilpotent`: the `U`-submodule of vectors killed by
  a power of `Fᵢ`, when `[1 - aᵢⱼ]_(qᵢ)! ≠ 0` for every `j`.

## Main results

* `TauCeti.exists_pow_smul_smul_eq_zero_of_qCommString_eq_zero`: a vanishing `q`-commutator
  string of `w` over `z` makes `w` preserve the vectors killed by a power of `z`.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_f_pow_smul_f_smul_eq_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.exists_e_pow_smul_e_smul_eq_zero`: the Serre-relation
  cases.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_f_pow_smul_e_smul_eq_zero`: every `Eⱼ` preserves the
  vectors killed by a power of `Fᵢ`, for every `q`.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_f_pow_smul_smul_eq_zero`: every element of `U` does,
  when `[1 - aᵢⱼ]_(qᵢ)! ≠ 0` for every `j`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, Chapter 3.
-/

public section

namespace TauCeti

section QCommString

variable {K A M : Type*} [Field K] [Ring A] [Algebra K A] [AddCommGroup M] [Module A M]

/-- If the `q`-commutator string `qCommString q a z w N` vanishes and `[N]_q! ≠ 0`, then `w`
maps a vector killed by a power of `z` to a vector killed by a power of `z`. -/
theorem exists_pow_smul_smul_eq_zero_of_qCommString_eq_zero {q : K} {a : ℤ} {z w : A} {N : ℕ}
    (hN : qCommString q a z w N = 0) (hfac : quantumFactorial q N ≠ 0) {m : M}
    (hm : ∃ n : ℕ, z ^ n • m = 0) : ∃ n : ℕ, z ^ n • w • m = 0 := by
  let V : Set M := {x | ∃ n : ℕ, z ^ n • x = 0}
  have hadd {x y : M} (hx : x ∈ V) (hy : y ∈ V) : x + y ∈ V := by
    obtain ⟨n₁, h₁⟩ := hx
    obtain ⟨n₂, h₂⟩ := hy
    have hc : z ^ (n₁ + n₂) = z ^ n₂ * z ^ n₁ := by rw [← pow_add, add_comm]
    refine ⟨n₁ + n₂, ?_⟩
    rw [smul_add, hc, mul_smul, h₁, smul_zero, zero_add, ← hc, pow_add, mul_smul, h₂, smul_zero]
  have halg (c : K) {x : M} (hx : x ∈ V) : algebraMap K A c • x ∈ V := by
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, by rw [← mul_smul, ← Algebra.commutes, mul_smul, hn, smul_zero]⟩
  have hz {x : M} (hx : z • x ∈ V) : x ∈ V := by
    obtain ⟨n, hn⟩ := hx
    exact ⟨n + 1, by rw [pow_succ, mul_smul, hn]⟩
  have hstr (d : ℕ) (hd : d ≤ N) {x : M} (hx : x ∈ V) : qCommString q a z w (N - d) • x ∈ V := by
    induction d generalizing x with
    | zero => exact ⟨0, by simp [hN]⟩
    | succ d ih =>
      have hr : N - (d + 1) + 1 = N - d := by omega
      have hfr : quantumFactorial q (N - (d + 1) + 1) ≠ 0 :=
        quantumFactorial_ne_zero_of_le (by omega) hfac
      have hcomm := eq_add_of_sub_eq' (mul_qCommString_sub (a := a) z w hfr)
      rw [hr] at hcomm
      obtain ⟨n, hn⟩ := hx
      induction n generalizing x with
      | zero => rw [pow_zero, one_smul] at hn; subst hn; exact ⟨0, by simp⟩
      | succ n ihn =>
        refine hz ?_
        rw [← mul_smul, hcomm, add_smul, Algebra.smul_def, Algebra.smul_def, mul_smul, mul_smul,
          mul_smul]
        refine hadd (halg _ (ihn ?_)) (halg _ (ih (by omega) ⟨n + 1, hn⟩))
        rw [← mul_smul, ← pow_succ, hn]
  have h := hstr N le_rfl hm
  rwa [Nat.sub_self, qCommString_zero] at h

end QCommString

namespace QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {M : Type*} [AddCommGroup M]
  [Module (QuantizedEnvelopingAlgebra D q) M]

/-- When `[1 - aᵢⱼ]_(qᵢ)! ≠ 0`, `Fⱼ` maps a vector killed by a power of `Fᵢ` to a vector killed
by a power of `Fᵢ`. -/
theorem exists_f_pow_smul_f_smul_eq_zero {i j : ι}
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) {m : M}
    (hm : ∃ n : ℕ, f D q i ^ n • m = 0) : ∃ n : ℕ, f D q i ^ n • f D q j • m = 0 := by
  rcases eq_or_ne i j with rfl | hij
  · obtain ⟨n, hn⟩ := hm
    exact ⟨n, by rw [← mul_smul, ← pow_succ, pow_succ', mul_smul, hn, smul_zero]⟩
  refine exists_pow_smul_smul_eq_zero_of_qCommString_eq_zero (a := D.cartan i j) ?_ hfac hm
  rw [qCommString_serreLength D q (f D q) i j, serreF_eq_zero D q hij hfac, smul_zero]

/-- When `[1 - aᵢⱼ]_(qᵢ)! ≠ 0`, `Eⱼ` maps a vector killed by a power of `Eᵢ` to a vector killed
by a power of `Eᵢ`. -/
theorem exists_e_pow_smul_e_smul_eq_zero {i j : ι}
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) {m : M}
    (hm : ∃ n : ℕ, e D q i ^ n • m = 0) : ∃ n : ℕ, e D q i ^ n • e D q j • m = 0 := by
  rcases eq_or_ne i j with rfl | hij
  · obtain ⟨n, hn⟩ := hm
    exact ⟨n, by rw [← mul_smul, ← pow_succ, pow_succ', mul_smul, hn, smul_zero]⟩
  refine exists_pow_smul_smul_eq_zero_of_qCommString_eq_zero (a := D.cartan i j) ?_ hfac hm
  rw [qCommString_serreLength D q (e D q) i j, serreE_eq_zero D q hij hfac, smul_zero]

section Submodule

variable [Module K M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] {i : ι}

omit [Module K M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] in
private theorem exists_f_pow_smul_add {x y : M} (hx : ∃ n : ℕ, f D q i ^ n • x = 0)
    (hy : ∃ n : ℕ, f D q i ^ n • y = 0) : ∃ n : ℕ, f D q i ^ n • (x + y) = 0 := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  have hc : f D q i ^ (m + n) = f D q i ^ n * f D q i ^ m := by rw [← pow_add, add_comm]
  refine ⟨m + n, ?_⟩
  rw [smul_add, hc, mul_smul, hm, smul_zero, zero_add, ← hc, pow_add, mul_smul, hn, smul_zero]

private theorem exists_f_pow_smul_smul (c : K) {x : M} (hx : ∃ n : ℕ, f D q i ^ n • x = 0) :
    ∃ n : ℕ, f D q i ^ n • c • x = 0 := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, by rw [smul_comm, hn, smul_zero]⟩

omit [Module K M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] in
private theorem exists_f_pow_smul_f_pow_smul (p : ℕ) {x : M}
    (hx : ∃ n : ℕ, f D q i ^ n • x = 0) : ∃ n : ℕ, f D q i ^ n • f D q i ^ p • x = 0 := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, by rw [← mul_smul, ← pow_add, add_comm, pow_add, mul_smul, hn, smul_zero]⟩

/-- `Fᵢⁿ K_y = q^(n⟨αᵢ, y⟩) K_y Fᵢⁿ` on `M`. -/
private theorem f_pow_smul_k_smul (y : Y) (n : ℕ) (x : M) :
    f D q i ^ n • k D q y • x = (q ^ D.pairing (D.root i) y) ^ n • k D q y • f D q i ^ n • x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_smul, ← mul_smul (f D q i), f_mul_k, smul_assoc, mul_smul, smul_comm,
      ih, smul_smul, ← pow_succ', ← mul_smul (f D q i ^ n), ← pow_succ]

private theorem exists_f_pow_smul_k_smul (y : Y) {x : M} (hx : ∃ n : ℕ, f D q i ^ n • x = 0) :
    ∃ n : ℕ, f D q i ^ n • k D q y • x = 0 := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, by rw [f_pow_smul_k_smul, hn, smul_zero, smul_zero]⟩

/-- `Eⱼ` maps a vector killed by a power of `Fᵢ` to a vector killed by a power of `Fᵢ`: for
`j ≠ i` the two commute, and for `j = i` the commutator `Eᵢ Fᵢⁿ⁺¹ - Fᵢⁿ⁺¹ Eᵢ` is `Fᵢⁿ` times a
combination of `Kᵢ` and `Kᵢ⁻¹` (`e_mul_f_pow_succ_sub`). -/
theorem exists_f_pow_smul_e_smul_eq_zero (j : ι) {m : M}
    (hm : ∃ n : ℕ, f D q i ^ n • m = 0) : ∃ n : ℕ, f D q i ^ n • e D q j • m = 0 := by
  obtain ⟨n, hn⟩ := hm
  rcases eq_or_ne j i with rfl | hji
  · cases n with
    | zero => rw [pow_zero, one_smul] at hn; exact ⟨0, by simp [hn]⟩
    | succ p =>
      set qj := q ^ D.symmetrizer j
      set C := quantumInteger qj ((p : ℤ) + 1) * (qj - qj⁻¹)⁻¹
      set x := qj ^ (-(p : ℤ)) • simpleK D q j • m - qj ^ (p : ℤ) • simpleKInv D q j • m
      have hx : ∃ n : ℕ, f D q j ^ n • f D q j ^ p • x = 0 := by
        refine exists_f_pow_smul_f_pow_smul p ?_
        rw [show x = qj ^ (-(p : ℤ)) • simpleK D q j • m +
            (-qj ^ (p : ℤ)) • simpleKInv D q j • m by rw [neg_smul, ← sub_eq_add_neg]]
        rw [simpleK_def, simpleKInv_def]
        exact exists_f_pow_smul_add (exists_f_pow_smul_smul _ (exists_f_pow_smul_k_smul _ ⟨_, hn⟩))
          (exists_f_pow_smul_smul _ (exists_f_pow_smul_k_smul _ ⟨_, hn⟩))
      have hfe : f D q j ^ (p + 1) * e D q j =
          e D q j * f D q j ^ (p + 1) - C • (f D q j ^ p *
            (qj ^ (-(p : ℤ)) • simpleK D q j - qj ^ (p : ℤ) • simpleKInv D q j)) := by
        rw [← e_mul_f_pow_succ_sub D q j p, sub_sub_cancel]
      have h1 : f D q j ^ (p + 1) • e D q j • m = (-C) • f D q j ^ p • x := by
        rw [← mul_smul, hfe, sub_smul, mul_smul, hn, smul_zero, zero_sub, neg_smul, smul_assoc,
          mul_smul (f D q j ^ p), sub_smul, smul_assoc, smul_assoc]
      obtain ⟨N, hN⟩ := exists_f_pow_smul_smul (-C) hx
      exact ⟨N + (p + 1), by rw [pow_add, mul_smul, h1, hN]⟩
  · exact ⟨n, by rw [← mul_smul, ← ((commute_e_f D q hji).pow_right n).eq, mul_smul, hn,
      smul_zero]⟩

/-- When `[1 - aᵢⱼ]_(qᵢ)! ≠ 0` for every `j`, every element of `U` maps a vector killed by a
power of `Fᵢ` to a vector killed by a power of `Fᵢ`. So these vectors form a `U`-submodule
(`fLocallyNilpotent`). -/
theorem exists_f_pow_smul_smul_eq_zero
    (hfac : ∀ j, quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)
    (u : QuantizedEnvelopingAlgebra D q) {m : M} (hm : ∃ n : ℕ, f D q i ^ n • m = 0) :
    ∃ n : ℕ, f D q i ^ n • u • m = 0 := by
  induction u using QuantizedEnvelopingAlgebra.induction generalizing m with
  | algebraMap' c => rw [algebraMap_smul]; exact exists_f_pow_smul_smul c hm
  | e j => exact exists_f_pow_smul_e_smul_eq_zero j hm
  | f j => exact exists_f_pow_smul_f_smul_eq_zero (hfac j) hm
  | k y => exact exists_f_pow_smul_k_smul y hm
  | add a b ha hb => rw [add_smul]; exact exists_f_pow_smul_add (ha hm) (hb hm)
  | mul a b ha hb => rw [mul_smul]; exact ha (hb hm)

variable (D q M) in
/-- The `U`-submodule of vectors killed by a power of `Fᵢ`, when `[1 - aᵢⱼ]_(qᵢ)! ≠ 0` for every
`j`. -/
def fLocallyNilpotent (i : ι)
    (hfac : ∀ j, quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    Submodule (QuantizedEnvelopingAlgebra D q) M where
  carrier := {m | ∃ n : ℕ, f D q i ^ n • m = 0}
  add_mem' hx hy := exists_f_pow_smul_add hx hy
  zero_mem' := ⟨0, by simp⟩
  smul_mem' u _ hm := exists_f_pow_smul_smul_eq_zero hfac u hm

theorem mem_fLocallyNilpotent
    {hfac : ∀ j, quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0} {m : M} :
    m ∈ fLocallyNilpotent D q M i hfac ↔ ∃ n : ℕ, f D q i ^ n • m = 0 :=
  Iff.rfl

end Submodule

end QuantizedEnvelopingAlgebra

end TauCeti
