/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.Expanders.RotationMap.HalfLoop
public import TauCeti.Combinatorics.Expanders.RotationMap.Spectral
import TauCeti.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import TauCeti.Analysis.SpecialFunctions.Trigonometric.RootsOfUnity
import TauCeti.Combinatorics.Expanders.RotationMap.Cayley

/-!
# Rotation maps of cycles

The rotation map `TauCeti.cycleRotation n` of the cycle on the vertices `Fin n` has two ports at
each vertex: the port `0` at `v` leads to `v + 1`, where it is the port `1`, and the port `1` at `v`
leads to `v - 1`, where it is the port `0`. For `n ≥ 3` its adjacency counts are the adjacency
matrix of Mathlib's `SimpleGraph.cycleGraph n` (`TauCeti.adjCount_cycleRotation`). For `n = 2` it is
a double edge, and for `n = 1` a loop.

The eigenvalues of the normalized adjacency matrix on the vectors of coordinate sum zero are
`cos (2πk/n)` for `k` not divisible by `n`. The spectral parameter is the largest of their absolute
values:

* `λ(Cₙ) = 1` for even `n`, attained at `k = n/2` by the eigenvalue `-1`: an even cycle is bipartite
  (`TauCeti.secondEigenvalue_cycleRotation_of_even`);
* `λ(Cₙ) = cos (π/n)` for odd `n ≥ 3`, attained at `k = (n - 1)/2` by the eigenvalue `-cos (π/n)`
  (`TauCeti.secondEigenvalue_cycleRotation_of_odd`). In particular `λ(C₅) = (1 + √5)/4`
  (`TauCeti.secondEigenvalue_cycleRotation_five`).

With a half-loop at each vertex the eigenvalues become `(1 + 2 cos (2πk/n))/3`, and the spectral
parameter is `(1 + 2 cos (2π/n))/3` for every `n ≥ 3`, of either parity
(`TauCeti.secondEigenvalue_addHalfLoops_cycleRotation`).

## References

* S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bulletin of the
  American Mathematical Society 43 (2006), §2.4.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.3.
-/

public section

open Finset Real
open scoped BigOperators

namespace TauCeti

variable (n : ℕ) [NeZero n]

/-- The rotation map of the cycle on `Fin n`: the port `0` at `v` leads to `v + 1`, arriving there
at the port `1`, and the port `1` at `v` leads to `v - 1`, arriving there at the port `0`. -/
def cycleRotation : Fin n × Fin 2 → Fin n × Fin 2 :=
  fun x ↦ (x.1 + ![1, -1] x.2, x.2.rev)

/-- The port `i` of the cycle moves by `![1, -1] i` and arrives at the other port. -/
theorem cycleRotation_apply (v : Fin n) (i : Fin 2) :
    cycleRotation n (v, i) = (v + ![1, -1] i, i.rev) := (rfl)

/-- The port `0` of the cycle steps forward. -/
@[simp] theorem cycleRotation_apply_zero (v : Fin n) :
    cycleRotation n (v, 0) = (v + 1, 1) := (rfl)

/-- The port `1` of the cycle steps backward. -/
@[simp] theorem cycleRotation_apply_one (v : Fin n) :
    cycleRotation n (v, 1) = (v - 1, 0) := by
  simp [cycleRotation_apply, sub_eq_add_neg]

/-- The labelling of the cycle is a rotation map: a step forward is undone by a step backward. -/
theorem cycleRotation_involutive : Function.Involutive (cycleRotation n) := by
  rintro ⟨v, i⟩
  fin_cases i <;> simp

/-- For `n ≥ 3`, the adjacency counts of `cycleRotation n` are the adjacency matrix of the cycle
graph. -/
theorem adjCount_cycleRotation (hn : 3 ≤ n) :
    adjCount (cycleRotation n) = (SimpleGraph.cycleGraph n).adjMatrix ℕ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  -- The two neighbours of a vertex are distinct.
  have hne : (1 : Fin (m + 2)) ≠ -1 := by
    rw [Ne, Fin.ext_iff, Fin.val_neg', Fin.val_one, Nat.mod_eq_of_lt (by omega)]
    omega
  ext v w
  simp only [adjCount_apply, card_filter, Fin.sum_univ_two, cycleRotation_apply_zero,
    cycleRotation_apply_one, SimpleGraph.adjMatrix_apply, SimpleGraph.cycleGraph_adj]
  have h₁ : v + 1 = w ↔ w - v = 1 := by rw [sub_eq_iff_eq_add', eq_comm]
  have h₂ : v - 1 = w ↔ v - w = 1 := sub_eq_iff_comm
  have h₃ : ¬(w - v = 1 ∧ v - w = 1) := fun ⟨h, h'⟩ ↦ hne (by rw [← h, neg_sub, h', h])
  simp only [h₁, h₂]
  split_ifs <;> simp_all

variable {n}

/-- The nontrivial characters `ψ` of `Fin n` have `ψ 1 + ψ (-1) = 2 cos (2πk/n)`, where `k` runs
through the integers not divisible by `n`. -/
private theorem image_addChar_one_add_neg_one :
    (fun ψ : AddChar (Fin n) ℂ ↦ ψ 1 + ψ (-1)) '' {0}ᶜ =
      (fun k : ℤ ↦ ((2 * cos (2 * π * k / n) : ℝ) : ℂ)) '' {k | ¬(n : ℤ) ∣ k} := by
  -- Transport the characters of `ZMod n` along `ZMod.finEquiv n`.
  let e : Fin n ≃+ ZMod n := (ZMod.finEquiv n).toAddEquiv
  have he : e 1 = ((1 : ℤ) : ZMod n) := by simp [e]
  let Φ (k : ℤ) : AddChar (Fin n) ℂ :=
    (AddChar.zmodAddEquiv (k : ZMod n)).compAddMonoidHom e.toAddMonoidHom
  have hval (k : ℤ) : Φ k 1 + Φ k (-1) = ((2 * cos (2 * π * k / n) : ℝ) : ℂ) := by
    have h : Φ k 1 = Complex.exp ((2 * π * k / n : ℝ) * Complex.I) := by
      have h' : Φ k 1 = AddChar.zmod n (k : ZMod n) (e 1) := by
        simp [Φ, AddChar.circleEquivComplex_apply]
      rw [h', he, AddChar.zmod_intCast, Circle.coe_exp, Int.cast_one, mul_one, mul_div_assoc]
    rw [AddChar.map_neg_eq_conj, Complex.add_conj, h, Complex.exp_ofReal_mul_I_re]
  have hzero (k : ℤ) : Φ k = 0 ↔ (n : ℤ) ∣ k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h0 : (0 : AddChar (Fin n) ℂ) =
        (0 : AddChar (ZMod n) ℂ).compAddMonoidHom e.toAddMonoidHom := by ext; simp
    rw [h0, (AddChar.compAddMonoidHom_injective_left _ e.surjective).eq_iff,
      EmbeddingLike.map_eq_zero_iff]
  have hsurj (ψ : AddChar (Fin n) ℂ) : ∃ k, Φ k = ψ := by
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective
      (AddChar.zmodAddEquiv.symm (ψ.compAddMonoidHom e.symm.toAddMonoidHom))
    refine ⟨k, ?_⟩
    ext a
    simp [Φ, hk, -AddChar.zmodAddEquiv_apply]
  ext z
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    obtain ⟨k, rfl⟩ := hsurj ψ
    exact ⟨k, fun hk ↦ hψ ((hzero k).2 hk), (hval k).symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨Φ k, fun h ↦ hk ((hzero k).1 h), hval k⟩

/-- For `n ≥ 2`, the spectral parameter of the cycle is the largest `|cos (2πk/n)|` over the
integers `k` not divisible by `n`. -/
private theorem isGreatest_secondEigenvalue_cycleRotation (hn : 2 ≤ n) :
    IsGreatest ((fun k : ℤ ↦ |cos (2 * π * k / n)|) '' {k | ¬(n : ℤ) ∣ k})
      (secondEigenvalue (cycleRotation n)) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have h := isGreatest_secondEigenvalue_of_fst_eq_add (cycleRotation_involutive n)
    (s := ![1, -1]) fun a i ↦ by rw [cycleRotation_apply]
  have hf : (fun ψ : AddChar (Fin n) ℂ ↦ ‖𝔼 i, ψ (![1, -1] i)‖) =
      (fun z ↦ ‖z / 2‖) ∘ fun ψ ↦ ψ 1 + ψ (-1) := by
    funext ψ
    simp [Fintype.expect_eq_sum_div_card]
  rw [hf, Set.image_comp, image_addChar_one_add_neg_one, ← Set.image_comp] at h
  convert h using 3 with k
  rw [Function.comp_apply, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.norm_real,
    mul_div_cancel_left₀ _ two_ne_zero, Real.norm_eq_abs]

/-- For `n ≥ 2`, the spectral parameter of the cycle with half-loops is the largest
`|1 + 2 cos (2πk/n)|/3` over the integers `k` not divisible by `n`. -/
private theorem isGreatest_secondEigenvalue_addHalfLoops_cycleRotation (hn : 2 ≤ n) :
    IsGreatest ((fun k : ℤ ↦ |(1 + 2 * cos (2 * π * k / n)) / 3|) '' {k | ¬(n : ℤ) ∣ k})
      (secondEigenvalue (addHalfLoops (cycleRotation n))) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have h := isGreatest_secondEigenvalue_of_fst_eq_add
    (addHalfLoops_involutive_iff.2 (cycleRotation_involutive n))
    (s := fun i ↦ i.elim 0 ![1, -1]) fun a i ↦ by
      cases i <;> simp [cycleRotation_apply]
  have hf : (fun ψ : AddChar (Fin n) ℂ ↦ ‖𝔼 i : Option (Fin 2), ψ (i.elim 0 ![1, -1])‖) =
      (fun z ↦ ‖(1 + z) / 3‖) ∘ fun ψ ↦ ψ 1 + ψ (-1) := by
    funext ψ
    norm_num [Fintype.expect_eq_sum_div_card, Fintype.sum_option]
  rw [hf, Set.image_comp, image_addChar_one_add_neg_one, ← Set.image_comp] at h
  convert h using 3 with k
  rw [Function.comp_apply, ← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs]

/-- The spectral parameter of an even cycle, a bipartite graph, is `1`. -/
theorem secondEigenvalue_cycleRotation_of_even (hn : Even n) :
    secondEigenvalue (cycleRotation n) = 1 := by
  obtain ⟨m, rfl⟩ := hn
  have hm : m ≠ 0 := by rintro rfl; exact NeZero.ne (0 + 0) rfl
  refine le_antisymm (secondEigenvalue_le_one (cycleRotation_involutive _)) ?_
  refine (isGreatest_secondEigenvalue_cycleRotation (by omega)).2 ⟨m, ?_, ?_⟩
  · rw [Set.mem_ofPred_eq, Int.natCast_dvd_natCast]
    exact fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
  · have h : 2 * π * ((m : ℤ) : ℝ) / ((m + m : ℕ) : ℝ) = π := by
      push_cast
      field_simp
      ring
    simp only [h, cos_pi, abs_neg, abs_one]

/-- The spectral parameter of an odd cycle with at least three vertices is `cos (π/n)`. -/
theorem secondEigenvalue_cycleRotation_of_odd (hn : Odd n) (hn1 : n ≠ 1) :
    secondEigenvalue (cycleRotation n) = cos (π / n) := by
  have hpos := NeZero.pos n
  have hn3 : 3 ≤ n := by obtain ⟨m, rfl⟩ := hn; omega
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hle : π / n ≤ π / 3 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hnR
  have hcos : 0 ≤ cos (π / n) := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by have : 0 ≤ π / n := by positivity
        linarith [pi_pos]) (by linarith [pi_pos])
  obtain ⟨⟨k, hk, hkv⟩, hub⟩ := isGreatest_secondEigenvalue_cycleRotation (n := n) (by omega)
  refine le_antisymm ?_ ?_
  · rw [← hkv, abs_le]
    refine ⟨neg_cos_pi_div_le_cos_two_pi_mul_div hn k,
      (cos_two_pi_mul_div_le_cos_two_pi_div hk).trans ?_⟩
    refine cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [pi_pos]
    · gcongr
      linarith [pi_pos]
  · obtain ⟨m, hm⟩ := hn
    refine hub ⟨m, fun h ↦ ?_, ?_⟩
    · have := Int.le_of_dvd (by omega) h
      omega
    · have h : 2 * π * ((m : ℤ) : ℝ) / n = π - π / n := by
        have hnm : (n : ℝ) = 2 * m + 1 := by exact_mod_cast hm
        field_simp
        push_cast
        linear_combination -hnm
      simp only [h, cos_pi_sub, abs_neg, abs_of_nonneg hcos]

/-- The spectral parameter of the five-cycle is `cos (π/5) = (1 + √5)/4`. -/
@[simp] theorem secondEigenvalue_cycleRotation_five :
    secondEigenvalue (cycleRotation 5) = (1 + √5) / 4 := by
  rw [secondEigenvalue_cycleRotation_of_odd (by decide) (by decide), Nat.cast_ofNat,
    cos_pi_div_five]

/-- For `n ≥ 3`, the spectral parameter of the cycle with a half-loop at each vertex is
`(1 + 2 cos (2π/n))/3`. -/
theorem secondEigenvalue_addHalfLoops_cycleRotation (hn : 3 ≤ n) :
    secondEigenvalue (addHalfLoops (cycleRotation n)) = (1 + 2 * cos (2 * π / n)) / 3 := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hcos : -1 / 2 ≤ cos (2 * π / n) := by
    have h : cos (2 * π / 3) = -1 / 2 := by
      rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
      norm_num
    rw [← h]
    refine cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) ?_
    gcongr
  obtain ⟨⟨k, hk, hkv⟩, hub⟩ :=
    isGreatest_secondEigenvalue_addHalfLoops_cycleRotation (n := n) (by omega)
  refine le_antisymm ?_ ?_
  · have hle := cos_two_pi_mul_div_le_cos_two_pi_div hk
    -- The lower bound `-1 ≤ cos (2πk/n) + cos (2π/n)`.
    have hge : -1 ≤ cos (2 * π * k / n) + cos (2 * π / n) := by
      rcases hn.eq_or_lt with rfl | hn4
      · have h := neg_cos_pi_div_le_cos_two_pi_mul_div (n := 3) (by decide) k
        rw [Nat.cast_ofNat, cos_pi_div_three] at h
        push_cast at hcos ⊢
        linarith
      · have hn4R : (4 : ℝ) ≤ n := by exact_mod_cast hn4
        have h : 2 * π / n ≤ π / 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [pi_pos]
        have h0 : 0 ≤ 2 * π / n := by positivity
        linarith [neg_one_le_cos (2 * π * k / n),
          cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h]
    rw [← hkv, abs_le]
    constructor <;> linarith
  · refine hub ⟨1, fun h ↦ ?_, ?_⟩
    · have := Int.le_of_dvd one_pos h
      omega
    · simp only [Int.cast_one, mul_one]
      exact abs_of_nonneg (by linarith)

end TauCeti
