/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Binomial
public import TauCeti.Algebra.SteenrodAlgebra.AdemFamily
public import TauCeti.Algebra.SteenrodAlgebra.Singer.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Binomial

/-!
# Singer's formula and the Cartan formula

Let `p` be a prime and let `T i` be additive operators on an abelian group `M`, in the place of the
reduced powers `P^i`, or of the squares `Sq^i` for `p = 2`. Let `y` be a class of degree `k`, in the
place of the polynomial generator of the cohomology of `BC_p`: `k = 1` for `p = 2` and `k = 2` for
odd `p`. Then `P^i` raises degrees by `k (p - 1) i`, and it acts on the monomial `t_d` of degree `d`
by `P^i t_d = (⌊d / k⌋ choose i) t_(d + k (p - 1) i)`.

This file compares two families of operators.

* `TauCeti.SingerModule.singerHom` is Singer's twisted formula
  `t_d ⊗ a ↦ ∑_{j ≤ s / p} (⌊d / k⌋ - (p - 1) j choose s - p j) t_(d + k (p - 1) (s - j)) ⊗ T_j a`
  on the finite sums of terms `t_d ⊗ a`.
* `TauCeti.SingerModule.cartanHom` is the action on families of coefficients `ℤ → M`, that is, on
  series in the `t_d` which may be infinite in both directions, given by the Cartan formula.

The expansion `t_d ⊗ a ↦ ∑_n (-1)^n t_(d - k (p - 1) n) ⊗ T_n a`
(`TauCeti.SingerModule.expansion`) is injective if `T_0` is. It takes the first operator to the
second if `M` is killed by `p` and the products `T_i T_j` satisfy the Adem relations
(`TauCeti.SingerModule.expansion_singerHom`). The operators given by the Cartan formula satisfy the
Adem relations (`TauCeti.SingerModule.isAdemFamily_cartanHom`), and hence so do Singer's. In this
way the Singer constructions at the prime 2 and at odd primes are shown to be modules over the
Steenrod algebra.

## References

* J. F. Adams, J. H. Gunawardena and H. Miller, *The Segal conjecture for elementary abelian
  p-groups*, Topology 24 (1985), 435–460.
* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Documenta Mathematica 17
  (2012), 861–909, Section 3.1.
-/

public section

noncomputable section

namespace TauCeti

namespace SingerModule

open Finset

variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

/-! ### The expansion -/

section Expansion

/-- The map `t_d ⊗ a ↦ ∑_n (-1)^n t_(d - c n) ⊗ T_n a` into families of coefficients, that is, into
series which may be infinite in the negative direction. -/
def expansion (c : ℕ) (T : ℕ → M →+ N) : SingerModule M →+ (ℤ → N) :=
  liftAddHom fun d ↦ AddMonoidHom.pi fun m ↦
    if m ≤ d ∧ (c : ℤ) ∣ d - m then
      (-1 : ℤ) ^ ((d - m) / c).toNat • T ((d - m) / c).toNat else 0

variable {c : ℕ} (T : ℕ → M →+ N)

/-- The coefficients of the expansion of `t_d ⊗ a`. -/
theorem expansion_single (d m : ℤ) (a : M) : expansion c T (single d a) m =
    if m ≤ d ∧ (c : ℤ) ∣ d - m then
      (-1 : ℤ) ^ ((d - m) / c).toNat • T ((d - m) / c).toNat a else 0 := by
  rw [expansion, liftAddHom_single, AddMonoidHom.pi_apply]
  split_ifs <;> simp

/-- The expansion of `t_d ⊗ a` has no terms `t_m` in degrees `m` which are not of the form
`d - c n`. -/
theorem expansion_single_eq_zero {d m : ℤ} (h : ∀ n : ℕ, m ≠ d - c * n) (a : M) :
    expansion c T (single d a) m = 0 := by
  rw [expansion_single, ite_eq_right]
  rintro ⟨hm, q, hq⟩
  obtain hq0 | hq0 := le_or_gt 0 q
  · exact h q.toNat (by rw [Int.toNat_of_nonneg hq0]; lia)
  · obtain rfl : m = d := le_antisymm hm (by nlinarith)
    exact h 0 (by simp)

/-- The coefficient of `t_(d - c n)` in the expansion of `t_d ⊗ a`. -/
@[simp]
theorem expansion_single_apply_sub (hc : c ≠ 0) (d : ℤ) (n : ℕ) (a : M) :
    expansion c T (single d a) (d - c * n) = (-1 : ℤ) ^ n • T n a := by
  have hn : (d - (d - c * n)) / c = (n : ℤ) := by
    rw [sub_sub_cancel, Int.mul_ediv_cancel_left _ (by exact_mod_cast hc)]
  rw [expansion_single, hn, Int.toNat_natCast, ite_eq_left ⟨sub_le_self _ (by positivity), by simp⟩]

/-- The expansion of `t_d ⊗ a` has no terms in degrees `d + c n` for `n > 0`. -/
theorem expansion_single_apply_add_eq_zero (hc : c ≠ 0) (d : ℤ) {n : ℕ} (hn : 0 < n) (a : M) :
    expansion c T (single d a) (d + c * n) = 0 := by
  rw [expansion_single, ite_eq_right]
  have : (0 : ℤ) < c * n := by positivity
  exact fun h ↦ by lia

/-- The coefficient of `t_(e - c n)` in the expansion of `t_(e - c j) ⊗ a`. -/
theorem expansion_single_sub_apply_sub (hc : c ≠ 0) (e : ℤ) (j n : ℕ) (a : M) :
    expansion c T (single (e - c * j) a) (e - c * n) =
      if j ≤ n then (-1 : ℤ) ^ (n - j) • T (n - j) a else 0 := by
  split_ifs with h
  · rw [show e - c * n = e - c * j - c * (n - j : ℕ) by rw [Nat.cast_sub h]; ring,
      expansion_single_apply_sub T hc]
  · refine expansion_single_eq_zero T (fun i hi ↦ h ?_) a
    have : (c : ℤ) * n = c * (j + i) := by linear_combination -hi
    have := mul_left_cancel₀ (by exact_mod_cast hc) this
    lia

/-- The coefficient of `t_(e - c n)` in the expansion of a sum with the coefficients of Singer's
formula, `∑_{j ≤ s / p} (r - (p - 1) j choose s - p j) t_(e - c j) ⊗ S j`. It is the sum of the
terms `(-1)^i (r - (p - 1) j choose s - p j) T_i (S j)` with `i + j = n` and `p j ≤ s`. -/
theorem expansion_sum_choose_smul_single_apply_sub {p : ℕ} (hp : 0 < p) (hc : c ≠ 0)
    (S : ℕ → M) (r e : ℤ) (s n : ℕ) :
    expansion c T (∑ j ∈ range (s / p + 1),
        Ring.choose (r - (p - 1) * j) (s - p * j) • single (e - c * j) (S j)) (e - c * n) =
      ∑ kl ∈ antidiagonal n, (if p * kl.2 ≤ s then
        (-1) ^ kl.1 * Ring.choose (r - (p - 1) * kl.2) (s - p * kl.2) else 0) •
          T kl.1 (S kl.2) := by
  simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply,
    expansion_single_sub_apply_sub T hc]
  have hle (j : ℕ) : j ∈ range (s / p + 1) ↔ p * j ≤ s := by
    rw [mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp, mul_comm]
  rw [← sum_filter_of_ne (p := (· ≤ n)) fun j _ hj ↦ by
    by_contra h
    exact hj (by rw [ite_eq_right h, smul_zero])]
  refine sum_of_injOn (fun j ↦ (n - j, j)) (fun j _ j' _ h ↦ congrArg Prod.snd h) ?_ ?_ ?_
  · intro j hj
    simp only [mem_coe, mem_filter, mem_antidiagonal] at hj ⊢
    lia
  · rintro ⟨k, l⟩ h h'
    rw [mem_antidiagonal] at h
    refine (congrArg (· • _) (ite_eq_right fun hl ↦ h' ⟨l, ?_, ?_⟩)).trans (zero_smul _ _)
    · simp only [mem_coe, mem_filter, hle]; lia
    · simp only [Prod.mk.injEq]; lia
  · intro j hj
    rw [mem_filter, hle] at hj
    dsimp only
    rw [ite_eq_left hj.2, ite_eq_left hj.1, smul_smul, mul_comm]

/-- The expansion of a sum of terms in the degrees `e - c j` has no terms `t_m` in degrees `m` which
are not of the form `e - c n`. -/
theorem expansion_sum_smul_single_eq_zero {e m : ℤ} (h : ∀ n : ℕ, m ≠ e - c * n) (t : Finset ℕ)
    (z : ℕ → ℤ) (S : ℕ → M) :
    expansion c T (∑ j ∈ t, z j • single (e - c * j) (S j)) m = 0 := by
  simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply]
  refine sum_eq_zero fun j _ ↦ ?_
  rw [expansion_single_eq_zero, smul_zero]
  exact fun n hn ↦ h (j + n) (by rw [hn, Nat.cast_add]; ring)

/-- If all terms of `v` have degree at most `m`, the coefficient of `t_m` in the expansion of `v` is
the image of the one in `v` under `T 0`. -/
private theorem expansion_apply_of_forall_lt (v : SingerModule M) (m : ℤ)
    (hv : ∀ r, m < r → coeff r v = 0) : expansion c T v m = T 0 (coeff m v) := by
  suffices h : ∀ r, expansion c T (single r (coeff r v)) m =
      T 0 (coeff m (single r (coeff r v))) by
    rw [← sum_single_coeff v]
    simp only [map_sum, Finset.sum_apply]
    exact sum_congr rfl fun r _ ↦ h r
  intro r
  rcases lt_trichotomy m r with hr | rfl | hr
  · simp [hv r hr]
  · simp [expansion_single]
  · rw [coeff_single_of_ne hr.ne, expansion_single, ite_eq_right fun h ↦ hr.not_ge h.1, map_zero]

/-- The expansion is injective if `T 0` is, since it takes leading terms to leading terms. -/
theorem expansion_injective {T : ℕ → M →+ N} (hT : Function.Injective (T 0)) :
    Function.Injective (expansion c T) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hne
  have hs : (support v).Nonempty := by
    refine ne_empty_iff_nonempty.1 fun h ↦ hne ?_
    rw [← sum_single_coeff v, h, sum_empty]
  refine mem_support_iff.1 ((support v).max'_mem hs) ((map_eq_zero_iff _ hT).1
    ((expansion_apply_of_forall_lt T v _ fun r hr ↦ ?_).symm.trans (congrFun hv _)))
  by_contra h
  exact ((support v).le_max' r (mem_support_iff.2 h)).not_gt hr

end Expansion

/-! ### The Cartan formula and Singer's formula -/

section Cartan

/-- The operator on families of coefficients given by the Cartan formula, for operators `T i` in the
place of `P^i` and a class `y` of degree `k`:
`t_d ⊗ a ↦ ∑_{i + j = s} (⌊d / k⌋ choose i) t_(d + k (p - 1) i) ⊗ T_j a`. -/
def cartanHom (p k : ℕ) (T : ℕ → M →+ N) (s : ℕ) : (ℤ → M) →+ (ℤ → N) :=
  AddMonoidHom.pi fun m ↦ ∑ ij ∈ antidiagonal s, Ring.choose (m / k - (p - 1) * (ij.1 : ℕ)) ij.1 •
    (T ij.2).comp (Pi.evalAddMonoidHom _ (m - (k * (p - 1) : ℕ) * (ij.1 : ℕ)))

/-- The operator on the Singer module given by Singer's formula, for operators `T i` in the place of
`P^i` and a class `y` of degree `k`: `t_d ⊗ a ↦
∑_{j ≤ s / p} (⌊d / k⌋ - (p - 1) j choose s - p j) t_(d + k (p - 1) (s - j)) ⊗ T_j a`. -/
def singerHom (p k : ℕ) (T : ℕ → M →+ N) (s : ℕ) : SingerModule M →+ SingerModule N :=
  liftAddHom fun d ↦ ∑ j ∈ range (s / p + 1), Ring.choose (d / k - (p - 1) * j : ℤ) (s - p * j) •
    (single (d + (k * (p - 1) : ℕ) * s - (k * (p - 1) : ℕ) * j)).comp (T j)

variable {p k : ℕ} (T : ℕ → M →+ N)

/-- The coefficients of the operator given by the Cartan formula. -/
@[simp]
theorem cartanHom_apply (s : ℕ) (F : ℤ → M) (m : ℤ) :
    cartanHom p k T s F m = ∑ ij ∈ antidiagonal s,
      Ring.choose (m / k - (p - 1) * (ij.1 : ℕ)) ij.1 •
        T ij.2 (F (m - (k * (p - 1) : ℕ) * (ij.1 : ℕ))) := by
  simp [cartanHom]

/-- **Singer's formula.** -/
@[simp]
theorem singerHom_single (s : ℕ) (d : ℤ) (a : M) :
    singerHom p k T s (single d a) = ∑ j ∈ range (s / p + 1),
      Ring.choose (d / k - (p - 1) * j : ℤ) (s - p * j) •
        single (d + (k * (p - 1) : ℕ) * s - (k * (p - 1) : ℕ) * j) (T j a) := by
  simp [singerHom]

/-- Raising the degree by `k (p - 1) i` raises the exponent `⌊e / k⌋` of `y` by `(p - 1) i`. -/
private theorem add_mul_ediv (hp : 0 < p) (hk : k ≠ 0) (e i : ℤ) :
    (e + (k * (p - 1) : ℕ) * i) / k = e / k + (p - 1) * i := by
  rw [Nat.cast_mul, Nat.cast_pred hp, mul_assoc, Int.add_mul_ediv_left _ _ (by exact_mod_cast hk)]

/-- Lowering the degree by `k (p - 1) i` lowers the exponent `⌊e / k⌋` of `y` by `(p - 1) i`. -/
private theorem sub_mul_ediv (hp : 0 < p) (hk : k ≠ 0) (e i : ℤ) :
    (e - (k * (p - 1) : ℕ) * i) / k = e / k - (p - 1) * i := by
  simpa [sub_eq_add_neg] using add_mul_ediv hp hk e (-i)

/-- The coefficient of `t_m` in the operator given by the Cartan formula depends only on the
coefficients in the degrees `m - k (p - 1) i`. -/
theorem cartanHom_congr {s : ℕ} {F G : ℤ → M} {m : ℤ}
    (h : ∀ i : ℕ, F (m - (k * (p - 1) : ℕ) * i) = G (m - (k * (p - 1) : ℕ) * i)) :
    cartanHom p k T s F m = cartanHom p k T s G m := by
  simp only [cartanHom_apply, h]

/-- Let `F` be a series and let `m` be a degree such that the exponent `⌊m / k⌋` of `y` is one more
than `⌊(m - e) / k⌋`. For the operator of degree `s + 1` given by the Cartan formula, applied to the
shift of `F` by the degree `e`, the coefficient of `t_m` is the sum of the coefficient of
`t_(m - e)` for the operator of degree `s + 1` applied to `F` and the coefficient of
`t_(m - e - k (p - 1))` for the operator of degree `s` applied to `F`. -/
theorem cartanHom_succ_comp_sub_apply (hp : 0 < p) {e m : ℤ} (hm : m / k = (m - e) / k + 1)
    (s : ℕ) (F : ℤ → M) :
    cartanHom p k T (s + 1) (fun m ↦ F (m - e)) m = cartanHom p k T (s + 1) F (m - e) +
      cartanHom p k T s F (m - e - (k * (p - 1) : ℕ)) := by
  have hk : k ≠ 0 := by rintro rfl; simp at hm
  have h : (m - e - (k * (p - 1) : ℕ)) / k = (m - e) / k - (p - 1) := by
    simpa using sub_mul_ediv hp hk (m - e) 1
  simp only [cartanHom_apply, Nat.sum_antidiagonal_succ, hm, h, Ring.choose_zero_right, add_assoc]
  congr 1
  · simp
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun ij _ ↦ ?_
    rw [show (m - e) / k + 1 - (p - 1) * ((ij.1 + 1 : ℕ) : ℤ) =
        (m - e) / k - (p - 1) * ((ij.1 + 1 : ℕ) : ℤ) + 1 by ring, Ring.choose_succ_succ, add_smul,
      add_comm]
    congr 3 <;> push_cast <;> ring_nf

/-- The coefficients of a sum of terms `t_(d + k (p - 1) (s' - j)) ⊗ S j` with the binomial
coefficients of Singer's formula, in terms of the exponent `⌊t / k⌋` instead of `⌊d / k⌋`. -/
theorem coeff_sum_choose_smul_single (hp : 0 < p) (hk : k ≠ 0) (S : ℕ → M) (d t : ℤ) (s s' : ℕ) :
    coeff t (∑ j ∈ range (s / p + 1), Ring.choose (d / k - (p - 1) * j : ℤ) (s - p * j) •
        single (d + (k * (p - 1) : ℕ) * s' - (k * (p - 1) : ℕ) * j) (S j)) =
      ∑ j ∈ range (s / p + 1), Ring.choose (t / k - (p - 1) * s' : ℤ) (s - p * j) •
        if d = t - (k * (p - 1) : ℕ) * s' + (k * (p - 1) : ℕ) * j then S j else 0 := by
  simp only [map_sum, map_zsmul, coeff_single]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases h : d + (k * (p - 1) : ℕ) * s' - (k * (p - 1) : ℕ) * j = t
  · rw [ite_eq_left h, ite_eq_left (by linear_combination h), ← h, add_sub_assoc, ← mul_sub,
      add_mul_ediv hp hk]
    congr 2
    ring
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (by linear_combination h'), smul_zero, smul_zero]

/-- The coefficients of the operator given by Singer's formula. -/
theorem coeff_singerHom (hp : 0 < p) (hk : k ≠ 0) (s : ℕ) (t : ℤ) (v : SingerModule M) :
    coeff t (singerHom p k T s v) = ∑ j ∈ range (s / p + 1),
      Ring.choose (t / k - (p - 1) * s : ℤ) (s - p * j) •
        T j (coeff (t - (k * (p - 1) : ℕ) * s + (k * (p - 1) : ℕ) * j) v) := by
  induction v using induction with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw, smul_add, sum_add_distrib]
  | single d a =>
    simp only [singerHom_single, coeff_sum_choose_smul_single hp hk, coeff_single, apply_ite (T _),
      map_zero]

/-- The Cartan formula for a series such as `∑_l (-1)^l t_(e - k (p - 1) l) ⊗ S l`: the coefficient
of `t_(e - k (p - 1) l)` is `(-1)^l S l` for `l ≥ 0`, and the one of `t_(e + k (p - 1) l)` is zero
for `l > 0`. After the operator of degree `s` is applied, the coefficient of
`t_(e + k (p - 1) s - k (p - 1) n)` is the sum of the terms
`(-1)^l (⌊e / k⌋ - (p - 1) l choose s - j) T_j (S l)` with `j + l = n` and `j ≤ s`. -/
theorem cartanHom_apply_add_sub {F : ℤ → M} {S : ℕ → M} {e : ℤ}
    (hF : ∀ l : ℕ, F (e - (k * (p - 1) : ℕ) * l) = (-1 : ℤ) ^ l • S l)
    (hF' : ∀ l : ℕ, 0 < l → F (e + (k * (p - 1) : ℕ) * l) = 0) (s n : ℕ) :
    cartanHom p k T s F (e + (k * (p - 1) : ℕ) * s - (k * (p - 1) : ℕ) * n) =
      ∑ kl ∈ antidiagonal n, (if kl.1 ≤ s then
        (-1) ^ kl.2 * Ring.choose (e / k - (p - 1) * kl.2) (s - kl.1) else 0) •
          T kl.1 (S kl.2) := by
  obtain hc | hc := eq_or_ne (k * (p - 1)) 0
  · -- In this degenerate case the hypotheses imply that `F e` and all `S l` vanish.
    have hFe : F e = 0 := by simpa [hc] using hF' 1 one_pos
    have hS (l : ℕ) : S l = 0 :=
      (isUnit_one.neg.pow l).smul_eq_zero.1 (by simpa [hc, hFe] using (hF l).symm)
    simp [hc, hFe, hS]
  have hk : k ≠ 0 := left_ne_zero_of_mul hc
  have hp : 0 < p := by have := right_ne_zero_of_mul hc; lia
  rw [cartanHom_apply, ← sum_filter_of_ne (p := fun ij ↦ ij.2 ≤ n)]
  · refine sum_of_injOn (fun ij ↦ (ij.2, n - ij.2)) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hi ⟨i', j'⟩ hi' h
      simp only [mem_coe, mem_filter, mem_antidiagonal, Prod.mk.injEq] at hi hi' h ⊢
      lia
    · intro ij hij
      simp only [mem_coe, mem_filter, mem_antidiagonal] at hij ⊢
      lia
    · rintro ⟨q, l⟩ h h'
      rw [mem_antidiagonal] at h
      refine (congrArg (· • _) (ite_eq_right fun hq ↦ h' ⟨(s - q, q), ?_, ?_⟩)).trans
        (zero_smul _ _)
      · simp only [mem_coe, mem_filter, mem_antidiagonal]; lia
      · simp only [Prod.mk.injEq]; lia
    · rintro ⟨i, j⟩ hij
      simp only [mem_filter, mem_antidiagonal] at hij
      obtain ⟨rfl, hj⟩ := hij
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
      have h₁ : e + (k * (p - 1) : ℕ) * (i + j : ℕ) - (k * (p - 1) : ℕ) * (j + l : ℕ) =
          e + (k * (p - 1) : ℕ) * (i - l : ℤ) := by push_cast; ring
      have h₂ : e + (k * (p - 1) : ℕ) * (i - l : ℤ) - (k * (p - 1) : ℕ) * (i : ℕ) =
          e - (k * (p - 1) : ℕ) * l := by ring
      dsimp only
      rw [h₁, h₂, hF, add_mul_ediv hp hk, ite_eq_left (Nat.le_add_left j i),
        Nat.add_sub_cancel_left, Nat.add_sub_cancel, map_zsmul, smul_smul, mul_comm]
      congr 3
      ring
  · rintro ⟨i, j⟩ hij h
    rw [mem_antidiagonal] at hij
    by_contra hj
    refine h ?_
    dsimp only at hj ⊢
    rw [show e + (k * (p - 1) : ℕ) * s - (k * (p - 1) : ℕ) * n - (k * (p - 1) : ℕ) * (i : ℕ) =
      e + (k * (p - 1) : ℕ) * (j - n : ℕ) by rw [← hij, Nat.cast_sub (by lia)]; push_cast; ring,
      hF' _ (by lia), map_zero, smul_zero]

/-- If a series vanishes outside the degrees `e - k (p - 1) l` with `l ≥ 0`, its image under the
operator of degree `s` given by the Cartan formula vanishes outside the degrees
`e + k (p - 1) s - k (p - 1) n` with `n ≥ 0`. -/
theorem cartanHom_apply_eq_zero {F : ℤ → M} {e m : ℤ} {s : ℕ}
    (hF : ∀ m, (∀ l : ℕ, m ≠ e - (k * (p - 1) : ℕ) * l) → F m = 0)
    (hm : ∀ n : ℕ, m ≠ e + (k * (p - 1) : ℕ) * s - (k * (p - 1) : ℕ) * n) :
    cartanHom p k T s F m = 0 := by
  rw [cartanHom_apply]
  refine sum_eq_zero fun ij hij ↦ ?_
  rw [hF, map_zero, smul_zero]
  intro l hl
  refine hm (ij.2 + l) ?_
  rw [← mem_antidiagonal.1 hij, Nat.cast_add, Nat.cast_add]
  linear_combination hl

/-- If `N` is killed by `p`, then taking the coefficient of `t_m` for `⌊m / k⌋ = -1` commutes with
the operators given by the Cartan formula. This is the property of the residue which makes the
augmentation of the Singer construction linear. -/
theorem cartanHom_apply_of_ediv_eq_neg_one {m : ℤ} (hm : m / k = -1) (s : ℕ)
    (hN : ∀ x : N, p • x = 0) (F : ℤ → M) : cartanHom p k T s F m = T s (F m) := by
  rw [cartanHom_apply, sum_eq_single (0, s)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    rw [mem_antidiagonal] at hij
    have hi : i ≠ 0 := fun h ↦ hne (by simp only [Prod.mk.injEq]; lia)
    obtain ⟨c, hc⟩ : (p : ℤ) ∣ Ring.choose (m / k - (p - 1) * (i : ℕ) : ℤ) i := by
      obtain rfl | hp := p.eq_zero_or_pos
      · rw [hm, show (-1 - ((0 : ℕ) - 1) * (i : ℕ) : ℤ) = (i - 1 : ℕ) by lia, Ring.choose_natCast,
          Nat.choose_eq_zero_of_lt (by lia)]
      have h := Ring.natCast_dvd_choose_neg_natCast_sub_one (R := ℤ) (p - 1) hi
      rwa [Nat.sub_add_cancel hp, Nat.cast_mul, Nat.cast_pred hp, neg_sub_comm, ← hm] at h
    dsimp only
    rw [hc, mul_comm, mul_smul, natCast_zsmul, hN, smul_zero]
  · intro h
    exact (h (by simp)).elim

end Cartan

/-! ### The Adem relations -/

section Adem

variable {p k : ℕ}

/-- If `T 0 = 0`, the operator given by the Cartan formula for the operators `T i` in the degree
`s + 1` is the one for the operators `T (i + 1)` in the degree `s`. -/
theorem cartanHom_succ {T : ℕ → M →+ N} (hT : ∀ x, T 0 x = 0) (s : ℕ) (F : ℤ → M) :
    cartanHom p k T (s + 1) F = cartanHom p k (fun i ↦ T (i + 1)) s F :=
  funext fun m ↦ by
    simp only [cartanHom_apply, Nat.sum_antidiagonal_succ', hT, smul_zero, zero_add]

variable [Fact p.Prime]

/-- **The Cartan formula preserves the Adem relations.** If the `T i (U j x)` satisfy the Adem
relations, so do the composites of the operators which are given by the Cartan formula. -/
theorem isAdemFamily_cartanHom (hk : k ≠ 0) (hN : ∀ x : N, p • x = 0) {T : ℕ → P →+ N}
    {U : ℕ → M →+ P} (hT : ∀ x, IsAdemFamily p fun i j ↦ T i (U j x)) (F : ℤ → M) :
    IsAdemFamily p fun i j ↦ cartanHom p k T i (cartanHom p k U j F) := by
  have hp := (Fact.out : p.Prime).pos
  refine .pi fun m ↦ ?_
  let _ : Module (ZMod p) N := AddCommGroup.zmodModule hN
  convert isAdemFamily_sum_antidiagonal_choose_mul_choose_smul
    (b := fun e i j ↦ T i (U j (F (m - (k * (p - 1) : ℕ) * (e : ℕ)))))
    (fun e ↦ hT _) (m / k) using 3 with i j
  simp only [cartanHom_apply, map_sum, map_zsmul, smul_sum, smul_smul]
  refine sum_congr rfl fun ii _ ↦ sum_congr rfl fun jj _ ↦ ?_
  rw [sub_mul_ediv hp hk, Nat.cast_add, mul_add, ← sub_sub m]

/-- The expansion takes Singer's formula to the Cartan formula. -/
theorem expansion_singerHom (hk : k ≠ 0) (hM : ∀ x : M, p • x = 0) {T : ℕ → M →+ M}
    (hT : ∀ x, IsAdemFamily p fun i j ↦ T i (T j x)) (s : ℕ) (v : SingerModule M) :
    expansion (k * (p - 1)) T (singerHom p k T s v) =
      cartanHom p k T s (expansion (k * (p - 1)) T v) := by
  have hp := (Fact.out : p.Prime).pos
  have hc : k * (p - 1) ≠ 0 :=
    mul_ne_zero hk (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'
  let _ : Module (ZMod p) M := AddCommGroup.zmodModule hM
  induction v using induction with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single e a =>
    rw [singerHom_single]
    funext m
    by_cases hm : ∃ n : ℕ, m = e + (k * (p - 1) : ℕ) * s - (k * (p - 1) : ℕ) * n
    · obtain ⟨n, rfl⟩ := hm
      rw [expansion_sum_choose_smul_single_apply_sub T hp hc,
        cartanHom_apply_add_sub T (fun l ↦ expansion_single_apply_sub T hc e l a)
          (fun l hl ↦ expansion_single_apply_add_eq_zero T hc e hl a),
        (hT a).sum_antidiagonal_choose_smul_eq n s]
    · push Not at hm
      rw [cartanHom_apply_eq_zero T (fun m hm ↦ expansion_single_eq_zero T hm a) hm]
      exact expansion_sum_smul_single_eq_zero T hm _ _ _

end Adem

end SingerModule

end TauCeti
