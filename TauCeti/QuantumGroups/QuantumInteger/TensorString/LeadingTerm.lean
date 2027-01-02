/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import TauCeti.QuantumGroups.QuantumInteger.TensorString.Ladder
import Mathlib.RingTheory.Nakayama
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.QuantumGroups.QuantumInteger.LeadingTerm
import TauCeti.RingTheory.Ideal.Operations.LinearMap
import TauCeti.RingTheory.Localization.Submodule

/-!
# Tensor products of two strings modulo the maximal ideal of a local ring

Let `O` be a local ring with maximal ideal `𝔪` and let `K` be a field that is an `O`-algebra. Let
`t ∈ 𝔪` have nonzero image in `K`, and take the parameter `Q = t⁻¹`. Let `p a b` be a family of
vectors with `p a b = 0` for `a > l` or `b > m`, on which `F` acts like the lowering generator of
quantum `sl₂` on the products of the members of two strings of lengths `l` and `m`
(`TauCeti.IsTensorStringF`). For `k ≤ l` and `k ≤ m` there is a highest vector `w_k` in the span of
the `p a b` with `a + b = k` (`TauCeti.tensorHighestVector`), and `w_k, F w_k, F^(2) w_k, …` is a
string of length `l + m - 2k`. This file computes the members of these strings modulo `𝔪` times the
`O`-span of the `p a b`: each one is congruent to a vector `p a b`, and every pair `(a, b)` with
`a ≤ l` and `b ≤ m` occurs once. The vectors `p a b` of different pairs can be equal or zero.

It follows that operators which shift these strings map every `p a b` to one of its two neighbours,
or to zero, modulo `𝔪`. This is Kashiwara's tensor product rule.

## Main results

* `TauCeti.IsTensorStringF.quantumDividedPower_tensorHighestVector_sub_mem`: the vector
  `F^(n) w_k` is congruent to `p k n` for `n ≤ m - k`, and to `p (k + n - (m - k)) (m - k)` for
  `n ≥ m - k`. For `n > l + m - 2k` both vectors are zero.
* `TauCeti.IsTensorStringF.lowering_apply_sub_ite_mem`,
  `TauCeti.IsTensorStringF.raising_apply_sub_ite_mem`: the tensor product rule for operators that
  lower or raise the strings by one step.

## Implementation notes

The first half of the string through `w_k` is computed from the powers of `t` in the coefficients
of `F^(n) w_k`. The second half follows by exchanging the two strings and the two generators
(`TauCeti.flipTensorLadder`), as the lowest vector `F^(l + m - 2k) w_k` is `c` times the highest
vector of the exchanged ladder, with `c ≡ 1` modulo `𝔪`.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.3.
-/

public section

open Finset IsLocalRing Module

namespace TauCeti

variable {O K P : Type*} [CommRing O] [IsLocalRing O] [Field K] [Algebra O K] [AddCommGroup P]
  [Module K P] [Module O P] [IsScalarTower O K P] {t : O} {l m k n : ℕ} {p : ℕ → ℕ → P}
  {S : Submodule O P}

local notation "Q" => (algebraMap O K t)⁻¹

private theorem exists_hasLeadingZPow_coeff (ht : algebraMap O K t ≠ 0) (htm : t ∈ maximalIdeal O)
    (hkl : k ≤ l) (hkm : k ≤ m) {b s : ℕ} (hb : b ≤ k) (hs : s ≤ n) :
    ∃ x : K, HasLeadingZPow t ((s : ℤ) * (m - k - n + s) + b * (m - k - n + 1)) x ∧
      tensorHighestCoeff Q l m k b * (Q ^ ((s : ℤ) * (n - s : ℕ) - s * (m - 2 * b)) *
        (quantumBinomial Q (k - b + s) s * quantumBinomial Q (b + (n - s)) (n - s))) =
          (-1) ^ b * x := by
  have hz (z : ℤ) : HasLeadingZPow t (-z) (Q ^ z) := by
    simpa [inv_zpow'] using HasLeadingZPow.self ht (-z)
  have hB {i j : ℕ} (hij : j ≤ i) := hasLeadingZPow_quantumBinomial ht htm hij
  have h := (hz (-((b : ℤ) * (l - 2 * k + b + 1)))).mul
    ((hB (Nat.le_add_left b (l - k))).div (hB (hb.trans hkm))) |>.mul
      ((hz ((s : ℤ) * (n - s : ℕ) - s * (m - 2 * b))).mul
        ((hB (Nat.le_add_left s (k - b))).mul (hB (Nat.le_add_left (n - s) b))))
  refine ⟨_, (congrArg (HasLeadingZPow t · _) ?_).mp h, ?_⟩
  · push_cast [Nat.cast_sub hs, Nat.cast_sub hkl, Nat.cast_sub hb]
    ring
  · simp only [tensorHighestCoeff_def, quantumBinomial_inv, mul_assoc]

namespace IsTensorStringF

variable {F : End K P}

/-- The upper half of the string through `w_k`: `F^(n) w_k ≡ p k n` for `n ≤ m - k`. -/
private theorem quantumDividedPower_tensorHighestVector_sub_mem_of_le
    (h : IsTensorStringF Q m p F) (ht : algebraMap O K t ≠ 0) (htm : t ∈ maximalIdeal O)
    (hS : ∀ a b, p a b ∈ S) (hkl : k ≤ l) (hn : n + k ≤ m) :
    quantumDividedPower Q F n (tensorHighestVector Q l m k p) - p k n ∈ maximalIdeal O • S := by
  have hgen := (isGenericQuantumParameter_map_of_mem_maximalIdeal ht htm).inv
  have hF := quantumFactorial_ne_zero hgen n
  let c (b s : ℕ) : K := tensorHighestCoeff Q l m k b *
    (Q ^ ((s : ℤ) * (n - s : ℕ) - s * (m - 2 * b)) *
      (quantumBinomial Q (k - b + s) s * quantumBinomial Q (b + (n - s)) (n - s)))
  have hsum : quantumDividedPower Q F n (tensorHighestVector Q l m k p) =
      ∑ b ∈ range (k + 1), ∑ s ∈ range (n + 1), c b s • p (k - b + s) (b + (n - s)) := by
    rw [tensorHighestVector_def, map_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [map_smul, h.quantumDividedPower_apply hF, smul_sum]
    exact sum_congr rfl fun s _ => smul_smul _ _ _
  have hc {b s : ℕ} (hb : b ≤ k) (hs : s ≤ n) (h0 : b ≠ 0 ∨ s ≠ 0) :
      c b s • p (k - b + s) (b + (n - s)) ∈ maximalIdeal O • S := by
    obtain ⟨x, hx, hxc⟩ := exists_hasLeadingZPow_coeff ht htm hkl (m := m) (by omega) hb hs
    have hd : 0 < (s : ℤ) * (m - k - n + s) + b * (m - k - n + 1) := by
      have h1 : (0 : ℤ) ≤ m - k - n := by omega
      rcases h0 with h0 | h0
      · have : (0 : ℤ) < b := by omega
        positivity
      · have : (0 : ℤ) < s := by omega
        positivity
    obtain ⟨a, ha, hax⟩ := hx.exists_mem_maximalIdeal htm hd
    have hca : algebraMap O K ((-1) ^ b * a) = c b s := by
      rw [map_mul, hax, map_pow, map_neg, map_one]
      exact hxc.symm
    rw [← hca, algebraMap_smul]
    exact Submodule.smul_mem_smul (Ideal.mul_mem_left _ _ ha) (hS _ _)
  have h00 : c 0 0 = 1 := by simp [c]
  rw [hsum, sum_range_succ', sum_range_succ', h00]
  simp only [Nat.sub_zero, zero_add, add_zero, one_smul, add_sub_assoc, sub_self]
  refine add_mem (sum_mem fun b hb => sum_mem fun s hs => ?_) (sum_mem fun s hs => ?_)
  · exact hc (by simpa using hb) (by simpa [Nat.lt_succ_iff] using hs) (.inl b.succ_ne_zero)
  · simpa using hc k.zero_le (b := 0) (s := s + 1) (by simpa using hs) (.inr s.succ_ne_zero)

end IsTensorStringF

/-! ### The lower half of a string -/

/-- In a tensor ladder, let `x` and `x'` be congruent to the same vector `p a b`, for `a ≤ l` and
`b ≤ m`, modulo `𝔪` times the span of the ladder. If `x = c x'`, then `c` is the image of an element
of `1 + 𝔪`. -/
private theorem hasLeadingZPow_of_eq_smul {F E : End K P} (h : IsTensorLadder Q l m p F E)
    (ht : algebraMap O K t ≠ 0) {a b : ℕ} (ha : a ≤ l) (hb : b ≤ m) {x x' : P} {c : K}
    (hc : x = c • x')
    (hx : x - p a b ∈ maximalIdeal O • Submodule.span O (Set.range fun r : ℕ × ℕ => p r.1 r.2))
    (hx' : x' - p a b ∈ maximalIdeal O • Submodule.span O (Set.range fun r : ℕ × ℕ => p r.1 r.2)) :
    HasLeadingZPow t 0 c := by
  classical
  -- The coefficient of `p a b`, as a linear functional on `P`.
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Dual K P, ∀ r : (Set.Iic l ×ˢ Set.Iic m : Set (ℕ × ℕ)),
      ψ (p r.val.1 r.val.2) = if (a, b) = r.val then 1 else 0 := by
    obtain ⟨f, hf⟩ := h.linearIndepOn.linearIndependent.exists_dual_forall_apply_eq_ite
    exact ⟨f ⟨(a, b), ha, hb⟩, fun r => (hf _ r).trans (by simp only [Subtype.ext_iff])⟩
  have hψS : ∀ y ∈ Submodule.span O (Set.range fun r : ℕ × ℕ => p r.1 r.2),
      ψ y ∈ IsLocalization.coeSubmodule K (⊤ : Ideal O) := fun y hy => by
    refine (Submodule.image_span_subset (ψ.restrictScalars O) _ _).2 ?_ (Set.mem_image_of_mem _ hy)
    rintro _ ⟨r, rfl⟩
    rw [LinearMap.restrictScalars_apply]
    by_cases hr : r ∈ (Set.Iic l ×ˢ Set.Iic m : Set (ℕ × ℕ))
    · rw [hψ ⟨r, hr⟩, IsLocalization.mem_coeSubmodule]
      split_ifs
      · exact ⟨1, trivial, map_one _⟩
      · exact ⟨0, trivial, map_zero _⟩
    · have hr' : l < r.1 ∨ m < r.2 := by
        simp only [Set.mem_prod, Set.mem_Iic] at hr
        omega
      simp [h.eq_zero _ _ hr']
  have hψm {y : P} (hy : y - p a b ∈
      maximalIdeal O • Submodule.span O (Set.range fun r : ℕ × ℕ => p r.1 r.2)) :
      HasLeadingZPow t 0 (ψ y) := by
    have h1 := Submodule.map_mem_smul hψS hy
    rw [map_sub, hψ ⟨(a, b), ha, hb⟩, ite_eq_left rfl, ← IsLocalization.coeSubmodule_mul_eq_smul,
      IsLocalization.coeSubmodule_top, mul_one] at h1
    exact (hasLeadingZPow_zero_iff_sub_one_mem ht).2 h1
  have h2 := (hψm hx).div (hψm hx')
  rwa [hc, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ (hψm hx').ne_zero, sub_zero] at h2

/-- The lower half of the string through `w_k` in a tensor ladder: `F^(n) w_k ≡ p (l - j) (m - k)`
for `n + j = l + m - 2k` and `j ≤ l - k`. -/
private theorem IsTensorLadder.quantumDividedPower_tensorHighestVector_sub_mem
    {F E : End K P} (h : IsTensorLadder Q l m p F E)
    (ht : algebraMap O K t ≠ 0) (htm : t ∈ maximalIdeal O) (hkm : k ≤ m) {j : ℕ}
    (hj : j + k ≤ l) (hn : n + j = m - k + (l - k)) :
    quantumDividedPower Q F n (tensorHighestVector Q l m k p) - p (l - j) (m - k) ∈
      maximalIdeal O • Submodule.span O (Set.range fun r : ℕ × ℕ => p r.1 r.2) := by
  have hkl : k ≤ l := by omega
  have hgen := (isGenericQuantumParameter_map_of_mem_maximalIdeal ht htm).inv
  have hfac := quantumFactorial_ne_zero hgen
  have hS (a b : ℕ) : p a b ∈ Submodule.span O (Set.range fun r : ℕ × ℕ => p r.1 r.2) :=
    Submodule.subset_span ⟨(a, b), rfl⟩
  have hS' (a b : ℕ) :
      flipTensorLadder l m p a b ∈ Submodule.span O (Set.range fun r : ℕ × ℕ => p r.1 r.2) := by
    by_cases hab : a ≤ m ∧ b ≤ l
    · rw [flipTensorLadder_of_le hab.1 hab.2]
      exact hS _ _
    · rw [flipTensorLadder_eq_zero (by omega)]
      exact zero_mem _
  obtain ⟨c, -, hc⟩ := h.isTensorStringF.exists_quantumDividedPower_tensorHighestVector_eq_smul
    h.eq_zero (hfac l) (hfac m) hkl hkm (hfac _)
  -- `E^(i)` takes the last vector of the string to `F^(N - i) w_k`.
  have hE {i n : ℕ} (hi : n + i = m - k + (l - k)) :
      quantumDividedPower Q F n (tensorHighestVector Q l m k p) =
        c • quantumDividedPower Q E i (tensorHighestVector Q m l k (flipTensorLadder l m p)) := by
    have h1 := h.isTensorStringF.quantumDividedPower_E_quantumDividedPower h.isTensorStringE
      (hfac m) hkl hkm (i := n) (j := i) (hfac _) (by omega)
    rw [show l + m - 2 * k - n = i by omega, quantumBinomial_self, one_smul] at h1
    rw [← h1, hi, hc, map_smul]
  have hE' {i : ℕ} (hi : i + k ≤ l) :=
    h.flip.isTensorStringF.quantumDividedPower_tensorHighestVector_sub_mem_of_le ht htm hS' hkm hi
  have hc0 : HasLeadingZPow t 0 c := by
    refine hasLeadingZPow_of_eq_smul h ht hkl (Nat.sub_le m k) (hE (i := l - k) (n := m - k) rfl)
      (h.isTensorStringF.quantumDividedPower_tensorHighestVector_sub_mem_of_le ht htm hS hkl
        (by omega)) ?_
    have h1 := hE' (i := l - k) (by omega)
    rwa [flipTensorLadder_of_le hkm (Nat.sub_le l k), Nat.sub_sub_self hkl] at h1
  obtain ⟨u, hu, rfl⟩ := (hasLeadingZPow_zero_iff ht).1 hc0
  have h1 := hE' hj
  rw [flipTensorLadder_of_le hkm (by omega)] at h1
  rw [hE hn, algebraMap_smul]
  have h2 := add_mem (Submodule.smul_mem _ u h1)
    (Submodule.smul_mem_smul hu (hS (l - j) (m - k)))
  rwa [smul_sub, sub_smul, one_smul, sub_add_sub_cancel] at h2

namespace IsTensorStringF

variable {F : End K P}

/-- **Strings in a tensor product modulo `𝔪`.** Let `F` act on the vectors `p a b` as on the
products of the members of two strings (`IsTensorStringF`), with the parameter `t⁻¹` for a `t ∈ 𝔪`
with nonzero image in `K`. Let `p a b = 0` for `a > l` or `b > m`, and let `S` be an `O`-submodule
that contains all `p a b`. For `k ≤ l` and `k ≤ m` the string through the highest vector `w_k` has
length `l + m - 2k`, and modulo `𝔪 S` its members are the vectors
`p k 0, …, p k (m - k), p (k + 1) (m - k), …, p l (m - k)`. The statement holds for all `n`: beyond
the end of the string both vectors are zero. -/
theorem quantumDividedPower_tensorHighestVector_sub_mem (h : IsTensorStringF Q m p F)
    (hp : ∀ a b, l < a ∨ m < b → p a b = 0) (ht : algebraMap O K t ≠ 0)
    (htm : t ∈ maximalIdeal O) (hS : ∀ a b, p a b ∈ S) (hkl : k ≤ l) (hkm : k ≤ m)
    (n : ℕ) :
    quantumDividedPower Q F n (tensorHighestVector Q l m k p) -
      p (k + (n - (m - k))) (min n (m - k)) ∈ maximalIdeal O • S := by
  rcases lt_or_ge (l + m) (n + 2 * k) with hn | hn
  · rw [h.quantumDividedPower_tensorHighestVector_eq_zero hp (quantumFactorial_ne_zero
      (isGenericQuantumParameter_map_of_mem_maximalIdeal ht htm).inv m) hkl hkm hn,
      hp _ _ (.inl (by omega)), sub_zero]
    exact zero_mem _
  rcases le_total n (m - k) with hle | hle
  · rw [Nat.sub_eq_zero_of_le hle, min_eq_left hle, add_zero]
    exact h.quantumDividedPower_tensorHighestVector_sub_mem_of_le ht htm hS hkl (by omega)
  · obtain ⟨e, F₀, E₀, φ, h₀, hφ, hF⟩ := h.exists_isTensorLadder_map_eq hp
    have h1 := h₀.quantumDividedPower_tensorHighestVector_sub_mem ht htm hkm
      (j := l + m - 2 * k - n) (n := n) (by omega) (by omega)
    have h2 := Submodule.map_mem_smul_span_range (g := φ) (w := fun r : ℕ × ℕ => p r.1 r.2)
      (fun r => by rw [hφ]; exact Submodule.subset_span ⟨r, rfl⟩) h1
    have h3 := Submodule.smul_mono le_rfl
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun r : ℕ × ℕ => hS r.1 r.2)) h2
    rw [map_sub, ← hF, ← LinearMap.tensorHighestVector_map, hφ] at h3
    simp only [hφ] at h3
    rwa [min_eq_right hle, show k + (n - (m - k)) = l - (l + m - 2 * k - n) by omega]

/-! ### Operators that shift the strings -/

/-- The string through a highest vector on which the vector `p a b` lies modulo `𝔪`, and its place
on it. -/
private theorem quantumDividedPower_tensorHighestVector_min_sub_mem
    (h : IsTensorStringF Q m p F) (hp : ∀ a b, l < a ∨ m < b → p a b = 0)
    (ht : algebraMap O K t ≠ 0) (htm : t ∈ maximalIdeal O) (hS : ∀ a b, p a b ∈ S) {a b : ℕ}
    (ha : a ≤ l) (hb : b ≤ m) :
    quantumDividedPower Q F (b + (a - min a (m - b)))
      (tensorHighestVector Q l m (min a (m - b)) p) - p a b ∈ maximalIdeal O • S := by
  have h1 := h.quantumDividedPower_tensorHighestVector_sub_mem hp ht htm hS
    (k := min a (m - b)) (by omega) (by omega) (b + (a - min a (m - b)))
  convert h1 using 3 <;> omega

/-- The span of the vectors `p a b` is generated by the members of the strings through the highest
vectors. -/
private theorem span_range_le_span_string (h : IsTensorStringF Q m p F)
    (hp : ∀ a b, l < a ∨ m < b → p a b = 0) (ht : algebraMap O K t ≠ 0)
    (htm : t ∈ maximalIdeal O) :
    Submodule.span O (Set.range fun r : ℕ × ℕ => p r.1 r.2) ≤
      Submodule.span O {x | ∃ k n, k ≤ l ∧ k ≤ m ∧
        quantumDividedPower Q F n (tensorHighestVector Q l m k p) = x} := by
  have hS (a b : ℕ) : p a b ∈ Submodule.span O (Set.range fun r : ℕ × ℕ => p r.1 r.2) :=
    Submodule.subset_span ⟨(a, b), rfl⟩
  have hfin : (Set.range fun r : ℕ × ℕ => p r.1 r.2).Finite := by
    refine (((Set.finite_Iic l).prod (Set.finite_Iic m)).image
      (fun r : ℕ × ℕ => p r.1 r.2) |>.insert 0).subset (Set.range_subset_iff.2 fun r => ?_)
    by_cases hr : l < r.1 ∨ m < r.2
    · exact .inl (hp _ _ hr)
    · exact .inr ⟨r, ⟨by simpa using fun h1 => hr (.inl h1), by simpa using fun h1 => hr (.inr h1)⟩,
        rfl⟩
  -- Nakayama's lemma: the strings generate the span modulo `𝔪`.
  refine Submodule.le_of_le_smul_of_le_jacobson (Submodule.fg_span hfin)
    (ringJacobson_eq_maximalIdeal O).ge (Submodule.span_le.2 (Set.range_subset_iff.2 fun r => ?_))
  by_cases hr : l < r.1 ∨ m < r.2
  · simp [hp _ _ hr]
  · have h1 := h.quantumDividedPower_tensorHighestVector_min_sub_mem hp ht htm hS
      (a := r.1) (b := r.2) (by omega) (by omega)
    have h2 : quantumDividedPower Q F (r.2 + (r.1 - min r.1 (m - r.2)))
        (tensorHighestVector Q l m (min r.1 (m - r.2)) p) ∈
          Submodule.span O {x | ∃ k n, k ≤ l ∧ k ≤ m ∧
            quantumDividedPower Q F n (tensorHighestVector Q l m k p) = x} :=
      Submodule.subset_span ⟨_, _, by omega, by omega, rfl⟩
    simpa using sub_mem (Submodule.mem_sup_left h2) (Submodule.mem_sup_right h1)

section Operators

variable {G H : End K P}

/-- An operator that maps the members of the strings through the highest vectors into the span of
the `p a b` preserves this span. -/
private theorem apply_mem_span (h : IsTensorStringF Q m p F)
    (hp : ∀ a b, l < a ∨ m < b → p a b = 0) (ht : algebraMap O K t ≠ 0)
    (htm : t ∈ maximalIdeal O)
    (hG : ∀ k n, k ≤ l → k ≤ m →
      G (quantumDividedPower Q F n (tensorHighestVector Q l m k p)) ∈
        Submodule.span O (Set.range fun r : ℕ × ℕ => p r.1 r.2)) :
    ∀ y ∈ Submodule.span O (Set.range fun r : ℕ × ℕ => p r.1 r.2),
      G y ∈ Submodule.span O (Set.range fun r : ℕ × ℕ => p r.1 r.2) := fun y hy => by
  refine (Submodule.image_span_subset (G.restrictScalars O) _ _).2 ?_
    (Set.mem_image_of_mem _ (h.span_range_le_span_string hp ht htm hy))
  rintro _ ⟨k, n, hkl, hkm, rfl⟩
  exact hG k n hkl hkm

private theorem quantumDividedPower_tensorHighestVector_mem_span (h : IsTensorStringF Q m p F)
    (hp : ∀ a b, l < a ∨ m < b → p a b = 0) (ht : algebraMap O K t ≠ 0)
    (htm : t ∈ maximalIdeal O) (hkl : k ≤ l) (hkm : k ≤ m) (n : ℕ) :
    quantumDividedPower Q F n (tensorHighestVector Q l m k p) ∈
      Submodule.span O (Set.range fun r : ℕ × ℕ => p r.1 r.2) := by
  have hS (a b : ℕ) : p a b ∈ Submodule.span O (Set.range fun r : ℕ × ℕ => p r.1 r.2) :=
    Submodule.subset_span ⟨(a, b), rfl⟩
  exact (Submodule.sub_mem_iff_left _ (hS _ _)).1 (Submodule.smul_le_right
    (h.quantumDividedPower_tensorHighestVector_sub_mem hp ht htm hS hkl hkm n))

/-- **Kashiwara's tensor product rule for lowering, on the products of two strings.** Let `F` act on
the vectors `p a b` as on the products of the members of two strings (`IsTensorStringF`), with the
parameter `t⁻¹` for a `t ∈ 𝔪` with nonzero image in `K`, and let `p a b = 0` for `a > l` or `b > m`.
Let `G` be an operator that lowers by one step the strings through all highest vectors `w_k`. Then
`G (p a b)` is congruent to `p a (b + 1)` if `a + b < m`, and to `p (a + 1) b` otherwise, modulo `𝔪`
times the `O`-span of the vectors of the family. -/
theorem lowering_apply_sub_ite_mem (h : IsTensorStringF Q m p F)
    (hp : ∀ a b, l < a ∨ m < b → p a b = 0) (ht : algebraMap O K t ≠ 0)
    (htm : t ∈ maximalIdeal O)
    (hG : ∀ k ≤ l, k ≤ m → ∀ n, G (quantumDividedPower Q F n (tensorHighestVector Q l m k p)) =
      quantumDividedPower Q F (n + 1) (tensorHighestVector Q l m k p)) (a b : ℕ) :
    G (p a b) - (if a + b < m then p a (b + 1) else p (a + 1) b) ∈
      maximalIdeal O • Submodule.span O (Set.range fun r : ℕ × ℕ => p r.1 r.2) := by
  by_cases hab : l < a ∨ m < b
  · have h0 : (if a + b < m then p a (b + 1) else p (a + 1) b) = 0 := by
      split_ifs <;> exact hp _ _ (by omega)
    simp [hp a b hab, h0]
  have hS (a b : ℕ) : p a b ∈ Submodule.span O (Set.range fun r : ℕ × ℕ => p r.1 r.2) :=
    Submodule.subset_span ⟨(a, b), rfl⟩
  have hGS := h.apply_mem_span (G := G) hp ht htm fun k n hkl hkm => hG k hkl hkm n ▸
    h.quantumDividedPower_tensorHighestVector_mem_span hp ht htm hkl hkm _
  have h1 := Submodule.map_mem_smul hGS
    (h.quantumDividedPower_tensorHighestVector_min_sub_mem hp ht htm hS (a := a) (b := b)
      (by omega) (by omega))
  rw [map_sub, hG _ (by omega) (by omega)] at h1
  rw [← sub_sub_sub_cancel_left]
  refine sub_mem ?_ h1
  have h2 := h.quantumDividedPower_tensorHighestVector_sub_mem hp ht htm hS
    (k := min a (m - b)) (by omega) (by omega) (b + (a - min a (m - b)) + 1)
  split_ifs with hab
  · convert h2 using 3 <;> omega
  · convert h2 using 3 <;> omega

/-- **Kashiwara's tensor product rule for raising, on the products of two strings.** Let the vectors
`p a b`, `F` and `t` be as in `lowering_apply_sub_ite_mem`, and let `H` be an operator that kills
all highest vectors `w_k` and raises the strings through them by one step. For `a ≤ l`, `H (p a b)`
is congruent to `p a (b - 1)` if `a + b ≤ m`, where this is read as `0` for `b = 0`, and to
`p (a - 1) b` otherwise, modulo `𝔪` times the `O`-span of the vectors of the family. -/
theorem raising_apply_sub_ite_mem (h : IsTensorStringF Q m p F)
    (hp : ∀ a b, l < a ∨ m < b → p a b = 0) (ht : algebraMap O K t ≠ 0)
    (htm : t ∈ maximalIdeal O)
    (hH₀ : ∀ k ≤ l, k ≤ m → H (tensorHighestVector Q l m k p) = 0)
    (hH : ∀ k ≤ l, k ≤ m → ∀ n < l + m - 2 * k,
      H (quantumDividedPower Q F (n + 1) (tensorHighestVector Q l m k p)) =
        quantumDividedPower Q F n (tensorHighestVector Q l m k p))
    {a : ℕ} (ha : a ≤ l) (b : ℕ) :
    H (p a b) - (if a + b ≤ m then if b = 0 then 0 else p a (b - 1) else p (a - 1) b) ∈
      maximalIdeal O • Submodule.span O (Set.range fun r : ℕ × ℕ => p r.1 r.2) := by
  rcases lt_or_ge m b with hb | hb
  · simp [hp a b (.inr hb), hp (a - 1) b (.inr hb), show ¬ a + b ≤ m by omega]
  have hS (a b : ℕ) : p a b ∈ Submodule.span O (Set.range fun r : ℕ × ℕ => p r.1 r.2) :=
    Submodule.subset_span ⟨(a, b), rfl⟩
  have hHS := h.apply_mem_span (G := H) hp ht htm fun k n hkl hkm => by
    rcases n with _ | n
    · simp [hH₀ k hkl hkm]
    · rcases lt_or_ge n (l + m - 2 * k) with hn | hn
      · rw [hH k hkl hkm n hn]
        exact h.quantumDividedPower_tensorHighestVector_mem_span hp ht htm hkl hkm _
      · rw [h.quantumDividedPower_tensorHighestVector_eq_zero hp (quantumFactorial_ne_zero
          (isGenericQuantumParameter_map_of_mem_maximalIdeal ht htm).inv m) hkl hkm (by omega),
          map_zero]
        exact zero_mem _
  have h1 := Submodule.map_mem_smul hHS
    (h.quantumDividedPower_tensorHighestVector_min_sub_mem hp ht htm hS ha hb)
  rw [map_sub] at h1
  rw [← sub_sub_sub_cancel_left]
  refine sub_mem ?_ h1
  obtain hn | ⟨n, hn⟩ : b + (a - min a (m - b)) = 0 ∨ ∃ n, b + (a - min a (m - b)) = n + 1 :=
    Nat.eq_zero_or_eq_succ_pred _ |>.imp_right fun h => ⟨_, h⟩
  · rw [hn, quantumDividedPower_zero, one_apply_eq_self, hH₀ _ (by omega) (by omega),
      ite_eq_left (by omega), ite_eq_left (by omega), sub_zero]
    exact zero_mem _
  · rw [hn, hH _ (by omega) (by omega) n (by omega)]
    have h2 := h.quantumDividedPower_tensorHighestVector_sub_mem hp ht htm hS
      (k := min a (m - b)) (by omega) (by omega) n
    split_ifs with hab hb0
    · omega
    · convert h2 using 3 <;> omega
    · convert h2 using 3 <;> omega

end Operators

end IsTensorStringF

end TauCeti
