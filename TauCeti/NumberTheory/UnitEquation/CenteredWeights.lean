/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.ProjectiveTuple
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
public import Mathlib.RingTheory.DedekindDomain.SInteger

import TauCeti.Algebra.Order.BigOperators.Sum.PosPart
import TauCeti.NumberTheory.NumberField.Global.Places.Height

/-!
# Centered local weights for large solutions of a unit equation

At each place discard a coordinate with maximal logarithmic pattern entry, including the
entry zero for the constant coordinate. Add one common offset to the remaining entries so
that their total sum is zero. The resulting weights make the product of the weighted local
maxima small for a perturbed tuple whose logarithms follow the pattern.

A difference of two balanced logarithmic tables is balanced. The sum of its positive parts is
therefore half its absolute sum. This controls the local maxima using the error h/(2n) of the
logarithmic pattern cover.

## References

* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables
  which lie in a multiplicative group*, Annals of Mathematics 155 (2002), §9, Lemma 9.1.
-/

open Finset Real

namespace TauCeti

section Centering

variable {V : Type*} [Fintype V] [Nonempty V] {n : ℕ}

/-- The common offset subtracts the average omitted logarithmic contribution from the sum
of the local maxima. -/
private theorem sum_iSup_sub_centered_le (hn : 2 ≤ n)
    (m X Z : Fin (n + 1) → V → ℝ) (hm : ∑ i, ∑ v, m i v = 0)
    (hX : ∑ i, ∑ v, X i v = 0) (j : V → Fin (n + 1)) (hj : ∀ v i, m i v ≤ m (j v) v)
    {h : ℝ} (hh : 0 ≤ h) (hhX : ∑ v, ⨆ i, X i v = h)
    (hZ : (∑ v, ⨆ i, Z i v) ≤ h / (8 * n))
    (herr : (∑ i, ∑ v, |X i v - h * m i v|) ≤ h / (2 * n)) :
    (∑ v, ⨆ i : {i // i ≠ j v}, X i v + Z i v -
      h * (m i v + (∑ w, m (j w) w) / (n * Fintype.card V))) ≤ -h / (2 * n) := by
  let A (v : V) := ∑ i, max (X i v - h * m i v) 0
  let M := ∑ v, m (j v) v
  let γ := M / (n * (Fintype.card V : ℝ))
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have he : ∑ i, ∑ v, (X i v - h * m i v) = 0 := by
    simp only [sum_sub_distrib, ← mul_sum, hX, hm, mul_zero, sub_zero]
  have hA : (∑ v, A v) ≤ h / (4 * n) := by
    have habs : 2 * (∑ v, A v) = ∑ i, ∑ v, |X i v - h * m i v| := by
      dsimp only [A]
      rw [sum_comm (f := fun v i ↦ max (X i v - h * m i v) 0)]
      simpa only [Fintype.sum_prod_type, nsmul_eq_mul, Nat.cast_ofNat] using
        (two_nsmul_sum_max_eq_sum_abs (univ : Finset (Fin (n + 1) × V))
          (fun p ↦ X p.1 p.2 - h * m p.1 p.2)
          (by simpa only [Fintype.sum_prod_type] using he))
    calc
      _ ≤ (h / (2 * n)) / 2 := (le_div_iff₀ two_pos).2 (by linarith [habs.trans_le herr])
      _ = _ := by ring
  have hlocal (i : Fin (n + 1)) (v : V) : X i v - h * m i v ≤ A v :=
    (le_max_left _ 0).trans
      (single_le_sum (f := fun k ↦ max (X k v - h * m k v) 0)
        (fun _ _ ↦ le_max_right _ _) (mem_univ i))
  -- The omitted coordinates capture the affine height up to the positive error.
  have hM : h ≤ h * M + ∑ v, A v := calc
    h = ∑ v, ⨆ i, X i v := hhX.symm
    _ ≤ ∑ v, (h * m (j v) v + A v) := sum_le_sum fun v _ ↦ ciSup_le fun i ↦ by
      linarith [hlocal i v, mul_le_mul_of_nonneg_left (hj v i) hh]
    _ = _ := by rw [sum_add_distrib, ← mul_sum]
  have hγ : (Fintype.card V : ℝ) * (h * γ) = h * M / n := by dsimp only [γ]; field_simp
  have hn' : 0 < (n : ℝ) := by positivity
  have hA' := hA.trans (div_le_div_of_nonneg_left hh (by norm_num : (0 : ℝ) < 8)
    (by linarith : (8 : ℝ) ≤ 4 * n))
  calc
    _ ≤ ∑ v, (A v + (⨆ i, Z i v) - h * γ) := by
      refine sum_le_sum fun v _ ↦ ?_
      have : Nonempty {i // i ≠ j v} := by
        let i : Fin n := ⟨0, by omega⟩
        exact ⟨⟨(j v).succAbove i, (j v).succAbove_ne i⟩⟩
      exact ciSup_le fun i ↦ by
        linarith [hlocal i v, le_ciSup (Set.finite_range (Z · v)).bddAbove (i : Fin (n + 1))]
    _ = (∑ v, A v) + (∑ v, ⨆ i, Z i v) - h * M / n := by
      rw [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hγ]
    _ ≤ h / (4 * n) + h / (8 * n) - (h / n - h / (8 * n)) := by
      have hMn : h / n - (∑ v, A v) / n ≤ h * M / n := by
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by linarith) hn'.le
      have hAn : (∑ v, A v) / n ≤ h / (8 * n) := by
        simpa only [div_div] using div_le_div_of_nonneg_right hA' hn'.le
      linarith only [hA, hZ, hMn, hAn]
    _ = -h / (2 * n) := by ring

/-- Center a balanced local logarithmic pattern after discarding one maximal entry per place.
For every balanced table of logarithms of height h, the centered weights bound the sum of the
retained local maxima when the perturbation height is at most h/(8n) and the absolute error
in the pattern is at most h/(2n). -/
private theorem exists_log_weights_sum_zero (hn : 2 ≤ n)
    (m : Fin n → V → ℝ) (hm : ∑ i, ∑ v, m i v = 0)
    (hmabs : (∑ i, ∑ v, |m i v|) ≤ 2 * n) :
    ∃ (j : V → Fin (n + 1)) (c : (v : V) → {i // i ≠ j v} → ℝ),
      (∀ v i, Fin.cons (α := fun _ ↦ V → ℝ) 0 m i v ≤ Fin.cons (α := fun _ ↦ V → ℝ) 0 m (j v) v) ∧
      (∑ v, ∑ i, c v i) = 0 ∧ (∑ v, ∑ i, |c v i|) ≤ 2 * n ∧
      ∀ (X Z : Fin (n + 1) → V → ℝ) {h : ℝ}, 0 ≤ h →
        (∑ i, ∑ v, X i v) = 0 → (∑ v, ⨆ i, X i v) = h →
        (∑ v, ⨆ i, Z i v) ≤ h / (8 * n) →
        (∑ i, ∑ v, |X i v - h * Fin.cons (α := fun _ ↦ V → ℝ) 0 m i v|) ≤ h / (2 * n) →
        (∑ v, ⨆ i : {i // i ≠ j v}, X i v + Z i v - h * c v i) ≤ -h / (2 * n) := by
  classical
  let m₀ := Fin.cons (α := fun _ ↦ V → ℝ) 0 m
  choose j hj using fun v : V ↦
    exists_eq_ciSup_of_finite (f := fun i : Fin (n + 1) ↦ m₀ i v)
  have hmax (v i) : m₀ i v ≤ m₀ (j v) v := by
    rw [hj]
    exact le_ciSup (Set.finite_range (m₀ · v)).bddAbove i
  let M := ∑ v, m₀ (j v) v
  let γ := M / (n * (Fintype.card V : ℝ))
  have hm₀ : ∑ v, ∑ i, m₀ i v = 0 := by rw [sum_comm, Fin.sum_univ_succ]; simpa [m₀] using hm
  have hsplit (v : V) (f : Fin (n + 1) → ℝ) : (∑ i : {i // i ≠ j v}, f i) + f (j v) = ∑ i, f i := by
    rw [← sum_erase_add _ _ (mem_univ (j v))]
    congr 1
    exact (sum_subtype _ (by simp) _).symm
  have hcard (v : V) : (∑ _i : {i // i ≠ j v}, γ) = n * γ := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    rw [Fintype.card_subtype_compl (· = j v), Fintype.card_subtype_eq (j v), Fintype.card_fin,
      Nat.add_sub_cancel]
  have hγ : (∑ _v : V, (n : ℝ) * γ) = M := by
    have hN : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hV : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [sum_const, card_univ, nsmul_eq_mul, γ]
    field_simp
  have htop (v : V) : 0 ≤ m₀ (j v) v := hmax v 0
  have hmabs₀ : (∑ v, ∑ i, |m₀ i v|) ≤ 2 * n := by
    rw [sum_comm, Fin.sum_univ_succ]; simpa [m₀] using hmabs
  -- Adding the nonnegative offset costs at most the absolute mass of the omitted entries.
  have hγ0 : 0 ≤ γ := div_nonneg (sum_nonneg fun v _ ↦ htop v) (by positivity)
  refine ⟨j, fun v i ↦ m₀ i v + γ, hmax, ?_, ?_, ?_⟩
  · simp only [sum_add_distrib, hcard, hγ]
    dsimp only [M]
    rw [← sum_add_distrib]
    exact (sum_congr rfl (fun v _ ↦ hsplit v (m₀ · v))).trans hm₀
  · calc
      _ ≤ ∑ v, ∑ i : {i // i ≠ j v}, (|m₀ i v| + γ) :=
        sum_le_sum fun v _ ↦ sum_le_sum fun i _ ↦ by
          simpa only [abs_of_nonneg hγ0] using abs_add_le (m₀ i v) γ
      _ = ∑ v, ∑ i, |m₀ i v| := by
        simp only [sum_add_distrib, hcard, hγ]
        rw [← sum_add_distrib]
        exact sum_congr rfl fun v _ ↦ by
          rw [← abs_of_nonneg (htop v)]
          exact hsplit v (fun i ↦ |m₀ i v|)
      _ ≤ 2 * n := hmabs₀
  · intro X Z h hh hX hhX hZ herr
    exact sum_iSup_sub_centered_le hn m₀ X Z (by rwa [sum_comm] at hm₀) hX j hmax
      hh hhX hZ herr

end Centering

end TauCeti

public section

namespace TauCeti.NumberField.SUnit

open GlobalNumberFields IsDedekindDomain _root_.NumberField

variable {K : Type*} [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- A product supported on the places in S and the infinite places can be indexed by their
disjoint union. -/
private theorem prod_eq_finprod (f : Place K → ℝ)
    (hf : ∀ v ∉ S, f (Sum.inl v) = 1) :
    (∏ v : S ⊕ InfinitePlace K, f (v.map Subtype.val id)) = ∏ᶠ v, f v := by
  classical
  rw [finprod_eq_prod_of_mulSupport_subset f (s := S.disjSum univ) ?_, prod_disjSum,
    Fintype.prod_sum_type, ← S.prod_coe_sort]
  · simp
  · rintro (v | v) hv
    · exact inl_mem_disjSum.mpr (by_contra fun h ↦ hv (hf v h))
    · simp

/-- Finite places outside S contribute 1 to the local height of a tuple of S-units. -/
private theorem normalizedAbsValue_eq_one (u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    normalizedAbsValue (Sum.inl v) (u : Kˣ) = 1 := by
  rw [normalizedAbsValue_inl, HeightOneSpectrum.adicAbv_def,
    Set.unit_valuation_eq_one _ _ u hv]
  simp

/-- The product formula for the local logarithms of an S-unit on their finite index set. -/
private theorem sum_log_normAbs (u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    ∑ v : S ⊕ InfinitePlace K, log (normAbs (v.map Subtype.val id) (u : Kˣ)) = 0 := by
  rw [← log_prod (fun v _ ↦ (normAbs_pos _ (u : Kˣ).ne_zero).ne'),
    prod_eq_finprod S (fun v ↦ normAbs v (u : Kˣ)) ?_, finprod_normAbs_eq_one (u : Kˣ).ne_zero,
    log_one]
  intro v hv
  rw [normAbs_apply, normalizedAbsValue_eq_one S u hv, one_rpow]

/-- The affine logarithmic height of a tuple of S-units is the sum over the places in S and the
infinite places of the maximum of zero and the degree-normalized local logarithms. -/
theorem absoluteLogHeightAff_eq_sum_iSup_log_normAbs {n : ℕ}
    (x : Fin n → (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    absoluteLogHeightAff (fun i ↦ ((x i : Kˣ) : K)) = ∑ v : S ⊕ InfinitePlace K,
      ⨆ i : Fin (n + 1), log (normAbs (v.map Subtype.val id)
        (Fin.cons (α := fun _ ↦ K) 1 (fun k ↦ ((x k : Kˣ) : K)) i)) := by
  let y : Fin (n + 1) → K := Fin.cons 1 (fun k ↦ ((x k : Kˣ) : K))
  have hy (i : Fin (n + 1)) : y i ≠ 0 :=
    Fin.cases one_ne_zero (fun k ↦ (x k : Kˣ).ne_zero) i
  let f (v : Place K) := ⨆ i, normalizedAbsValue v (y i)
  have hf (v : Place K) : 0 < f v :=
    (normalizedAbsValue_pos v (hy 0)).trans_le
      (le_ciSup (Set.finite_range (fun i ↦ normalizedAbsValue v (y i))).bddAbove 0)
  have hsup (v : Place K) :
      (⨆ i, log (normAbs v (y i))) = log (f v) / Module.finrank ℚ K := by
    simp_rw [normAbs_apply, log_rpow (normalizedAbsValue_pos _ (hy _)), one_div_mul_eq_div]
    symm
    exact Finite.map_iSup_of_monotoneOn (s := Set.Ioi 0)
      (fun _ ha _ _ hab ↦ div_le_div_of_nonneg_right (log_le_log ha hab) (by positivity))
      (fun i ↦ normalizedAbsValue_pos _ (hy i))
  have houtside (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) : f (Sum.inl v) = 1 := by
    have hone (i : Fin (n + 1)) : normalizedAbsValue (Sum.inl v) (y i) = 1 :=
      Fin.cases (map_one _) (fun k ↦ normalizedAbsValue_eq_one S (x k) hv) i
    simp [f, hone]
  rw [absoluteLogHeightAff_eq, Height.logHeight_eq_log_mulHeight,
    mulHeight_eq_finprod_iSup_normalizedAbsValue (Function.ne_iff.mpr ⟨0, hy 0⟩),
    ← prod_eq_finprod S f houtside, log_prod (fun v _ ↦ (hf (v.map Subtype.val id)).ne'), sum_div]
  exact sum_congr rfl fun v _ ↦ (hsup (v.map Subtype.val id)).symm

/-- Above the large-height cutoff, the perturbation budget is at most one eighth of the
affine logarithmic height per coordinate. -/
private theorem perturbation_budget_le {n : ℕ} (hn : 2 ≤ n) {h : ℝ}
    (hh : 4 * n * log n < h) :
    (n : ℝ)⁻¹ * exp (-((5 * n : ℝ) ^ (3 * n))) * (1 + h) ≤ h / (8 * n) := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := by positivity
  have hlog : (1 / 2 : ℝ) ≤ log n := by
    have h₂ := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    exact (by norm_num at h₂ ⊢; exact h₂ : (1 / 2 : ℝ) ≤ log 2) |>.trans
      (log_le_log two_pos hN)
  have hh₁ : 1 ≤ h := by nlinarith
  have hpow : (1000 : ℝ) ≤ (5 * n : ℝ) ^ (3 * n) := calc
    (1000 : ℝ) = 10 ^ (3 : ℕ) := by norm_num
    _ ≤ (5 * n : ℝ) ^ (3 : ℕ) := by gcongr; linarith
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have he : exp (-((5 * n : ℝ) ^ (3 * n))) ≤ 1 / 16 := by
    rw [exp_neg, inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (by linarith [add_one_le_exp ((5 * n : ℝ) ^ (3 * n))])
  have hdiv : h / (8 * (n : ℝ)) = (n : ℝ)⁻¹ * (h / 8) := by ring
  rw [hdiv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hn'.le)
  calc
    _ ≤ (1 / 16) * (1 + h) := mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ h / 8 := by linarith

/-- **The weighted height bound for a large logarithmic pattern.** For a balanced pattern m with
total absolute sum at most 2n, choose an index j(v) attaining the maximum of (0,m) at each
place. There are weights on the n remaining indices at each place with sum zero and total
absolute sum at most one. Both choices depend only on the pattern.

For each tuple x of S-units of affine logarithmic height h above 4n log n, whose local
logarithms differ from h times the pattern by total absolute error at most h/(2n), and each
perturbation z in the prescribed affine height budget, the product of the weighted local
maxima is at most Q raised to -1/(2n(4n+1)), for Q = exp((4n+1)h).

At a solution y = xz of the unit equation, the initial coordinate 1 in (1,y) is the value
of the linear form that sums the coordinates of y. Thus the retained entries are values
of n of the n+1 linear forms used for the large-solution cover. -/
theorem exists_local_weights_prod_iSup_le {n : ℕ} (hn : 2 ≤ n)
    (m : Fin n → (S ⊕ InfinitePlace K) → ℝ) (hm : ∀ i, ∑ v, m i v = 0)
    (hmabs : (∑ i, ∑ v, |m i v|) ≤ 2 * n) :
    ∃ (j : (S ⊕ InfinitePlace K) → Fin (n + 1))
      (c : (v : S ⊕ InfinitePlace K) → {i // i ≠ j v} → ℝ),
      (∀ v i, Fin.cons (α := fun _ ↦ (S ⊕ InfinitePlace K) → ℝ) 0 m i v ≤
        Fin.cons (α := fun _ ↦ (S ⊕ InfinitePlace K) → ℝ) 0 m (j v) v) ∧
      (∑ v, ∑ i, c v i) = 0 ∧ (∑ v, ∑ i, |c v i|) ≤ 1 ∧
      ∀ (x z : Fin n → (S : Set (HeightOneSpectrum (𝓞 K))).unit K),
        let h := absoluteLogHeightAff (fun i ↦ ((x i : Kˣ) : K))
        let Q := exp ((4 * n + 1) * h)
        4 * n * log n < h →
        absoluteLogHeightAff (fun i ↦ ((z i : Kˣ) : K)) ≤
          (n : ℝ)⁻¹ * exp (-((5 * n : ℝ) ^ (3 * n))) * (1 + h) →
        (∑ i, ∑ v, |log (normAbs (v.map Subtype.val id) ((x i : Kˣ) : K)) - h * m i v|) ≤
          h / (2 * n) →
        (∏ v : S ⊕ InfinitePlace K, ⨆ i : {i // i ≠ j v},
          normAbs (v.map Subtype.val id)
            (Fin.cons (α := fun _ ↦ K) 1 (fun k ↦ ((x k : Kˣ) : K) * (z k : Kˣ)) i) *
              Q ^ (-c v i)) ≤
          Q ^ (-(1 / (2 * n * (4 * n + 1)) : ℝ)) := by
  classical
  have h4 : 0 < (4 * n + 1 : ℝ) := by positivity
  obtain ⟨j, c, hj, hc, hcabs, hbound⟩ :=
    exists_log_weights_sum_zero hn m (by simp [hm]) hmabs
  refine ⟨j, fun v i ↦ c v i / (4 * n + 1), hj, by simp only [← sum_div, hc, zero_div], ?_, ?_⟩
  · simp only [abs_div, abs_of_pos h4, ← sum_div]
    exact (div_le_one h4).mpr (hcabs.trans (by linarith))
  intro x z h Q hh hz herr
  let X (i : Fin (n + 1)) (v : S ⊕ InfinitePlace K) :=
    log (normAbs (v.map Subtype.val id) (Fin.cons (α := fun _ ↦ K) 1 (fun k ↦ ((x k : Kˣ) : K)) i))
  let Z (i : Fin (n + 1)) (v : S ⊕ InfinitePlace K) :=
    log (normAbs (v.map Subtype.val id) (Fin.cons (α := fun _ ↦ K) 1 (fun k ↦ ((z k : Kˣ) : K)) i))
  have hX : ∑ i, ∑ v, X i v = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [X, Fin.cons_zero, map_one, log_one, sum_const_zero, zero_add, Fin.cons_succ]
    exact sum_eq_zero fun i _ ↦ sum_log_normAbs S (x i)
  have hsum := hbound X Z (absoluteLogHeightAff_nonneg _) hX
    (absoluteLogHeightAff_eq_sum_iSup_log_normAbs S x).symm
    ((absoluteLogHeightAff_eq_sum_iSup_log_normAbs S z).symm.le.trans
      (hz.trans (perturbation_budget_le hn hh))) (by simpa [Fin.sum_univ_succ, X] using herr)
  have hne (u : Fin n → (S : Set (HeightOneSpectrum (𝓞 K))).unit K) (i : Fin (n + 1)) :
      Fin.cons (α := fun _ ↦ K) 1 (fun k ↦ ((u k : Kˣ) : K)) i ≠ 0 :=
    Fin.cases one_ne_zero (fun k ↦ (u k : Kˣ).ne_zero) i
  have hval (v : S ⊕ InfinitePlace K) (i : {i // i ≠ j v}) :
      exp (X i v + Z i v - h * c v i) =
        normAbs (v.map Subtype.val id)
          (Fin.cons (α := fun _ ↦ K) 1 (fun k ↦ ((x k : Kˣ) : K) * (z k : Kˣ)) i) *
            Q ^ (-(c v i / (4 * n + 1))) := by
    simp only [Q, sub_eq_add_neg, exp_add, ← exp_mul]
    have he : - (h * c v i) = (4 * n + 1) * h * -(c v i / (4 * n + 1)) := by field_simp
    rw [he]
    congr 1
    dsimp only [X, Z]
    rw [exp_log (normAbs_pos _ (hne x _)), exp_log (normAbs_pos _ (hne z _)),
      ← map_mul]
    congr 1
    exact Fin.cases (by simp) (fun _ ↦ by simp) i.val
  have hq : exp (-h / (2 * n)) = Q ^ (-(1 / (2 * n * (4 * n + 1)) : ℝ)) := by
    simp only [Q, ← exp_mul]
    congr 1
    field_simp
  rw [← hq]
  refine le_trans ?_ (exp_le_exp.mpr hsum)
  rw [exp_sum]
  refine le_of_eq (prod_congr rfl fun v _ ↦ ?_)
  let i₀ : Fin n := ⟨0, by omega⟩
  have : Nonempty {i // i ≠ j v} := ⟨⟨(j v).succAbove i₀, (j v).succAbove_ne i₀⟩⟩
  rw [Finite.map_iSup_of_monotone (fun i : {i // i ≠ j v} ↦ X i v + Z i v - h * c v i)
    exp_monotone]
  exact congrArg iSup (funext fun i ↦ (hval v i).symm)

end TauCeti.NumberField.SUnit
