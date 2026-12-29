/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.Sample.Basic
import TauCeti.LinearAlgebra.CoordTensor.ForcedValue
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic

/-!
# The raw cost of a price at an absolute value

Let `H` be a function of tensors over a field `A` on the finite sets of sites, for instance a local
price for the trivial absolute value at a width function `W`, and let `u` be an absolute value on
`A`. The *raw cost* of `H` at `u` (`TauCeti.rawCost`) is

`R(T) = H(T) + e_u(T)`, with the entry size `e_u(T) = log₂ max_x u(T_x)`.

If `A` is a number field and `u = |·|_v ^ e` for a finite place `v`, with the degree-normalised
absolute value `|·|_v` (`TauCeti.GlobalNumberFields.normAbs`), this is
`R(T) = H(T) + e · log₂ max_x |T_x|_v`, the most direct way to move `H` to the place `v`.

* If `H` is a flexible price for the trivial absolute value and `u` is nonarchimedean, then `R` is
  a flexible price for `u` (`TauCeti.isFlexiblePrice_rawCost`). For every `u`, `R ≤ H` on tensors
  whose entries have `u ≤ 1` (`TauCeti.rawCost_le`), as a sample of `H` (`TauCeti.IsSample`) must
  satisfy.
* A sample must also be a local price for `u` at the width of `H`, and this fails for `R` in
  general. If `H` is a local price for the trivial absolute value at the width `W` and `u` is
  nontrivial, then `R` is a local price for `u` at the width `W` exactly when `u` is nonarchimedean
  and `W` vanishes on every nonempty set (`TauCeti.isLocalPrice_rawCost_iff`). Indeed, for
  `W S > 0` and `0 < u(π) < 1`, the diagonal tensor `D_S(1, π)` has `H(D_S(1, π)) = W S` and entry
  size `0`, so `R(D_S(1, π)) = W S`. A local price for `u` at the width `W` gives it the smaller
  value `soft_(W S)(0, log₂ u(π)) = W S · log₂ (1 + u(π) ^ (1 / W S))`. If `W` vanishes on nonempty
  sets, then `H` vanishes on nonzero tensors and `R` is the entry size, a local price for
  nonarchimedean `u` at such widths.
* Hence, if `A` contains a number field `K` and `W S ≠ 0` for some nonempty `S`, the raw cost of a
  local price `H` for the trivial absolute value at the width `W` is not a sample of `H` at any
  finite place of `K` (`TauCeti.not_isSample_rawCost`).

## Main definitions

* `TauCeti.rawCost`: the raw cost `H + e_u` of a function of tensors at an absolute value.

## Main results

* `TauCeti.isFlexiblePrice_rawCost`: the raw cost at a nonarchimedean `u` of a flexible price for
  the trivial absolute value is a flexible price for `u`.
* `TauCeti.rawCost_le`: the raw cost lies below `H` on tensors whose entries have `u ≤ 1`.
* `TauCeti.rawCost_eq_entrySize`: the raw cost of a local price for the trivial absolute value is
  the entry size if the width vanishes on nonempty sets.
* `TauCeti.isLocalPrice_rawCost_iff`: for a nontrivial `u`, the raw cost of a local price for the
  trivial absolute value at the width `W` is a local price for `u` at the width `W` exactly when
  `u` is nonarchimedean and `W` vanishes on nonempty sets.
* `TauCeti.not_isSample_rawCost`: over a field containing a number field, the raw cost of a local
  price for the trivial absolute value at a width that is nonzero on some nonempty set is not a
  sample of that price at any finite place.

## References

* OpenAI, *Adelic comparison for tensors and Hodge filtrations*, December 11, 2026 edition, in the
  repository [openai/math](https://github.com/openai/math); not peer reviewed. The value of
  `diag(1, p^m)` at a finite place, in the paragraph after Theorem A.1, p. 7, is the value of a
  local price that the raw cost misses. That paper uses natural logarithms.
-/

public section

namespace TauCeti

open CoordTensor

variable {A X : Type*} [Field A]

/-- The raw cost `R(T) = H(T) + e_u(T)` of a function `H` of tensors at an absolute value `u`: the
value of `H` plus the entry size `e_u(T) = log₂ max_x u(T_x)`. -/
noncomputable def rawCost (H : (S : Finset X) → CoordTensor A S → WithBot ℝ)
    (u : AbsoluteValue A ℝ) (S : Finset X) (T : CoordTensor A S) : WithBot ℝ :=
  H S T + T.entrySize u

variable {H : (S : Finset X) → CoordTensor A S → WithBot ℝ} {u : AbsoluteValue A ℝ}
  {W : Finset X → ℝ}

/-- The defining formula of the raw cost. -/
theorem rawCost_apply (S : Finset X) (T : CoordTensor A S) :
    rawCost H u S T = H S T + T.entrySize u :=
  (rfl)

/-- The raw cost lies below `H` on tensors whose entries all have `u ≤ 1`. -/
theorem rawCost_le {S : Finset X} {T : CoordTensor A S} (hT : ∀ x, u (T.coeff x) ≤ 1) :
    rawCost H u S T ≤ H S T := by
  refine add_le_of_nonpos_right (entrySize_le_iff (T := T) (v := u).2 fun x _ => ?_)
  rw [WithBot.coe_le_zero]
  exact Real.logb_nonpos one_lt_two (u.nonneg _) (hT x)

variable [DecidableEq X]

/-- On a nonempty set `S` with `W S > 0`, a local price for a nonarchimedean absolute value `u` at
the width `W` gives the diagonal tensor `D_S(1, π)`, for `0 < u(π) < 1`, a value below `W S`. -/
private theorem apply_diagonal_one_pi_lt {F : (S : Finset X) → CoordTensor A S → WithBot ℝ}
    (hF : IsLocalPrice u W F) {S : Finset X} (hS : S.Nonempty) (hW : 0 < W S) {π : A}
    (hπ0 : π ≠ 0) (hπ1 : u π < 1) :
    F S (diagonal (fun _ => 2) ![1, π]) < ((W S : ℝ) : WithBot ℝ) := by
  classical
  have hc (j : Fin 2) : ![1, π] j ≠ 0 := by
    fin_cases j
    · exact one_ne_zero
    · exact hπ0
  rw [hF.apply_diagonal hS _ _ fun j _ _ => j.isLt,
    softMax_subtype (c := fun j : Fin 2 => ((Real.logb 2 (u (![1, π] j)) : ℝ) : WithBot ℝ))
      (fun j => ![1, π] j ≠ 0) fun j hj => absurd (hc j) hj,
    softMax_coe_of_pos hW, WithBot.coe_lt_coe, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, Real.logb_one, zero_div,
    Real.rpow_zero]
  -- The term of `π` is `2 ^ (log₂ u(π) / W S) < 1`, so the sum is below `2`.
  have hlt : (2 : ℝ) ^ (Real.logb 2 (u π) / W S) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (div_neg_of_neg_of_pos (Real.logb_neg one_lt_two (u.pos hπ0) hπ1) hW)
  calc W S * Real.logb 2 (1 + (2 : ℝ) ^ (Real.logb 2 (u π) / W S))
      < W S * Real.logb 2 2 := mul_lt_mul_of_pos_left
        (Real.logb_lt_logb one_lt_two (by positivity) (by linarith)) hW
    _ = W S := by rw [Real.logb_self_eq_one one_lt_two, mul_one]

variable [DecidableEq A]

/-- The raw cost at a nonarchimedean absolute value `u` of a flexible price for the trivial
absolute value is a flexible price for `u`. -/
theorem isFlexiblePrice_rawCost (hH : IsFlexiblePrice AbsoluteValue.trivial H)
    (hu : IsNonarchimedean u) : IsFlexiblePrice u (rawCost H u) :=
  hH.add_of_trivial (isFlexiblePrice_entrySize hu)

/-- If `W` vanishes on nonempty sets, the raw cost of a local price for the trivial absolute value
at the width `W` is the entry size: the local price vanishes on nonzero tensors. -/
theorem rawCost_eq_entrySize (hH : IsLocalPrice AbsoluteValue.trivial W H)
    (hW : ∀ S : Finset X, S.Nonempty → W S = 0) (S : Finset X) (T : CoordTensor A S) :
    rawCost H u S T = T.entrySize u := by
  rw [rawCost_apply]
  by_cases hT : T.coeff = 0
  · rw [(hH.eq_bot_iff S T).2 hT, WithBot.bot_add, entrySize_of_coeff_eq_zero hT]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [hH.apply_eq_zero_of_trivial_of_subsingleton hT, zero_add]
  · rw [hH.apply_eq_zero_of_trivial_of_width_eq_zero (hW S hS) hT, zero_add]

/-- **The raw cost is a local price only at widths vanishing on nonempty sets.** Let `H` be a local
price for the trivial absolute value at the width `W`, and `u` a nontrivial absolute value. The
raw cost `R = H + e_u` is a local price for `u` at the width `W` exactly when `u` is nonarchimedean
and `W` vanishes on every nonempty set. -/
theorem isLocalPrice_rawCost_iff (hH : IsLocalPrice AbsoluteValue.trivial W H)
    (hu : u.IsNontrivial) :
    IsLocalPrice u W (rawCost H u) ↔ IsNonarchimedean u ∧ ∀ S : Finset X, S.Nonempty → W S = 0 := by
  refine ⟨fun hR => ⟨hR.nonarchimedean, fun S hS => ?_⟩, fun ⟨hv, hW⟩ => ?_⟩
  · -- On `D_S(1, π)`, `H` takes the value `W S` and the entry size is at least `log₂ u(1) = 0`.
    by_contra hW0
    have hW : 0 < W S := (hH.width_nonneg S hS).lt_of_ne' hW0
    obtain ⟨π, hπ0, hπ1⟩ := hu.exists_abv_lt_one
    have : Nonempty S := hS.to_subtype
    let x₀ : ∀ s, Fin ((diagonal (fun _ : S => 2) ![1, π]).dim s) := fun _ => ⟨0, by simp⟩
    have hD : (diagonal (fun _ : S => 2) ![1, π]).coeff x₀ = 1 :=
      coeff_diagonal_of_forall_eq (j := 0) _ fun _ => rfl
    have hHD : H S (diagonal (fun _ => 2) ![1, π]) = ((W S : ℝ) : WithBot ℝ) := by
      rw [hH.apply_diagonal_of_trivial hS _ (Function.ne_iff.2 ⟨0, by simp⟩)
        fun j _ _ => j.isLt, Finset.filter_true_of_mem fun j _ => ?_, Finset.card_univ,
        Fintype.card_fin, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, mul_one]
      fin_cases j
      · exact one_ne_zero
      · exact hπ0
    have hle : ((W S : ℝ) : WithBot ℝ) ≤ rawCost H u S (diagonal (fun _ => 2) ![1, π]) := by
      rw [rawCost_apply, hHD]
      refine le_add_of_nonneg_right ((le_of_eq ?_).trans
        (logb_abv_coeff_le_entrySize (by rw [hD]; exact one_ne_zero)))
      rw [hD, map_one, Real.logb_one, WithBot.coe_zero]
    exact (hle.trans_lt (apply_diagonal_one_pi_lt hR hS hW hπ0 hπ1)).false
  · have hR : rawCost H u = fun _ T => T.entrySize u :=
      funext fun S => funext fun T => rawCost_eq_entrySize hH hW S T
    exact hR ▸ isLocalPrice_entrySize_iff.2 ⟨hv, hW⟩

section NumberField

open IsDedekindDomain NumberField GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- **The raw cost is not a sample.** Let `ι : K →+* A` be a ring homomorphism from a number field
`K`, let `H` be a local price for the trivial absolute value of `A` at a width `W` with `W S ≠ 0`
for some nonempty set `S` of sites, and let `v` be a finite place of `K`. For every exponent `e` and
every absolute value `u` on `A`, the raw cost `H + e_u` is not a sample of `H` at `v` and `e`. -/
theorem not_isSample_rawCost (ι : K →+* A) (hH : IsLocalPrice AbsoluteValue.trivial W H)
    {S : Finset X} (hS : S.Nonempty) (hW : W S ≠ 0) (v : HeightOneSpectrum (𝓞 K)) (e : ℝ)
    (u : AbsoluteValue A ℝ) : ¬ IsSample ι H W v e u (rawCost H u) := by
  intro h
  -- `u` is nontrivial: for `π ∈ K` with `0 < |π|_v < 1`, `u (ι π) = |π|_v ^ e ≠ 1`.
  obtain ⟨π, hπ0, hπ1⟩ := (v.isNontrivial_adicAbv (K := K)
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).exists_abv_lt_one
  -- `NumberField.HeightOneSpectrum.adicAbv K v` is defined as `v.adicAbv` at the base `N(v)`.
  have hπ1' : NumberField.HeightOneSpectrum.adicAbv K v π < 1 := hπ1
  have ha0 : 0 < normAbs (Sum.inl v) π := normAbs_pos _ hπ0
  have ha1 : normAbs (Sum.inl v) π < 1 := by
    rw [normAbs_inl]
    exact Real.rpow_lt_one (AbsoluteValue.nonneg _ _) hπ1'
      (one_div_pos.2 (Nat.cast_pos.2 Module.finrank_pos))
  have hu : u.IsNontrivial := by
    refine ⟨ι π, (map_ne_zero ι).2 hπ0, fun h1 => ?_⟩
    rw [h.map_apply] at h1
    rcases lt_trichotomy e 0 with he | rfl | he
    · exact (Real.one_lt_rpow_of_pos_of_lt_one_of_neg ha0 ha1 he).ne' h1
    · -- For `e = 0` no absolute value is `|·|_v ^ 0`, which is `1` at `0`.
      simpa using h.map_apply 0
    · exact (Real.rpow_lt_one ha0.le ha1 he).ne h1
  exact hW (((isLocalPrice_rawCost_iff hH hu).1 h.isLocalPrice).2 S hS)

end NumberField

end TauCeti
