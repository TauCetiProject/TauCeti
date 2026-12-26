/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.FlexiblePrice
public import TauCeti.NumberTheory.Height.Arakelov.Arch

/-!
# The archimedean obstruction and the height inequality

Let `K` be a number field, `X` a set of sites and `H` a function of the tensors over `K` placed
at the sites of `X`, for instance a flexible price for the trivial absolute value of `K`
(`TauCeti.IsFlexiblePrice`). A tensor on a finite set `S ⊆ X` of sites is a coordinate tensor
`T : CoordTensor K S`, and its `k`-th power is the Kronecker power `npowRec k T`. At an infinite
place `w`, `‖·‖_w` is the Euclidean norm `NumberField.InfinitePlace.archNorm`, and
`arch T = ∑_w n_w log₂ ‖T‖_w` is `TauCeti.arch`; at a finite place `v`, `|·|_v` is the
degree-normalized absolute value `TauCeti.GlobalNumberFields.normAbs`. These two predicates limit
how closely the powers of a tensor `T` can be approximated by cheaper tensors, that is tensors `Z`
with `H(Z) ≤ k (H(T) - γ)` for a fixed rate `γ > 0`:

* `TauCeti.HasArchObstruction H S T α γ`: it is not the case that every power `T^⊗k` is `E + Z`
  with `‖E‖_w ≤ 2^(-α k)` at every infinite place `w` and `H(Z) ≤ k (H(T) - γ)`. So the
  obstruction holds as soon as one power has no such decomposition.
* `TauCeti.HeightInequality H S T c`: for every finite set `s` of finite places, all reals `β_v`
  and every `δ > 0`, if for infinitely many `k` and every `v ∈ s` some `Z_v` has
  `H(Z_v) ≤ k (H(T) - δ)` and `|(T^⊗k - Z_v)_x|_v ≤ 2^(k β_v)` at every entry `x`, then
  `∑_(v ∈ s) β_v + arch T ≥ c`. The height inequality proper is the bound `c = 0`.

For a flexible price `H` for the trivial absolute value, every nonzero tensor has `H ≥ 0`
(`TauCeti.IsFlexiblePrice.nonneg_of_trivial`). So at a tensor `T` with `H(T) = 0` the only cheaper
tensor is `0`, and both predicates reduce to the arithmetic of the entries of `T`. At a nonzero
tensor `T` with entries in the ring of integers and `H(T) = 0`:

* no power `T^⊗k` with `k ≥ 1` is within `2^(-α k)` of a cheaper tensor at every infinite place,
  for any rates `α, γ > 0`, because a nonzero algebraic integer is not small at every infinite
  place (`TauCeti.IsFlexiblePrice.not_exists_coeff_npowRec_eq_add_of_apply_eq_zero`); in
  particular `H` has the archimedean obstruction at `T` at all rates;
* `H` satisfies the height inequality at `T`, by the bound of the logarithmic Euclidean height in
  terms of `arch` and the finite places where `T` is not integral
  (`TauCeti.logb_height2_le_arch_add_sum`).

A flexible price for the trivial absolute value vanishes on nonzero tensors with all legs at one
site (`TauCeti.IsFlexiblePrice.apply_eq_zero_of_trivial_of_subsingleton`), which gives the case of
one site: there `H` has the archimedean obstruction at all rates and satisfies the height
inequality at every nonzero integral tensor, and no power `T^⊗k` with `k ≥ 1` decomposes as above.

## Main definitions

* `TauCeti.HasArchObstruction`: the archimedean obstruction at a tensor at rates `(α, γ)`.
* `TauCeti.HeightInequality`: the height inequality at a tensor with a bound `c`.

## Main results

* `TauCeti.hasArchObstruction_of_not_exists`: the obstruction holds as soon as one power has no
  decomposition.
* `TauCeti.HeightInequality.mono`: a height inequality with a bound `c` gives every smaller bound.
* `TauCeti.IsFlexiblePrice.not_exists_coeff_npowRec_eq_add_of_apply_eq_zero`: at a nonzero
  integral tensor of price `0`, no power `T^⊗k` with `k ≥ 1` is `E + Z` with `E` small at every
  infinite place and `Z` cheaper.
* `TauCeti.IsFlexiblePrice.hasArchObstruction_of_apply_eq_zero`,
  `TauCeti.IsFlexiblePrice.heightInequality_of_apply_eq_zero`: the archimedean obstruction and the
  height inequality at a nonzero integral tensor of price `0`.
* `TauCeti.IsFlexiblePrice.hasArchObstruction_of_subsingleton`,
  `TauCeti.IsFlexiblePrice.heightInequality_of_subsingleton`: the case of a tensor with all legs
  at one site.
-/

public section

namespace TauCeti

open CoordTensor NumberField Filter Real
open IsDedekindDomain (HeightOneSpectrum)
open GlobalNumberFields (normAbs normAbs_pos normAbs_inl_le_one_of_isIntegral)

variable {K X : Type*} [Field K] [DecidableEq X]

section Predicates

/-- `H` has the archimedean obstruction at the tensor `T` at rates `(α, γ)` when it is not the
case that every power `T^⊗k` is `E + Z` with `‖E‖_w ≤ 2^(-α k)` at every infinite place `w` and
`H(Z) ≤ k (H(T) - γ)`. So it holds as soon as one power `T^⊗k` has no such decomposition. -/
def HasArchObstruction (H : (S : Finset X) → CoordTensor K S → WithBot ℝ) (S : Finset X)
    (T : CoordTensor K S) (α γ : ℝ) : Prop :=
  ¬ ∀ k : ℕ, ∃ E Z : (∀ s, Fin ((npowRec k T).dim s)) → K,
    (npowRec k T).coeff = E + Z ∧ (∀ w : InfinitePlace K, w.archNorm E ≤ (2 : ℝ) ^ (-(α * k))) ∧
      H S ⟨_, Z⟩ + ((k * γ : ℝ) : WithBot ℝ) ≤ k • H S T

/-- The archimedean obstruction at rates `(α, γ)` holds as soon as one power `T^⊗k` is not
`E + Z` with `‖E‖_w ≤ 2^(-α k)` at every infinite place `w` and `H(Z) ≤ k (H(T) - γ)`. -/
theorem hasArchObstruction_of_not_exists {H : (S : Finset X) → CoordTensor K S → WithBot ℝ}
    {S : Finset X} {T : CoordTensor K S} {α γ : ℝ} (k : ℕ)
    (h : ¬ ∃ E Z : (∀ s, Fin ((npowRec k T).dim s)) → K,
      (npowRec k T).coeff = E + Z ∧
        (∀ w : InfinitePlace K, w.archNorm E ≤ (2 : ℝ) ^ (-(α * k))) ∧
        H S ⟨_, Z⟩ + ((k * γ : ℝ) : WithBot ℝ) ≤ k • H S T) :
    HasArchObstruction H S T α γ := by
  rw [HasArchObstruction]
  exact fun h' => h (h' k)

variable [NumberField K]

/-- `H` satisfies the height inequality at the tensor `T` with the bound `c` when, for every
finite set `s` of finite places, all reals `β_v` and every `δ > 0`, the following holds: if for
infinitely many `k` and every `v ∈ s` some `Z_v` has `H(Z_v) ≤ k (H(T) - δ)` and
`|(T^⊗k - Z_v)_x|_v ≤ 2^(k β_v)` at every entry `x`, then `∑_(v ∈ s) β_v + arch T ≥ c`. Here
`|·|_v` is the degree-normalized absolute value `TauCeti.GlobalNumberFields.normAbs`. The height
inequality proper is the bound `c = 0`. -/
def HeightInequality (H : (S : Finset X) → CoordTensor K S → WithBot ℝ) (S : Finset X)
    (T : CoordTensor K S) (c : ℝ) : Prop :=
  ∀ (s : Finset (HeightOneSpectrum (𝓞 K))) (β : HeightOneSpectrum (𝓞 K) → ℝ) (δ : ℝ), 0 < δ →
    (∃ᶠ k in atTop, ∀ v ∈ s, ∃ Z : (∀ s, Fin ((npowRec k T).dim s)) → K,
      H S ⟨_, Z⟩ + ((k * δ : ℝ) : WithBot ℝ) ≤ k • H S T ∧
        ∀ x, normAbs (.inl v) ((npowRec k T).coeff x - Z x) ≤ (2 : ℝ) ^ (k * β v)) →
    c ≤ ∑ v ∈ s, β v + arch T.coeff

/-- A height inequality with the bound `c` gives the height inequality with every bound
`c' ≤ c`. -/
theorem HeightInequality.mono {H : (S : Finset X) → CoordTensor K S → WithBot ℝ} {S : Finset X}
    {T : CoordTensor K S} {c c' : ℝ} (h : HeightInequality H S T c) (hc : c' ≤ c) :
    HeightInequality H S T c' :=
  fun s β δ hδ hk => hc.trans (h s β δ hδ hk)

end Predicates

namespace IsFlexiblePrice

variable [DecidableEq K] {H : (S : Finset X) → CoordTensor K S → WithBot ℝ}
  {S : Finset X} {T : CoordTensor K S}

/-- For a flexible price `H` for the trivial absolute value with `H(T) = 0`, a tensor `Z` with
`H(Z) + c ≤ k H(T)` for some `c > 0` is zero: every nonzero tensor has `H ≥ 0`. -/
private theorem coeff_eq_zero_of_add_le_nsmul
    (hH : IsFlexiblePrice (AbsoluteValue.trivial : AbsoluteValue K ℝ) H) (hHT : H S T = 0)
    {k : ℕ} {Z : CoordTensor K S} {c : ℝ} (hc : 0 < c)
    (h : H S Z + (c : WithBot ℝ) ≤ k • H S T) : Z.coeff = 0 := by
  by_contra hZ
  rw [hHT, nsmul_zero] at h
  have h0 : ((0 + c : ℝ) : WithBot ℝ) ≤ 0 :=
    (WithBot.coe_add 0 c).trans_le ((add_le_add (hH.nonneg_of_trivial hZ) le_rfl).trans h)
  exact hc.not_ge (by simpa using h0)

variable [NumberField K]

/-- Let `H` be a flexible price for the trivial absolute value of a number field and `T` a tensor
with entries in the ring of integers and `H(T) = 0`. For rates `α, γ > 0` and `k ≥ 1`, the power
`T^⊗k` is not `E + Z` with `‖E‖_w ≤ 2^(-α k)` at every infinite place `w` and
`H(Z) ≤ k (H(T) - γ)`. Indeed `Z` would be `0`, and a nonzero entry `T_x` would have
`|T_x|_w ≤ 2^(-α)` at every infinite place, against `arch` of a nonzero algebraic integer being
nonnegative. -/
theorem not_exists_coeff_npowRec_eq_add_of_apply_eq_zero
    (hH : IsFlexiblePrice (AbsoluteValue.trivial : AbsoluteValue K ℝ) H)
    (hTi : ∀ x, IsIntegral ℤ (T.coeff x)) (hHT : H S T = 0) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ E Z : (∀ s, Fin ((npowRec k T).dim s)) → K,
      (npowRec k T).coeff = E + Z ∧
        (∀ w : InfinitePlace K, w.archNorm E ≤ (2 : ℝ) ^ (-(α * k))) ∧
        H S ⟨_, Z⟩ + ((k * γ : ℝ) : WithBot ℝ) ≤ k • H S T := by
  rintro ⟨E, Z, hEZ, hE, hZ⟩
  have hZ0 : Z = 0 := hH.coeff_eq_zero_of_add_le_nsmul hHT (by positivity) hZ
  rw [hZ0, add_zero] at hEZ
  have hT : T.coeff ≠ 0 := fun h => by simp [(hH.eq_bot_iff S T).mpr h] at hHT
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hT
  obtain ⟨y, hy⟩ := exists_coeff_npowRec_eq_pow T k x
  -- At every infinite place, the entry `T_x` has `|T_x|_w ≤ 2^(-α)`.
  have hw (w : InfinitePlace K) : logb 2 (w (T.coeff x)) ≤ -α := by
    rw [logb_le_iff_le_rpow one_lt_two (w.pos_iff.mpr hx)]
    refine le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity) ?_
    rw [← map_pow, ← hy, hEZ, ← rpow_mul_natCast zero_le_two]
    exact (w.apply_le_archNorm E y).trans ((hE w).trans_eq (by rw [neg_mul]))
  -- So `arch` of the one-entry family `T_x` is at most `-α < 0`.
  have harch : arch (fun _ : Unit => T.coeff x) ≤ -α := by
    have hd : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
    simp_rw [arch_def, InfinitePlace.archNorm_def, Finset.univ_unique, Finset.sum_singleton,
      sqrt_sq (apply_nonneg _ _)]
    calc ∑ w : InfinitePlace K, (w.mult : ℝ) / Module.finrank ℚ K * logb 2 (w (T.coeff x))
        ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) / Module.finrank ℚ K * -α :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hw w) (by positivity)
      _ = -α := by
          rw [← Finset.sum_mul, ← Finset.sum_div, ← Nat.cast_sum, InfinitePlace.sum_mult_eq,
            div_self hd.ne', one_mul]
  linarith [arch_nonneg fun _ : Unit => hTi x]

/-- A flexible price `H` for the trivial absolute value of a number field has the archimedean
obstruction at rates `α, γ > 0` at every tensor with entries in the ring of integers and
`H(T) = 0`: already the first power `T` has no decomposition `E + Z` with `E` small and `Z`
cheaper (`TauCeti.IsFlexiblePrice.not_exists_coeff_npowRec_eq_add_of_apply_eq_zero`). -/
theorem hasArchObstruction_of_apply_eq_zero
    (hH : IsFlexiblePrice (AbsoluteValue.trivial : AbsoluteValue K ℝ) H)
    (hTi : ∀ x, IsIntegral ℤ (T.coeff x)) (hHT : H S T = 0) {α γ : ℝ} (hα : 0 < α)
    (hγ : 0 < γ) : HasArchObstruction H S T α γ :=
  hasArchObstruction_of_not_exists 1
    (hH.not_exists_coeff_npowRec_eq_add_of_apply_eq_zero hTi hHT hα hγ le_rfl)

/-- A flexible price `H` for the trivial absolute value of a number field satisfies the height
inequality at every tensor `T` with entries in the ring of integers and `H(T) = 0`. The cheaper
tensors `Z_v` are `0`, so the hypothesis bounds every entry, `|T_x|_v ≤ 2^(β_v)` at each `v ∈ s`,
and the bound `0 ≤ log₂ height2 T ≤ arch T + ∑_(v ∈ s) log₂ max_x |T_x|_v` concludes. -/
theorem heightInequality_of_apply_eq_zero
    (hH : IsFlexiblePrice (AbsoluteValue.trivial : AbsoluteValue K ℝ) H)
    (hTi : ∀ x, IsIntegral ℤ (T.coeff x)) (hHT : H S T = 0) : HeightInequality H S T 0 := by
  intro s β δ hδ h
  obtain ⟨k, hks, hk⟩ := (h.and_eventually (eventually_ge_atTop 1)).exists
  have hT : T.coeff ≠ 0 := fun h => by simp [(hH.eq_bot_iff S T).mpr h] at hHT
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hT
  have : Nonempty (∀ p, Fin (T.dim p)) := ⟨x₀⟩
  have hβ (v) (hv : v ∈ s) : logb 2 (⨆ x, normAbs (.inl v) (T.coeff x)) ≤ β v := by
    obtain ⟨Z, hZ, hZx⟩ := hks v hv
    have hZ0 : Z = 0 := hH.coeff_eq_zero_of_add_le_nsmul hHT (by positivity) hZ
    have hpos : 0 < ⨆ x, normAbs (.inl v) (T.coeff x) := (normAbs_pos _ hx₀).trans_le
      (le_ciSup (f := fun x => normAbs (.inl v) (T.coeff x)) (Set.finite_range _).bddAbove x₀)
    rw [logb_le_iff_le_rpow one_lt_two hpos]
    refine ciSup_le fun x => le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity) ?_
    obtain ⟨y, hy⟩ := exists_coeff_npowRec_eq_pow T k x
    have := hZx y
    rwa [hZ0, Pi.zero_apply, sub_zero, hy, map_pow, mul_comm, rpow_mul_natCast zero_le_two]
      at this
  have h0 := logb_nonneg one_lt_two (one_le_height2_of_ne_zero hT)
  have h1 := logb_height2_le_arch_add_sum (S := s) fun v _ x =>
    normAbs_inl_le_one_of_isIntegral v (hTi x)
  linarith [Finset.sum_le_sum hβ]

/-- A flexible price `H` for the trivial absolute value of a number field has the archimedean
obstruction at rates `α, γ > 0` at every nonzero tensor with all legs at one site and entries in
the ring of integers. With
`TauCeti.IsFlexiblePrice.not_exists_coeff_npowRec_eq_add_of_apply_eq_zero`, no power `T^⊗k` with
`k ≥ 1` has a decomposition `E + Z` with `E` small and `Z` cheaper. -/
theorem hasArchObstruction_of_subsingleton
    (hH : IsFlexiblePrice (AbsoluteValue.trivial : AbsoluteValue K ℝ) H) [Subsingleton S]
    (hTi : ∀ x, IsIntegral ℤ (T.coeff x)) (hT : T.coeff ≠ 0) {α γ : ℝ} (hα : 0 < α)
    (hγ : 0 < γ) : HasArchObstruction H S T α γ :=
  hH.hasArchObstruction_of_apply_eq_zero hTi (hH.apply_eq_zero_of_trivial_of_subsingleton hT) hα hγ

/-- A flexible price `H` for the trivial absolute value of a number field satisfies the height
inequality at every nonzero tensor with all legs at one site and entries in the ring of
integers. -/
theorem heightInequality_of_subsingleton
    (hH : IsFlexiblePrice (AbsoluteValue.trivial : AbsoluteValue K ℝ) H) [Subsingleton S]
    (hTi : ∀ x, IsIntegral ℤ (T.coeff x)) (hT : T.coeff ≠ 0) : HeightInequality H S T 0 :=
  hH.heightInequality_of_apply_eq_zero hTi (hH.apply_eq_zero_of_trivial_of_subsingleton hT)

end IsFlexiblePrice

end TauCeti
