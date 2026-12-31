/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Hypergeometric.Dictionary
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.AddCircle

/-!
# Admissible parameters and integer parameter vectors

Over a field with `q` elements, the finite hypergeometric sum of Beukers–Cohen–Mellit is indexed
by a pair of parameter multisets whose classes in `ℚ/ℤ` are killed by `q - 1`, and its terms are
powers of multiplicative characters with the integer exponents `(q - 1) αᵢ` and `(q - 1) βⱼ`
attached to the parameter classes `αᵢ` and `βⱼ`.  This file sets up both objects:

* `TauCeti.Hypergeometric.Parameters.Admissible`: `P.Admissible q` says `(q - 1) • x = 0` for
  every class `x` of the pair; for a cyclotomic datum this is divisibility of `q - 1` by the lcm
  of its indices (`CyclotomicData.admissible_iff_lcm_dvd`).
* `TauCeti.Hypergeometric.intParam`, `TauCeti.Hypergeometric.intParamZMod`: the integer
  parameter `⌊(q - 1) * rep x⌋` of a class and its residue modulo `q - 1`.  On admissible classes
  the floor is exact, `intCast_intParam_eq_mul_rep`, and the residue recovers the class through
  `ZMod.toRatAddCircle`, `toRatAddCircle_intParamZMod`.
* `TauCeti.Hypergeometric.Parameters.intParams`,
  `TauCeti.Hypergeometric.Parameters.intParamsZMod`: the integer parameter multisets of `P.α` and
  `P.β`, and their reductions modulo `q - 1`.  Reduction is injective on admissible classes
  (`intParamZMod_injOn`), so on admissible pairs it preserves disjointness and multiplicities.

## Main declarations

* `TauCeti.Hypergeometric.Parameters.Admissible`, with
  `TauCeti.Hypergeometric.Parameters.admissible_iff_denominator_dvd`,
  `TauCeti.Hypergeometric.Parameters.admissible_swap` and
  `TauCeti.Hypergeometric.CyclotomicData.admissible_iff_lcm_dvd`.
* `TauCeti.Hypergeometric.intParam`, `TauCeti.Hypergeometric.intParamZMod`, with
  `TauCeti.Hypergeometric.intParam_coe_of_mem`, `TauCeti.Hypergeometric.intParam_zero`,
  `TauCeti.Hypergeometric.intCast_intParam_eq_mul_rep`,
  `TauCeti.Hypergeometric.intParam_div_eq_rep`, `TauCeti.Hypergeometric.coe_intParam_div_eq`,
  `TauCeti.Hypergeometric.toRatAddCircle_intParamZMod`,
  `TauCeti.Hypergeometric.intParamZMod_injOn` and
  `TauCeti.Hypergeometric.intCast_eq_intParamZMod`.
* `TauCeti.Hypergeometric.Parameters.intParams`,
  `TauCeti.Hypergeometric.Parameters.intParamsZMod`, with their projections `intParams_fst`,
  `intParams_snd`, `intParamsZMod_fst`, `intParamsZMod_snd`, the swap laws `intParams_swap`,
  `intParamsZMod_swap`, the disjointness and multiplicity results `disjoint_intParamsZMod`,
  `count_intParamsZMod_fst`, `count_intParamsZMod_snd`, and the cardinality results
  `card_intParams_fst`, `card_intParams_snd`, `card_intParams_fst_eq_card_intParams_snd`.

## References

* F. Beukers, H. Cohen and A. Mellit, *Finite hypergeometric functions*, Pure Appl. Math. Q. 11
  (2015), no. 4, Definition 1.1.
-/

public section

namespace TauCeti.Hypergeometric

/-! ### Admissibility -/

namespace Parameters

variable (P : Parameters)

/-- `P` is admissible for `q` when `(q - 1)` kills every parameter class. -/
def Admissible (q : ℕ) : Prop :=
  ∀ x ∈ P.α + P.β, (q - 1) • x = 0

/-- Admissibility is divisibility of `q - 1` by the common denominator. -/
theorem admissible_iff_denominator_dvd (q : ℕ) :
    P.Admissible q ↔ P.denominator ∣ q - 1 :=
  (P.denominator_dvd_iff (n := q - 1)).symm

/-- Swapping the two sides of a parameter pair preserves admissibility. -/
@[simp]
theorem admissible_swap (q : ℕ) : P.swap.Admissible q ↔ P.Admissible q := by
  simp only [Admissible, swap_α, swap_β, add_comm]

end Parameters

namespace CyclotomicData

variable (D : CyclotomicData)

/-- For a cyclotomic datum, admissibility is divisibility of `q - 1` by the lcm of the
cyclotomic indices. -/
theorem admissible_iff_lcm_dvd (q : ℕ) :
    D.toParameters.Admissible q ↔ (D.A + D.B).lcm ∣ q - 1 := by
  rw [Parameters.admissible_iff_denominator_dvd, denominator_toParameters]

end CyclotomicData

/-! ### The integer parameter of a class -/

/-- The integer parameter `𝔮 * rep x` of a class, with the floor making it total.  In
applications `𝔮 = q - 1` is the order of the group of multiplicative characters of a field
with `q` elements. -/
noncomputable def intParam (𝔮 : ℕ) (x : AddCircle (1 : ℚ)) : ℤ :=
  ⌊(𝔮 : ℚ) * rep x⌋

/-- The reduction of the integer parameter modulo `𝔮`. -/
noncomputable def intParamZMod (𝔮 : ℕ) (x : AddCircle (1 : ℚ)) : ZMod 𝔮 :=
  (intParam 𝔮 x : ZMod 𝔮)

/-- The integer parameter is the floor of `𝔮` times the representative. -/
theorem intParam_apply (𝔮 : ℕ) (x : AddCircle (1 : ℚ)) :
    intParam 𝔮 x = ⌊(𝔮 : ℚ) * rep x⌋ := (rfl)

/-- The reduced integer parameter is the cast of the integer parameter. -/
theorem intParamZMod_apply (𝔮 : ℕ) (x : AddCircle (1 : ℚ)) :
    intParamZMod 𝔮 x = (intParam 𝔮 x : ZMod 𝔮) := (rfl)

/-- The integer parameter of the class of a rational in `(0, 1]` is the floor of `𝔮` times it. -/
theorem intParam_coe_of_mem (𝔮 : ℕ) {r : ℚ} (hr : r ∈ Set.Ioc (0 : ℚ) 1) :
    intParam 𝔮 (r : AddCircle (1 : ℚ)) = ⌊(𝔮 : ℚ) * r⌋ := by
  rw [intParam_apply, rep_coe_of_mem hr]

/-- The class of `0` is represented by `1`, so its integer parameter is `𝔮`. -/
@[simp]
theorem intParam_zero (𝔮 : ℕ) : intParam 𝔮 0 = 𝔮 := by
  rw [intParam_apply, rep_zero, mul_one, Int.floor_natCast]

/-- The class of `0` has reduced integer parameter `0`. -/
@[simp]
theorem intParamZMod_zero (𝔮 : ℕ) : intParamZMod 𝔮 0 = 0 := by
  rw [intParamZMod_apply, intParam_zero]
  simp

/-- On admissible classes the floor defining `intParam` is exact: `𝔮 * rep x` is an integer. -/
theorem intCast_intParam_eq_mul_rep {𝔮 : ℕ} {x : AddCircle (1 : ℚ)} (hx : 𝔮 • x = 0) :
    (intParam 𝔮 x : ℚ) = (𝔮 : ℚ) * rep x := by
  have hcoe : ((((𝔮 : ℚ) * rep x : ℚ) : AddCircle (1 : ℚ))) = 0 := by
    rw [show (𝔮 : ℚ) * rep x = (𝔮 • rep x : ℚ) by rw [nsmul_eq_mul]]
    rw [AddCircle.coe_nsmul, coe_rep, hx]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℚ))).mp hcoe
  have hk' : (k : ℚ) = (𝔮 : ℚ) * rep x := by simpa using hk
  have hfloor : intParam 𝔮 x = k := by
    dsimp [intParam]
    rw [← hk']
    simp
  rw [hfloor, hk']

/-- On admissible classes, dividing the integer parameter by `𝔮` recovers the representative. -/
theorem intParam_div_eq_rep {𝔮 : ℕ} (h𝔮 : 0 < 𝔮) {x : AddCircle (1 : ℚ)} (hx : 𝔮 • x = 0) :
    (intParam 𝔮 x : ℚ) / 𝔮 = rep x := by
  rw [intCast_intParam_eq_mul_rep hx, mul_div_cancel_left₀ _ (by exact_mod_cast h𝔮.ne')]

/-- On admissible classes, the class of `intParam 𝔮 x / 𝔮` is `x`. -/
theorem coe_intParam_div_eq {𝔮 : ℕ} (h𝔮 : 0 < 𝔮) {x : AddCircle (1 : ℚ)} (hx : 𝔮 • x = 0) :
    (((intParam 𝔮 x : ℚ) / 𝔮 : ℚ) : AddCircle (1 : ℚ)) = x := by
  rw [intParam_div_eq_rep h𝔮 hx, coe_rep]

/-- The reduction `intParamZMod 𝔮` is a section of `ZMod.toRatAddCircle` on classes killed by
`𝔮`. -/
theorem toRatAddCircle_intParamZMod {𝔮 : ℕ} (h𝔮 : 0 < 𝔮) {x : AddCircle (1 : ℚ)}
    (hx : 𝔮 • x = 0) :
    ZMod.toRatAddCircle 𝔮 (intParamZMod 𝔮 x) = x := by
  rw [intParamZMod_apply, ZMod.toRatAddCircle_intCast]
  exact coe_intParam_div_eq h𝔮 hx

/-- On the classes killed by `𝔮`, reduction modulo `𝔮` is injective. -/
theorem intParamZMod_injOn {𝔮 : ℕ} (h𝔮 : 0 < 𝔮) :
    Set.InjOn (intParamZMod 𝔮) {x : AddCircle (1 : ℚ) | 𝔮 • x = 0} := by
  intro x hx y hy h
  rw [← toRatAddCircle_intParamZMod h𝔮 hx, h, toRatAddCircle_intParamZMod h𝔮 hy]

/-- An integer lift of `𝔮 * r` reduces modulo `𝔮` to the integer parameter of the class of `r`;
in particular the reduced parameter does not depend on the chosen integer lift. -/
theorem intCast_eq_intParamZMod {𝔮 : ℕ} {r : ℚ} {n : ℤ} (hn : (n : ℚ) = 𝔮 * r) :
    (n : ZMod 𝔮) = intParamZMod 𝔮 (r : AddCircle (1 : ℚ)) := by
  set x : AddCircle (1 : ℚ) := (r : AddCircle (1 : ℚ))
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_coe_iff_exists_zsmul (p := (1 : ℚ))
    (a := r) (b := rep x)).mp (by rw [coe_rep])
  have hmQ : (m : ℚ) = r - rep x := by simpa using hm
  have hk : ((n - (𝔮 : ℤ) * m : ℤ) : ℚ) = (𝔮 : ℚ) * rep x := by
    push_cast
    rw [hn]
    have : r = rep x + (m : ℚ) := by linarith
    rw [this]
    ring
  have hfloor : intParam 𝔮 x = n - (𝔮 : ℤ) * m := by
    rw [intParam_apply, ← hk, Int.floor_intCast]
  rw [intParamZMod_apply, hfloor]
  push_cast
  simp

/-! ### Integer parameter vectors -/

namespace Parameters

variable (P : Parameters)

/-- The pair of integer parameter multisets of a parameter pair: the integer parameters
`intParam 𝔮 x` for `x ∈ P.α` and for `x ∈ P.β`. -/
noncomputable def intParams (𝔮 : ℕ) : Multiset ℤ × Multiset ℤ :=
  (P.α.map (intParam 𝔮), P.β.map (intParam 𝔮))

/-- The pair of integer parameter multisets reduced modulo `𝔮`: the image of `P.intParams 𝔮`
under the cast `ℤ → ZMod 𝔮`. -/
noncomputable def intParamsZMod (𝔮 : ℕ) :
    Multiset (ZMod 𝔮) × Multiset (ZMod 𝔮) :=
  ((P.intParams 𝔮).1.map (Int.cast : ℤ → ZMod 𝔮),
    (P.intParams 𝔮).2.map (Int.cast : ℤ → ZMod 𝔮))

/-- The first integer parameter multiset is the image of `P.α` under `intParam`. -/
@[simp]
theorem intParams_fst (𝔮 : ℕ) : (P.intParams 𝔮).1 = P.α.map (intParam 𝔮) := (rfl)

/-- The second integer parameter multiset is the image of `P.β` under `intParam`. -/
@[simp]
theorem intParams_snd (𝔮 : ℕ) : (P.intParams 𝔮).2 = P.β.map (intParam 𝔮) := (rfl)

/-- The cast of the integer parameter multiset of `α` is the class reduction of `P.α`. -/
@[simp]
theorem intParamsZMod_fst (𝔮 : ℕ) :
    (P.intParamsZMod 𝔮).1 = P.α.map (intParamZMod 𝔮) := by
  simp [intParamsZMod, intParams, intParamZMod_apply, Multiset.map_map]

/-- The cast of the integer parameter multiset of `β` is the class reduction of `P.β`. -/
@[simp]
theorem intParamsZMod_snd (𝔮 : ℕ) :
    (P.intParamsZMod 𝔮).2 = P.β.map (intParamZMod 𝔮) := by
  simp [intParamsZMod, intParams, intParamZMod_apply, Multiset.map_map]

/-- Swapping `P` swaps its integer parameter multisets. -/
@[simp]
theorem intParams_swap (𝔮 : ℕ) :
    P.swap.intParams 𝔮 = (P.intParams 𝔮).swap := by
  ext <;> simp [intParams]

/-- Swapping `P` swaps its reduced integer parameter multisets. -/
@[simp]
theorem intParamsZMod_swap (𝔮 : ℕ) :
    P.swap.intParamsZMod 𝔮 = (P.intParamsZMod 𝔮).swap := by
  ext <;> simp [intParamsZMod, intParams]

/-- The reduced integer parameter multisets of an admissible pair are disjoint. -/
theorem disjoint_intParamsZMod {q : ℕ} (hq : 2 ≤ q) (hP : P.Admissible q) :
    Disjoint (P.intParamsZMod (q - 1)).1 (P.intParamsZMod (q - 1)).2 := by
  rw [intParamsZMod_fst, intParamsZMod_snd]
  refine Multiset.disjoint_map_map.2 fun a ha b hb h ↦ ?_
  exact Multiset.disjoint_iff_ne.1 P.disjoint a ha b hb
    (intParamZMod_injOn (by omega) (hP a (Multiset.mem_add.2 (.inl ha)))
      (hP b (Multiset.mem_add.2 (.inr hb))) h)

/-- For an admissible pair, the reduced parameter multiset of `α` has the same multiplicities as
`α`: the count of `intParamZMod (q - 1) x` is the count of `x`. -/
theorem count_intParamsZMod_fst {q : ℕ} (hq : 2 ≤ q) (hP : P.Admissible q)
    {x : AddCircle (1 : ℚ)} (hx : x ∈ P.α) :
    (P.intParamsZMod (q - 1)).1.count (intParamZMod (q - 1) x) = P.α.count x := by
  rw [intParamsZMod_fst]
  refine Multiset.count_map_eq_count (intParamZMod (q - 1)) P.α ?_ x hx
  intro a ha b hb h
  exact intParamZMod_injOn (by omega) (hP a (Multiset.mem_add.2 (.inl ha)))
    (hP b (Multiset.mem_add.2 (.inl hb))) h

/-- For an admissible pair, the reduced parameter multiset of `β` has the same multiplicities as
`β`: the count of `intParamZMod (q - 1) x` is the count of `x`. -/
theorem count_intParamsZMod_snd {q : ℕ} (hq : 2 ≤ q) (hP : P.Admissible q)
    {x : AddCircle (1 : ℚ)} (hx : x ∈ P.β) :
    (P.intParamsZMod (q - 1)).2.count (intParamZMod (q - 1) x) = P.β.count x := by
  rw [intParamsZMod_snd]
  refine Multiset.count_map_eq_count (intParamZMod (q - 1)) P.β ?_ x hx
  intro a ha b hb h
  exact intParamZMod_injOn (by omega) (hP a (Multiset.mem_add.2 (.inr ha)))
    (hP b (Multiset.mem_add.2 (.inr hb))) h

/-- The first integer parameter multiset has the same cardinality as `P.α`. -/
theorem card_intParams_fst (𝔮 : ℕ) : (P.intParams 𝔮).1.card = P.α.card := by
  simp

/-- The second integer parameter multiset has the same cardinality as `P.β`. -/
theorem card_intParams_snd (𝔮 : ℕ) : (P.intParams 𝔮).2.card = P.β.card := by
  simp

/-- The two integer parameter multisets of a parameter pair have the same cardinality. -/
theorem card_intParams_fst_eq_card_intParams_snd (𝔮 : ℕ) :
    (P.intParams 𝔮).1.card = (P.intParams 𝔮).2.card := by
  rw [card_intParams_fst, card_intParams_snd, P.card_eq]

end Parameters

/-! ### Examples

The labels `A2.2_B1.1`, `A2.2_B4` and `A3_B1.1` are LMFDB labels: the digits after `A` and `B`
list the indices of `A` and `B`, separated by `_`. -/

/-- The datum `A2.2_B1.1`, with `A = {2, 2}` and `B = {1, 1}`. -/
private def A22B11 : CyclotomicData where
  A := {2, 2}
  B := {1, 1}
  pos := by decide
  disjoint := by simp [Multiset.disjoint_left]
  totient_sum_eq := by decide

/-- The datum `A2.2_B4`, with `A = {2, 2}` and `B = {4}`. -/
private def A22B4 : CyclotomicData where
  A := {2, 2}
  B := {4}
  pos := by decide
  disjoint := by simp [Multiset.disjoint_left]
  totient_sum_eq := by decide

/-- The datum `A3_B1.1`, with `A = {3}` and `B = {1, 1}`. -/
private def A3B11 : CyclotomicData where
  A := {3}
  B := {1, 1}
  pos := by decide
  disjoint := by simp [Multiset.disjoint_left]
  totient_sum_eq := by decide

private theorem primitiveClasses_two :
    primitiveClasses ({2} : Multiset ℕ) = {((1 / 2 : ℚ) : AddCircle (1 : ℚ))} := by
  rw [primitiveClasses_singleton]
  have h : ((Finset.Icc 1 2).filter (Nat.Coprime 2)).val = [1] := by decide
  rw [h]
  norm_num

private theorem primitiveClasses_four :
    primitiveClasses ({4} : Multiset ℕ) =
      {((1 / 4 : ℚ) : AddCircle (1 : ℚ)), ((3 / 4 : ℚ) : AddCircle (1 : ℚ))} := by
  rw [primitiveClasses_singleton]
  have h : ((Finset.Icc 1 4).filter (Nat.Coprime 4)).val = [1, 3] := by decide
  rw [h, ← Multiset.cons_coe, ← Multiset.coe_singleton]
  norm_num

private theorem primitiveClasses_three :
    primitiveClasses ({3} : Multiset ℕ) =
      {((1 / 3 : ℚ) : AddCircle (1 : ℚ)), ((2 / 3 : ℚ) : AddCircle (1 : ℚ))} := by
  rw [primitiveClasses_singleton]
  have h : ((Finset.Icc 1 3).filter (Nat.Coprime 3)).val = [1, 2] := by decide
  rw [h, ← Multiset.cons_coe, ← Multiset.coe_singleton]
  norm_num

private theorem primitiveClasses_one :
    primitiveClasses ({1} : Multiset ℕ) = {(0 : AddCircle (1 : ℚ))} := by
  rw [primitiveClasses_singleton]
  have h : ((Finset.Icc 1 1).filter (Nat.Coprime 1)).val = [1] := by decide
  rw [h]
  norm_num

@[simp] private theorem intParam_four_half :
    intParam 4 ((2⁻¹ : ℚ) : AddCircle (1 : ℚ)) = 2 := by
  rw [intParam_coe_of_mem _ ⟨by norm_num, by norm_num⟩]
  norm_num

@[simp] private theorem intParam_four_quarter :
    intParam 4 ((4⁻¹ : ℚ) : AddCircle (1 : ℚ)) = 1 := by
  rw [intParam_coe_of_mem _ ⟨by norm_num, by norm_num⟩]
  norm_num

@[simp] private theorem intParam_four_three_quarters :
    intParam 4 ((3 / 4 : ℚ) : AddCircle (1 : ℚ)) = 3 := by
  rw [intParam_coe_of_mem _ ⟨by norm_num, by norm_num⟩]
  norm_num

@[simp] private theorem intParam_six_third :
    intParam 6 ((3⁻¹ : ℚ) : AddCircle (1 : ℚ)) = 2 := by
  rw [intParam_coe_of_mem _ ⟨by norm_num, by norm_num⟩]
  norm_num

@[simp] private theorem intParam_six_two_thirds :
    intParam 6 ((2 / 3 : ℚ) : AddCircle (1 : ℚ)) = 4 := by
  rw [intParam_coe_of_mem _ ⟨by norm_num, by norm_num⟩]
  norm_num

example : A22B11.toParameters.Admissible 5 := by
  rw [CyclotomicData.admissible_iff_lcm_dvd]
  decide

example : A22B4.toParameters.Admissible 5 := by
  rw [CyclotomicData.admissible_iff_lcm_dvd]
  decide

example : ¬ A22B4.toParameters.Admissible 3 := by
  rw [CyclotomicData.admissible_iff_lcm_dvd]
  decide

example : A3B11.toParameters.Admissible 7 := by
  rw [CyclotomicData.admissible_iff_lcm_dvd]
  decide

example : ¬ A3B11.toParameters.Admissible 5 := by
  rw [CyclotomicData.admissible_iff_lcm_dvd]
  decide

example : intParam 4 (0 : AddCircle (1 : ℚ)) = 4 := by simp

private theorem A22B11_intParams :
    A22B11.toParameters.intParams 4 = ({2, 2}, {4, 4}) := by
  simp [Parameters.intParams, A22B11, primitiveClasses_cons, primitiveClasses_two,
    primitiveClasses_one]

private theorem A22B4_intParams :
    A22B4.toParameters.intParams 4 = ({2, 2}, {1, 3}) := by
  simp [Parameters.intParams, A22B4, primitiveClasses_cons, primitiveClasses_two,
    primitiveClasses_four]

private theorem A3B11_intParams :
    A3B11.toParameters.intParams 6 = ({2, 4}, {6, 6}) := by
  simp [Parameters.intParams, A3B11, primitiveClasses_cons, primitiveClasses_three,
    primitiveClasses_one]

example : A22B11.toParameters.intParamsZMod 4 = ({2, 2}, {0, 0}) := by
  rw [Parameters.intParamsZMod, A22B11_intParams]
  have h4 : (4 : ZMod 4) = 0 := by decide
  simp [h4]

example : A22B4.toParameters.intParamsZMod 4 = ({2, 2}, {1, 3}) := by
  rw [Parameters.intParamsZMod, A22B4_intParams]
  simp

example : A3B11.toParameters.intParamsZMod 6 = ({2, 4}, {0, 0}) := by
  rw [Parameters.intParamsZMod, A3B11_intParams]
  have h6 : (6 : ZMod 6) = 0 := by decide
  simp [h6]

end TauCeti.Hypergeometric
