/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PPartition.ComajPolynomial
public import TauCeti.Combinatorics.Enumerative.PPartition.OrderPolynomial
public import TauCeti.Order.Grade.ChainCondition

import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.Order.Grade.HeightShift

/-!
# Chain conditions on a poset and its natural labellings

Let `P` be a finite poset with `p` elements and `γ` a natural labelling of `P`, one that is
injective and monotone. The `(P, γ)`-partitions are then the monotone maps, and those for the
reversed order of the labels are the strictly monotone maps. Adding the height turns the former into
the latter (`TauCeti.addHeight`), and it reaches all of them exactly when `P` satisfies a chain
condition. Reciprocity relates the polynomials that count the two kinds of maps, so the chain
conditions become symmetries of these polynomials.

* The comajor index polynomial `W_P = ∑_w q^(comaj(γ ∘ w))` is monic of degree `C(p, 2) - δ(P)`,
  where `δ(P)` is the sum of the heights of the elements. It is palindromic exactly when `P`
  satisfies the δ-chain condition: all principal lower sets are uniformly graded.
* Let `ℓ` be the length of `P`. The order polynomial `Ω_P` vanishes at `-1, …, -ℓ`. Its value at
  `-ℓ - 1` is `(-1)^p` exactly when `P` satisfies the λ-chain condition: every element lies on a
  chain of `ℓ + 1` elements. The symmetry `Ω_P(-ℓ - x) = (-1)^p Ω_P(x)` holds exactly when `P` is
  uniformly graded: all maximal chains have the same number of elements.

## Main results

* `Monotone.monic_pPartitionComajPolynomial`, `Monotone.natDegree_pPartitionComajPolynomial`.
* `Monotone.deltaChainCondition_iff_pPartitionGenFun`,
  `Monotone.deltaChainCondition_iff_reflect_pPartitionComajPolynomial`: the δ-chain condition as an
  identity of generating functions, and as the symmetry of the comajor index polynomial.
* `Monotone.eval_neg_natCast_orderPolynomial_eq_zero`: the negative zeros of the order polynomial.
* `Monotone.lambdaChainCondition_iff_eval_orderPolynomial`: the λ-chain condition as a value of the
  order polynomial.
* `Monotone.tfae_isUniformlyGraded`: uniformly graded posets and the symmetry of the order
  polynomial.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.15.4: Corollary 3.15.13,
  Theorem 3.15.16 and Corollary 3.15.18.
* R. P. Stanley, *Ordered structures and partitions*, Memoirs of the AMS 119 (1972), §§18–19.
-/

public section

namespace TauCeti

open Finset Polynomial _root_.Order
open Function (Injective Surjective)

variable {P L : Type*} [PartialOrder P] [Fintype P]

section ComajPolynomial

open Classical in
/-- Adding the height maps the monotone maps `P → ℕ` of size `m` into the strictly monotone maps of
size `m + ∑ t, height t`. -/
private theorem image_add_height_subset (m : ℕ) :
    ({f ∈ piAntidiag (univ : Finset P) m | Monotone f}.image
        fun f t => f t + (height t).toNat) ⊆
      {g ∈ piAntidiag (univ : Finset P) (m + ∑ t : P, (height t).toNat) | StrictMono g} := by
  intro g hg
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
  rw [mem_filter, mem_piAntidiag] at hf ⊢
  exact ⟨⟨by rw [sum_add_distrib, hf.1.1], fun _ _ => mem_univ _⟩,
    hf.2.add_strictMono strictMono_toNat_height⟩

omit [Fintype P] in
/-- Adding the height is injective on functions `P → ℕ`. -/
private theorem add_height_injective :
    Injective fun (f : P → ℕ) (t : P) => f t + (height t).toNat :=
  fun _ _ h => funext fun t => Nat.add_right_cancel (congrFun h t)

open Classical in
/-- The δ-chain condition says that there are as many monotone maps `P → ℕ` of size `m` as strictly
monotone ones of size `m + ∑ t, height t`, for every `m`. -/
private theorem deltaChainCondition_iff_card_eq :
    DeltaChainCondition P ↔ ∀ m : ℕ,
      #{g ∈ piAntidiag (univ : Finset P) (m + ∑ t : P, (height t).toNat) | StrictMono g} =
        #{f ∈ piAntidiag (univ : Finset P) m | Monotone f} := by
  rw [← surjective_addHeight_iff]
  constructor
  · intro h m
    rw [← card_image_of_injective {f ∈ piAntidiag (univ : Finset P) m | Monotone f}
      add_height_injective]
    refine congrArg _ ((image_add_height_subset m).antisymm fun g hg => ?_).symm
    rw [mem_filter, mem_piAntidiag] at hg
    obtain ⟨f, hf⟩ := h ⟨g, hg.2⟩
    have hg' (t : P) : g t = f t + (height t).toNat := by
      rw [← val_addHeight_apply, hf]
    have hsum := hg.1.1
    simp only [hg', sum_add_distrib, Nat.add_right_cancel_iff] at hsum
    exact mem_image.mpr ⟨f, by simp [hsum, f.monotone], funext fun t => (hg' t).symm⟩
  · intro h g
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le'
      (sum_le_sum fun (t : P) (_ : t ∈ univ) => g.prop.toNat_height_le t)
    have himage := eq_of_subset_of_card_le (image_add_height_subset (P := P) m)
      (by rw [card_image_of_injective _ add_height_injective, h m])
    have hg : g.val ∈ ({g ∈ piAntidiag (univ : Finset P) (m + ∑ t : P, (height t).toNat) |
        StrictMono g} : Finset (P → ℕ)) := by
      simp [hm, g.prop]
    rw [← himage, mem_image] at hg
    obtain ⟨f, hf, hfg⟩ := hg
    refine ⟨⟨f, (mem_filter.mp hf).2⟩, Subtype.ext <| funext fun t => ?_⟩
    rw [val_addHeight_apply]
    exact congrFun hfg t

open Classical in
/-- A strictly monotone map `P → ℕ` has size at least `∑ t, height t`. -/
private theorem card_filter_strictMono_eq_zero {m : ℕ} (hm : m < ∑ t : P, (height t).toNat) :
    #{g ∈ piAntidiag (univ : Finset P) m | StrictMono g} = 0 := by
  refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun g hg hmono => hm.not_ge ?_)
  rw [← (mem_piAntidiag.mp hg).1]
  exact sum_le_sum fun t _ => hmono.toNat_height_le t

open Classical in
/-- The height is the only strictly monotone map `P → ℕ` of the least possible size. -/
private theorem card_filter_strictMono_eq_one :
    #{g ∈ piAntidiag (univ : Finset P) (∑ t : P, (height t).toNat) | StrictMono g} = 1 := by
  refine card_eq_one.mpr ⟨fun t => (height t).toNat, eq_singleton_iff_unique_mem.mpr
    ⟨by simp [strictMono_toNat_height], fun g hg => ?_⟩⟩
  rw [mem_filter, mem_piAntidiag] at hg
  exact funext fun t => ((sum_eq_sum_iff_of_le fun t _ => hg.2.toNat_height_le t).mp hg.1.1.symm t
    (mem_univ t)).symm

section GenFun

variable [PartialOrder L] {γ : P → L}

omit [Fintype P] in
/-- For a natural labelling and the reversed order of the labels, the P-partitions are the strictly
monotone maps. -/
private theorem isPPartition_toDual_comp_iff (hγ : Monotone γ) (hγi : Injective γ) {f : P → ℕ} :
    IsPPartition (OrderDual.toDual ∘ γ) f ↔ StrictMono f :=
  isPPartition_iff_strictMono (hγ.strictMono_of_injective hγi).dual_right

/-- **The δ-chain condition and generating functions**: for a natural labelling `γ`, all principal
lower sets of `P` are uniformly graded exactly when the generating function of the strictly monotone
maps `P → ℕ` is that of the monotone maps times `q^(∑ t, height t)`. The strictly monotone maps are
the P-partitions for the reversed order of the labels. -/
theorem _root_.Monotone.deltaChainCondition_iff_pPartitionGenFun (R : Type*) [Semiring R]
    [CharZero R] (hγ : Monotone γ) (hγi : Injective γ) :
    DeltaChainCondition P ↔ pPartitionGenFun R (OrderDual.toDual ∘ γ) =
      PowerSeries.X ^ (∑ t : P, (height t).toNat) * pPartitionGenFun R γ := by
  classical
  rw [deltaChainCondition_iff_card_eq]
  constructor
  · intro h
    ext n
    simp only [PowerSeries.coeff_X_pow_mul', coeff_pPartitionGenFun,
      isPPartition_toDual_comp_iff hγ hγi, isPPartition_iff_monotone hγ]
    split_ifs with hn
    · rw [← h, Nat.sub_add_cancel hn]
    · rw [card_filter_strictMono_eq_zero (not_le.mp hn), Nat.cast_zero]
  · intro h m
    have := congrArg (PowerSeries.coeff (m + ∑ t : P, (height t).toNat)) h
    simpa only [PowerSeries.coeff_X_pow_mul', le_add_iff_nonneg_left, zero_le, ite_true,
      Nat.add_sub_cancel, coeff_pPartitionGenFun, isPPartition_toDual_comp_iff hγ hγi,
      isPPartition_iff_monotone hγ, Nat.cast_inj] using this

end GenFun

variable [LinearOrder L] {γ : P → L}

/-- The comajor index polynomial for the reversed order of the labels starts with the term
`q^(∑ t, height t)`. -/
private theorem coeff_pPartitionComajPolynomial_toDual_comp (hγ : Monotone γ) (hγi : Injective γ) :
    (∀ m < ∑ t : P, (height t).toNat,
      (pPartitionComajPolynomial (OrderDual.toDual ∘ γ)).coeff m = 0) ∧
    (pPartitionComajPolynomial (OrderDual.toDual ∘ γ)).coeff (∑ t : P, (height t).toNat) = 1 := by
  classical
  have hW := pPartitionGenFun_mul_prod_eq_coe_pPartitionComajPolynomial ℤ
    (OrderDual.toDual.injective.comp hγi)
  simp only [Int.castRingHom_int, Polynomial.map_id] at hW
  obtain ⟨G, hG⟩ : PowerSeries.X ^ (∑ t : P, (height t).toNat) ∣
      pPartitionGenFun ℤ (OrderDual.toDual ∘ γ) := PowerSeries.X_pow_dvd_iff.mpr fun m hm => by
    simp only [coeff_pPartitionGenFun, isPPartition_toDual_comp_iff hγ hγi,
      card_filter_strictMono_eq_zero hm, Nat.cast_zero]
  have hG0 : PowerSeries.constantCoeff G = 1 := by
    have := congrArg (PowerSeries.coeff (∑ t : P, (height t).toNat)) hG
    simpa only [coeff_pPartitionGenFun, isPPartition_toDual_comp_iff hγ hγi,
      card_filter_strictMono_eq_one, Nat.cast_one, PowerSeries.coeff_X_pow_mul', le_refl, ite_true,
      Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, eq_comm] using this
  rw [hG, mul_assoc] at hW
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [← Polynomial.coeff_coe, ← hW, PowerSeries.coeff_X_pow_mul', ite_eq_right hm.not_ge]
  · rw [← Polynomial.coeff_coe, ← hW, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl,
      Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hG0, map_prod]
    simp

/-- The sum of the heights of the elements of a poset with `p` elements is at most `C(p, 2)`. -/
private theorem sum_height_le_choose_two (hγ : Monotone γ) (hγi : Injective γ) :
    ∑ t : P, (height t).toNat ≤ (Fintype.card P).choose 2 :=
  (le_natDegree_of_ne_zero <| by
    rw [(coeff_pPartitionComajPolynomial_toDual_comp hγ hγi).2]
    exact one_ne_zero).trans (natDegree_pPartitionComajPolynomial_le _)

/-- For a natural labelling, the comajor index polynomial has degree at most
`C(p, 2) - ∑ t, height t`, and its coefficient in this degree is `1`. -/
private theorem natDegree_le_and_coeff_eq_one (hγ : Monotone γ) (hγi : Injective γ) :
    (pPartitionComajPolynomial γ).natDegree ≤
        (Fintype.card P).choose 2 - ∑ t : P, (height t).toNat ∧
      (pPartitionComajPolynomial γ).coeff
        ((Fintype.card P).choose 2 - ∑ t : P, (height t).toNat) = 1 := by
  obtain ⟨h₀, h₁⟩ := coeff_pPartitionComajPolynomial_toDual_comp hγ hγi
  have hle := sum_height_le_choose_two hγ hγi
  have hcoeff {i : ℕ} (hi : i ≤ (Fintype.card P).choose 2) : (pPartitionComajPolynomial γ).coeff i =
      (pPartitionComajPolynomial (OrderDual.toDual ∘ γ)).coeff ((Fintype.card P).choose 2 - i) := by
    rw [pPartitionComajPolynomial_toDual_comp hγi, coeff_reflect, revAt_le (Nat.sub_le _ _),
      Nat.sub_sub_self hi]
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_, ?_⟩
  · by_cases hi' : i ≤ (Fintype.card P).choose 2
    · rw [hcoeff hi', h₀ _ (by omega)]
    · exact coeff_eq_zero_of_natDegree_lt
        ((natDegree_pPartitionComajPolynomial_le γ).trans_lt (not_le.mp hi'))
  · rw [hcoeff (Nat.sub_le _ _), Nat.sub_sub_self hle, h₁]

/-- **The comajor index polynomial of a natural labelling is monic** (Stanley): exactly one linear
extension has the greatest comajor index. -/
theorem _root_.Monotone.monic_pPartitionComajPolynomial (hγ : Monotone γ) (hγi : Injective γ) :
    (pPartitionComajPolynomial γ).Monic :=
  have h := natDegree_le_and_coeff_eq_one hγ hγi
  monic_of_natDegree_le_of_coeff_eq_one _ h.1 h.2

/-- **The degree of the comajor index polynomial of a natural labelling** (Stanley): for a poset
with `p` elements it is `C(p, 2)` minus the sum of the heights of the elements. -/
theorem _root_.Monotone.natDegree_pPartitionComajPolynomial (hγ : Monotone γ)
    (hγi : Injective γ) :
    (pPartitionComajPolynomial γ).natDegree =
      (Fintype.card P).choose 2 - ∑ t : P, (height t).toNat :=
  have h := natDegree_le_and_coeff_eq_one hγ hγi
  natDegree_eq_of_le_of_coeff_ne_zero h.1 (h.2.symm ▸ one_ne_zero)

/-- **The δ-chain condition and the comajor index polynomial** (Stanley): for a natural labelling of
a poset with `p` elements, all principal lower sets are uniformly graded exactly when the comajor
index polynomial is palindromic, that is, equal to its reflection in its degree
`C(p, 2) - ∑ t, height t`. -/
theorem _root_.Monotone.deltaChainCondition_iff_reflect_pPartitionComajPolynomial
    (hγ : Monotone γ) (hγi : Injective γ) :
    DeltaChainCondition P ↔
      (pPartitionComajPolynomial γ).reflect
        ((Fintype.card P).choose 2 - ∑ t : P, (height t).toNat) = pPartitionComajPolynomial γ := by
  -- multiply the identity of generating functions by the common denominator
  have hprod : ∏ i ∈ range (Fintype.card P), (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ) ≠ 0 :=
    fun h => by simpa using congrArg PowerSeries.constantCoeff h
  have hW := pPartitionGenFun_mul_prod_eq_coe_pPartitionComajPolynomial ℤ hγi
  have hW' := pPartitionGenFun_mul_prod_eq_coe_pPartitionComajPolynomial ℤ
    (OrderDual.toDual.injective.comp hγi)
  simp only [Int.castRingHom_int, Polynomial.map_id] at hW hW'
  -- the reflection in `C(p, 2)` is the reflection in the degree, times `q^(∑ t, height t)`
  have hreflect := reflect_mul (1 : ℤ[X]) (pPartitionComajPolynomial γ)
    (F := ∑ t : P, (height t).toNat) (by simp) (natDegree_le_and_coeff_eq_one hγ hγi).1
  rw [one_mul, reflect_one, Nat.add_sub_cancel' (sum_height_le_choose_two hγ hγi)] at hreflect
  rw [hγ.deltaChainCondition_iff_pPartitionGenFun ℤ hγi, ← mul_left_inj' hprod, mul_assoc, hW, hW',
    pPartitionComajPolynomial_toDual_comp hγi, hreflect, ← Polynomial.coe_X, ← Polynomial.coe_pow,
    ← Polynomial.coe_mul, Polynomial.coe_inj, mul_right_inj' (pow_ne_zero _ X_ne_zero)]

end ComajPolynomial

section OrderPolynomial

variable [Preorder L] {γ : P → L}

/-- **Negative zeros of the order polynomial**: for a monotone labelling of a poset of length `ℓ`,
the order polynomial vanishes at `0, -1, …, -ℓ`. -/
theorem _root_.Monotone.eval_neg_natCast_orderPolynomial_eq_zero (hγ : Monotone γ) {m : ℕ}
    (hm : (m : WithBot ℕ∞) ≤ krullDim P) : (orderPolynomial γ).eval (-(m : ℚ)) = 0 := by
  obtain ⟨q, rfl⟩ := le_krullDim_iff.mp hm
  have : IsEmpty {f : P → Fin q.length // StrictMono f} := ⟨fun f => by
    simpa using (q.map _ f.prop).length_lt_card⟩
  rw [hγ.eval_neg_natCast_orderPolynomial, Nat.card_of_isEmpty, Nat.cast_zero, mul_zero]

variable {ℓ : ℕ}

/-- The symmetry of the order polynomial at a natural number `i` says that shifting by the height
the monotone maps to `Fin i` gives all strictly monotone maps to `Fin (ℓ + i)`. -/
private theorem eval_orderPolynomial_eq_iff (hγ : Monotone γ) (hℓ : krullDim P = ℓ) (i : ℕ) :
    (orderPolynomial γ).eval (-(ℓ : ℚ) - i) =
        (-1) ^ Fintype.card P * (orderPolynomial γ).eval (i : ℚ) ↔
      Surjective (addHeightFin hℓ i) := by
  have h := hγ.eval_neg_natCast_orderPolynomial (ℓ + i)
  rw [Nat.cast_add, neg_add'] at h
  rw [h, hγ.eval_natCast_orderPolynomial, mul_right_inj' (pow_ne_zero _ (by norm_num)),
    Nat.cast_inj, eq_comm]
  have := Nat.bijective_iff_injective_and_card (addHeightFin hℓ i)
  exact ⟨fun h => (this.mpr ⟨addHeightFin_injective hℓ i, h⟩).surjective,
    fun h => (this.mp ⟨addHeightFin_injective hℓ i, h⟩).2⟩

/-- A poset has exactly one monotone map to a chain of one element. -/
private theorem eval_one_orderPolynomial (hγ : Monotone γ) : (orderPolynomial γ).eval 1 = 1 := by
  have : Nonempty (P →o Fin 1) := ⟨⟨fun _ => 0, monotone_const⟩⟩
  have : Subsingleton (P →o Fin 1) := ⟨fun f g => OrderHom.ext _ _ (Subsingleton.elim _ _)⟩
  simpa using hγ.eval_natCast_orderPolynomial 1

/-- **The λ-chain condition and the order polynomial** (Stanley): for a monotone labelling of a
poset with `p` elements and length `ℓ`, every element lies on a chain of `ℓ + 1` elements exactly
when the order polynomial has the value `(-1)^p` at `-ℓ - 1`. -/
theorem _root_.Monotone.lambdaChainCondition_iff_eval_orderPolynomial (hγ : Monotone γ)
    (hℓ : krullDim P = ℓ) :
    LambdaChainCondition P ↔
      (orderPolynomial γ).eval (-(ℓ : ℚ) - 1) = (-1) ^ Fintype.card P := by
  simpa [eval_one_orderPolynomial hγ] using
    ((eval_orderPolynomial_eq_iff hγ hℓ 1).trans (surjective_addHeightFin_one_iff hℓ)).symm

/-- **Uniformly graded posets and the symmetry of the order polynomial** (Stanley): for a monotone
labelling of a poset with `p` elements and length `ℓ`, all maximal chains have the same number of
elements exactly when `Ω(-ℓ - x) = (-1)^p Ω(x)`. This identity at `x = 1`, where `Ω(1) = 1`, and at
`x = 2` is enough. -/
theorem _root_.Monotone.tfae_isUniformlyGraded (hγ : Monotone γ) (hℓ : krullDim P = ℓ) :
    List.TFAE [IsUniformlyGraded P,
      (orderPolynomial γ).eval (-(ℓ : ℚ) - 1) = (-1) ^ Fintype.card P ∧
        (orderPolynomial γ).eval (-(ℓ : ℚ) - 2) =
          (-1) ^ Fintype.card P * (orderPolynomial γ).eval 2,
      ∀ m : ℤ, (orderPolynomial γ).eval (-(ℓ : ℚ) - m) =
        (-1) ^ Fintype.card P * (orderPolynomial γ).eval (m : ℚ),
      ∀ x : ℚ, (orderPolynomial γ).eval (-(ℓ : ℚ) - x) =
        (-1) ^ Fintype.card P * (orderPolynomial γ).eval x] := by
  tfae_have 1 → 4 := fun h x => by
    -- both sides are polynomials in `x` that agree at the natural numbers
    have key : (orderPolynomial γ).comp (-C (ℓ : ℚ) - X) =
        C ((-1) ^ Fintype.card P) * orderPolynomial γ :=
      eq_of_infinite_eval_eq _ _ <| Set.infinite_of_injective_forall_mem Nat.cast_injective
        fun i => by simpa using
          (eval_orderPolynomial_eq_iff hγ hℓ i).mpr (h.surjective_addHeightFin hℓ i)
    simpa using congrArg (Polynomial.eval x) key
  tfae_have 4 → 3 := fun h m => h m
  tfae_have 3 → 2 := fun h =>
    ⟨by simpa [eval_one_orderPolynomial hγ] using h 1, by simpa using h 2⟩
  tfae_have 2 → 1 := fun ⟨h₁, h₂⟩ => (isUniformlyGraded_iff_surjective_addHeightFin hℓ).mpr
    ⟨(eval_orderPolynomial_eq_iff hγ hℓ 1).mp (by simpa [eval_one_orderPolynomial hγ] using h₁),
      (eval_orderPolynomial_eq_iff hγ hℓ 2).mp (by simpa using h₂)⟩
  tfae_finish

end OrderPolynomial

end TauCeti
