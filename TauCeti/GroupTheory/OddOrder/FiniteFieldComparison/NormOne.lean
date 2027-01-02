/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.RootsOfUnity.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.AddCharacter.FiniteField

/-!
# Norm-one scalars and finite-field comparison lemmas (Appendix C)

This file establishes the finite-field norm-one structure and Lemmas C.1 and C.2 from Bender and
Glauberman, Appendix C, used in the proof of the Odd Order prime comparison theorem.

## Main definitions

* `TauCeti.GroupTheory.OddOrder.unitsProdRootsOfUnityEquiv`: for a field extension `F / K` with
  `(|F| - 1) / (|K| - 1)` coprime to `|K| - 1`, the direct-product isomorphism
  `Kˣ × rootsOfUnity ((|F| - 1) / (|K| - 1)) F ≃* Fˣ`.

## Main results

* `TauCeti.GroupTheory.OddOrder.mem_rootsOfUnity_iff_norm_eq_one`,
  `TauCeti.GroupTheory.OddOrder.natCard_rootsOfUnity_card_sub_one_div`,
  `TauCeti.GroupTheory.OddOrder.eq_one_of_algebraMap_eq_rootsOfUnity`,
  `TauCeti.GroupTheory.OddOrder.existsUnique_algebraMap_mul_rootsOfUnity`: identification of
  `rootsOfUnity ((|F| - 1) / (|K| - 1)) F` as the kernel of `Algebra.norm K`, its cardinality, and
  unique factorization of nonzero elements of `F` under coprimality.
* `TauCeti.GroupTheory.OddOrder.appendixC_action_fixedPointFree`,
  `TauCeti.GroupTheory.OddOrder.appendixC_notMem_normalizer_U`: freeness of the scalar conjugation
  action of `U` on `P \ {1}` and non-normalization of nontrivial `U` by `Pe 1`.
* `TauCeti.GroupTheory.OddOrder.appendixC_le_finrank_of_inv_closed`: Lemma C.1 (polynomial bound
  `p ≤ [F : 𝔽_p]` from inversion closure of `{a ∈ F | N(a) = N(2 - a) = 1}`).
* `TauCeti.GroupTheory.OddOrder.appendixC_exists_norm_one_pair`: Lemma C.2 (existence of
  `a ≠ 1` with `N(a) = N(2 - a) = 1` in any proper finite-field extension `F / K` with
  `gcd((|F| - 1) / (|K| - 1), |K| - 1) = 1`).

## References

* H. Bender and G. Glauberman, *Local Analysis for the Odd Order Theorem*, LMS Lecture Note
  Series 188, Cambridge University Press, 1994, Appendix C, Lemmas C.1 and C.2.
-/

namespace TauCeti.GroupTheory.OddOrder

public section

noncomputable section

open scoped BigOperators

/-! ### Finite-field norm-one subgroup and coprime factorization -/

/-- For a finite-field extension `F / K`, the `(|F| - 1) / (|K| - 1)`-th roots of unity in `F`
are precisely the units of norm `1` over `K`. -/
theorem mem_rootsOfUnity_iff_norm_eq_one {K F : Type*} [Field K] [Field F] [Finite F]
    [Algebra K F] (u : Fˣ) :
    u ∈ rootsOfUnity ((Nat.card F - 1) / (Nat.card K - 1)) F ↔ Algebra.norm K (u : F) = 1 := by
  rw [mem_rootsOfUnity', ← (algebraMap K F).injective.eq_iff, map_one,
    FiniteField.algebraMap_norm_eq_pow]

/-- For a field extension `F / K`, the norm-one subgroup `rootsOfUnity ((|F| - 1) / (|K| - 1)) F`
has order `(|F| - 1) / (|K| - 1)` (both sides being `0` when `F` is infinite). -/
theorem natCard_rootsOfUnity_card_sub_one_div (K F : Type*) [Field K] [Field F] [Algebra K F] :
    Nat.card (rootsOfUnity ((Nat.card F - 1) / (Nat.card K - 1)) F) =
      (Nat.card F - 1) / (Nat.card K - 1) := by
  rcases finite_or_infinite F with _ | _
  · have : Finite K := Finite.of_injective _ (algebraMap K F).injective
    have hker : rootsOfUnity ((Nat.card F - 1) / (Nat.card K - 1)) F =
        (Units.map (Algebra.norm K : F →* K)).ker := by
      ext u
      rw [mem_rootsOfUnity_iff_norm_eq_one, MonoidHom.mem_ker, Units.ext_iff]
      rfl
    have hind : (Units.map (Algebra.norm K : F →* K)).ker.index = Nat.card K - 1 := by
      rw [← Nat.card_units]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _
        (FiniteField.unitsMap_norm_surjective K F))
    rw [hker]
    exact Nat.eq_div_of_mul_eq_left (Nat.sub_pos_of_lt Finite.one_lt_card).ne' (by
      rw [← hind, Subgroup.card_mul_index, Nat.card_units])
  · rw [Nat.card_eq_zero_of_infinite (α := F), Nat.zero_sub, Nat.zero_div, rootsOfUnity_zero,
      Subgroup.card_top, Nat.card_units, Nat.card_eq_zero_of_infinite]

/-- When `m` is coprime to `|K| - 1`, the images of `Kˣ` and `rootsOfUnity m F` intersect
trivially in `F`. -/
theorem eq_one_of_algebraMap_eq_rootsOfUnity {K F : Type*} [Field K] [Field F] [Algebra K F]
    {m : ℕ} (hcop : Nat.Coprime m (Nat.card K - 1)) {r : Kˣ} {u : rootsOfUnity m F}
    (heq : algebraMap K F (r : K) = ((u : Fˣ) : F)) : r = 1 ∧ u = 1 := by
  have hrk : r ^ (Nat.card K - 1) = 1 := by
    rw [← Nat.card_units]
    rcases finite_or_infinite Kˣ with _ | _
    · let := Fintype.ofFinite Kˣ
      rw [Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    · rw [Nat.card_eq_zero_of_infinite, pow_zero]
  have hum : (u : Fˣ) ^ m = 1 := (mem_rootsOfUnity m (u : Fˣ)).mp u.prop
  have huk : (u : Fˣ) ^ (Nat.card K - 1) = 1 := Units.ext <| by
    simpa [← heq, ← map_pow] using congrArg (algebraMap K F) (congrArg Units.val hrk)
  have hu1 : (u : Fˣ) = 1 := (pow_eq_one_iff_of_coprime hcop).mp ⟨hum, huk⟩
  exact ⟨Units.ext ((algebraMap K F).injective (by simp [heq, hu1])), Subtype.ext hu1⟩

private theorem bijective_unitsProdRootsOfUnity {K F : Type*} [Field K] [Field F] [Algebra K F]
    (hcop : Nat.Coprime ((Nat.card F - 1) / (Nat.card K - 1)) (Nat.card K - 1)) :
    Function.Bijective
      ((Units.map (algebraMap K F : K →* F)).coprod
        (rootsOfUnity ((Nat.card F - 1) / (Nat.card K - 1)) F).subtype) := by
  have hinj : Function.Injective
      ((Units.map (algebraMap K F : K →* F)).coprod
        (rootsOfUnity ((Nat.card F - 1) / (Nat.card K - 1)) F).subtype) := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    rintro ⟨r, u⟩ hx
    rw [MonoidHom.mem_ker, MonoidHom.coprod_apply] at hx
    have heq : algebraMap K F (r : K) = (((u⁻¹ : rootsOfUnity _ F) : Fˣ) : F) := by
      have h1 : Units.map (algebraMap K F : K →* F) r = (u : Fˣ)⁻¹ :=
        eq_inv_of_mul_eq_one_left hx
      simpa using congrArg Units.val h1
    obtain ⟨hr, hu⟩ := eq_one_of_algebraMap_eq_rootsOfUnity hcop heq
    exact Prod.ext hr (inv_eq_one.mp hu)
  refine ⟨hinj, ?_⟩
  rcases finite_or_infinite F with _ | _
  · have : Finite K := Finite.of_injective _ (algebraMap K F).injective
    have : Module.Finite K F := .of_finite
    let := Fintype.ofFinite Fˣ
    let := Fintype.ofFinite Kˣ
    let := Fintype.ofFinite (rootsOfUnity ((Nat.card F - 1) / (Nat.card K - 1)) F)
    refine ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩).right
    have hdvd : Nat.card K - 1 ∣ Nat.card F - 1 := by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := F)]
      exact Nat.sub_one_dvd_pow_sub_one _ _
    rw [Fintype.card_prod, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
      Fintype.card_eq_nat_card, Nat.card_units, Nat.card_units,
      natCard_rootsOfUnity_card_sub_one_div K F, mul_comm, Nat.div_mul_cancel hdvd]
  · intro y
    have hm0 : (Nat.card F - 1) / (Nat.card K - 1) = 0 := by
      rw [Nat.card_eq_zero_of_infinite (α := F), Nat.zero_sub, Nat.zero_div]
    refine ⟨(1, ⟨y, by rw [hm0, mem_rootsOfUnity, pow_zero]⟩), ?_⟩
    simp

/-- For a field extension `F / K` with `(|F| - 1) / (|K| - 1)` coprime to `|K| - 1`, multiplication
induces an isomorphism `Kˣ × rootsOfUnity ((|F| - 1) / (|K| - 1)) F ≃* Fˣ`. -/
def unitsProdRootsOfUnityEquiv (K F : Type*) [Field K] [Field F] [Algebra K F]
    (hcop : Nat.Coprime ((Nat.card F - 1) / (Nat.card K - 1)) (Nat.card K - 1)) :
    Kˣ × rootsOfUnity ((Nat.card F - 1) / (Nat.card K - 1)) F ≃* Fˣ :=
  MulEquiv.ofBijective
    ((Units.map (algebraMap K F : K →* F)).coprod
      (rootsOfUnity ((Nat.card F - 1) / (Nat.card K - 1)) F).subtype)
    (bijective_unitsProdRootsOfUnity hcop)

/-- Computation rule for `unitsProdRootsOfUnityEquiv`. -/
@[simp]
theorem unitsProdRootsOfUnityEquiv_apply {K F : Type*} [Field K] [Field F] [Algebra K F]
    (hcop : Nat.Coprime ((Nat.card F - 1) / (Nat.card K - 1)) (Nat.card K - 1))
    (x : Kˣ × rootsOfUnity ((Nat.card F - 1) / (Nat.card K - 1)) F) :
    unitsProdRootsOfUnityEquiv K F hcop x =
      Units.map (algebraMap K F : K →* F) x.fst * (x.snd : Fˣ) := by
  rw [unitsProdRootsOfUnityEquiv, MulEquiv.ofBijective_apply, MonoidHom.coprod_apply]
  rfl

/-- Every nonzero element of `F` factors uniquely as `algebraMap K F r * u` with `r : Kˣ` and
`u ∈ rootsOfUnity ((|F| - 1) / (|K| - 1)) F` when `(|F| - 1) / (|K| - 1)` is coprime to
`|K| - 1`. -/
theorem existsUnique_algebraMap_mul_rootsOfUnity {K F : Type*} [Field K] [Field F] [Algebra K F]
    (hcop : Nat.Coprime ((Nat.card F - 1) / (Nat.card K - 1)) (Nat.card K - 1))
    {z : F} (hz : z ≠ 0) :
    ∃! x : Kˣ × rootsOfUnity ((Nat.card F - 1) / (Nat.card K - 1)) F,
      algebraMap K F (x.fst : K) * ((x.snd : Fˣ) : F) = z := by
  let e := unitsProdRootsOfUnityEquiv K F hcop
  refine ⟨e.symm (Units.mk0 z hz), ?_, fun x hx ↦ ?_⟩
  · have h := congrArg Units.val (e.apply_symm_apply (Units.mk0 z hz))
    rw [show e (e.symm (Units.mk0 z hz)) =
      Units.map (algebraMap K F : K →* F) (e.symm (Units.mk0 z hz)).fst *
        ((e.symm (Units.mk0 z hz)).snd : Fˣ) from unitsProdRootsOfUnityEquiv_apply hcop _] at h
    simpa [Units.val_mul] using h
  · exact e.eq_symm_apply.mpr (Units.ext (by
      rw [unitsProdRootsOfUnityEquiv_apply, Units.val_mul]; simpa using hx))

/-! ### Scalar conjugation action of `U` on `P` -/

/-- The scalar conjugation action of `U ≃ rootsOfUnity m F` on `P ≃ (F, +)` is fixed-point-free
on `P \ {1}`. -/
theorem appendixC_action_fixedPointFree {G F : Type*} [Group G] [CommSemiring F]
    [IsCancelMulZero F] {m : ℕ} {P U : Subgroup G}
    (Pe : Multiplicative F ≃* P) (Ue : rootsOfUnity m F ≃* U)
    (hact : ∀ (z : F) (w : rootsOfUnity m F),
      (Ue w : G)⁻¹ * (Pe (Multiplicative.ofAdd z) : G) * (Ue w : G) =
        (Pe (Multiplicative.ofAdd (z * ((w : Fˣ) : F))) : G))
    {z : F} {w : rootsOfUnity m F}
    (hfix : (Ue w : G)⁻¹ * (Pe (Multiplicative.ofAdd z) : G) * (Ue w : G) =
      (Pe (Multiplicative.ofAdd z) : G)) : z = 0 ∨ w = 1 := by
  rw [hact] at hfix
  have hmul : z * ((w : Fˣ) : F) = z := by
    simpa using congrArg Multiplicative.toAdd (Pe.injective (Subtype.ext hfix))
  rcases eq_or_ne z 0 with rfl | hz
  · exact Or.inl rfl
  · exact Or.inr (Subtype.ext (Units.ext (mul_left_cancel₀ hz (by simpa using hmul))))

/-- When `rootsOfUnity m F` is nontrivial, the image of `1 ∈ F` in `P` does not normalize `U`. -/
theorem appendixC_notMem_normalizer_U {G F : Type*} [Group G] [CommSemiring F] {m : ℕ}
    {P U : Subgroup G} (Pe : Multiplicative F ≃* P) (Ue : rootsOfUnity m F ≃* U)
    [Nontrivial (rootsOfUnity m F)]
    (hact : ∀ (z : F) (w : rootsOfUnity m F),
      (Ue w : G)⁻¹ * (Pe (Multiplicative.ofAdd z) : G) * (Ue w : G) =
        (Pe (Multiplicative.ofAdd (z * ((w : Fˣ) : F))) : G)) :
    (Pe (Multiplicative.ofAdd (1 : F)) : G) ∉ Subgroup.normalizer (U : Set G) := by
  intro hnorm
  obtain ⟨w, hw1⟩ := exists_ne (1 : rootsOfUnity m F)
  let s : G := (Pe (Multiplicative.ofAdd (1 : F)) : G)
  have hsU : s⁻¹ * (Ue w : G) * s ∈ U :=
    (Subgroup.mem_normalizer_iff''.mp hnorm (Ue w : G)).mp (Ue w).prop
  obtain ⟨w', hw'⟩ := Ue.surjective ⟨s⁻¹ * (Ue w : G) * s, hsU⟩
  have hw'_coe : (Ue w' : G) = s⁻¹ * (Ue w : G) * s := congrArg Subtype.val hw'
  have hcommP : ∀ z : F, s⁻¹ * (Pe (Multiplicative.ofAdd z) : G) * s =
      (Pe (Multiplicative.ofAdd z) : G) := fun z ↦ by
    have hmul : s * (Pe (Multiplicative.ofAdd z) : G) = (Pe (Multiplicative.ofAdd z) : G) * s := by
      simp only [s, ← Subgroup.coe_mul, ← map_mul, ← ofAdd_add, add_comm]
    calc s⁻¹ * (Pe (Multiplicative.ofAdd z) : G) * s = s⁻¹ * (s * (Pe (Multiplicative.ofAdd z) : G))
          := by rw [mul_assoc, ← hmul]
      _ = _ := by group
  have hw'_eq : w' = w := by
    have h1 : (Pe (Multiplicative.ofAdd ((w' : Fˣ) : F)) : G) =
        (Pe (Multiplicative.ofAdd ((w : Fˣ) : F)) : G) := by
      calc (Pe (Multiplicative.ofAdd ((w' : Fˣ) : F)) : G)
            = (Ue w' : G)⁻¹ * s * (Ue w' : G) := by simpa [s] using (hact 1 w').symm
        _ = s⁻¹ * ((Ue w : G)⁻¹ * s * (Ue w : G)) * s := by rw [hw'_coe]; group
        _ = s⁻¹ * (Pe (Multiplicative.ofAdd ((w : Fˣ) : F)) : G) * s := by simpa [s] using hact 1 w
        _ = (Pe (Multiplicative.ofAdd ((w : Fˣ) : F)) : G) := hcommP _
    exact Subtype.ext (Units.ext (by
      simpa using congrArg Multiplicative.toAdd (Pe.injective (Subtype.ext h1))))
  have hfix : (Ue w : G)⁻¹ * s * (Ue w : G) = s := by
    calc (Ue w : G)⁻¹ * s * (Ue w : G) = (Ue w : G)⁻¹ * s * (s⁻¹ * (Ue w : G) * s) := by
          rw [← hw'_coe, hw'_eq]
      _ = s := by group
  have hact1 := hact 1 w
  rw [one_mul, show (Pe (Multiplicative.ofAdd (1 : F)) : G) = s from rfl, hfix] at hact1
  exact hw1 (Subtype.ext (Units.ext (by
    simpa [s] using (congrArg Multiplicative.toAdd (Pe.injective (Subtype.ext hact1))).symm)))

/-! ### Lemma C.1: polynomial bound under inversion closure -/

private theorem mem_E_iter_ratio {K F : Type*} [Field K] [Field F] [Algebra K F] {a : F}
    (ha : Algebra.norm K a = 1) (h2a : Algebra.norm K (2 - a) = 1)
    (hinv : ∀ x : F, Algebra.norm K x = 1 → Algebra.norm K (2 - x) = 1 →
      Algebra.norm K (2 - x⁻¹) = 1) (k : ℕ) :
    Algebra.norm K ((1 - a) * (k : F) + 1) = 1 := by
  by_cases hfin : Module.Finite K F
  swap
  · exact Algebra.norm_eq_one_of_not_module_finite hfin _
  let h : ℕ → F := fun n ↦ (1 - a) * (n : F) + 1
  have hnorm_inv : ∀ x : F, Algebra.norm K x = 1 → Algebra.norm K x⁻¹ = 1 := fun x hx ↦ by
    have hx0 : x ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← hx, h0, Algebra.norm_zero])
    have hmul : Algebra.norm K x⁻¹ * Algebra.norm K x = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    rwa [hx, mul_one] at hmul
  have hstep : ∀ x : F, Algebra.norm K x = 1 → Algebra.norm K (2 - x) = 1 →
      Algebra.norm K (2 - x)⁻¹ = 1 ∧ Algebra.norm K (2 - (2 - x)⁻¹) = 1 :=
    fun x hx h2x ↦ ⟨hnorm_inv (2 - x) h2x, hinv (2 - x) h2x (by simpa using hx)⟩
  have hrat : ∀ n : ℕ, Algebra.norm K (h n / h (n + 1)) = 1 ∧
      Algebra.norm K (2 - h n / h (n + 1)) = 1 ∧ h (n + 1) ≠ 0 := by
    intro n
    induction n with
    | zero =>
      have h1ne : h 1 ≠ 0 := fun h0 ↦ zero_ne_one (by
        have h2 : 2 - a = 0 := by simp only [h, Nat.cast_one, mul_one] at h0; linear_combination h0
        rw [← h2a, h2, Algebra.norm_zero])
      have hEq : h 0 / h 1 = (2 - a)⁻¹ := by
        simp only [h, Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, mul_one, one_div]
        congr 1; ring
      obtain ⟨hA, hB⟩ := hstep a ha h2a
      exact ⟨hEq ▸ hA, hEq ▸ hB, h1ne⟩
    | succ n ih =>
      obtain ⟨hA, hB, hn1⟩ := ih
      obtain ⟨hA', hB'⟩ := hstep _ hA hB
      have h2ne : 2 - h n / h (n + 1) ≠ 0 := fun h0 ↦
        zero_ne_one (by rw [← hB, h0, Algebra.norm_zero])
      have hident : 2 - h n / h (n + 1) = h (n + 2) / h (n + 1) := by
        field_simp [hn1]; simp only [h]; push_cast; ring
      have hn2 : h (n + 2) ≠ 0 := fun h0 ↦ h2ne (by rw [hident, h0, zero_div])
      have hEq : h (n + 1) / h (n + 2) = (2 - h n / h (n + 1))⁻¹ := by rw [hident, inv_div]
      exact ⟨hEq ▸ hA', hEq ▸ hB', hn2⟩
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hr, _, hk1⟩ := hrat k
    have hmul : Algebra.norm K (h k / h (k + 1)) * Algebra.norm K (h (k + 1)) =
        Algebra.norm K (h k) := by rw [← map_mul, div_mul_cancel₀ _ hk1]
    rwa [hr, one_mul, ih] at hmul

private theorem eval_normPoly_eq_one {F : Type*} [Field F] [Finite F] {p : ℕ}
    [Algebra (ZMod p) F] {a : F}
    (ha : Algebra.norm (ZMod p) a = 1) (h2a : Algebra.norm (ZMod p) (2 - a) = 1)
    (hinv : ∀ x : F, Algebra.norm (ZMod p) x = 1 → Algebra.norm (ZMod p) (2 - x) = 1 →
      Algebra.norm (ZMod p) (2 - x⁻¹) = 1) (r : ZMod p) :
    (∏ i ∈ Finset.range (Module.finrank (ZMod p) F),
        (Polynomial.C ((1 - a) ^ p ^ i) * Polynomial.X + 1)).eval
      (algebraMap (ZMod p) F r) = 1 := by
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    have : CharP F p := (Algebra.charP_iff (ZMod p) F p).mp (ZMod.charP p)
    have hpow : (∏ i ∈ Finset.range (Module.finrank (ZMod p) F),
          (Polynomial.C ((1 - a) ^ p ^ i) * Polynomial.X + 1)).eval (algebraMap (ZMod p) F r) =
        ((1 - a) * (r.val : F) + 1) ^ ((p ^ Module.finrank (ZMod p) F - 1) / (p - 1)) := by
      rw [Polynomial.eval_prod, ← Nat.geomSum_eq hp.two_le _, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, add_pow_char_pow, mul_pow, one_pow,
        ← map_natCast (algebraMap (ZMod p) F), ZMod.natCast_zmod_val, ← map_pow, ZMod.pow_card_pow]
    rw [hpow]
    have h1 := congrArg (algebraMap (ZMod p) F) (mem_E_iter_ratio ha h2a hinv r.val)
    rwa [map_one, FiniteField.algebraMap_norm_eq_pow, ← FiniteField.pow_finrank_eq_natCard p F,
      Nat.card_zmod] at h1
  · have hq : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
    have hq_ne : ((ringChar F : ℕ) : ZMod p) ≠ 0 := fun h0 ↦ by
      have hdvd : p ∣ ringChar F := (ZMod.natCast_eq_zero_iff (ringChar F) p).mp h0
      rcases hq.eq_one_or_self_of_dvd p hdvd with rfl | rfl
      · have h10 := congrArg (algebraMap (ZMod 1) F) (Subsingleton.elim (1 : ZMod 1) 0)
        simp at h10
      · exact hp hq
    have hrank : Module.rank (ZMod p) F = 0 := le_antisymm (by
      rw [Module.rank_def]
      refine ciSup_le fun ⟨s, hs⟩ ↦ ?_
      have hse : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hq_ne (linearIndependent_iff'.mp hs {⟨x, hx⟩} (fun _ ↦ ((ringChar F : ℕ) : ZMod p))
          (by simp [Algebra.smul_def, map_natCast]) ⟨x, hx⟩
          (Finset.mem_singleton_self _))
      simp [hse]) zero_le
    have hfin0 : Module.finrank (ZMod p) F = 0 := by rw [Module.finrank, hrank, map_zero]
    simp [hfin0]

/-- **Lemma C.1** (Bender-Glauberman, Appendix C): if `{a ∈ F | N(a) = 1 ∧ N(2 - a) = 1}` is
closed under inversion and contains an element `a ≠ 1`, then `p ≤ Module.finrank (ZMod p) F`. -/
theorem appendixC_le_finrank_of_inv_closed {F : Type*} [Field F] [Finite F] {p : ℕ}
    [Algebra (ZMod p) F] (hp : p.Prime)
    (a : F) (ha : Algebra.norm (ZMod p) a = 1) (h2a : Algebra.norm (ZMod p) (2 - a) = 1)
    (ha1 : a ≠ 1)
    (hinv : ∀ x : F, Algebra.norm (ZMod p) x = 1 → Algebra.norm (ZMod p) (2 - x) = 1 →
      Algebra.norm (ZMod p) (2 - x⁻¹) = 1) :
    p ≤ Module.finrank (ZMod p) F := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hq : 0 < Module.finrank (ZMod p) F := Module.finrank_pos
  open Polynomial in
  let P : F[X] := ∏ i ∈ Finset.range (Module.finrank (ZMod p) F),
    (C ((1 - a) ^ p ^ i) * X + 1)
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have hlin : ∀ i : ℕ, (C ((1 - a) ^ p ^ i) * X + 1 : F[X]).natDegree = 1 := fun i ↦ by
    have h1 : (C ((1 - a) ^ p ^ i) * X : F[X]).natDegree = 1 :=
      natDegree_C_mul_X _ (pow_ne_zero _ h1a)
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one, h1]; omega), h1]
  have hdeg : P.natDegree = Module.finrank (ZMod p) F := by
    rw [Polynomial.natDegree_prod _ _ fun i _ h0 ↦ by
      have := hlin i; rw [h0, natDegree_zero] at this; omega]
    rw [Finset.sum_congr rfl fun i _ ↦ hlin i]; simp
  have hP1ne : P - 1 ≠ 0 := fun h0 ↦ by
    have := hdeg; rw [sub_eq_zero.mp h0, Polynomial.natDegree_one] at this; omega
  have hcard_le : (Finset.univ.image (algebraMap (ZMod p) F)).card ≤ (P - 1).roots.card :=
    (Finset.card_le_card fun x hx ↦ by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP1ne).mpr ?_)
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_one,
        eval_normPoly_eq_one ha h2a hinv r, sub_self]).trans
      (Multiset.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) F).injective, Finset.card_univ,
    ZMod.card p] at hcard_le
  exact hcard_le.trans ((Polynomial.card_roots' _).trans
    ((Polynomial.natDegree_sub_le _ _).trans (by simp [hdeg])))

/-! ### Lemma C.2: existence of a nontrivial norm-one pair -/

private theorem coprime_div_sub_one_iff {r : ℕ} (hr : 2 ≤ r) (q : ℕ) :
    Nat.Coprime ((r ^ q - 1) / (r - 1)) (r - 1) ↔ Nat.Coprime q (r - 1) := by
  rw [← Nat.geomSum_eq hr q, Nat.Coprime, Nat.Coprime]
  have hmod : (∑ i ∈ Finset.range q, r ^ i) ≡ q [MOD r - 1] := by
    have : NeZero (r - 1) := ⟨by omega⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    have hr1 : (r : ZMod (r - 1)) = 1 := by
      rw [show r = (r - 1) + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    simp [hr1]
  rw [hmod.gcd_eq]

private theorem exists_cubic_no_root {K : Type*} [Field K] [Finite K] :
    ∃ c : K, ∀ r : K,
      (Polynomial.X * (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C c) +
        (Polynomial.X - Polynomial.C 1)).eval r ≠ 0 := by
  open Polynomial in
  by_contra hall
  push Not at hall
  choose rf hrf using hall
  have hrf0 : ∀ c, rf c ≠ 0 := fun c h0 ↦ by have := hrf c; rw [h0] at this; simp at this
  have hrf2 : ∀ c, rf c ≠ 2 := fun c h2 ↦ by
    have := hrf c; rw [h2] at this
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C] at this
    exact one_ne_zero (by linear_combination this : (1 : K) = 0)
  have hinj : Function.Injective rf := fun c₁ c₂ h ↦ by
    have e1 := hrf c₁; have e2 := hrf c₂
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C] at e1 e2
    rw [h] at e1
    rcases mul_eq_zero.mp (by linear_combination e1 - e2 :
      rf c₂ * (rf c₂ - 2) * (c₂ - c₁) = 0) with h0 | h0
    · rcases mul_eq_zero.mp h0 with h0 | h0
      · exact absurd h0 (hrf0 c₂)
      · exact absurd (sub_eq_zero.mp h0) (hrf2 c₂)
    · exact (sub_eq_zero.mp h0).symm
  obtain ⟨c, hc⟩ := (Finite.injective_iff_surjective.mp hinj) 0
  exact hrf0 c hc

private theorem exists_norm_one_pair_cubic {K F : Type*} [Field K] [Field F] [Finite F]
    [Algebra K F] (hdeg : Module.finrank K F = 3) :
    ∃ a : F, Algebra.norm K a = 1 ∧ Algebra.norm K (2 - a) = 1 ∧ a ≠ 1 := by
  have : Finite K := Finite.of_injective _ (algebraMap K F).injective
  open Polynomial in
  obtain ⟨c, hno⟩ := exists_cubic_no_root (K := K)
  let g : K[X] := X * (X - C 2) * (X - C c) + (X - C 1)
  have h3 : (X * (X - C 2) * (X - C c) : K[X]).natDegree = 3 := by
    rw [natDegree_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero 2)) (X_sub_C_ne_zero c),
      natDegree_mul X_ne_zero (X_sub_C_ne_zero 2), natDegree_X, natDegree_X_sub_C,
      natDegree_X_sub_C]
  have h1lt3 : (X - C 1 : K[X]).natDegree < (X * (X - C 2) * (X - C c) : K[X]).natDegree := by
    have := natDegree_X_sub_C_le (1 : K); omega
  have hgmon : g.Monic :=
    ((monic_X.mul (monic_X_sub_C 2)).mul (monic_X_sub_C c)).add_of_left (degree_lt_degree h1lt3)
  have hgdeg : g.natDegree = 3 := by rw [natDegree_add_eq_left_of_natDegree_lt h1lt3, h3]
  have : Fact (Irreducible g) :=
    ⟨Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hgdeg]) hno⟩
  let L := AdjoinRoot g
  let pb := AdjoinRoot.powerBasis hgmon.ne_zero
  have hdim : pb.dim = 3 := by simp [pb, AdjoinRoot.powerBasis_dim, hgdeg]
  have hmin : minpoly K pb.gen = g := AdjoinRoot.minpoly_powerBasis_gen_of_monic hgmon
  have : Finite L := Finite.of_equiv _ pb.basis.equivFun.symm.toEquiv
  let := Fintype.ofFinite F
  let := Fintype.ofFinite L
  have hcardLF : Fintype.card L = Fintype.card F := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
      Module.natCard_eq_pow_finrank (K := K) (V := L),
      Module.natCard_eq_pow_finrank (K := K) (V := F), pb.finrank, hdim, hdeg]
  have : IsSplittingField K L (X ^ Fintype.card F - X) :=
    hcardLF ▸ FiniteField.isSplittingField_sub L K
  let e : L ≃ₐ[K] F := (IsSplittingField.algEquiv L (X ^ Fintype.card F - X)).trans
    (IsSplittingField.algEquiv F (X ^ Fintype.card F - X)).symm
  refine ⟨e pb.gen, ?_, ?_, ?_⟩
  · rw [Algebra.norm_eq_of_algEquiv e, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb, hdim,
      hmin, coeff_zero_eq_eval_zero]
    simp only [g, eval_add, eval_mul, eval_sub, eval_X, eval_C]; ring
  · rw [show (2 : F) - e pb.gen = e (2 - pb.gen) by rw [map_sub, map_ofNat],
      Algebra.norm_eq_of_algEquiv e, Algebra.norm_eq_matrix_det pb.basis, map_sub,
      show Algebra.leftMulMatrix pb.basis (2 : L) = Matrix.scalar _ (2 : K) by
        rw [show (2 : L) = algebraMap K L 2 from (map_ofNat _ 2).symm, AlgHom.commutes]; rfl,
      ← Matrix.eval_charpoly, charpoly_leftMulMatrix pb, hmin]
    simp only [g, eval_add, eval_mul, eval_sub, eval_X, eval_C]; ring
  · intro h1
    have h0 := minpoly.aeval K pb.gen
    have hgen : pb.gen = 1 := e.injective (by simpa using h1)
    rw [hmin, hgen, show (1 : L) = algebraMap K L 1 from (map_one _).symm,
      Polynomial.aeval_algebraMap_apply] at h0
    exact hno 1 ((algebraMap K L).injective (by rw [map_zero]; exact h0))

private noncomputable def expSum {F : Type*} [Field F] [Finite F] {m : ℕ}
    [Fintype (rootsOfUnity m F)] (c : F) : ℂ :=
  ∑ u : rootsOfUnity m F, TauCeti.FiniteField.stdAddChar F (c * ((u : Fˣ) : F))

private theorem expSum_mul {F : Type*} [Field F] [Finite F] {m : ℕ}
    [Fintype (rootsOfUnity m F)] (c : F) (v : rootsOfUnity m F) :
    expSum (m := m) (c * ((v : Fˣ) : F)) = expSum (m := m) c :=
  Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun _ ↦ by simp [mul_assoc]

private theorem expSum_zero {F : Type*} [Field F] [Finite F] {m : ℕ}
    [Fintype (rootsOfUnity m F)] :
    expSum (m := m) (0 : F) = (Nat.card (rootsOfUnity m F) : ℂ) := by
  rw [expSum]
  simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, Fintype.card_eq_nat_card]

private theorem sum_nonzero_split {K F : Type*} [Field K] [Field F] [Fintype Kˣ] [Fintype F]
    [DecidableEq F] [Algebra K F]
    (hcop : Nat.Coprime ((Nat.card F - 1) / (Nat.card K - 1)) (Nat.card K - 1))
    {α : Type*} [AddCommMonoid α] (g : F → α)
    (hg : ∀ (c : F) (u : rootsOfUnity ((Nat.card F - 1) / (Nat.card K - 1)) F),
      g (c * ((u : Fˣ) : F)) = g c) :
    ∑ c ∈ Finset.univ.erase (0 : F), g c =
      ((Nat.card F - 1) / (Nat.card K - 1)) • ∑ r : Kˣ, g (algebraMap K F (r : K)) := by
  let := Fintype.ofFinite (rootsOfUnity ((Nat.card F - 1) / (Nat.card K - 1)) F)
  let := Fintype.ofFinite Fˣ
  have h1 : ∑ c ∈ Finset.univ.erase (0 : F), g c = ∑ u : Fˣ, g (u : F) :=
    (Finset.sum_bij (fun (u : Fˣ) _ ↦ (u : F))
      (fun u _ ↦ Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Units.ext h)
      (fun c hc ↦ ⟨Units.mk0 c (Finset.mem_erase.mp hc).left, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [h1, ← Fintype.sum_equiv (unitsProdRootsOfUnityEquiv K F hcop).toEquiv
    (fun x ↦ g (algebraMap K F (x.fst : K))) (fun u : Fˣ ↦ g (u : F)) fun ⟨r, u⟩ ↦ by
      change g (algebraMap K F (r : K)) = g (unitsProdRootsOfUnityEquiv K F hcop (r, u) : F)
      rw [unitsProdRootsOfUnityEquiv_apply, Units.val_mul]
      simpa using (hg (algebraMap K F r) u).symm]
  rw [Fintype.sum_prod_type_right]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
    natCard_rootsOfUnity_card_sub_one_div K F]

private theorem expSum_norm_sq_sum {F : Type*} [Field F] [Fintype F] {m : ℕ}
    [Fintype (rootsOfUnity m F)] :
    ∑ c : F, (‖expSum (m := m) c‖ ^ 2 : ℂ) =
      (Nat.card (rootsOfUnity m F) : ℂ) * (Nat.card F : ℂ) := by
  classical
  have hsq : ∀ c : F, (‖expSum (m := m) c‖ ^ 2 : ℂ) =
      ∑ v : rootsOfUnity m F,
        expSum (m := m) c * TauCeti.FiniteField.stdAddChar F (-(c * ((v : Fˣ) : F))) := fun c ↦ by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      ← Complex.star_def, expSum, star_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [Complex.star_def, ← AddChar.map_neg_eq_conj]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  trans ∑ _v : rootsOfUnity m F, (Nat.card F : ℂ)
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Fintype.sum_equiv (Equiv.mulRight₀ ((v : Fˣ) : F) (v : Fˣ).ne_zero) _
      (fun c : F ↦ expSum (m := m) c * TauCeti.FiniteField.stdAddChar F (-c)) fun c ↦ by
        simp only [Equiv.mulRight₀_apply]
        rw [expSum_mul c v]]
    have h2 : ∀ c : F, expSum (m := m) c * TauCeti.FiniteField.stdAddChar F (-c) =
        ∑ u : rootsOfUnity m F,
          TauCeti.FiniteField.stdAddChar F (c * (((u : Fˣ) : F) - 1)) := fun c ↦ by
      rw [expSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    simp_rw [h2]
    rw [Finset.sum_comm]
    simp_rw [AddChar.sum_mulShift _ (TauCeti.FiniteField.isPrimitive_stdAddChar F), sub_eq_zero]
    rw [Finset.sum_eq_single (1 : rootsOfUnity m F) (fun u _ hu ↦ by
      simp [show ((u : Fˣ) : F) ≠ 1 from fun h ↦ hu (Subtype.ext (Units.ext h))])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [OneMemClass.coe_one, Units.val_one, ↓reduceIte, Fintype.card_eq_nat_card]
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]

private theorem expSum_parseval {K F : Type*} [Field K] [Field F] [Fintype Kˣ] [Finite F]
    [Algebra K F] [Fintype (rootsOfUnity ((Nat.card F - 1) / (Nat.card K - 1)) F)]
    (hcop : Nat.Coprime ((Nat.card F - 1) / (Nat.card K - 1)) (Nat.card K - 1)) :
    ∑ r : Kˣ, ‖expSum (m := (Nat.card F - 1) / (Nat.card K - 1))
        (algebraMap K F (r : K))‖ ^ 2 =
      (Nat.card F : ℝ) - (((Nat.card F - 1) / (Nat.card K - 1) : ℕ) : ℝ) := by
  classical
  have : Finite K := Finite.of_injective _ (algebraMap K F).injective
  let := Fintype.ofFinite F
  let m := (Nat.card F - 1) / (Nat.card K - 1)
  have hm_pos : 0 < m := Nat.div_pos
    (Nat.sub_le_sub_right (Nat.card_le_card_of_injective _ (algebraMap K F).injective) 1)
    (Nat.sub_pos_of_lt Finite.one_lt_card)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have htot : ∑ c : F, (‖expSum (m := m) c‖ ^ 2 : ℂ) = (m : ℂ) * (Nat.card F : ℂ) := by
    rw [expSum_norm_sq_sum, natCard_rootsOfUnity_card_sub_one_div K F]
  have htotR : ∑ c : F, ‖expSum (m := m) c‖ ^ 2 = (m : ℝ) * (Nat.card F : ℝ) := by
    exact_mod_cast htot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), expSum_zero,
    natCard_rootsOfUnity_card_sub_one_div K F, Complex.norm_natCast,
    sum_nonzero_split hcop _ (fun c u ↦ by rw [expSum_mul]), nsmul_eq_mul] at htotR
  apply mul_left_cancel₀ hm0
  have hfin : (m : ℝ) * ∑ r : Kˣ, ‖expSum (m := m) (algebraMap K F (r : K))‖ ^ 2 =
      (m : ℝ) * ((Nat.card F : ℝ) - (m : ℝ)) := by
    dsimp only [m] at htotR ⊢
    linear_combination htotR
  convert hfin using 2

private theorem expSum_sq_sum {K F : Type*} [Field K] [Field F] [Fintype F] [Algebra K F]
    [Fintype (rootsOfUnity ((Nat.card F - 1) / (Nat.card K - 1)) F)] :
    ∑ c : F, expSum (m := (Nat.card F - 1) / (Nat.card K - 1)) c ^ 2 *
        TauCeti.FiniteField.stdAddChar F (-(2 * c)) =
      (Nat.card F : ℂ) * (Nat.card {u : rootsOfUnity ((Nat.card F - 1) / (Nat.card K - 1)) F //
        Algebra.norm K (2 - ((u : Fˣ) : F)) = 1} : ℂ) := by
  classical
  let m := (Nat.card F - 1) / (Nat.card K - 1)
  have h2 : ∀ c : F, expSum (m := m) c ^ 2 * TauCeti.FiniteField.stdAddChar F (-(2 * c)) =
      ∑ u : rootsOfUnity m F, ∑ v : rootsOfUnity m F,
        TauCeti.FiniteField.stdAddChar F (c * (((u : Fˣ) : F) + ((v : Fˣ) : F) - 2)) := fun c ↦ by
    rw [sq, mul_assoc, expSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
  simp_rw [h2]
  rw [Finset.sum_comm]
  trans ∑ u : rootsOfUnity m F,
      if Algebra.norm K (2 - ((u : Fˣ) : F)) = 1 then (Nat.card F : ℂ) else 0
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [AddChar.sum_mulShift _ (TauCeti.FiniteField.isPrimitive_stdAddChar F),
      Fintype.card_eq_nat_card, Nat.cast_ite, Nat.cast_zero]
    by_cases hE : Algebra.norm K (2 - ((u : Fˣ) : F)) = 1
    · simp only [hE, ↓reduceIte]
      have h20 : 2 - ((u : Fˣ) : F) ≠ 0 := fun h0 ↦
        zero_ne_one (by rw [← hE, h0, Algebra.norm_zero])
      let v₀ : rootsOfUnity m F := ⟨Units.mk0 _ h20,
        (mem_rootsOfUnity_iff_norm_eq_one (K := K) _).mpr hE⟩
      rw [Finset.sum_eq_single v₀ (fun v _ hne ↦ by
        simp only [ite_eq_right_iff]
        intro hv
        have hv0 : ((v₀ : Fˣ) : F) = 2 - ((u : Fˣ) : F) := rfl
        exact absurd (Subtype.ext (Units.ext (by rw [hv0]; linear_combination hv))) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [v₀]
    · simp only [hE, ↓reduceIte]
      refine Finset.sum_eq_zero fun v _ ↦ by
        simp only [ite_eq_right_iff]
        intro hv
        have hveq : 2 - ((u : Fˣ) : F) = ((v : Fˣ) : F) := by linear_combination -hv
        exact absurd (hveq ▸ (mem_rootsOfUnity_iff_norm_eq_one (K := K) _).mp v.prop) hE
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm,
      Nat.card_eq_fintype_card (α := {u : rootsOfUnity m F //
        Algebra.norm K (2 - ((u : Fˣ) : F)) = 1}), Fintype.card_subtype]

private theorem expSum_sq_mul_conj_sum {K F : Type*} [Field K] [Field F] [Fintype F]
    [Algebra K F] [Fintype (rootsOfUnity ((Nat.card F - 1) / (Nat.card K - 1)) F)] :
    ∑ c : F, expSum (m := (Nat.card F - 1) / (Nat.card K - 1)) c ^ 2 *
        star (expSum (m := (Nat.card F - 1) / (Nat.card K - 1)) (2 * c)) =
      (((Nat.card F - 1) / (Nat.card K - 1) : ℕ) : ℂ) * ((Nat.card F : ℂ) *
        (Nat.card {u : rootsOfUnity ((Nat.card F - 1) / (Nat.card K - 1)) F //
          Algebra.norm K (2 - ((u : Fˣ) : F)) = 1} : ℂ)) := by
  let m := (Nat.card F - 1) / (Nat.card K - 1)
  have hsq : ∀ c : F, expSum (m := m) c ^ 2 * star (expSum (m := m) (2 * c)) =
      ∑ w : rootsOfUnity m F,
        expSum (m := m) c ^ 2 *
          TauCeti.FiniteField.stdAddChar F (-(2 * c * ((w : Fˣ) : F))) := fun c ↦ by
    rw [show expSum (m := m) (2 * c) = ∑ w : rootsOfUnity m F,
      TauCeti.FiniteField.stdAddChar F (2 * c * ((w : Fˣ) : F)) from rfl,
      star_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [Complex.star_def, ← AddChar.map_neg_eq_conj]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  trans ∑ _w : rootsOfUnity m F,
      ∑ c : F, expSum (m := m) c ^ 2 * TauCeti.FiniteField.stdAddChar F (-(2 * c))
  · refine Finset.sum_congr rfl fun w _ ↦
      Fintype.sum_equiv (Equiv.mulRight₀ ((w : Fˣ) : F) (w : Fˣ).ne_zero) _ _ fun c ↦ by
        simp only [Equiv.mulRight₀_apply]
        rw [expSum_mul c w, mul_assoc]
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card,
      natCard_rootsOfUnity_card_sub_one_div K F, expSum_sq_sum (K := K)]

private theorem expSum_pair_count {K F : Type*} [Field K] [Field F] [Fintype Kˣ] [Finite F]
    [Algebra K F] [Fintype (rootsOfUnity ((Nat.card F - 1) / (Nat.card K - 1)) F)]
    (hcop : Nat.Coprime ((Nat.card F - 1) / (Nat.card K - 1)) (Nat.card K - 1)) :
    (Nat.card F : ℂ) * (Nat.card {u : rootsOfUnity ((Nat.card F - 1) / (Nat.card K - 1)) F //
        Algebra.norm K (2 - ((u : Fˣ) : F)) = 1} : ℂ) =
      (((Nat.card F - 1) / (Nat.card K - 1) : ℕ) : ℂ) ^ 2 +
      ∑ r : Kˣ, expSum (m := (Nat.card F - 1) / (Nat.card K - 1)) (algebraMap K F (r : K)) ^ 2 *
        star (expSum (m := (Nat.card F - 1) / (Nat.card K - 1))
          (algebraMap K F ((2 : K) * (r : K)))) := by
  classical
  have : Finite K := Finite.of_injective _ (algebraMap K F).injective
  let := Fintype.ofFinite F
  let m := (Nat.card F - 1) / (Nat.card K - 1)
  have hm_pos : 0 < m := Nat.div_pos
    (Nat.sub_le_sub_right (Nat.card_le_card_of_injective _ (algebraMap K F).injective) 1)
    (Nat.sub_pos_of_lt Finite.one_lt_card)
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hcount := expSum_sq_mul_conj_sum (K := K) (F := F)
  have h0 : expSum (m := m) (0 : F) ^ 2 * star (expSum (m := m) (2 * (0 : F))) = (m : ℂ) ^ 3 := by
    simp only [mul_zero, expSum_zero, star_natCast]
    rw [show Nat.card (rootsOfUnity m F) = m from natCard_rootsOfUnity_card_sub_one_div K F]
    ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), h0,
    sum_nonzero_split hcop _ (fun c u ↦ by rw [expSum_mul, ← mul_assoc, expSum_mul]),
    nsmul_eq_mul] at hcount
  apply mul_left_cancel₀ hm0
  have hfin : (m : ℂ) * ((Nat.card F : ℂ) * (Nat.card {u : rootsOfUnity m F //
      Algebra.norm K (2 - ((u : Fˣ) : F)) = 1} : ℂ)) = (m : ℂ) * ((m : ℂ) ^ 2 +
      ∑ r : Kˣ, expSum (m := m) (algebraMap K F (r : K)) ^ 2 *
        star (expSum (m := m) (2 * algebraMap K F (r : K)))) := by
    linear_combination hcount.symm
  convert hfin using 3
  refine Finset.sum_congr (congrArg _ (Subsingleton.elim _ _)) fun r _ ↦ ?_
  rw [map_mul, map_ofNat]

private theorem ge_four_ineq {r q : ℕ} (hr2 : 2 ≤ r) (hq4 : 4 ≤ q) :
    r ^ q ≤ ((r ^ q - 1) / (r - 1)) ^ 2 ∧
      (r ^ q) ^ 3 < (((r ^ q - 1) / (r - 1)) ^ 2 - r ^ q) ^ 2 := by
  have hmge : r ^ (q - 1) + r ^ (q - 2) ≤ (r ^ q - 1) / (r - 1) := by
    rw [← Nat.geomSum_eq hr2 q]
    have hsub : ({q - 2, q - 1} : Finset ℕ) ⊆ Finset.range q := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact Finset.mem_range.mpr (by omega)
    have hsum := Finset.sum_le_sum_of_subset (f := fun i ↦ r ^ i) hsub
    rw [Finset.sum_pair (by omega), add_comm] at hsum; exact hsum
  have hsq : r ^ (2 * q - 2) + 2 * r ^ (2 * q - 3) + r ^ (2 * q - 4) ≤
      ((r ^ q - 1) / (r - 1)) ^ 2 := by
    have h1 : (r ^ (q - 1) + r ^ (q - 2)) ^ 2 =
        r ^ (2 * q - 2) + 2 * r ^ (2 * q - 3) + r ^ (2 * q - 4) := by
      calc (r ^ (q - 1) + r ^ (q - 2)) ^ 2
            = r ^ (q - 1) * r ^ (q - 1) + 2 * (r ^ (q - 1) * r ^ (q - 2)) +
                r ^ (q - 2) * r ^ (q - 2) := by ring
        _ = _ := by
          rw [← pow_add, ← pow_add, ← pow_add, show q - 1 + (q - 1) = 2 * q - 2 by omega,
            show q - 1 + (q - 2) = 2 * q - 3 by omega, show q - 2 + (q - 2) = 2 * q - 4 by omega]
    exact h1 ▸ Nat.pow_le_pow_left hmge 2
  have hlt1 : r ^ q < 2 * r ^ (2 * q - 3) := by
    have hle : r ^ q ≤ r ^ (2 * q - 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpos : 0 < r ^ (2 * q - 3) := pow_pos (by omega) _
    omega
  have hgt : r ^ (2 * q - 2) < ((r ^ q - 1) / (r - 1)) ^ 2 - r ^ q := by omega
  have hle3 : (r ^ q) ^ 3 ≤ (r ^ (2 * q - 2)) ^ 2 := by
    rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨by omega, hle3.trans_lt (Nat.pow_lt_pow_left hgt (by omega))⟩

private theorem sum_sq_mul_shift_le {G : Type*} [Group G] [Fintype G]
    (S : G → ℝ) (u : G) {B : ℝ} (hB : ∑ r : G, S r ^ 2 ≤ B) :
    (∑ r : G, S r ^ 2 * S (u * r)) ^ 2 ≤ B ^ 3 := by
  set T := ∑ r : G, S r ^ 2
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h4le : ∑ r : G, (S r ^ 2) ^ 2 ≤ T ^ 2 := by
    calc ∑ r : G, (S r ^ 2) ^ 2 = ∑ r : G, S r ^ 2 * S r ^ 2 := by simp_rw [sq]
      _ ≤ ∑ r : G, S r ^ 2 * T := Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)) (sq_nonneg _)
      _ = T ^ 2 := by rw [← Finset.sum_mul, sq]
  have h2eq : ∑ r : G, S (u * r) ^ 2 = T :=
    Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun _ ↦ rfl
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ S r ^ 2) (fun r ↦ S (u * r))).trans
    (by rw [h2eq]; exact (mul_le_mul_of_nonneg_right h4le hT0).trans (by
      rw [show T ^ 2 * T = T ^ 3 by ring]; exact pow_le_pow_left₀ hT0 hB 3))

private theorem exists_norm_one_pair_char_two {K F : Type*} [Field K] [Field F] [Finite F]
    [Algebra K F] (hdeg : 2 ≤ Module.finrank K F) (h2 : (2 : K) = 0) :
    ∃ a : F, Algebra.norm K a = 1 ∧ Algebra.norm K (2 - a) = 1 ∧ a ≠ 1 := by
  have : Finite K := Finite.of_injective _ (algebraMap K F).injective
  have hr2 : 2 ≤ Nat.card K := Finite.one_lt_card
  have h2F : (2 : F) = 0 := by rw [← map_ofNat (algebraMap K F) 2, h2, map_zero]
  have hm1 : 1 < (Nat.card F - 1) / (Nat.card K - 1) := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := F), ← Nat.geomSum_eq hr2 _]
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (Module.finrank K F) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact Finset.mem_range.mpr (by omega)
    have hsum : Nat.card K ^ 0 + Nat.card K ^ 1 ≤
        ∑ i ∈ Finset.range (Module.finrank K F), Nat.card K ^ i := by
      simpa using Finset.sum_le_sum_of_subset (f := fun i ↦ Nat.card K ^ i) hsub
    simp only [pow_zero, pow_one] at hsum; omega
  have : Nontrivial (rootsOfUnity ((Nat.card F - 1) / (Nat.card K - 1)) F) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rwa [natCard_rootsOfUnity_card_sub_one_div K F])
  obtain ⟨u, hu1⟩ := exists_ne (1 : rootsOfUnity ((Nat.card F - 1) / (Nat.card K - 1)) F)
  have hnu : Algebra.norm K ((u : Fˣ) : F) = 1 :=
    (mem_rootsOfUnity_iff_norm_eq_one (K := K) _).mp u.prop
  refine ⟨((u : Fˣ) : F), hnu, ?_, fun h ↦ hu1 (Subtype.ext (Units.ext h))⟩
  have hneg : (2 : F) - ((u : Fˣ) : F) = ((u : Fˣ) : F) := by
    have : ((u : Fˣ) : F) + ((u : Fˣ) : F) = 0 := by rw [← two_mul, h2F, zero_mul]
    linear_combination h2F - this
  rwa [hneg]

private theorem exists_norm_one_pair_ge_four {K F : Type*} [Field K] [Field F] [Finite F]
    [Algebra K F] (hq4 : 4 ≤ Module.finrank K F)
    (hcop : Nat.Coprime ((Nat.card F - 1) / (Nat.card K - 1)) (Nat.card K - 1)) :
    ∃ a : F, Algebra.norm K a = 1 ∧ Algebra.norm K (2 - a) = 1 ∧ a ≠ 1 := by
  classical
  by_cases h2 : (2 : K) = 0
  · exact exists_norm_one_pair_char_two (by omega) h2
  have : Finite K := Finite.of_injective _ (algebraMap K F).injective
  let := Fintype.ofFinite Kˣ; let := Fintype.ofFinite F
  let m := (Nat.card F - 1) / (Nat.card K - 1)
  let := Fintype.ofFinite (rootsOfUnity m F)
  by_contra hnone; push Not at hnone
  have hE1 : Nat.card {u : rootsOfUnity m F // Algebra.norm K (2 - ((u : Fˣ) : F)) = 1} = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, show (Finset.univ.filter
        fun u : rootsOfUnity m F ↦ Algebra.norm K (2 - ((u : Fˣ) : F)) = 1) = {1} by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h2 ↦ Subtype.ext (Units.ext (hnone _
        ((mem_rootsOfUnity_iff_norm_eq_one (K := K) _).mp u.prop) h2)),
        fun h ↦ by rw [h]; simp [show (2 : F) - 1 = 1 by ring]⟩]
    simp
  have hcnt := expSum_pair_count (K := K) (F := F) hcop
  have hpar := expSum_parseval (K := K) (F := F) hcop
  let S : Kˣ → ℝ := fun r ↦ ‖expSum (m := m) (algebraMap K F (r : K))‖
  have h2u : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr h2
  have hR : |(m : ℝ) ^ 2 - (Nat.card F : ℝ)| ≤ ∑ r : Kˣ, S r ^ 2 * S (h2u.unit * r) := by
    rw [hE1, Nat.cast_one, mul_one] at hcnt
    have hdiff : ∑ r : Kˣ, expSum (m := m) (algebraMap K F (r : K)) ^ 2 *
        star (expSum (m := m) (algebraMap K F ((2 : K) * (r : K)))) =
        (((Nat.card F : ℝ) - (m : ℝ) ^ 2 : ℝ) : ℂ) := by
      rw [show (((Nat.card F : ℝ) - (m : ℝ) ^ 2 : ℝ) : ℂ) = (Nat.card F : ℂ) - (m : ℂ) ^ 2 by
        push_cast; rfl]
      linear_combination -hcnt
    have := norm_sum_le (s := Finset.univ) (f := fun r : Kˣ ↦
      expSum (m := m) (algebraMap K F (r : K)) ^ 2 *
        star (expSum (m := m) (algebraMap K F ((2 : K) * (r : K)))))
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at this
    exact this.trans (Finset.sum_le_sum fun r _ ↦ by
      simp only [S, norm_mul, norm_pow, norm_star, Units.val_mul, IsUnit.unit_spec]; rfl)
  have hCS : |(m : ℝ) ^ 2 - (Nat.card F : ℝ)| ^ 2 ≤ (Nat.card F : ℝ) ^ 3 :=
    (pow_le_pow_left₀ (abs_nonneg _) hR 2).trans
      (sum_sq_mul_shift_le S h2u.unit (by linarith [hpar, Nat.cast_nonneg (α := ℝ) m]))
  have hcard : Nat.card F = Nat.card K ^ Module.finrank K F :=
    Module.natCard_eq_pow_finrank (K := K) (V := F)
  obtain ⟨hle, hgt⟩ := ge_four_ineq (Finite.one_lt_card (α := K)) hq4
  rw [← hcard] at hle hgt
  have hbigR : (Nat.card F : ℝ) ^ 3 < |(m : ℝ) ^ 2 - (Nat.card F : ℝ)| ^ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]; exact_mod_cast hgt
  linarith

/-- **Lemma C.2** (Bender-Glauberman, Appendix C): for any proper finite-field extension `F / K`
with `gcd((|F| - 1) / (|K| - 1), |K| - 1) = 1`, there exists `a ∈ F` with `a ≠ 1` and
`N(a) = N(2 - a) = 1`. -/
theorem appendixC_exists_norm_one_pair {K F : Type*} [Field K] [Field F] [Algebra K F]
    (hdeg : 2 ≤ Module.finrank K F)
    (hcop : Nat.Coprime ((Nat.card F - 1) / (Nat.card K - 1)) (Nat.card K - 1)) :
    ∃ a : F, Algebra.norm K a = 1 ∧ Algebra.norm K (2 - a) = 1 ∧ a ≠ 1 := by
  have : Finite F := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    have hK1 : Nat.card K - 1 = 1 := by
      rw [Nat.card_eq_zero_of_infinite (α := F), Nat.zero_sub, Nat.zero_div] at hcop
      exact (Nat.coprime_zero_left (Nat.card K - 1)).mp hcop
    have : Finite K := Nat.finite_of_card_ne_zero (by omega)
    have hnotfin : ¬ Module.Finite K F := fun _ ↦
      have := Module.finite_of_finite K (M := F); not_finite F
    have := Module.finrank_of_infinite_dimensional hnotfin
    omega
  have : Finite K := Finite.of_injective _ (algebraMap K F).injective
  have hr2 : 2 ≤ Nat.card K := Finite.one_lt_card
  have hcard : Nat.card F = Nat.card K ^ Module.finrank K F :=
    Module.natCard_eq_pow_finrank (K := K) (V := F)
  by_cases h2 : (2 : K) = 0
  · exact exists_norm_one_pair_char_two hdeg h2
  · let := Fintype.ofFinite K
    have hchar2 : ringChar K ≠ 2 := fun h ↦ h2 (by
      have := ringChar.spec K 2; rw [h] at this; exact_mod_cast this.mpr dvd_rfl)
    have hrodd : Odd (Nat.card K) := by
      rw [← Fintype.card_eq_nat_card, Nat.odd_iff]
      exact FiniteField.odd_card_of_char_ne_two hchar2
    have hqcop : Nat.Coprime (Module.finrank K F) (Nat.card K - 1) :=
      (coprime_div_sub_one_iff hr2 _).mp (hcard ▸ hcop)
    have hqodd : Odd (Module.finrank K F) := Nat.not_even_iff_odd.mp fun hev ↦ by
      have h2K : 2 ∣ Nat.card K - 1 := by rcases hrodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
      have h2q : 2 ∣ Module.finrank K F := even_iff_two_dvd.mp hev
      exact absurd (Nat.dvd_gcd h2q h2K) (by rw [hqcop.gcd_eq_one]; decide)
    by_cases hq3 : Module.finrank K F = 3
    · exact exists_norm_one_pair_cubic hq3
    · exact exists_norm_one_pair_ge_four (by rcases hqodd with ⟨k, hk⟩; omega) hcop

end
end

/-! ### Concrete field-side checks -/

section

/-- Check at `p = 3, q = 2, F = GF(9)`: the norm kernel has order `4`, and coprimality fails. -/
example : Nat.card (rootsOfUnity ((3 ^ 2 - 1) / (3 - 1)) (GaloisField 3 2)) = 4 ∧
    ¬ Nat.Coprime ((3 ^ 2 - 1) / (3 - 1)) (3 - 1) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨?_, by decide⟩
  have h := natCard_rootsOfUnity_card_sub_one_div (ZMod 3) (GaloisField 3 2)
  rw [GaloisField.card 3 2 (by omega), Nat.card_zmod] at h
  simpa using h

/-- Check at `p = 3, q = 5`: `y = 1` cannot normalize `U` because `U` acts freely on `P \ {1}`. -/
example {G : Type*} [Group G] {P U : Subgroup G}
    (Pe : Multiplicative (GaloisField 3 5) ≃* P)
    (Ue : rootsOfUnity ((3 ^ 5 - 1) / (3 - 1)) (GaloisField 3 5) ≃* U)
    (hact : ∀ (z : GaloisField 3 5) (w : rootsOfUnity ((3 ^ 5 - 1) / (3 - 1)) (GaloisField 3 5)),
      (Ue w : G)⁻¹ * (Pe (Multiplicative.ofAdd z) : G) * (Ue w : G) =
        (Pe (Multiplicative.ofAdd (z * ((w : (GaloisField 3 5)ˣ) : GaloisField 3 5))) : G))
    (h1 : (Pe (Multiplicative.ofAdd (1 : GaloisField 3 5)) : G) ∈ Subgroup.normalizer (U : Set G)) :
    False := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard : Nat.card (rootsOfUnity ((3 ^ 5 - 1) / (3 - 1)) (GaloisField 3 5)) = 121 := by
    have h := natCard_rootsOfUnity_card_sub_one_div (ZMod 3) (GaloisField 3 5)
    rw [GaloisField.card 3 5 (by omega), Nat.card_zmod] at h
    simpa using h
  have : Nontrivial (rootsOfUnity ((3 ^ 5 - 1) / (3 - 1)) (GaloisField 3 5)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact appendixC_notMem_normalizer_U Pe Ue hact h1

end

end TauCeti.GroupTheory.OddOrder
