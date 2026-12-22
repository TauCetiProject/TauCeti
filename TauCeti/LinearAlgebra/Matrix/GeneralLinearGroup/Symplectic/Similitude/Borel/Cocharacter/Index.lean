/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Index
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Borel.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Cocharacter
-- Non-public, used only in the proofs: counting cosets through a function, membership in a
-- conjugate subgroup, the elements of the conjugates of the Klingen level, and the index of a line
-- congruence subgroup in the Borel subgroup.
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.GroupTheory.Index.NatCard
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Borel.LineCongruence
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.KlingenLevel.Cocharacter

/-!
# Indices of the conjugates of the Klingen level by the cocharacters

Let `R` be a commutative ring that embeds into a commutative ring `K`, let `ϖ : R` have invertible
image `π` in `K`, and let `f` be a homomorphism from `R` to a field. Let `Π` be the image in
`GSp(l ⊕ l, K)` of the Klingen level at `i : l`, and let `t = μ_{inl i}(π)` for the Klingen
cocharacter `μ_{inl i}`.

Let `x` be a similitude over `R` that maps `e_i` to `e_j` and `f_i` to a multiple of `e_{j.swap}`,
and let `B` be the Borel subgroup. With `N` the number of elements of `R ⧸ (ϖ)`, this file computes
```
[B ∩ x Π x⁻¹ : B ∩ x Π x⁻¹ ∩ (x t) Π (x t)⁻¹] = N ^ (sum of the weights of μ_j before j.swap),
```
where "before" refers to the flag order `e_0 < … < e_{g-1} < f_{g-1} < … < f_0`. The exponent is
`2g - a` for the basis vector `e_a` and `a` for the basis vector `f_a`. For `GSp₄` and the basis
vectors `e_0, e_1, f_1, f_0` it is `4, 3, 1, 0`.

The elements of the smaller group are the `b` in the larger one for which the column of `b` with
index `j.swap` is divisible by `ϖ²` at `j` and by `ϖ` at the other indices different from `j.swap`.
Modulo `ϖ`, this column is arbitrary before `j.swap`, which gives the index of a line congruence
subgroup (`TauCeti.GSp.relIndex_lineCongruenceSubgroup`). Suppose that it vanishes modulo `ϖ`
outside `j.swap`. If `j` comes before `j.swap`, then the entry at `j`, divided by `ϖ`, is arbitrary
modulo `ϖ`. If `j` comes after `j.swap`, then the entry at `j` is `0`, because `b` lies in `B`.

## Main results

* `TauCeti.GSp.relIndex_conjAct_klingenCocharacter`: the index above.
* `TauCeti.GSp.sum_klingenWeight_inl`, `TauCeti.GSp.sum_klingenWeight_inr`: its exponent.

## References

* V. Pilloni, *Higher coherent cohomology and p-adic modular forms of singular weights*, Duke
  Math. J. 169 (2020), no. 9, 1647–1807, §5.1.
-/

public section

open Matrix
open scoped Pointwise

namespace TauCeti

namespace GSp

variable {l R : Type*} [Fintype l] [LinearOrder l] [CommRing R] {j : l ⊕ l}
  {J L : Subgroup (GSp l R)}

/-! ### The index of a conjugate of the Klingen level -/

variable {ϖ : R}

/-- Let `b` and `b'` be elements of the Borel subgroup whose columns with index `j.swap` vanish
outside `j.swap` modulo an ideal `I`. The entry of `b⁻¹ b'` at `(j, j.swap)` lies in `I²` exactly
when `b'_{j, j.swap} b_{j.swap, j.swap} - b_{j, j.swap} b'_{j.swap, j.swap}` does. -/
private theorem inv_mul_apply_swap_mem_sq_iff {I : Ideal R} {b b' : GSp l R} (hb : b ∈ borel l R)
    (hb' : b' ∈ borel l R) (hbI : b ∈ (lineCongruenceSubgroup j.swap I).comap (GSp l R).subtype)
    (hbI' : b' ∈ (lineCongruenceSubgroup j.swap I).comap (GSp l R).subtype) :
    ((b⁻¹ * b' : GSp l R) : GL (l ⊕ l) R).val j j.swap ∈ I ^ 2 ↔
      (b' : GL (l ⊕ l) R).val j j.swap * (b : GL (l ⊕ l) R).val j.swap j.swap -
        (b : GL (l ⊕ l) R).val j j.swap * (b' : GL (l ⊕ l) R).val j.swap j.swap ∈ I ^ 2 := by
  -- For `h = b⁻¹ b'`, the entry of `b' = b h` at `(j, j.swap)` is
  -- `b_{j, j} h_{j, j.swap} + b_{j, j.swap} h_{j.swap, j.swap}` modulo `I²`.
  have h₁ := (I ^ 2).mul_mem_right ((b : GL (l ⊕ l) R).val j.swap j.swap) <|
    mul_apply_swap_sub_mem_sq (N := b⁻¹ * b') (mem_lineCongruenceSubgroup_iff.1 hbI)
      (mem_lineCongruenceSubgroup_iff.1 (mul_mem (inv_mem hbI) hbI'))
  have h₂ : (b' : GL (l ⊕ l) R).val j.swap j.swap = (b : GL (l ⊕ l) R).val j.swap j.swap *
      ((b⁻¹ * b' : GSp l R) : GL (l ⊕ l) R).val j.swap j.swap := by
    have h := congrArg (fun u : l ⊕ l → Rˣ ↦ (u j.swap : R)) <|
      map_mul (borelDiag l R) ⟨b, hb⟩ ⟨b⁻¹ * b', mul_mem (inv_mem hb) hb'⟩
    simpa using h
  obtain ⟨u, hu⟩ := (isUnit_apply_self_of_mem_borel hb j).mul
    (isUnit_apply_self_of_mem_borel hb j.swap)
  rw [← Ideal.unit_mul_mem_iff_mem (I ^ 2) u.isUnit, hu]
  rw [mul_inv_cancel_left] at h₁
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · convert (I ^ 2).add_mem h₁ h using 1
    rw [h₂]
    ring
  · convert (I ^ 2).sub_mem h h₁ using 1
    rw [h₂]
    ring

/-- Let `J` be as in `TauCeti.GSp.relIndex_lineCongruenceSubgroup`, with `j` before `j.swap` in flag
order. Among the elements of `J` whose column with index `j.swap` vanishes outside `j.swap` modulo
`ϖ`, those whose entry at `(j, j.swap)` is divisible by `ϖ²` form a subgroup of index `|R ⧸ (ϖ)|`:
the coset of `b` is determined by `(b_{j, j.swap} / ϖ) b_{j.swap, j.swap}⁻¹` modulo `ϖ`. -/
private theorem relIndex_inf_lineCongruenceSubgroup (hϖ : ϖ ∈ nonZeroDivisors R)
    (hJB : J ≤ borel l R)
    (hJ : borel l R ⊓ (lineCongruenceSubgroup j ⊥).comap (GSp l R).subtype ≤ J)
    (hj : flagRank l j < flagRank l j.swap)
    (hL : ∀ b ∈ J, b ∈ L ↔ ∀ d, ϖ ^ klingenWeight j d ∣ (b : GL (l ⊕ l) R).val d j.swap) :
    (L ⊓ J).relIndex
        ((lineCongruenceSubgroup j.swap (Ideal.span {ϖ})).comap (GSp l R).subtype ⊓ J) =
      Nat.card (R ⧸ Ideal.span {ϖ}) := by
  set Γ := (lineCongruenceSubgroup j.swap (Ideal.span {ϖ})).comap (GSp l R).subtype ⊓ J
  have hjj : j ≠ j.swap := fun h ↦ hj.ne (congrArg _ h)
  have hΓ {b : GSp l R} (hb : b ∈ Γ) {d} (hd : d ≠ j.swap) :
      ϖ ∣ (b : GL (l ⊕ l) R).val d j.swap :=
    Ideal.mem_span_singleton.1 (mem_lineCongruenceSubgroup_iff.1 hb.1 d hd)
  choose z hz using fun b : Γ ↦ hΓ b.property hjj
  let u (b : Γ) : Rˣ := borelDiag l R ⟨b, hJB b.property.2⟩ j.swap
  have hu (b : Γ) : ((b : GSp l R) : GL (l ⊕ l) R).val j.swap j.swap = u b := by simp [u]
  rw [Subgroup.relIndex_eq_natCard_of_surjective
    (f := fun b : Γ ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (↑(u b)⁻¹ * z b))]
  · intro r
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨b, hb, h⟩ := exists_mem_apply_swap_eq_of_borel_inf_le hJ
      (x := Pi.single j.swap 1 + Pi.single j (ϖ * r)) (by simp [hjj.symm]) fun d hd ↦ by
        simp [show d ≠ j.swap by rintro rfl; exact lt_irrefl _ hd,
          show d ≠ j by rintro rfl; exact lt_asymm hj hd]
    have hbΓ : b ∈ Γ := ⟨mem_lineCongruenceSubgroup_iff.2 fun d hd ↦ by
      by_cases hd' : d = j <;> simp [h, hd, hd', hjj, Ideal.mem_span_singleton], hb⟩
    have hu₁ : u ⟨b, hbΓ⟩ = 1 := Units.ext <| (hu ⟨b, hbΓ⟩).symm.trans (by simp [h, hjj.symm])
    have hz₁ : z ⟨b, hbΓ⟩ = r := (mul_cancel_left_mem_nonZeroDivisors hϖ).1 <|
      (hz ⟨b, hbΓ⟩).symm.trans (by simp [h, hjj])
    exact ⟨⟨b, hbΓ⟩, by simp [hu₁, hz₁]⟩
  · intro b b'
    have hbb' : (b : GSp l R)⁻¹ * b' ∈ Γ := mul_mem (inv_mem b.property) b'.property
    have hbJ : (b : GSp l R)⁻¹ * b' ∈ J := hbb'.2
    have h₁ : (b : GSp l R)⁻¹ * b' ∈ L ⊓ J ↔
        ϖ ^ 2 ∣ (((b : GSp l R)⁻¹ * b' : GSp l R) : GL (l ⊕ l) R).val j j.swap := by
      rw [Subgroup.mem_inf, and_iff_left hbJ, hL _ hbJ]
      refine ⟨fun H ↦ by simpa using H j, fun H d ↦ ?_⟩
      by_cases hd : d = j
      · simpa [hd] using H
      by_cases hd' : d = j.swap
      · simp [hd']
      · simpa [klingenWeight_of_ne hd hd'] using hΓ hbb' hd'
    have h₂ := inv_mul_apply_swap_mem_sq_iff (hJB b.property.2) (hJB b'.property.2) b.property.1
      b'.property.1
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, Ideal.mem_span_singleton, hz b, hz b',
      hu, hu] at h₂
    have h₃ : ϖ * z b' * u b - ϖ * z b * u b' =
        ϖ * (↑(u b')⁻¹ * z b' - ↑(u b)⁻¹ * z b) * ↑(u b * u b') := by
      rw [Units.val_mul]
      linear_combination ϖ * z b * u b' * (u b).inv_mul - ϖ * z b' * u b * (u b').inv_mul
    rw [eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    rw [h₁, h₂, h₃, Units.dvd_mul_right, pow_two, dvd_cancel_left_mem_nonZeroDivisors hϖ]

/-- Let `J` be as in `TauCeti.GSp.relIndex_lineCongruenceSubgroup`. The elements of `J` whose column
with index `j.swap` is divisible by `ϖ²` at `j` and by `ϖ` at the other indices different from
`j.swap` form a subgroup of index `|R ⧸ (ϖ)| ^ s`, where `s` is the sum of the weights of `μ_j` at
the indices before `j.swap` in flag order. -/
private theorem relIndex_eq_pow_sum_klingenWeight (hϖ : ϖ ∈ nonZeroDivisors R)
    (hJB : J ≤ borel l R)
    (hJ : borel l R ⊓ (lineCongruenceSubgroup j ⊥).comap (GSp l R).subtype ≤ J)
    (hL : ∀ b ∈ J, b ∈ L ↔ ∀ d, ϖ ^ klingenWeight j d ∣ (b : GL (l ⊕ l) R).val d j.swap) :
    L.relIndex J = Nat.card (R ⧸ Ideal.span {ϖ}) ^
      ∑ d with flagRank l d < flagRank l j.swap, klingenWeight j d := by
  have h₁ := relIndex_lineCongruenceSubgroup hJB hJ (Ideal.span {ϖ})
  set L₁ := (lineCongruenceSubgroup j.swap (Ideal.span {ϖ})).comap (GSp l R).subtype
  -- The weights before `j.swap` are `1`, except for the weight `2` at `j`.
  have hsum : ∑ d with flagRank l d < flagRank l j.swap, klingenWeight j d =
      (Finset.univ.filter fun d ↦ flagRank l d < flagRank l j.swap).card +
        if flagRank l j < flagRank l j.swap then 1 else 0 := by
    have h (d) (hd : d ∈ Finset.univ.filter fun d ↦ flagRank l d < flagRank l j.swap) :
        klingenWeight j d = 1 + if d = j then 1 else 0 := by
      have hd' : d ≠ j.swap := by rintro rfl; exact lt_irrefl _ (Finset.mem_filter.1 hd).2
      by_cases hdj : d = j
      · simp [hdj]
      · simp [klingenWeight_of_ne hdj hd', hdj]
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.sum_ite_eq']
    simp
  have hle : L ⊓ J ≤ L₁ ⊓ J := fun b ⟨hb, hbJ⟩ ↦ ⟨mem_lineCongruenceSubgroup_iff.2 fun d hd ↦
    Ideal.mem_span_singleton.2 <|
      (dvd_pow_self ϖ (klingenWeight_eq_zero_iff.not.2 hd)).trans ((hL b hbJ).1 hb d), hbJ⟩
  rw [hsum, pow_add, ← h₁, ← Subgroup.inf_relIndex_right L, ← Subgroup.inf_relIndex_right L₁]
  split_ifs with hj
  · rw [← Subgroup.relIndex_mul_relIndex _ _ _ hle inf_le_right,
      relIndex_inf_lineCongruenceSubgroup hϖ hJB hJ hj hL, pow_one, mul_comm]
  · rw [pow_zero, mul_one]
    refine congrArg (·.relIndex J) (le_antisymm hle fun b ⟨hb, hbJ⟩ ↦
      ⟨(hL b hbJ).2 fun d ↦ ?_, hbJ⟩)
    by_cases hd' : d = j.swap
    · simp [hd']
    by_cases hd : d = j
    · -- `j` comes after `j.swap`, so the entry vanishes.
      rw [hd, mem_borel_iff_blockTriangular.1 (hJB hbJ) ((not_lt.1 hj).lt_of_ne fun h ↦
        hd' (hd.trans (flagRank_injective l h).symm))]
      exact dvd_zero _
    · rw [klingenWeight_of_ne hd hd', pow_one, ← Ideal.mem_span_singleton]
      exact mem_lineCongruenceSubgroup_iff.1 hb d hd'

section Borel

variable {K F : Type*} [CommRing K] [Algebra R K] [Field F] {f : R →+* F} {π : Kˣ} {i : l}

/-- **The index of a conjugate of the Klingen level in the Borel subgroup.** Let `R` be a
commutative ring that embeds into `K`, let `ϖ : R` have invertible image `π` in `K`, and let `Π` be
the image in `GSp(l ⊕ l, K)` of the Klingen level at `i`. Let `x` be a similitude over `R` that maps
`e_i` to `e_j` and `f_i` to a multiple of `e_{j.swap}`, and let `t = μ_{inl i}(π)`. The index of
`B ∩ x Π x⁻¹ ∩ (x t) Π (x t)⁻¹` in `B ∩ x Π x⁻¹` is `|R ⧸ (ϖ)| ^ s`, where `s` is the sum of the
weights of `μ_j` at the indices before `j.swap` in flag order. The exponent `s` is computed in
`TauCeti.GSp.sum_klingenWeight_inl` and `TauCeti.GSp.sum_klingenWeight_inr`. -/
theorem relIndex_conjAct_klingenCocharacter (hinj : Function.Injective (algebraMap R K))
    (hπ : algebraMap R K ϖ = π) {x : GSp l R}
    (hx : ((x : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single (Sum.inl i) 1 =
      Pi.single j 1) {u : R}
    (hx' : ((x : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single (Sum.inr i) 1 =
      Pi.single j.swap u) :
    (ConjAct.toConjAct (map l (algebraMap R K) x * klingenCocharacter l K (Sum.inl i) π) •
      (klingenLevel l f i).map (map l (algebraMap R K))).relIndex
        (borel l K ⊓ ConjAct.toConjAct (map l (algebraMap R K) x) •
          (klingenLevel l f i).map (map l (algebraMap R K))) =
      Nat.card (R ⧸ Ideal.span {ϖ}) ^
        ∑ d with flagRank l d < flagRank l j.swap, klingenWeight j d := by
  -- The larger group comes from `B ∩ x Π x⁻¹` over `R`.
  have hJ : borel l K ⊓ ConjAct.toConjAct (map l (algebraMap R K) x) •
      (klingenLevel l f i).map (map l (algebraMap R K)) =
        (borel l R ⊓ ConjAct.toConjAct x • klingenLevel l f i).map (map l (algebraMap R K)) := by
    ext p
    simp only [Subgroup.mem_inf, Subgroup.mem_conjAct_smul_iff, Subgroup.mem_map]
    constructor
    · rintro ⟨hpB, k, hk, hkp⟩
      have hp : map l (algebraMap R K) (x * k * x⁻¹) = p := by
        rw [map_mul, map_mul, hkp, map_inv]
        group
      refine ⟨x * k * x⁻¹, ⟨?_, by simpa [mul_assoc] using hk⟩, hp⟩
      rwa [← comap_borel hinj, Subgroup.mem_comap, hp]
    · rintro ⟨b, ⟨hb, hb'⟩, rfl⟩
      exact ⟨map_mem_borel _ hb, _, hb', by simp⟩
  rw [hJ, ← Subgroup.relIndex_comap]
  refine relIndex_eq_pow_sum_klingenWeight (mem_nonZeroDivisors_iff_right.2 fun y hy ↦ hinj ?_)
    inf_le_left (fun b ⟨hb, hb'⟩ ↦ Subgroup.mem_inf.2 ⟨hb, ?_⟩) fun b hb ↦ ?_
  · simpa [hπ] using congrArg (algebraMap R K) hy
  · rw [Subgroup.mem_conjAct_smul_iff, inv_mul_mul_mem_klingenLevel_iff hx]
    exact fun d hd ↦ by simpa using congrArg f (mem_lineCongruenceSubgroup_iff.1 hb' d hd)
  · rw [Subgroup.mem_comap, map_mem_conjAct_smul_map_klingenLevel_iff hinj hπ hx hx' hb.2]

end Borel

/-! ### The exponents -/

/-- The weights of `μ_{inr a}` at the indices before `inl a` in flag order add up to the number of
elements of `l` that are less than `a`. -/
theorem sum_klingenWeight_inr (a : l) :
    ∑ d with flagRank l d < flagRank l (Sum.inl a), klingenWeight (Sum.inr a) d =
      (Finset.univ.filter (· < a)).card := by
  rw [Finset.sum_filter, Fintype.sum_sum_type, Finset.card_filter]
  simp only [flagRank_inl_lt_inl_iff, not_flagRank_inr_lt_inl, ite_false, Finset.sum_const_zero,
    add_zero]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs with h
  · simp [klingenWeight_def, h.ne]
  · rfl

/-- The weights of `μ_{inl a}` at the indices before `inr a` in flag order add up to `2g - n`, where
`g` is the number of elements of `l` and `n` is the number of those that are less than `a`. -/
theorem sum_klingenWeight_inl (a : l) :
    ∑ d with flagRank l d < flagRank l (Sum.inr a), klingenWeight (Sum.inl a) d =
      2 * Fintype.card l - (Finset.univ.filter (· < a)).card := by
  -- The weights at the other indices are `1` at `inr b` for `b < a` and `0` at `inr a`.
  have h : ∑ d with ¬flagRank l d < flagRank l (Sum.inr a), klingenWeight (Sum.inl a) d =
      (Finset.univ.filter (· < a)).card := by
    rw [Finset.sum_filter, Fintype.sum_sum_type, Finset.card_filter]
    simp only [flagRank_inl_lt_inr, flagRank_inr_lt_inr_iff, not_true_eq_false, ite_false,
      Finset.sum_const_zero, zero_add, not_lt]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    obtain hb | rfl | hb := lt_trichotomy b a
    · simp [klingenWeight_def, hb.ne, hb.le, hb]
    · simp [klingenWeight_def]
    · simp [hb.not_ge, hb.not_gt]
  rw [← sum_klingenWeight (Sum.inl a), ← Finset.sum_filter_add_sum_filter_not Finset.univ
    fun d ↦ flagRank l d < flagRank l (Sum.inr a), h, Nat.add_sub_cancel]

end GSp

end TauCeti
