/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.Power
import TauCeti.Data.Nat.GCD

/-!
# The geometric extension degree of a polynomial

For a polynomial `P` over a field `k`, a *torsion ratio* is a quotient `α / β` of two roots of
`P` in a splitting field which has finite order. The *geometric extension degree*
`Polynomial.geometricExtensionDegree P` is the least common multiple of the orders of the torsion
ratios; it is `1` if there is no torsion ratio. It is the least `s > 0` such that the `s`-th powers
of the roots have no non-trivial torsion ratio. For an integer polynomial, apply it to the image in
`ℚ[X]`.

Motivation: let `P` be the characteristic polynomial of the Frobenius of an abelian variety over a
finite field. By Tate's theorem on endomorphisms, which is not used here, this number is the degree
of the least extension over which all geometric endomorphisms are defined.

## Main results

* `Polynomial.geometricExtensionDegree_dvd_iff`: over any field where `P` splits, the degree divides
  `s` exactly when `ρ ^ s = 1` for every torsion ratio `ρ`.
* `Polynomial.geometricExtensionDegree_dvd_of_rootSet_subset`,
  `Polynomial.geometricExtensionDegree_eq_of_rootSet_eq`: the degree is monotone for divisibility
  in the set of roots in a splitting field, and depends only on this set.
* `Polynomial.geometricExtensionDegree_eq_sInf`, `Polynomial.geometricExtensionDegree_eq_one_iff`:
  the degree is the least positive such `s`, and it is `1` exactly when every torsion ratio is `1`.
* `Polynomial.geometricExtensionDegree_dvd_iff_forall_pow_eq`,
  `Polynomial.geometricExtensionDegree_dvd_iff_forall_countP_eq`: the degree divides `s` exactly
  when, for every `t > 0`, passing from `s`-th to `(s * t)`-th powers creates no new coincidence
  between powers of roots.
* `Polynomial.geometricExtensionDegree_weilPower`: the degree of the `r`-th Weil power of a monic
  `P` whose geometric extension degree is `m` is `m / gcd m r`.
* `Polynomial.geometricExtensionDegree_eq_one_of_natDegree_le_one`,
  `Polynomial.geometricExtensionDegree_X_pow`: the degree is `1` for a polynomial of degree at most
  one and for `X ^ n`.
* `Polynomial.geometricExtensionDegree_map`: the degree does not change under a homomorphism of
  fields.
* `Polynomial.geometricExtensionDegree_dvd_of_dvd`, `Polynomial.geometricExtensionDegree_pow`: the
  degree of a divisor of a nonzero polynomial divides its degree, and a power `P ^ n` with `n ≠ 0`
  has the degree of `P`.

## References

* J. Tate, *Endomorphisms of abelian varieties over finite fields*, Invent. Math. 2 (1966), 134–144.
* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. École Norm. Sup. (4) 2
  (1969), Chapter 2.
* The LMFDB knowl `av.endomorphism_field` and the invariant `geometric_extension_degree` of its
  `av.fq` data: the degree of the least field of definition of all geometric endomorphisms. This
  file defines the number from the roots of `P` instead, and does not prove that the two agree.
-/

public section

open TauCeti

namespace Polynomial

variable {k : Type*} [Field k] {P : k[X]}

open scoped Classical Pointwise in
/-- The geometric extension degree of a polynomial `P` over a field: the least common multiple of
the orders of those quotients `α / β` of roots of `P` in its splitting field which have finite
order. It is `1` if there is no such quotient. See `geometricExtensionDegree_dvd_iff` for the
computation in any field where `P` splits. -/
noncomputable def geometricExtensionDegree (P : k[X]) : ℕ :=
  (((P.rootSet P.SplittingField).toFinset / (P.rootSet P.SplittingField).toFinset).filter
    IsOfFinOrder).lcm orderOf

open scoped Classical Pointwise in
/-- The defining formula of `geometricExtensionDegree`. -/
theorem geometricExtensionDegree_def (P : k[X]) :
    geometricExtensionDegree P =
      (((P.rootSet P.SplittingField).toFinset / (P.rootSet P.SplittingField).toFinset).filter
        IsOfFinOrder).lcm orderOf := by
  rw [geometricExtensionDegree]

/-- The geometric extension degree is positive. -/
theorem geometricExtensionDegree_pos (P : k[X]) : 0 < geometricExtensionDegree P := by
  classical
  rw [geometricExtensionDegree_def, Nat.pos_iff_ne_zero, Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨ρ, hρ, h⟩
  exact (Finset.mem_filter.1 hρ).2.orderOf_pos.ne' h

section Splits

variable {L : Type*} [Field L] [Algebra k L]

/-- If `P` splits over a field `L`, the geometric extension degree of `P` divides `s` exactly when
`(α / β) ^ s = 1` for all roots `α`, `β` of `P` in `L` whose quotient has finite order. -/
theorem geometricExtensionDegree_dvd_iff (hs : (P.map (algebraMap k L)).Splits) {s : ℕ} :
    geometricExtensionDegree P ∣ s ↔ ∀ α ∈ P.rootSet L, ∀ β ∈ P.rootSet L,
      IsOfFinOrder (α / β) → (α / β) ^ s = 1 := by
  classical
  have key : geometricExtensionDegree P ∣ s ↔ ∀ α ∈ P.rootSet P.SplittingField,
      ∀ β ∈ P.rootSet P.SplittingField, IsOfFinOrder (α / β) → (α / β) ^ s = 1 := by
    simp only [geometricExtensionDegree_def, Finset.lcm_dvd_iff, Finset.mem_filter, and_imp,
      orderOf_dvd_iff_pow_eq_one]
    simp only [← Finset.mem_coe, Finset.coe_div, Set.coe_toFinset, ← Set.image2_div,
      Set.forall_mem_image2]
  let φ := SplittingField.lift P hs
  have hinj : Function.Injective (φ : P.SplittingField →* L) := φ.toRingHom.injective
  rw [key, ← (SplittingField.splits P).image_rootSet φ]
  simp only [Set.forall_mem_image, ← map_div₀]
  refine forall₂_congr fun α _ ↦ forall₂_congr fun β _ ↦ imp_congr ?_ ?_
  · exact (hinj.isOfFinOrder_iff (x := α / β)).symm
  · rw [← map_pow, map_eq_one_iff φ φ.toRingHom.injective]

/-- The geometric extension degree is the least positive `s` such that `(α / β) ^ s = 1` for all
quotients of finite order of roots `α`, `β` of `P` in a field where `P` splits. -/
theorem geometricExtensionDegree_eq_sInf (hs : (P.map (algebraMap k L)).Splits) :
    geometricExtensionDegree P = sInf {s | 0 < s ∧ ∀ α ∈ P.rootSet L, ∀ β ∈ P.rootSet L,
      IsOfFinOrder (α / β) → (α / β) ^ s = 1} :=
  Eq.symm <| IsLeast.csInf_eq
    ⟨⟨geometricExtensionDegree_pos P, (geometricExtensionDegree_dvd_iff hs).1 dvd_rfl⟩,
      fun _ h ↦ Nat.le_of_dvd h.1 ((geometricExtensionDegree_dvd_iff hs).2 h.2)⟩

/-- The geometric extension degree is `1` exactly when every quotient of finite order of two
roots of `P`, in a field where `P` splits, is `1`. -/
theorem geometricExtensionDegree_eq_one_iff (hs : (P.map (algebraMap k L)).Splits) :
    geometricExtensionDegree P = 1 ↔ ∀ α ∈ P.rootSet L, ∀ β ∈ P.rootSet L,
      IsOfFinOrder (α / β) → α / β = 1 := by
  rw [← Nat.dvd_one, geometricExtensionDegree_dvd_iff hs]
  simp only [pow_one]

end Splits

section Domain

variable {L : Type*} [CommRing L] [IsDomain L] [Algebra k L]

/-- Let `P` split over an integral domain `L`, and let `Q` be a polynomial over a possibly different
base field. If every root of `P` in `L` is a root of `Q`, the geometric extension degree of `P`
divides that of `Q`. -/
theorem geometricExtensionDegree_dvd_of_rootSet_subset {k' : Type*} [Field k'] [Algebra k' L]
    {Q : k'[X]} (hP : (P.map (algebraMap k L)).Splits) (h : P.rootSet L ⊆ Q.rootSet L) :
    geometricExtensionDegree P ∣ geometricExtensionDegree Q := by
  -- Compare in a splitting field `M` of `Q` over the fraction field `F` of `L`.
  let F := FractionRing L
  have hPF : (P.map (algebraMap k F)).Splits := hP.of_isScalarTower F
  have hsub : P.rootSet F ⊆ Q.rootSet F := by
    rw [← hP.image_rootSet_algebraMap]
    rintro _ ⟨α, hα, rfl⟩
    exact rootSet_mapsTo (IsScalarTower.toAlgHom k' L F) (h hα)
  let M := (Q.map (algebraMap k' F)).SplittingField
  have hQ : (Q.map (algebraMap k' M)).Splits := by
    rw [IsScalarTower.algebraMap_eq k' F M, ← map_map]
    exact SplittingField.splits _
  have hmem : ∀ α ∈ P.rootSet F, algebraMap F M α ∈ Q.rootSet M := fun α hα ↦
    rootSet_mapsTo (IsScalarTower.toAlgHom k' F M) (hsub hα)
  refine (geometricExtensionDegree_dvd_iff hPF).2 fun α hα β hβ hfin ↦ (algebraMap F M).injective ?_
  rw [map_pow, map_div₀, map_one]
  refine (geometricExtensionDegree_dvd_iff hQ).1 dvd_rfl _ (hmem α hα) _ (hmem β hβ) ?_
  rw [← map_div₀]
  exact (algebraMap F M).toMonoidHom.isOfFinOrder hfin

/-- Polynomials which split over an integral domain `L` and have the same roots there have
the same geometric extension degree. -/
theorem geometricExtensionDegree_eq_of_rootSet_eq {k' : Type*} [Field k'] [Algebra k' L]
    {Q : k'[X]} (hP : (P.map (algebraMap k L)).Splits) (hQ : (Q.map (algebraMap k' L)).Splits)
    (h : P.rootSet L = Q.rootSet L) :
    geometricExtensionDegree P = geometricExtensionDegree Q :=
  Nat.dvd_antisymm (geometricExtensionDegree_dvd_of_rootSet_subset hP h.le)
    (geometricExtensionDegree_dvd_of_rootSet_subset hQ h.ge)

/-- If `P` splits over an integral domain `L`, the geometric extension degree of `P` divides `s`
exactly when, for all `t > 0` and all roots `α`, `β` of `P` in `L`, `α ^ (s * t) = β ^ (s * t)`
implies `α ^ s = β ^ s`. -/
theorem geometricExtensionDegree_dvd_iff_forall_pow_eq (hs : (P.map (algebraMap k L)).Splits)
    {s : ℕ} : geometricExtensionDegree P ∣ s ↔ ∀ t, 0 < t → ∀ α ∈ P.rootSet L,
      ∀ β ∈ P.rootSet L, α ^ (s * t) = β ^ (s * t) → α ^ s = β ^ s := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  -- The criterion by quotients holds in the fraction field `F` of `L`, so move the roots there.
  let F := FractionRing L
  have hsF : (P.map (algebraMap k F)).Splits := hs.of_isScalarTower F
  have himg : P.rootSet F = algebraMap L F '' P.rootSet L := hs.image_rootSet_algebraMap.symm
  have hroots : (∀ t, 0 < t → ∀ α ∈ P.rootSet L, ∀ β ∈ P.rootSet L,
      α ^ (s * t) = β ^ (s * t) → α ^ s = β ^ s) ↔ ∀ t, 0 < t → ∀ α ∈ P.rootSet F,
      ∀ β ∈ P.rootSet F, α ^ (s * t) = β ^ (s * t) → α ^ s = β ^ s := by
    simp only [himg, Set.forall_mem_image, ← map_pow,
      (FaithfulSMul.algebraMap_injective L F).eq_iff]
  rw [hroots, geometricExtensionDegree_dvd_iff hsF]
  constructor
  · intro h t ht α hα β hβ hpow
    have hst : s * t ≠ 0 := mul_ne_zero hs0 ht.ne'
    rcases eq_or_ne β 0 with rfl | hβ0
    · rw [zero_pow hst, pow_eq_zero_iff hst] at hpow
      rw [hpow]
    have hfin : IsOfFinOrder (α / β) := isOfFinOrder_iff_pow_eq_one.2
      ⟨s * t, Nat.pos_of_ne_zero hst, by rw [div_pow, hpow, div_self (pow_ne_zero _ hβ0)]⟩
    have h1 := h α hα β hβ hfin
    rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hβ0)] at h1
  · intro h α hα β hβ hfin
    have hβ0 : β ≠ 0 := fun hβ0 ↦ hfin.isUnit.ne_zero (by rw [hβ0, div_zero])
    have h1 : (α / β) ^ (s * orderOf (α / β)) = 1 := by
      rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hβ0)] at h1
    rw [div_pow, h _ hfin.orderOf_pos α hα β hβ h1, div_self (pow_ne_zero _ hβ0)]

/-- If `P` splits over an integral domain `L`, the geometric extension degree of `P` divides `s`
exactly when, for all `t > 0`, as many pairs of roots of `P` in `L`, counted with multiplicity, have
equal `(s * t)`-th powers as have equal `s`-th powers. -/
theorem geometricExtensionDegree_dvd_iff_forall_countP_eq [DecidableEq L]
    (hs : (P.map (algebraMap k L)).Splits) {s : ℕ} :
    geometricExtensionDegree P ∣ s ↔ ∀ t, 0 < t →
      (P.aroots L ×ˢ P.aroots L).countP (fun x ↦ x.1 ^ (s * t) = x.2 ^ (s * t)) =
        (P.aroots L ×ˢ P.aroots L).countP (fun x ↦ x.1 ^ s = x.2 ^ s) := by
  rw [geometricExtensionDegree_dvd_iff_forall_pow_eq hs]
  refine forall₂_congr fun t _ ↦ ?_
  set m := P.aroots L ×ˢ P.aroots L
  have hmono : ∀ x : L × L, x.1 ^ s = x.2 ^ s → x.1 ^ (s * t) = x.2 ^ (s * t) := fun x h ↦ by
    rw [pow_mul, pow_mul, h]
  have hfilter : m.countP (fun x ↦ x.1 ^ s = x.2 ^ s) =
      (m.filter fun x ↦ x.1 ^ (s * t) = x.2 ^ (s * t)).countP fun x ↦ x.1 ^ s = x.2 ^ s := by
    rw [Multiset.countP_filter]
    exact Multiset.countP_congr rfl fun x _ ↦ propext (iff_self_and.2 (hmono x))
  have hcard : m.countP (fun x ↦ x.1 ^ (s * t) = x.2 ^ (s * t)) =
      (m.filter fun x ↦ x.1 ^ (s * t) = x.2 ^ (s * t)).card :=
    Multiset.countP_eq_card_filter _ _
  rw [eq_comm, hfilter, hcard, Multiset.countP_eq_card]
  simp only [m, Multiset.mem_filter, Multiset.mem_product, mem_aroots', ← mem_rootSet',
    Prod.forall]
  grind

end Domain

/-- The geometric extension degree of a polynomial does not change under a homomorphism of
fields. -/
@[simp]
theorem geometricExtensionDegree_map {K : Type*} [Field K] (f : k →+* K) (P : k[X]) :
    geometricExtensionDegree (P.map f) = geometricExtensionDegree P := by
  let := f.toAlgebra
  rw [← f.algebraMap_toAlgebra]
  have hQ := SplittingField.splits (P.map (algebraMap k K))
  have hP : (P.map (algebraMap k (P.map (algebraMap k K)).SplittingField)).Splits := by
    rw [IsScalarTower.algebraMap_eq k K (P.map (algebraMap k K)).SplittingField, ← map_map]
    exact hQ
  exact geometricExtensionDegree_eq_of_rootSet_eq hQ hP (by simp only [rootSet_map])

/-- The geometric extension degree of a divisor of a nonzero polynomial `Q` divides that of `Q`. -/
theorem geometricExtensionDegree_dvd_of_dvd {Q : k[X]} (hQ : Q ≠ 0) (h : P ∣ Q) :
    geometricExtensionDegree P ∣ geometricExtensionDegree Q := by
  refine geometricExtensionDegree_dvd_of_rootSet_subset (SplittingField.splits P) fun α hα ↦ ?_
  exact mem_rootSet.2 ⟨hQ, aeval_eq_zero_of_dvd_aeval_eq_zero h (mem_rootSet.1 hα).2⟩

/-- A power `P ^ n` with `n ≠ 0` has the same geometric extension degree as `P`. -/
@[simp]
theorem geometricExtensionDegree_pow (P : k[X]) {n : ℕ} (hn : n ≠ 0) :
    geometricExtensionDegree (P ^ n) = geometricExtensionDegree P := by
  have hs := SplittingField.splits P
  refine geometricExtensionDegree_eq_of_rootSet_eq (L := P.SplittingField) ?_ hs ?_
  · rw [Polynomial.map_pow]
    exact hs.pow n
  · ext
    simp [mem_rootSet', Polynomial.map_pow, hn]

/-- The geometric extension degree of the `r`-th Weil power of a monic polynomial `P` is
`m / gcd m r`, where `m` is the geometric extension degree of `P`. -/
@[simp]
theorem geometricExtensionDegree_weilPower (hP : P.Monic) (r : ℕ) :
    geometricExtensionDegree (weilPower hP r) =
      geometricExtensionDegree P / (geometricExtensionDegree P).gcd r := by
  have hs : (P.map (algebraMap k P.SplittingField)).Splits := SplittingField.splits P
  refine Nat.dvd_right_iff_eq.1 fun s ↦ ?_
  rw [← Nat.dvd_mul_left_iff_div_gcd_dvd (geometricExtensionDegree_pos P).ne',
    geometricExtensionDegree_dvd_iff hs,
    geometricExtensionDegree_dvd_iff (splits_map_weilPower hP hs r),
    rootSet_weilPower_of_splits hP hs]
  simp only [Set.forall_mem_image, ← div_pow, ← pow_mul, isOfFinOrder_pow]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · simp only [hr, or_false]

/-- If the geometric extension degree of a monic polynomial divides `r`, its `r`-th Weil power
has geometric extension degree `1`. -/
theorem geometricExtensionDegree_weilPower_eq_one_of_dvd (hP : P.Monic) {r : ℕ}
    (h : geometricExtensionDegree P ∣ r) : geometricExtensionDegree (weilPower hP r) = 1 := by
  rw [geometricExtensionDegree_weilPower, Nat.gcd_eq_left h,
    Nat.div_self (geometricExtensionDegree_pos P)]

/-- A polynomial of degree at most one has geometric extension degree `1`. -/
theorem geometricExtensionDegree_eq_one_of_natDegree_le_one (h : P.natDegree ≤ 1) :
    geometricExtensionDegree P = 1 := by
  refine (geometricExtensionDegree_eq_one_iff (SplittingField.splits P)).2 fun α hα β hβ hfin ↦ ?_
  have hcard := (ncard_rootSet_le P P.SplittingField).trans h
  obtain rfl : α = β := (Set.ncard_le_one_iff (P.rootSet_finite _)).1 hcard hα hβ
  exact div_self fun h0 ↦ hfin.isUnit.ne_zero (by rw [h0, div_zero])

/-- A constant polynomial has geometric extension degree `1`. -/
@[simp]
theorem geometricExtensionDegree_C (a : k) : geometricExtensionDegree (C a) = 1 :=
  geometricExtensionDegree_eq_one_of_natDegree_le_one (by simp)

/-- The zero polynomial has geometric extension degree `1`. -/
@[simp]
theorem geometricExtensionDegree_zero : geometricExtensionDegree (0 : k[X]) = 1 :=
  geometricExtensionDegree_eq_one_of_natDegree_le_one (by simp)

/-- The polynomial `1` has geometric extension degree `1`. -/
@[simp]
theorem geometricExtensionDegree_one : geometricExtensionDegree (1 : k[X]) = 1 :=
  geometricExtensionDegree_eq_one_of_natDegree_le_one (by simp)

/-- A linear polynomial `X - a` has geometric extension degree `1`. -/
@[simp]
theorem geometricExtensionDegree_X_sub_C (a : k) : geometricExtensionDegree (X - C a) = 1 :=
  geometricExtensionDegree_eq_one_of_natDegree_le_one (natDegree_X_sub_C_le a)

/-- The polynomial `X` has geometric extension degree `1`. -/
@[simp]
theorem geometricExtensionDegree_X : geometricExtensionDegree (X : k[X]) = 1 :=
  geometricExtensionDegree_eq_one_of_natDegree_le_one natDegree_X_le

/-- `X ^ n` has geometric extension degree `1`. -/
@[simp]
theorem geometricExtensionDegree_X_pow (n : ℕ) :
    geometricExtensionDegree (X ^ n : k[X]) = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [geometricExtensionDegree_pow X hn, geometricExtensionDegree_X]

end Polynomial
