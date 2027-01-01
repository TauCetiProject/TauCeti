/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.Algebra.Group.Submonoid.NSMulSaturation
public import TauCeti.RingTheory.MvPowerSeries.GenFun
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Rat.Floor
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Data.Rat.NumDenDvd

/-!
# Lattice points of simplicial cones and half-open parallelepipeds

Let `α` be a finite family of vectors `αₖ : ι → ℕ`. Its *simplicial monoid* `M(α)` consists of the
vectors of natural numbers having a positive multiple that is a natural combination of the `αₖ`;
equivalently, they are the combinations `∑ₖ bₖ αₖ` with rational coefficients `bₖ ≥ 0` whose
coordinates are natural numbers. If the `αₖ` are linearly independent, these are the lattice points
of the simplicial cone spanned by the `αₖ`, and the *interior* `M⁺(α)`, where all `bₖ` are positive,
consists of the lattice points of its relative interior.

Splitting each coefficient into an integer and a fractional part shows that `M(α)` is covered by the
translates of the half-open parallelepiped `D(α)`, where `0 ≤ bₖ < 1`, by natural combinations of
the `αₖ`, and `M⁺(α)` by those of the opposite one `D⁺(α)`, where `0 < bₖ ≤ 1`. If the `αₖ` are
linearly independent, the translates are disjoint, so they tile `M(α)` and `M⁺(α)`. If the index
type `ι` of the coordinates is finite, then both parallelepipeds are finite, so for linearly
independent `αₖ` the generating functions of `M(α)` and `M⁺(α)` are polynomials divided by
`∏ₖ (1 - x^(αₖ))`. For any finite family, the map `β ↦ ∑ₖ αₖ - β` exchanges `D(α)` and `D⁺(α)`;
this symmetry is the source of the reciprocity between a rational cone and its interior.

All four sets are instances of `TauCeti.ratCombinations I α`, the vectors of natural numbers that
are combinations of `α` with rational coefficients in the set `I`, for `I` one of `[0, ∞)`,
`(0, ∞)`, `[0, 1)` and `(0, 1]`.

## Main definitions

* `TauCeti.ratCombinations I α`: combinations with coefficients in `I`.
* `TauCeti.simplicialMonoid α`, `TauCeti.simplicialInterior α`: `M(α)` and `M⁺(α)`.
* `TauCeti.fundamentalParallelepiped α`, `TauCeti.fundamentalParallelepipedBar α`: `D(α)` and
  `D⁺(α)`.

## Main results

* `TauCeti.finite_fundamentalParallelepiped`, `TauCeti.finite_fundamentalParallelepipedBar`:
  for vectors with finitely many coordinates, the parallelepipeds are finite.
* `TauCeti.fundamentalParallelepipedBar_eq_image`: `D⁺(α) = ∑ₖ αₖ - D(α)`.
* `TauCeti.bijOn_add_fundamentalParallelepiped`,
  `TauCeti.bijOn_add_fundamentalParallelepipedBar`: the tilings, for a linearly independent family.
* `TauCeti.genFun_simplicialMonoid_mul_prod`, `TauCeti.genFun_simplicialInterior_mul_prod`:
  the generating functions, with denominators cleared, for a linearly independent family of vectors
  with finitely many coordinates.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., Cambridge University Press, 2012,
  §4.5.
* M. Beck and S. Robins, *Computing the Continuous Discretely*, 2nd ed., Springer, 2015, §3.3.
-/

public section

open Finset

namespace TauCeti

variable {ι κ : Type*} [Fintype κ]

/-! ### Rational combinations with restricted coefficients -/

/-- The vectors of natural numbers that are rational combinations `∑ₖ bₖ αₖ` of the family `α`
with all coefficients `bₖ` in the set `I`. -/
def ratCombinations (I : Set ℚ) (α : κ → ι → ℕ) : Set (ι → ℕ) :=
  {γ | ∃ b : κ → ℚ, (∀ k, b k ∈ I) ∧ ∀ i, (γ i : ℚ) = ∑ k, b k * α k i}

variable {I J : Set ℚ} {α : κ → ι → ℕ} {γ : ι → ℕ}

theorem mem_ratCombinations :
    γ ∈ ratCombinations I α ↔
      ∃ b : κ → ℚ, (∀ k, b k ∈ I) ∧ ∀ i, (γ i : ℚ) = ∑ k, b k * α k i :=
  Iff.rfl

@[gcongr]
theorem ratCombinations_mono (h : I ⊆ J) : ratCombinations I α ⊆ ratCombinations J α :=
  fun _ ⟨b, hb, hγ⟩ => ⟨b, fun k => h (hb k), hγ⟩

/-- A combination with coefficients at most `1` is bounded by the sum of the family. -/
theorem le_sum_of_mem_ratCombinations (hI : I ⊆ Set.Iic 1) (hγ : γ ∈ ratCombinations I α) :
    γ ≤ ∑ k, α k := by
  obtain ⟨b, hb, hγ⟩ := hγ
  intro i
  have : (γ i : ℚ) ≤ ((∑ k, α k i : ℕ) : ℚ) := by
    rw [hγ, Nat.cast_sum]
    exact sum_le_sum fun k _ => mul_le_of_le_one_left (Nat.cast_nonneg _) (hI (hb k))
  simpa using Nat.cast_le.1 this

/-- For vectors with finitely many coordinates, if all elements of `I` are at most `1`, then the set
of combinations with coefficients in `I` is finite. -/
theorem finite_ratCombinations [Finite ι] (hI : I ⊆ Set.Iic 1) (α : κ → ι → ℕ) :
    (ratCombinations I α).Finite := by
  have := Fintype.ofFinite ι
  classical
  exact (Set.finite_Iic (∑ k, α k)).subset fun _ => le_sum_of_mem_ratCombinations hI

/-- If `I` is contained in `[0, 1]`, then the vectors `∑ₖ αₖ - β`, for `β` a combination with
coefficients in `I`, are exactly the combinations with all coefficients `bₖ` satisfying
`1 - bₖ ∈ I`. -/
theorem image_sum_sub_ratCombinations (hI : I ⊆ Set.Icc 0 1) (α : κ → ι → ℕ) :
    (fun β => ∑ k, α k - β) '' ratCombinations I α = ratCombinations ((1 - ·) ⁻¹' I) α := by
  have key {I : Set ℚ} (hI : I ⊆ Set.Iic 1) {β : ι → ℕ} (hβ : β ∈ ratCombinations I α) :
      ∑ k, α k - β ∈ ratCombinations ((1 - ·) ⁻¹' I) α := by
    have hle := le_sum_of_mem_ratCombinations hI hβ
    obtain ⟨b, hb, hβ⟩ := hβ
    refine ⟨fun k => 1 - b k, fun k => by simpa using hb k, fun i => ?_⟩
    rw [Pi.sub_apply, Nat.cast_sub (hle i), hβ]
    simp [sub_mul, sum_sub_distrib]
  apply Set.Subset.antisymm
  · rintro _ ⟨β, hβ, rfl⟩
    exact key (fun x hx => (hI hx).2) hβ
  · intro γ hγ
    have hJ : (1 - ·) ⁻¹' I ⊆ Set.Iic (1 : ℚ) := fun x hx => by
      simpa using (hI hx).1
    refine ⟨∑ k, α k - γ, ?_,
      funext fun i => tsub_tsub_cancel_of_le (le_sum_of_mem_ratCombinations hJ hγ i)⟩
    simpa [Set.preimage_preimage] using key hJ hγ

/-- Let `I` consist of nonnegative rational numbers, and let `J` be exactly the set of sums of an
element of `I` and a natural number. Then the combinations with coefficients in `J` are exactly the
sums of a combination with coefficients in `I` and a natural combination of the family. -/
theorem image_add_ratCombinations (hI : I ⊆ Set.Ici 0)
    (h : (fun p : ℚ × ℕ => p.1 + p.2) '' (I ×ˢ Set.univ) = J) (α : κ → ι → ℕ) :
    (fun p : (ι → ℕ) × (κ → ℕ) => p.1 + ∑ k, p.2 k • α k) ''
      (ratCombinations I α ×ˢ Set.univ) = ratCombinations J α := by
  subst h
  ext γ
  constructor
  · rintro ⟨⟨β, a⟩, ⟨⟨b, hb, hβ⟩, -⟩, rfl⟩
    exact ⟨fun k => b k + a k, fun k => ⟨(b k, a k), ⟨hb k, Set.mem_univ _⟩, rfl⟩, fun i => by
      simp [hβ, add_mul, sum_add_distrib]⟩
  · rintro ⟨c, hc, hγ⟩
    choose p hp hpc using hc
    have hγ' (i : ι) : (γ i : ℚ) =
        ∑ k, (p k).1 * α k i + ((∑ k, (p k).2 • α k) i : ℕ) := by
      simp [hγ, ← hpc, add_mul, sum_add_distrib]
    have hle : ∑ k, (p k).2 • α k ≤ γ := fun i => by
      have : 0 ≤ ∑ k, (p k).1 * (α k i : ℚ) :=
        sum_nonneg fun k _ => mul_nonneg (hI (hp k).1) (Nat.cast_nonneg _)
      exact_mod_cast (le_add_of_nonneg_left this).trans_eq (hγ' i).symm
    refine ⟨(γ - ∑ k, (p k).2 • α k, fun k => (p k).2),
      ⟨⟨fun k => (p k).1, fun k => (hp k).1, fun i => ?_⟩, Set.mem_univ _⟩,
      funext fun i => tsub_add_cancel_of_le (hle i)⟩
    dsimp only
    rw [Pi.sub_apply, Nat.cast_sub (hle i), hγ', add_sub_cancel_right]

/-- For a linearly independent family, if sums of an element of `I` and a natural number are
pairwise different, then so are the sums of a combination with coefficients in `I` and a natural
combination of the family. -/
theorem injOn_add_ratCombinations (hα : LinearIndependent ℚ fun k i => (α k i : ℚ))
    (h : Set.InjOn (fun p : ℚ × ℕ => p.1 + p.2) (I ×ˢ Set.univ)) :
    Set.InjOn (fun p : (ι → ℕ) × (κ → ℕ) => p.1 + ∑ k, p.2 k • α k)
      (ratCombinations I α ×ˢ Set.univ) := by
  rintro ⟨β, a⟩ ⟨⟨b, hb, hβ⟩, -⟩ ⟨β', a'⟩ ⟨⟨b', hb', hβ'⟩, -⟩ heq
  have hcoeff : (fun k => b k + (a k : ℚ)) = fun k => b' k + (a' k : ℚ) := by
    refine linearIndependent_iff_injective_fintypeLinearCombination.1 hα (funext fun i => ?_)
    have := congrArg (Nat.cast (R := ℚ)) (congrFun heq i)
    simpa [Fintype.linearCombination_apply, hβ, hβ', add_mul, sum_add_distrib] using this
  have hab (k : κ) : (b k, a k) = (b' k, a' k) :=
    h ⟨hb k, Set.mem_univ _⟩ ⟨hb' k, Set.mem_univ _⟩ (congrFun hcoeff k)
  obtain rfl : b = b' := funext fun k => congrArg Prod.fst (hab k)
  obtain rfl : a = a' := funext fun k => congrArg Prod.snd (hab k)
  exact Prod.ext (funext fun i => by exact_mod_cast (hβ i).trans (hβ' i).symm) rfl

/-- Combinations with nonnegative rational coefficients, multiplied by a common denominator:
if `I` consists of nonnegative rational numbers, then `γ` is a combination with coefficients in `I`
exactly when some positive multiple `n • γ` is a natural combination `∑ₖ cₖ αₖ` with all `cₖ / n`
in `I`. -/
theorem mem_ratCombinations_iff_exists_nsmul (hI : I ⊆ Set.Ici 0) :
    γ ∈ ratCombinations I α ↔
      ∃ n : ℕ, 0 < n ∧ ∃ c : κ → ℕ, (∀ k, (c k / n : ℚ) ∈ I) ∧ n • γ = ∑ k, c k • α k := by
  constructor
  · rintro ⟨b, hb, hγ⟩
    obtain ⟨n, c, hn, hc⟩ := exists_nat_mul_eq_natCast univ fun k _ => hI (hb k)
    refine ⟨n, hn, c, fun k => ?_, funext fun i => ?_⟩
    · rw [← hc k (mem_univ k), mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')]
      exact hb k
    · have : ((n * γ i : ℕ) : ℚ) = ((∑ k, c k * α k i : ℕ) : ℚ) := by
        simp only [Nat.cast_mul, hγ, Nat.cast_sum, mul_sum, ← hc _ (mem_univ _), mul_assoc]
      simpa using Nat.cast_injective this
  · rintro ⟨n, hn, c, hc, hγ⟩
    refine ⟨fun k => c k / n, hc, fun i => ?_⟩
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have := congrArg (Nat.cast (R := ℚ)) (congrFun hγ i)
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Finset.sum_apply, Nat.cast_sum] at this
    simp_rw [div_mul_eq_mul_div, ← sum_div]
    rw [← this, mul_div_cancel_left₀ _ hn']

section Rescaling

variable {κ' : Type*} [Fintype κ'] {β : κ' → ι → ℕ}

/-- Let `I` be closed under multiplication by positive rationals. If each member of `α` is a
positive rational multiple of the corresponding member of `β` after reindexing by `e`, then every
combination of `α` with coefficients in `I` is a combination of `β` with coefficients in `I`. -/
theorem ratCombinations_subset_of_equiv_pos_smul (hI : ∀ x ∈ I, ∀ c : ℚ, 0 < c → x * c ∈ I)
    (e : κ ≃ κ') {q : κ → ℚ} (hq : ∀ k, 0 < q k)
    (h : ∀ k, (fun i => (α k i : ℚ)) = q k • fun i => (β (e k) i : ℚ)) :
    ratCombinations I α ⊆ ratCombinations I β := by
  intro γ hγ
  obtain ⟨b, hb, hγ⟩ := mem_ratCombinations.1 hγ
  refine mem_ratCombinations.2 ⟨fun j => b (e.symm j) * q (e.symm j),
    fun j => hI _ (hb _) _ (hq _), fun i => ?_⟩
  rw [hγ i]
  refine Fintype.sum_equiv e (fun k => b k * (α k i : ℚ))
    (fun j => b (e.symm j) * q (e.symm j) * (β j i : ℚ)) fun k => ?_
  have hk := congrFun (h k) i
  simp only [Pi.smul_apply, smul_eq_mul] at hk
  simp [hk, mul_assoc]

/-- Let `I` be closed under multiplication by positive rationals. If each member of `α` is a
positive rational multiple of the corresponding member of `β` after reindexing, then `α` and `β`
have the same combinations with coefficients in `I`. -/
theorem ratCombinations_eq_of_equiv_pos_smul (hI : ∀ x ∈ I, ∀ c : ℚ, 0 < c → x * c ∈ I)
    (e : κ ≃ κ') {q : κ → ℚ} (hq : ∀ k, 0 < q k)
    (h : ∀ k, (fun i => (α k i : ℚ)) = q k • fun i => (β (e k) i : ℚ)) :
    ratCombinations I α = ratCombinations I β := by
  refine (ratCombinations_subset_of_equiv_pos_smul hI e hq h).antisymm
    (ratCombinations_subset_of_equiv_pos_smul hI e.symm (q := fun j => (q (e.symm j))⁻¹)
      (fun j => inv_pos.2 (hq _)) fun j =>
        (eq_inv_smul_iff₀ (hq (e.symm j)).ne').2
          (by simpa only [Equiv.apply_symm_apply] using (h (e.symm j)).symm))

end Rescaling

/-! ### The simplicial monoid and its interior -/

/-- The simplicial monoid `M(α)` of a finite family `α` of vectors of natural numbers: the vectors
having a positive multiple that is a natural combination of the family. -/
def simplicialMonoid (α : κ → ι → ℕ) : AddSubmonoid (ι → ℕ) :=
  (AddSubmonoid.closure (Set.range α)).nsmulSaturation

/-- The interior `M⁺(α)` of the simplicial monoid of `α`: the vectors having a positive multiple
that is a natural combination of the family with all coefficients positive. -/
def simplicialInterior (α : κ → ι → ℕ) : Set (ι → ℕ) :=
  {γ | ∃ n : ℕ, 0 < n ∧ ∃ c : κ → ℕ, (∀ k, 0 < c k) ∧ n • γ = ∑ k, c k • α k}

omit [Fintype κ] in
/-- The simplicial monoid is the saturation of the additive submonoid generated by the family. -/
theorem simplicialMonoid_eq_nsmulSaturation (α : κ → ι → ℕ) :
    simplicialMonoid α = (AddSubmonoid.closure (Set.range α)).nsmulSaturation :=
  (rfl)

theorem mem_simplicialMonoid :
    γ ∈ simplicialMonoid α ↔ ∃ n : ℕ, 0 < n ∧ ∃ c : κ → ℕ, n • γ = ∑ k, c k • α k := by
  simp [simplicialMonoid, AddSubmonoid.mem_closure_range_iff_of_fintype]

theorem mem_simplicialInterior :
    γ ∈ simplicialInterior α ↔
      ∃ n : ℕ, 0 < n ∧ ∃ c : κ → ℕ, (∀ k, 0 < c k) ∧ n • γ = ∑ k, c k • α k :=
  Iff.rfl

/-- The simplicial monoid consists of the combinations with nonnegative rational coefficients. -/
theorem coe_simplicialMonoid (α : κ → ι → ℕ) :
    (simplicialMonoid α : Set (ι → ℕ)) = ratCombinations (Set.Ici 0) α := by
  ext γ
  rw [SetLike.mem_coe, mem_simplicialMonoid, mem_ratCombinations_iff_exists_nsmul subset_rfl]
  simp only [Set.mem_Ici, div_nonneg, Nat.cast_nonneg, implies_true, true_and]

/-- The interior of the simplicial monoid consists of the combinations with positive rational
coefficients. -/
theorem simplicialInterior_eq_ratCombinations (α : κ → ι → ℕ) :
    simplicialInterior α = ratCombinations (Set.Ioi 0) α := by
  ext γ
  rw [mem_simplicialInterior, mem_ratCombinations_iff_exists_nsmul Set.Ioi_subset_Ici_self]
  refine exists_congr fun n => and_congr_right fun hn => exists_congr fun c => ?_
  simp [div_pos_iff_of_pos_right, hn]

/-- The interior of the simplicial monoid is contained in the simplicial monoid. -/
theorem simplicialInterior_subset_simplicialMonoid (α : κ → ι → ℕ) :
    simplicialInterior α ⊆ simplicialMonoid α := by
  rw [coe_simplicialMonoid, simplicialInterior_eq_ratCombinations]
  exact ratCombinations_mono Set.Ioi_subset_Ici_self

omit [Fintype κ] in
/-- The members of the family belong to its simplicial monoid. -/
@[simp]
theorem apply_mem_simplicialMonoid (α : κ → ι → ℕ) (k : κ) : α k ∈ simplicialMonoid α :=
  AddSubmonoid.le_nsmulSaturation (AddSubmonoid.subset_closure ⟨k, rfl⟩)

/-- For a finite coordinate type `ι`, the simplicial monoid of the unit vectors `Pi.single k 1`,
each having `1` in coordinate `k` and `0` elsewhere, is all of `ℕ^ι`. -/
@[simp]
theorem simplicialMonoid_single [Finite ι] [DecidableEq ι] :
    simplicialMonoid (fun k : ι => (Pi.single k (1 : ℕ) : ι → ℕ)) = ⊤ := by
  have := Fintype.ofFinite ι
  refine eq_top_iff.2 fun γ _ => ?_
  refine (mem_simplicialMonoid (α := fun k : ι => (Pi.single k (1 : ℕ) : ι → ℕ))).2
    ⟨1, Nat.one_pos, γ, ?_⟩
  ext i
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

omit [Fintype κ] in
/-- A simplicial monoid contains every vector having a positive multiple in it. -/
theorem nsmulSaturated_simplicialMonoid (α : κ → ι → ℕ) :
    (simplicialMonoid α).NSMulSaturated :=
  AddSubmonoid.nsmulSaturated_nsmulSaturation

omit [Fintype κ] in
/-- The simplicial monoid is the least saturated additive submonoid containing the family. -/
theorem simplicialMonoid_le_iff {S : AddSubmonoid (ι → ℕ)} (hS : S.NSMulSaturated) :
    simplicialMonoid α ≤ S ↔ ∀ k, α k ∈ S := by
  simp only [simplicialMonoid, AddSubmonoid.nsmulSaturation_le_iff_le hS, AddSubmonoid.closure_le,
    Set.range_subset_iff, SetLike.mem_coe]

section Rescaling

variable {κ' : Type*} [Fintype κ'] {β : κ' → ι → ℕ}

omit [Fintype κ] [Fintype κ'] in
/-- If each member of `α` is a rational multiple of the corresponding member of `β`
after reindexing, then the simplicial monoid of `α` is contained in that of `β`. -/
theorem simplicialMonoid_le_of_equiv_smul (e : κ ≃ κ') {q : κ → ℚ}
    (h : ∀ k, (fun i => (α k i : ℚ)) = q k • fun i => (β (e k) i : ℚ)) :
    simplicialMonoid α ≤ simplicialMonoid β := by
  have key (x y : ι → ℕ) (r : ℚ) (hr : 0 ≤ r) (hxy : ∀ i, (x i : ℚ) = r * (y i : ℚ)) :
      ∃ n m : ℕ, 0 < n ∧ n • x = m • y := by
    obtain ⟨n, c, hn, hc⟩ :=
      exists_nat_mul_eq_natCast (Finset.univ : Finset Unit) (x := fun _ => r) (fun _ _ => hr)
    refine ⟨n, c (), hn, funext fun i => ?_⟩
    have hc0 : (n : ℚ) * r = (c () : ℚ) := hc () (Finset.mem_univ _)
    exact_mod_cast (show ((n • x) i : ℚ) = ((c () • y) i : ℚ) by
      simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      rw [hxy i, ← mul_assoc, hc0])
  refine (simplicialMonoid_le_iff (nsmulSaturated_simplicialMonoid β)).2 fun k => ?_
  rcases le_or_gt 0 (q k) with hqk | hqk
  · obtain ⟨n, m, hn, hnm⟩ := key (α k) (β (e k)) (q k) hqk
      (fun i => by simpa using congrFun (h k) i)
    rw [simplicialMonoid_eq_nsmulSaturation, AddSubmonoid.mem_nsmulSaturation]
    refine ⟨n, hn, ?_⟩
    rw [hnm]
    exact (AddSubmonoid.closure (Set.range β)).nsmul_mem
      (AddSubmonoid.subset_closure ⟨e k, rfl⟩) m
  · -- A negative multiple of a natural vector is natural only when it is zero.
    have hα : α k = 0 := by
      ext i
      have hi : (α k i : ℚ) = q k * (β (e k) i : ℚ) := by simpa using congrFun (h k) i
      have hle : (α k i : ℚ) ≤ 0 := by
        rw [hi]
        exact mul_nonpos_of_nonpos_of_nonneg hqk.le (Nat.cast_nonneg _)
      exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)
    rw [hα]
    exact (simplicialMonoid β).zero_mem

omit [Fintype κ] [Fintype κ'] in
/-- A reindexed positive rational rescaling of a family, indexed by any type, has the same
simplicial monoid. -/
theorem simplicialMonoid_eq_of_equiv_pos_smul (e : κ ≃ κ') {q : κ → ℚ}
    (hq : ∀ k, 0 < q k) (h : ∀ k, (fun i => (α k i : ℚ)) = q k • fun i => (β (e k) i : ℚ)) :
    simplicialMonoid α = simplicialMonoid β :=
  le_antisymm
    (simplicialMonoid_le_of_equiv_smul e h)
    (simplicialMonoid_le_of_equiv_smul e.symm (q := fun j => (q (e.symm j))⁻¹) fun j =>
      (eq_inv_smul_iff₀ (hq (e.symm j)).ne').2
        (by simpa only [Equiv.apply_symm_apply] using (h (e.symm j)).symm))

/-- A reindexed positive rational rescaling of a family has the same interior. -/
theorem simplicialInterior_eq_of_equiv_pos_smul (e : κ ≃ κ') {q : κ → ℚ} (hq : ∀ k, 0 < q k)
    (h : ∀ k, (fun i => (α k i : ℚ)) = q k • fun i => (β (e k) i : ℚ)) :
    simplicialInterior α = simplicialInterior β := by
  rw [simplicialInterior_eq_ratCombinations, simplicialInterior_eq_ratCombinations]
  exact ratCombinations_eq_of_equiv_pos_smul
    (fun x hx c hc => Set.mem_Ioi.2 (mul_pos (Set.mem_Ioi.1 hx) hc)) e hq h

end Rescaling

/-! ### Half-open parallelepipeds -/

/-- The half-open parallelepiped `D(α)` of a finite family of vectors: the vectors of natural
numbers `∑ₖ bₖ αₖ` with rational coefficients `0 ≤ bₖ < 1`. -/
def fundamentalParallelepiped (α : κ → ι → ℕ) : Set (ι → ℕ) :=
  ratCombinations (Set.Ico 0 1) α

/-- The opposite half-open parallelepiped `D⁺(α)` of a finite family of vectors: the vectors of
natural numbers `∑ₖ bₖ αₖ` with rational coefficients `0 < bₖ ≤ 1`. -/
def fundamentalParallelepipedBar (α : κ → ι → ℕ) : Set (ι → ℕ) :=
  ratCombinations (Set.Ioc 0 1) α

/-- The half-open parallelepiped consists of the combinations with coefficients in `[0, 1)`. -/
theorem fundamentalParallelepiped_eq_ratCombinations (α : κ → ι → ℕ) :
    fundamentalParallelepiped α = ratCombinations (Set.Ico 0 1) α :=
  (rfl)

/-- The opposite half-open parallelepiped consists of the combinations with coefficients in
`(0, 1]`. -/
theorem fundamentalParallelepipedBar_eq_ratCombinations (α : κ → ι → ℕ) :
    fundamentalParallelepipedBar α = ratCombinations (Set.Ioc 0 1) α :=
  (rfl)

theorem mem_fundamentalParallelepiped :
    γ ∈ fundamentalParallelepiped α ↔
      ∃ b : κ → ℚ, (∀ k, 0 ≤ b k ∧ b k < 1) ∧ ∀ i, (γ i : ℚ) = ∑ k, b k * α k i :=
  Iff.rfl

theorem mem_fundamentalParallelepipedBar :
    γ ∈ fundamentalParallelepipedBar α ↔
      ∃ b : κ → ℚ, (∀ k, 0 < b k ∧ b k ≤ 1) ∧ ∀ i, (γ i : ℚ) = ∑ k, b k * α k i :=
  Iff.rfl

/-- The half-open parallelepiped is contained in the simplicial monoid. -/
theorem fundamentalParallelepiped_subset_simplicialMonoid (α : κ → ι → ℕ) :
    fundamentalParallelepiped α ⊆ simplicialMonoid α := by
  rw [coe_simplicialMonoid]
  exact ratCombinations_mono Set.Ico_subset_Ici_self

/-- The opposite half-open parallelepiped is contained in the interior of the simplicial monoid. -/
theorem fundamentalParallelepipedBar_subset_simplicialInterior (α : κ → ι → ℕ) :
    fundamentalParallelepipedBar α ⊆ simplicialInterior α := by
  rw [simplicialInterior_eq_ratCombinations]
  exact ratCombinations_mono Set.Ioc_subset_Ioi_self

@[simp]
theorem zero_mem_fundamentalParallelepiped (α : κ → ι → ℕ) :
    0 ∈ fundamentalParallelepiped α :=
  mem_fundamentalParallelepiped.2 ⟨0, by simp, by simp⟩

@[simp]
theorem sum_mem_fundamentalParallelepipedBar (α : κ → ι → ℕ) :
    ∑ k, α k ∈ fundamentalParallelepipedBar α :=
  mem_fundamentalParallelepipedBar.2 ⟨1, by simp, by simp⟩

/-- For vectors with finitely many coordinates, the half-open parallelepiped is finite. -/
theorem finite_fundamentalParallelepiped [Finite ι] (α : κ → ι → ℕ) :
    (fundamentalParallelepiped α).Finite :=
  finite_ratCombinations (Set.Ico_subset_Iio_self.trans Set.Iio_subset_Iic_self) α

/-- For vectors with finitely many coordinates, the opposite half-open parallelepiped is finite. -/
theorem finite_fundamentalParallelepipedBar [Finite ι] (α : κ → ι → ℕ) :
    (fundamentalParallelepipedBar α).Finite :=
  finite_ratCombinations Set.Ioc_subset_Iic_self α

/-- **The two half-open parallelepipeds are exchanged by `β ↦ ∑ₖ αₖ - β`** (Stanley,
Lemma 4.5.12). The family need not be linearly independent. -/
theorem fundamentalParallelepipedBar_eq_image (α : κ → ι → ℕ) :
    fundamentalParallelepipedBar α =
      (fun β => ∑ k, α k - β) '' fundamentalParallelepiped α := by
  rw [fundamentalParallelepiped, image_sum_sub_ratCombinations Set.Ico_subset_Icc_self,
    Set.preimage_const_sub_Ico, sub_self, sub_zero, fundamentalParallelepipedBar]

/-! ### Tilings by half-open parallelepipeds -/

/-- The sums of a vector of the half-open parallelepiped and a natural combination of the family are
exactly the vectors of the simplicial monoid. The family need not be linearly independent. -/
theorem image_add_fundamentalParallelepiped (α : κ → ι → ℕ) :
    (fun p : (ι → ℕ) × (κ → ℕ) => p.1 + ∑ k, p.2 k • α k) ''
      (fundamentalParallelepiped α ×ˢ Set.univ) = simplicialMonoid α := by
  rw [coe_simplicialMonoid]
  exact image_add_ratCombinations Set.Ico_subset_Ici_self image_add_natCast_Ico_prod_univ α

/-- The sums of a vector of the opposite half-open parallelepiped and a natural combination of the
family are exactly the vectors of the interior of the simplicial monoid. The family need not be
linearly independent. -/
theorem image_add_fundamentalParallelepipedBar (α : κ → ι → ℕ) :
    (fun p : (ι → ℕ) × (κ → ℕ) => p.1 + ∑ k, p.2 k • α k) ''
      (fundamentalParallelepipedBar α ×ˢ Set.univ) = simplicialInterior α := by
  rw [simplicialInterior_eq_ratCombinations]
  exact image_add_ratCombinations (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self)
    image_add_natCast_Ioc_prod_univ α

/-- **The half-open parallelepiped tiles the simplicial monoid** (Stanley, Lemma 4.5.7): for a
linearly independent family, `(β, a) ↦ β + ∑ₖ aₖ αₖ` is a bijection from `D(α) × ℕ^κ` onto
`M(α)`. -/
theorem bijOn_add_fundamentalParallelepiped
    (hα : LinearIndependent ℚ fun k i => (α k i : ℚ)) :
    Set.BijOn (fun p : (ι → ℕ) × (κ → ℕ) => p.1 + ∑ k, p.2 k • α k)
      (fundamentalParallelepiped α ×ˢ Set.univ) (simplicialMonoid α) := by
  rw [← image_add_fundamentalParallelepiped]
  exact (injOn_add_ratCombinations hα (injOn_add_natCast (I := Set.Ico (0 : ℚ) 1)
    fun _ hx _ hy => (sub_le_self _ hy.1).trans_lt hx.2)).bijOn_image

/-- **The opposite half-open parallelepiped tiles the interior of the simplicial monoid** (Stanley,
Lemma 4.5.7): for a linearly independent family, `(β, a) ↦ β + ∑ₖ aₖ αₖ` is a bijection from
`D⁺(α) × ℕ^κ` onto `M⁺(α)`. -/
theorem bijOn_add_fundamentalParallelepipedBar
    (hα : LinearIndependent ℚ fun k i => (α k i : ℚ)) :
    Set.BijOn (fun p : (ι → ℕ) × (κ → ℕ) => p.1 + ∑ k, p.2 k • α k)
      (fundamentalParallelepipedBar α ×ˢ Set.univ) (simplicialInterior α) := by
  rw [← image_add_fundamentalParallelepipedBar]
  exact (injOn_add_ratCombinations hα (injOn_add_natCast (I := Set.Ioc (0 : ℚ) 1)
    fun _ hx _ hy => (sub_lt_self _ hy.1).trans_le hx.2)).bijOn_image

/-! ### Generating functions -/

section GenFun

open MvPowerSeries

variable (R : Type*) [CommRing R] [Finite ι]

/-- **The generating function of a simplicial monoid** (Stanley, Corollary 4.5.8): for a linearly
independent family of vectors with finitely many coordinates,
`M(α)(x) ∏ₖ (1 - x^(αₖ)) = ∑_{β ∈ D(α)} x^β`. -/
theorem genFun_simplicialMonoid_mul_prod
    (hα : LinearIndependent ℚ fun k i => (α k i : ℚ)) :
    genFun R (simplicialMonoid α : Set (ι → ℕ)) *
        ∏ k, (1 - monomial (Finsupp.equivFunOnFinite.symm (α k)) 1) =
      ∑ β ∈ (finite_fundamentalParallelepiped α).toFinset,
        monomial (Finsupp.equivFunOnFinite.symm β) 1 := by
  rw [← genFun_coe_finset, Set.Finite.coe_toFinset, ← image_add_fundamentalParallelepiped]
  exact genFun_mul_prod_one_sub_monomial R (bijOn_add_fundamentalParallelepiped hα).injOn

/-- **The generating function of the interior of a simplicial monoid** (Stanley,
Corollary 4.5.8): for a linearly independent family of vectors with finitely many coordinates,
`M⁺(α)(x) ∏ₖ (1 - x^(αₖ)) = ∑_{β ∈ D⁺(α)} x^β`. -/
theorem genFun_simplicialInterior_mul_prod
    (hα : LinearIndependent ℚ fun k i => (α k i : ℚ)) :
    genFun R (simplicialInterior α) *
        ∏ k, (1 - monomial (Finsupp.equivFunOnFinite.symm (α k)) 1) =
      ∑ β ∈ (finite_fundamentalParallelepipedBar α).toFinset,
        monomial (Finsupp.equivFunOnFinite.symm β) 1 := by
  rw [← genFun_coe_finset, Set.Finite.coe_toFinset, ← image_add_fundamentalParallelepipedBar]
  exact genFun_mul_prod_one_sub_monomial R (bijOn_add_fundamentalParallelepipedBar hα).injOn

end GenFun

end TauCeti
