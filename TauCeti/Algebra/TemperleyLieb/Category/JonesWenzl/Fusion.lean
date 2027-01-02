/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.MiddleCap
import TauCeti.QuantumGroups.QuantumInteger.LucasSequence

/-!
# The fusion rule for Jones–Wenzl objects

Write `f_n` for the Jones–Wenzl projection and `X_n` for the object it cuts out of `of n` in the
idempotent completion of the linear Temperley–Lieb category. When `[1], …, [a + b]` are units,

`X_a ⊗ X_b ≅ ⨁_j X_(a+b-2j)`, over `0 ≤ j ≤ min a b`,

that is, the sum of the `X_c` over `c = |a - b|, |a - b| + 2, …, a + b`. This is the generic fusion
rule; the case `a ≥ 1`, `b = 1` is `TauCeti.TLCat.clebschGordanIso`.

When only `[1], …, [n]` are units and `[n + 1] = 0`, over a nontrivial ring, the hypothesis fails
for `a + b > n`. What holds then is a relation between morphisms with a truncated sum, modulo
negligible morphisms, see `TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.Completeness`. This
needs the lemmas on `p_j` and `i_j` for a given `j` when not all of `[1], …, [a + b]` are units, so
each of them states which quantum integers have to be units.

The projection `p_j` onto the summand `X_(a+b-2j)` caps off `j` nested pairs of strands between the
two factors, with a projection `f_k ⊗ f_l` before each cap, and ends with `f_(a+b-2j)`. The
inclusion `i_j` is its mirror image, with cups (`TauCeti.TLCat.dagger_fusionProj`). So `p_0` and
`i_0` are `f_(a+b)`.

Suppose again that `[1], …, [a + b]` are units, and let `0 ≤ j ≤ min a b`. For `j ≥ 1`, the last cup
of `i_j` and the first cap of `p_j` join the two factors. By the recursion of
`TauCeti.TLCat.fusionCupMid_comp_fusionCapMid_succ_succ`, with the initial cases
`TauCeti.TLCat.fusionCupMid_comp_fusionCapMid_zero_left` and
`TauCeti.TLCat.fusionCupMid_comp_fusionCapMid_zero_right`, inserting this cup and cap after the
inclusion `i_(j-1)` for `a - 1` and `b - 1` multiplies it by a ratio of quantum integers
(`TauCeti.TLCat.fusionIncl_comp_fusionCupMid_comp_fusionCapMid`). So, by induction on `j`,
`i_j ≫ p_j` is `θ_j f_(a+b-2j)` for an explicit unit `θ_j`. The composites `θ_j⁻¹ p_j ≫ i_j` add up
to `f_a ⊗ f_b`: by induction, the terms with `j ≥ 1` add up to an endomorphism that agrees with
`f_a ⊗ f_b` after composition with the morphism `TauCeti.TLCat.fusionCapMid`, so the difference is
killed by every generator, and it is `f_(a+b)` by uniqueness. Division is `Ring.inverse`, as in the
definition of `f_n`.

As for one strand, the decomposition is first stated in the idempotent completion as a bilimit
bicone, and it becomes an isomorphism with a biproduct in the additive and idempotent envelope
`Karoubi (Mat_ (TLCat R δ))`.

The objects `of a ⊗ of b` and `of (a + b)` agree by definition (`TauCeti.TLCat.tensorObj_of`), but
rewriting does not identify them. Where a composite passes through both forms, the associativity
and unit laws are therefore applied as terms, not by rewriting.

Likewise the point of `TauCeti.TLCat.fusionBicone` is `X_a ⊗ X_b` by definition
(`TauCeti.TLCat.fusionBicone_pt`), but it occurs in the types of the morphisms, so it cannot be
rewritten there. The steps that identify the two are marked in the proofs.

## Main definitions

* `TauCeti.TLCat.fusionProj δ a b j`, `TauCeti.TLCat.fusionIncl δ a b j`: the morphisms `p_j` and
  `i_j`.
* `TauCeti.TLCat.fusionScalar δ a b j`: the scalar `θ_j`.
* `TauCeti.TLCat.fusionπ`, `TauCeti.TLCat.fusionι`: the projections `p_j` and the normalized
  inclusions `θ_j⁻¹ i_j` in the idempotent completion.
* `TauCeti.TLCat.fusionBicone`: the bicone on the objects `X_(a+b-2j)` with point `X_a ⊗ X_b`.
* `TauCeti.TLCat.fusionIso`: `X_a ⊗ X_b ≅ ⨁_j X_(a+b-2j)` in the envelope.

## Main results

All of these hold when `[1], …, [a + b]` are units. The first three need fewer units, depending on
`j`; see their statements.

* `TauCeti.TLCat.fusionIncl_comp_fusionProj`: `i_j ≫ p_j = θ_j f_(a+b-2j)`, for every `j`.
* `TauCeti.TLCat.isUnit_fusionScalar`: `θ_j` is a unit for `j ≤ min a b`. In general this holds
  exactly when the quantum integers in its definition are units
  (`TauCeti.TLCat.isUnit_fusionScalar_iff`).
* `TauCeti.TLCat.exists_jonesWenzlHom_comp_comp_tensorHom_eq_smul_fusionIncl`: every morphism from
  `f_(a+b-2j)` to `f_a ⊗ f_b` is a multiple of `i_j`, except when `j > a = b`.
  `TauCeti.TLCat.exists_tensorHom_comp_comp_jonesWenzlHom_eq_smul_fusionProj` is its mirror image:
  with the same exception, every morphism from `f_a ⊗ f_b` to `f_(a+b-2j)` is a multiple of `p_j`.
* `TauCeti.TLCat.sum_smul_fusionProj_comp_fusionIncl`: `∑_j θ_j⁻¹ p_j ≫ i_j = f_a ⊗ f_b`, over
  `0 ≤ j ≤ min a b`.
* `TauCeti.TLCat.fusionIsBilimit`: the bicone is a bilimit.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, Lemma 4.0.7,
  p. 33, for `X_a ⊗ X_b` over the rational function field.
-/

public section

open CategoryTheory MonoidalCategory Idempotents Limits

namespace TauCeti.TLCat

open TemperleyLieb

universe u

variable {R : Type u} [CommRing R] {δ : R} {a b j : ℕ}

/-! ### The projections and inclusions of the summands -/

/-- The number of points of the summand is unchanged when `a`, `b` and `j` all increase by one. -/
private theorem fusionIndex_eq (a b j : ℕ) : a + b - 2 * j = a + 1 + (b + 1) - 2 * (j + 1) := by
  omega

variable (δ) in
/-- The morphism `p_j` from `a + b` points to `a + b - 2 j` points. For `j ≤ min a b` it is
`(f_a ⊗ f_b) ≫ cap ≫ (f_(a-1) ⊗ f_(b-1)) ≫ cap ≫ … ≫ cap ≫ f_(a+b-2j)`, with `j` caps, each of which
joins the last strand of the first factor to the first strand of the second. In particular `p_0` is
`f_(a+b)`. It is zero for `j > min a b`. -/
noncomputable def fusionProj : ∀ a b j : ℕ, (of a ⊗ of b : TLCat R δ) ⟶ of (a + b - 2 * j)
  | a, b, 0 => jonesWenzlHom δ (a + b)
  | a + 1, b + 1, j + 1 =>
    fusionCapMid δ a b ≫ fusionProj a b j ≫ eqToHom (congrArg of (fusionIndex_eq a b j))
  | 0, _, _ + 1 => 0
  | _ + 1, 0, _ + 1 => 0

variable (δ) in
/-- The morphism `i_j` from `a + b - 2 j` points to `a + b` points. For `j ≤ min a b` it is
`f_(a+b-2j) ≫ cup ≫ … ≫ cup ≫ (f_(a-1) ⊗ f_(b-1)) ≫ cup ≫ (f_a ⊗ f_b)`, with `j` cups, each of which
adds a last strand to the first factor and a first strand to the second. In particular `i_0` is
`f_(a+b)`. It is zero for `j > min a b`. -/
noncomputable def fusionIncl : ∀ a b j : ℕ, of (a + b - 2 * j) ⟶ (of a ⊗ of b : TLCat R δ)
  | a, b, 0 => jonesWenzlHom δ (a + b)
  | a + 1, b + 1, j + 1 =>
    eqToHom (congrArg of (fusionIndex_eq a b j).symm) ≫ fusionIncl a b j ≫ fusionCupMid δ a b
  | 0, _, _ + 1 => 0
  | _ + 1, 0, _ + 1 => 0

/-- The projection onto the top summand is `f_(a+b)`. -/
@[simp]
theorem fusionProj_zero (a b : ℕ) : fusionProj δ a b 0 = jonesWenzlHom δ (a + b) := by
  cases a <;> cases b <;> exact (rfl)

/-- The inclusion of the top summand is `f_(a+b)`. -/
@[simp]
theorem fusionIncl_zero (a b : ℕ) : fusionIncl δ a b 0 = jonesWenzlHom δ (a + b) := by
  cases a <;> cases b <;> exact (rfl)

/-- The first cap of `p_(j+1)`, on the innermost pair of strands, is split off by `fusionCapMid`. -/
theorem fusionProj_succ (a b j : ℕ) :
    fusionProj δ (a + 1) (b + 1) (j + 1) = fusionCapMid δ a b ≫ fusionProj δ a b j ≫
      eqToHom (congrArg of (by omega : a + b - 2 * j = a + 1 + (b + 1) - 2 * (j + 1))) :=
  (rfl)

/-- The last cup of `i_(j+1)`, on the innermost pair of strands, is split off by `fusionCupMid`. -/
theorem fusionIncl_succ (a b j : ℕ) :
    fusionIncl δ (a + 1) (b + 1) (j + 1) =
      eqToHom (congrArg of (by omega : a + 1 + (b + 1) - 2 * (j + 1) = a + b - 2 * j)) ≫
        fusionIncl δ a b j ≫ fusionCupMid δ a b :=
  (rfl)

/-- There is no projection onto a summand with index `j > min a b`. -/
theorem fusionProj_eq_zero_of_min_lt (hj : min a b < j) : fusionProj δ a b j = 0 := by
  induction j generalizing a b with
  | zero => omega
  | succ j ih =>
    match a, b with
    | a + 1, b + 1 => rw [fusionProj_succ, ih (by omega), zero_comp, comp_zero]
    | 0, b => simp [fusionProj]
    | a + 1, 0 => simp [fusionProj]

/-- There is no inclusion of a summand with index `j > min a b`. -/
theorem fusionIncl_eq_zero_of_min_lt (hj : min a b < j) : fusionIncl δ a b j = 0 := by
  induction j generalizing a b with
  | zero => omega
  | succ j ih =>
    match a, b with
    | a + 1, b + 1 => rw [fusionIncl_succ, ih (by omega), zero_comp, comp_zero]
    | 0, b => simp [fusionIncl]
    | a + 1, 0 => simp [fusionIncl]

/-- Vertical reflection turns `p_j` into `i_j`. -/
theorem dagger_fusionProj (a b j : ℕ) : dagger (fusionProj δ a b j) = fusionIncl δ a b j := by
  induction j generalizing a b with
  | zero =>
    rw [fusionProj_zero, fusionIncl_zero]
    exact dagger_jonesWenzlHom (a + b)
  | succ j ih =>
    match a, b with
    | a + 1, b + 1 =>
      rw [fusionProj_succ, fusionIncl_succ, dagger_comp, dagger_comp, dagger_eqToHom, ih,
        dagger_fusionCapMid, Category.assoc]
    | 0, b => rw [fusionProj_eq_zero_of_min_lt (by omega), fusionIncl_eq_zero_of_min_lt (by omega),
        dagger_zero]
    | a + 1, 0 => rw [fusionProj_eq_zero_of_min_lt (by omega),
        fusionIncl_eq_zero_of_min_lt (by omega), dagger_zero]

/-- Vertical reflection turns `i_j` into `p_j`. -/
theorem dagger_fusionIncl (a b j : ℕ) : dagger (fusionIncl δ a b j) = fusionProj δ a b j := by
  rw [← dagger_fusionProj, dagger_dagger]

/-- Vertical reflection turns `p_j` into `i_j`. This is `dagger_fusionProj` for
`verticalReflectHom`, to which `simp` rewrites the dagger. -/
@[simp]
theorem verticalReflectHom_fusionProj (a b j : ℕ) :
    verticalReflectHom (a + b) (a + b - 2 * j) (fusionProj δ a b j) =
      fusionIncl δ a b j :=
  (dagger_eq_verticalReflectHom _).symm.trans (dagger_fusionProj a b j)

/-- Vertical reflection turns `i_j` into `p_j`. This is `dagger_fusionIncl` for
`verticalReflectHom`, to which `simp` rewrites the dagger. -/
@[simp]
theorem verticalReflectHom_fusionIncl (a b j : ℕ) :
    verticalReflectHom (a + b - 2 * j) (a + b) (fusionIncl δ a b j) =
      fusionProj δ a b j :=
  (dagger_eq_verticalReflectHom _).symm.trans (dagger_fusionIncl a b j)

/-! ### The normalization -/

variable (δ) in
/-- The scalar `θ_j`: the product over `i < j` of
`[j - i] [a + b + 1 - j - i] / ([a - i] [b - i])`. When `[1], …, [a]`, `[1], …, [b]` and
`[1], …, [a + b - 2 j]` are units, `fusionIncl ≫ fusionProj = θ_j f_(a+b-2j)`, see
`fusionIncl_comp_fusionProj`. -/
noncomputable def fusionScalar (a b j : ℕ) : R :=
  ∏ i ∈ Finset.range j, qInt R δ (j - i) * qInt R δ (a + b + 1 - j - i) *
    Ring.inverse (qInt R δ (a - i)) * Ring.inverse (qInt R δ (b - i))

theorem fusionScalar_def (a b j : ℕ) :
    fusionScalar δ a b j = ∏ i ∈ Finset.range j, qInt R δ (j - i) * qInt R δ (a + b + 1 - j - i) *
      Ring.inverse (qInt R δ (a - i)) * Ring.inverse (qInt R δ (b - i)) :=
  (rfl)

@[simp]
theorem fusionScalar_zero (a b : ℕ) : fusionScalar δ a b 0 = 1 := by
  simp [fusionScalar_def]

/-- The scalar `θ_(j+1)` for `a + 1` and `b + 1` is `θ_j` for `a` and `b` times
`[j + 1] [a + b + 2 - j] / ([a + 1] [b + 1])`. -/
theorem fusionScalar_succ (a b j : ℕ) :
    fusionScalar δ (a + 1) (b + 1) (j + 1) =
      fusionScalar δ a b j * (qInt R δ (j + 1) * qInt R δ (a + b + 2 - j) *
        Ring.inverse (qInt R δ (a + 1)) * Ring.inverse (qInt R δ (b + 1))) := by
  rw [fusionScalar_def, Finset.prod_range_succ', fusionScalar_def]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show a + 1 + (b + 1) + 1 - (j + 1) - (i + 1) = a + b + 1 - j - i by omega,
      Nat.add_sub_add_right, Nat.add_sub_add_right, Nat.add_sub_add_right]
  · rw [Nat.sub_zero, Nat.sub_zero, Nat.sub_zero, Nat.sub_zero,
      show a + 1 + (b + 1) + 1 - (j + 1) = a + b + 2 - j by omega]

/-- `θ_j` vanishes for `j > min a b`, because of the factor `[0]⁻¹ = 0`. -/
theorem fusionScalar_eq_zero_of_min_lt (hj : min a b < j) : fusionScalar δ a b j = 0 := by
  rw [fusionScalar_def]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hj) ?_
  obtain h | h := min_choice a b <;> simp [h]

/-- `θ_j` is a unit exactly when all the quantum integers in its definition are units. -/
theorem isUnit_fusionScalar_iff :
    IsUnit (fusionScalar δ a b j) ↔ ∀ i < j, IsUnit (qInt R δ (j - i)) ∧
      IsUnit (qInt R δ (a + b + 1 - j - i)) ∧ IsUnit (qInt R δ (a - i)) ∧
        IsUnit (qInt R δ (b - i)) := by
  simp only [fusionScalar_def, IsUnit.prod_iff, Finset.mem_range, IsUnit.mul_iff,
    isUnit_ringInverse, and_assoc]

/-- `θ_j` is a unit for `j ≤ min a b`, when `[1], …, [a + b + 1 - j]` are units. For `j = 0` it is
enough that `[1], …, [a + b]` are units. -/
theorem isUnit_fusionScalar (hja : j ≤ a) (hjb : j ≤ b)
    (h : ∀ k ∈ Finset.Icc 1 (a + b - (j - 1)), IsUnit (qInt R δ k)) :
    IsUnit (fusionScalar δ a b j) :=
  isUnit_fusionScalar_iff.2 fun i hi ↦ by
    refine ⟨h _ ?_, h _ ?_, h _ ?_, h _ ?_⟩ <;> rw [Finset.mem_Icc] <;> omega

/-- `θ_j` vanishes if one of its factors `[a + b + 1 - j - i]` with `i < j` does. -/
theorem fusionScalar_eq_zero_of_qInt_eq_zero {i : ℕ} (hi : i < j)
    (h : qInt R δ (a + b + 1 - j - i) = 0) : fusionScalar δ a b j = 0 := by
  rw [fusionScalar_def]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by simp [h])

/-- If `θ_j [a + b - 2 j + 1] = 0`, in particular if `θ_j = 0`, and `[1], …, [a]` and `[1], …, [b]`
are units, then `[1], …, [a + b - 2 j]` are units. -/
theorem isUnit_qInt_of_fusionScalar_mul_qInt_eq_zero
    (ha : ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 b, IsUnit (qInt R δ k))
    (hθ : fusionScalar δ a b j * qInt R δ (a + b - 2 * j + 1) = 0) :
    ∀ k ∈ Finset.Icc 1 (a + b - 2 * j), IsUnit (qInt R δ k) := by
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hab (m : ℕ) (h₁ : 1 ≤ m) (h₂ : m ≤ max a b) : IsUnit (qInt R δ m) :=
    (le_max_iff.1 h₂).elim (fun h ↦ ha m (Finset.mem_Icc.mpr ⟨h₁, h⟩))
      fun h ↦ hb m (Finset.mem_Icc.mpr ⟨h₁, h⟩)
  by_cases hkm : k ≤ max a b
  · exact hab k hk.1 hkm
  -- Otherwise `[k]` is coprime to `[a + b - 2 j + 1]` and to every factor of `θ_j`, so to zero.
  -- The greatest common divisor of `k` and a number `l > k` with `l - k ≤ max a b` is at most
  -- `max a b`, because it divides their difference.
  have hg (l : ℕ) (hl : k < l) (hl' : l - k ≤ max a b) : IsCoprime (qInt R δ k) (qInt R δ l) := by
    have hd := Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.gcd_dvd_right k l) (Nat.gcd_dvd_left k l))
    exact isCoprime_qInt_iff.2 (hab _ (Nat.gcd_pos_of_pos_left _ hk.1) (by omega))
  rw [← isCoprime_zero_right, ← hθ, fusionScalar_def]
  refine (IsCoprime.prod_right fun i hi ↦ ?_).mul_right (hg _ (by omega) (by omega))
  rw [Finset.mem_range] at hi
  rw [isCoprime_mul_unit_right_right (hab (b - i) (by omega) (by omega)).ringInverse,
    isCoprime_mul_unit_right_right (hab (a - i) (by omega) (by omega)).ringInverse,
    isCoprime_mul_unit_left_right (hab (j - i) (by omega) (by omega))]
  exact hg _ (by omega) (by omega)

/-! ### The composites on the summands -/

/-- `f_(a+b)` followed by `fusionCupMid δ a b` and `fusionCapMid δ a b` is a multiple of `f_(a+b)`,
when `[1], …, [a + b]`, `[a + 1]` and `[b + 1]` are units. -/
private theorem jonesWenzlHom_comp_fusionCupMid_comp_fusionCapMid
    (h : ∀ k ∈ Finset.Icc 1 (a + b), IsUnit (qInt R δ k))
    (ha : ∀ k ∈ Finset.Icc 1 (a + 1), IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 (b + 1), IsUnit (qInt R δ k)) :
    jonesWenzlHom δ (a + b) ≫ fusionCupMid δ a b ≫ fusionCapMid δ a b =
      (qInt R δ (a + b + 2) * Ring.inverse (qInt R δ (a + 1)) * Ring.inverse (qInt R δ (b + 1))) •
        jonesWenzlHom δ (a + b) := by
  have habs := jonesWenzlHom_comp_tensorHom_jonesWenzlHom h
  cases a with
  | zero =>
    rw [fusionCupMid_comp_fusionCapMid_zero_left hb, Linear.comp_smul]
    simpa using congrArg (_ • ·) habs
  | succ a =>
    cases b with
    | zero =>
      rw [fusionCupMid_comp_fusionCapMid_zero_right ha, Linear.comp_smul]
      simpa using congrArg (_ • ·) habs
    | succ b =>
      rw [fusionCupMid_comp_fusionCapMid_succ_succ ha hb, Preadditive.comp_add, Linear.comp_smul,
        Linear.comp_smul]
      have h₁ := (jonesWenzlHom_comp_fusionCapMid_eq_zero_assoc h (fusionCupMid δ a b)).trans
        zero_comp
      rw [show a + 1 + (b + 1) + 2 = a + b + 4 by omega]
      refine (congrArg₂ (_ • · + _ • ·) habs h₁).trans ?_
      rw [smul_zero, add_zero]

/-- The inclusion `i_j` followed by `fusionCupMid δ a b` and `fusionCapMid δ a b` is a multiple of
`i_j`, when `[1], …, [a + b - 2 j]`, `[1], …, [a + 1]` and `[1], …, [b + 1]` are units. -/
theorem fusionIncl_comp_fusionCupMid_comp_fusionCapMid (j : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 (a + b - 2 * j), IsUnit (qInt R δ k))
    (ha : ∀ k ∈ Finset.Icc 1 (a + 1), IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 (b + 1), IsUnit (qInt R δ k)) :
    fusionIncl δ a b j ≫ fusionCupMid δ a b ≫ fusionCapMid δ a b =
      (qInt R δ (j + 1) * qInt R δ (a + b + 2 - j) * Ring.inverse (qInt R δ (a + 1)) *
        Ring.inverse (qInt R δ (b + 1))) • fusionIncl δ a b j := by
  induction j generalizing a b with
  | zero => simpa using jonesWenzlHom_comp_fusionCupMid_comp_fusionCapMid h ha hb
  | succ j ih =>
    by_cases hj : min a b < j + 1
    · rw [fusionIncl_eq_zero_of_min_lt hj, zero_comp, smul_zero]
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a by omega)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ b by omega)
    have ha' := isUnit_qInt_of_le (Nat.le_succ (a + 1)) ha
    have hb' := isUnit_qInt_of_le (Nat.le_succ (b + 1)) hb
    have ih' := ih (a := a) (b := b) (isUnit_qInt_of_le (by omega) h) ha' hb'
    have hA := Ring.inverse_mul_cancel _ (ha (a + 1) (by simp))
    have hB := Ring.inverse_mul_cancel _ (hb (b + 1) (by simp))
    have hq := qInt_add_add_one δ (j + 1) (a + b + 2 - j)
    rw [show j + 1 + (a + b + 2 - j) + 1 = a + b + 4 by omega,
      show a + b + 2 - j + 1 = a + 1 + (b + 1) + 2 - (j + 1) by omega] at hq
    rw [fusionCupMid_comp_fusionCapMid_succ_succ ha hb, fusionIncl_succ]
    simp only [Preadditive.comp_add, Linear.comp_smul, Category.assoc,
      fusionCupMid_comp_tensorHom_jonesWenzlHom (isUnit_qInt_of_le a.le_succ ha')
        (isUnit_qInt_of_le b.le_succ hb')]
    have h₂ : fusionIncl δ a b j ≫ fusionCupMid δ a b ≫ fusionCapMid δ a b ≫ fusionCupMid δ a b =
        (qInt R δ (j + 1) * qInt R δ (a + b + 2 - j) * Ring.inverse (qInt R δ (a + 1)) *
          Ring.inverse (qInt R δ (b + 1))) • fusionIncl δ a b j ≫ fusionCupMid δ a b := by
      rw [← Linear.smul_comp, ← ih']
      simp only [Category.assoc]
    rw [h₂, Linear.comp_smul, smul_smul, ← add_smul]
    congr 1
    linear_combination
      Ring.inverse (qInt R δ (a + 2)) * Ring.inverse (qInt R δ (b + 2)) * (hq +
        qInt R δ (j + 1) * qInt R δ (a + b + 2 - j) *
          (Ring.inverse (qInt R δ (b + 1)) * qInt R δ (b + 1) * hA + hB))

/-- **The composite of an inclusion and its projection**: `i_j ≫ p_j = θ_j f_(a+b-2j)`, when
`[1], …, [a]`, `[1], …, [b]` and `[1], …, [a + b - 2 j]` are units. Of these only the `[k]` with
`k < a + b` are needed, which makes a difference for `j = 0`, `a = 0` or `b = 0`. For `j > min a b`
both sides are zero. -/
@[reassoc]
theorem fusionIncl_comp_fusionProj (j : ℕ)
    (ha : ∀ k ∈ Finset.Icc 1 (min a (a + b - 1)), IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 (min b (a + b - 1)), IsUnit (qInt R δ k))
    (h : ∀ k ∈ Finset.Icc 1 (min (a + b - 2 * j) (a + b - 1)), IsUnit (qInt R δ k)) :
    fusionIncl δ a b j ≫ fusionProj δ a b j =
      fusionScalar δ a b j • jonesWenzlHom δ (a + b - 2 * j) := by
  induction j generalizing a b with
  | zero => simpa using jonesWenzlHom_comp_self (isUnit_qInt_of_le (by omega) h)
  | succ j ih =>
    by_cases hj : min a b < j + 1
    · rw [fusionIncl_eq_zero_of_min_lt hj, fusionScalar_eq_zero_of_min_lt hj, zero_comp, zero_smul]
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a by omega)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ b by omega)
    have hu := fusionIncl_comp_fusionCupMid_comp_fusionCapMid (a := a) (b := b) j
      (isUnit_qInt_of_le (by omega) h) (isUnit_qInt_of_le (by omega) ha)
      (isUnit_qInt_of_le (by omega) hb)
    have hm : fusionIncl δ a b j ≫ fusionCupMid δ a b ≫ fusionCapMid δ a b ≫ fusionProj δ a b j =
        fusionScalar δ (a + 1) (b + 1) (j + 1) • jonesWenzlHom δ (a + b - 2 * j) := by
      rw [← Category.assoc (fusionCupMid δ a b), ← Category.assoc, hu, Linear.smul_comp,
        ih (isUnit_qInt_of_le (by omega) ha) (isUnit_qInt_of_le (by omega) hb)
          (isUnit_qInt_of_le (by omega) h), smul_smul, fusionScalar_succ,
        mul_comm (fusionScalar δ a b j)]
    rw [fusionIncl_succ, fusionProj_succ]
    simp only [Category.assoc]
    rw [reassoc_of% hm]
    simp only [Linear.smul_comp, Linear.comp_smul]
    rw [eqToHom_naturality (jonesWenzlHom δ) (fusionIndex_eq a b j), eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]

/-- The normalized inclusion `θ_j⁻¹ i_j` is a section of `p_j` onto `f_(a+b-2j)`, when `θ_j` and
`[1], …, [a + b - 2 j]` are units. Of the latter only the `[k]` with `k < a + b` are needed. By
`isUnit_fusionScalar` this applies for `j ≤ min a b` when `[1], …, [a + b]` are units. -/
@[reassoc]
theorem smul_fusionIncl_comp_fusionProj (j : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 (min (a + b - 2 * j) (a + b - 1)), IsUnit (qInt R δ k))
    (hθ : IsUnit (fusionScalar δ a b j)) :
    (Ring.inverse (fusionScalar δ a b j) • fusionIncl δ a b j) ≫ fusionProj δ a b j =
      jonesWenzlHom δ (a + b - 2 * j) := by
  -- The quantum integers up to `[a]` and `[b]` that are not covered by `h` are factors of `θ_j`.
  have hab : (∀ k ∈ Finset.Icc 1 (min a (a + b - 1)), IsUnit (qInt R δ k)) ∧
      ∀ k ∈ Finset.Icc 1 (min b (a + b - 1)), IsUnit (qInt R δ k) := by
    by_cases hj : min a b < j
    · rw [fusionScalar_eq_zero_of_min_lt hj, isUnit_zero_iff] at hθ
      have := subsingleton_of_zero_eq_one hθ
      exact ⟨fun _ _ ↦ isUnit_of_subsingleton _, fun _ _ ↦ isUnit_of_subsingleton _⟩
    rw [isUnit_fusionScalar_iff] at hθ
    constructor <;> intro k hk <;> rw [Finset.mem_Icc] at hk <;> by_cases hkj : k ≤ a + b - 2 * j
    · exact h k (Finset.mem_Icc.mpr (by omega))
    · simpa only [Nat.sub_sub_self (show k ≤ a by omega)] using (hθ (a - k) (by omega)).2.2.1
    · exact h k (Finset.mem_Icc.mpr (by omega))
    · simpa only [Nat.sub_sub_self (show k ≤ b by omega)] using (hθ (b - k) (by omega)).2.2.2
  rw [Linear.smul_comp, fusionIncl_comp_fusionProj j hab.1 hab.2 h, smul_smul,
    Ring.inverse_mul_cancel _ hθ, one_smul]

/-- The composite `p_j ≫ i_j` for `a` and `b`, preceded by `fusionCapMid δ a b` and followed by
`fusionCupMid δ a b`, is the composite `p_(j+1) ≫ i_(j+1)` for `a + 1` and `b + 1`. -/
theorem fusionCapMid_comp_fusionProj_comp_fusionIncl_comp_fusionCupMid (a b j : ℕ) :
    fusionCapMid δ a b ≫ (fusionProj δ a b j ≫ fusionIncl δ a b j) ≫ fusionCupMid δ a b =
      fusionProj δ (a + 1) (b + 1) (j + 1) ≫ fusionIncl δ (a + 1) (b + 1) (j + 1) := by
  rw [fusionProj_succ, fusionIncl_succ]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- With the normalization `θ_(j+1)⁻¹` for `a + 1` and `b + 1`, the composite `p_j ≫ i_j` followed
by `fusionCupMid δ a b` and `fusionCapMid δ a b` is `θ_j⁻¹ p_j ≫ i_j`, when `[1], …, [a + 1]`,
`[1], …, [b + 1]`, `[1], …, [a + b - 2 j]` and `[a + b + 2 - j]` are units. For `j > min a b` both
sides are zero. -/
theorem smul_fusionProj_comp_fusionIncl_comp_fusionCupMid_comp_fusionCapMid (j : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 (a + b - 2 * j), IsUnit (qInt R δ k))
    (ha : ∀ k ∈ Finset.Icc 1 (a + 1), IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 (b + 1), IsUnit (qInt R δ k))
    (hu : IsUnit (qInt R δ (a + b + 2 - j))) :
    (Ring.inverse (fusionScalar δ (a + 1) (b + 1) (j + 1)) •
        (fusionProj δ a b j ≫ fusionIncl δ a b j)) ≫ fusionCupMid δ a b ≫ fusionCapMid δ a b =
      Ring.inverse (fusionScalar δ a b j) • (fusionProj δ a b j ≫ fusionIncl δ a b j) := by
  by_cases hj : min a b < j
  · simp only [fusionProj_eq_zero_of_min_lt hj, zero_comp, smul_zero]
  have hr : IsUnit (qInt R δ (j + 1) * qInt R δ (a + b + 2 - j) *
      Ring.inverse (qInt R δ (a + 1)) * Ring.inverse (qInt R δ (b + 1))) :=
    (((ha _ (Finset.mem_Icc.mpr (by omega))).mul hu).mul
      (ha _ (by simp)).ringInverse).mul (hb _ (by simp)).ringInverse
  rw [Linear.smul_comp, Category.assoc, fusionIncl_comp_fusionCupMid_comp_fusionCapMid j h ha hb,
    Linear.comp_smul, smul_smul, fusionScalar_succ, Ring.inverse_mul (.inr hr), mul_right_comm,
    Ring.inverse_mul_cancel _ hr, one_mul]

/-! ### Completeness -/

/-- `f_(0+b)` is `f_0 ⊗ f_b`. -/
private theorem jonesWenzlHom_zero_add (b : ℕ) :
    (jonesWenzlHom δ (0 + b) : (of 0 ⊗ of b : TLCat R δ) ⟶ of 0 ⊗ of b) =
      jonesWenzlHom δ 0 ⊗ₘ jonesWenzlHom δ b := by
  -- `of 0` is the tensor unit by definition (`TLCat.tensorUnit_eq`), so `id_whiskerLeft` applies.
  have h : of 0 ◁ jonesWenzlHom δ b = _ := id_whiskerLeft (jonesWenzlHom δ b)
  rw [leftUnitor_hom, leftUnitor_inv] at h
  rw [jonesWenzlHom_zero, id_tensorHom, h]
  have h₂ := eqToHom_naturality (jonesWenzlHom δ) (Nat.zero_add b)
  refine .trans ?_ ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _))
  rw [Category.assoc, eqToHom_trans, eqToHom_refl]
  exact (Category.comp_id _).symm

/-- If `w` inverts `I ≫ P` on `f_a ⊗ f_b`, where `P` and `I` are `fusionCapMid δ a b` and
`fusionCupMid δ a b`, then `f_(a+1) ⊗ f_(b+1) = P ≫ w ≫ I + f_(a+b+2)`, when
`[1], …, [a + b + 2]` are units: the difference is killed by every generator. -/
private theorem tensorHom_jonesWenzlHom_eq_add
    (h : ∀ k ∈ Finset.Icc 1 (a + 1 + (b + 1)), IsUnit (qInt R δ k))
    {w : (of a ⊗ of b : TLCat R δ) ⟶ of a ⊗ of b}
    (hw : w ≫ fusionCupMid δ a b ≫ fusionCapMid δ a b =
      jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ b) :
    jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (b + 1) =
      fusionCapMid δ a b ≫ w ≫ fusionCupMid δ a b + jonesWenzlHom δ (a + 1 + (b + 1)) := by
  have ha : ∀ k ∈ Finset.Icc 1 (a + 1), IsUnit (qInt R δ k) := isUnit_qInt_of_le (by omega) h
  have hb : ∀ k ∈ Finset.Icc 1 (b + 1), IsUnit (qInt R δ k) := isUnit_qInt_of_le (by omega) h
  have ha' := isUnit_qInt_of_le a.le_succ ha
  have hb' := isUnit_qInt_of_le b.le_succ hb
  rw [← sub_eq_iff_eq_add']
  refine eq_jonesWenzlHom_of_comp_asHom_e_eq_zero
    (comp_asHom_e_eq_zero_of_comp_fusionCapMid_eq_zero ha hb ?_ ?_) ?_
  · simp only [Preadditive.sub_comp, Category.assoc,
      tensorHom_jonesWenzlHom_comp_self (a := a + 1) (b := b + 1) ha' hb',
      fusionCupMid_comp_tensorHom_jonesWenzlHom ha' hb']
  · simp only [Preadditive.sub_comp, Category.assoc, hw,
      tensorHom_jonesWenzlHom_comp_fusionCapMid ha' hb',
      fusionCapMid_comp_tensorHom_jonesWenzlHom (isUnit_qInt_of_le (Nat.sub_le _ _) ha') hb,
      sub_self]
  · have h₁ := (jonesWenzlHom_comp_fusionCapMid_eq_zero_assoc h (w ≫ fusionCupMid δ a b)).trans
      zero_comp
    refine (Preadditive.comp_sub _ _ _).trans ?_
    exact (congrArg₂ (· - ·) (jonesWenzlHom_comp_tensorHom_jonesWenzlHom h) h₁).trans (sub_zero _)

/-- **Completeness**: `f_a ⊗ f_b` is the sum of the composites `θ_j⁻¹ p_j ≫ i_j` over
`0 ≤ j ≤ min a b`, when `[1], …, [a + b]` are units. -/
theorem sum_smul_fusionProj_comp_fusionIncl (a b : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 (a + b), IsUnit (qInt R δ k)) :
    ∑ j ∈ Finset.range (min a b + 1), Ring.inverse (fusionScalar δ a b j) •
      (fusionProj δ a b j ≫ fusionIncl δ a b j) = jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ b := by
  induction a generalizing b with
  | zero =>
    rw [Nat.zero_min, zero_add, Finset.sum_range_one, fusionScalar_zero, Ring.inverse_one, one_smul,
      fusionProj_zero, fusionIncl_zero, ← jonesWenzlHom_zero_add]
    exact jonesWenzlHom_comp_self (isUnit_qInt_of_le (Nat.sub_le _ _) h)
  | succ a ih =>
    cases b with
    | zero =>
      rw [Nat.min_zero, zero_add, Finset.sum_range_one, fusionScalar_zero, Ring.inverse_one,
        one_smul, fusionProj_zero, fusionIncl_zero, jonesWenzlHom_zero, tensorHom_id]
      -- `of (a + 1) ⊗ of 0` is `of (a + 1)` by definition (`TLCat.tensorObj_of`).
      exact (jonesWenzlHom_comp_self (isUnit_qInt_of_le (Nat.sub_le _ _) h)).trans
        (whiskerRight_of_zero _).symm
    | succ b =>
      have h' := isUnit_qInt_of_le (show a + b ≤ a + 1 + (b + 1) by omega) h
      have hs := tensorHom_jonesWenzlHom_eq_add (a := a) (b := b) (δ := δ) h
        (w := ∑ j ∈ Finset.range (min a b + 1),
          Ring.inverse (fusionScalar δ (a + 1) (b + 1) (j + 1)) •
            (fusionProj δ a b j ≫ fusionIncl δ a b j)) ?_
      · rw [hs, Nat.succ_min_succ, Finset.sum_range_succ']
        congr 1
        · rw [Preadditive.sum_comp, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Linear.smul_comp, Linear.comp_smul,
            fusionCapMid_comp_fusionProj_comp_fusionIncl_comp_fusionCupMid]
        · rw [fusionScalar_zero, Ring.inverse_one, one_smul, fusionProj_zero, fusionIncl_zero]
          exact jonesWenzlHom_comp_self (isUnit_qInt_of_le (Nat.sub_le _ _) h)
      · rw [← ih b h', Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun j hj ↦
          smul_fusionProj_comp_fusionIncl_comp_fusionCupMid_comp_fusionCapMid j
            (isUnit_qInt_of_le (by omega) h) (isUnit_qInt_of_le (by omega) h)
            (isUnit_qInt_of_le (by omega) h)
            (h _ (by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega))

/-! ### Absorption -/

/-- `p_j` absorbs `f_a ⊗ f_b`, when `[1], …, [a - 1]` and `[1], …, [b - 1]` are units. For `j = 0`,
where `p_0` is `f_(a+b)`, it is assumed that `[1], …, [a + b]` are units. -/
@[reassoc]
theorem tensorHom_jonesWenzlHom_comp_fusionProj (j : ℕ)
    (ha : ∀ k ∈ Finset.Icc 1 (a - 1), IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 (b - 1), IsUnit (qInt R δ k))
    (h : j = 0 → ∀ k ∈ Finset.Icc 1 (a + b), IsUnit (qInt R δ k)) :
    (jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ b) ≫ fusionProj δ a b j = fusionProj δ a b j := by
  match a, b, j with
  | a, b, 0 =>
    rw [fusionProj_zero]
    exact tensorHom_jonesWenzlHom_comp_jonesWenzlHom (h rfl)
  | a + 1, b + 1, j + 1 =>
    rw [fusionProj_succ, tensorHom_jonesWenzlHom_comp_fusionCapMid_assoc (a := a) (b := b) ha hb]
  | 0, b, j + 1 => rw [fusionProj_eq_zero_of_min_lt (by omega), comp_zero]
  | a + 1, 0, j + 1 => rw [fusionProj_eq_zero_of_min_lt (by omega), comp_zero]

/-- `i_j` absorbs `f_a ⊗ f_b`, when `[1], …, [a - 1]` and `[1], …, [b - 1]` are units. For `j = 0`,
where `i_0` is `f_(a+b)`, it is assumed that `[1], …, [a + b]` are units. -/
@[reassoc]
theorem fusionIncl_comp_tensorHom_jonesWenzlHom (j : ℕ)
    (ha : ∀ k ∈ Finset.Icc 1 (a - 1), IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 (b - 1), IsUnit (qInt R δ k))
    (h : j = 0 → ∀ k ∈ Finset.Icc 1 (a + b), IsUnit (qInt R δ k)) :
    fusionIncl δ a b j ≫ (jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ b) = fusionIncl δ a b j := by
  simpa only [dagger_comp, dagger_fusionProj, dagger_tensorHom_jonesWenzlHom] using
    congrArg dagger (tensorHom_jonesWenzlHom_comp_fusionProj j ha hb h)

/-- `p_j` absorbs `f_(a+b-2j)`, when `[1], …, [a + b - 2 j - 1]` are units. -/
@[reassoc]
theorem fusionProj_comp_jonesWenzlHom (j : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 (a + b - 2 * j - 1), IsUnit (qInt R δ k)) :
    fusionProj δ a b j ≫ jonesWenzlHom δ (a + b - 2 * j) = fusionProj δ a b j := by
  induction j generalizing a b with
  | zero =>
    rw [fusionProj_zero]
    exact jonesWenzlHom_comp_self h
  | succ j ih =>
    match a, b with
    | a + 1, b + 1 =>
      rw [fusionProj_succ, Category.assoc, Category.assoc,
        ← eqToHom_naturality (jonesWenzlHom δ)
          (by omega : a + b - 2 * j = a + 1 + (b + 1) - 2 * (j + 1)),
        reassoc_of% ih (a := a) (b := b) (isUnit_qInt_of_le (by omega) h)]
    | 0, b => rw [fusionProj_eq_zero_of_min_lt (by omega), zero_comp]
    | a + 1, 0 => rw [fusionProj_eq_zero_of_min_lt (by omega), zero_comp]

/-- `i_j` absorbs `f_(a+b-2j)`, when `[1], …, [a + b - 2 j - 1]` are units. -/
@[reassoc]
theorem jonesWenzlHom_comp_fusionIncl (j : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 (a + b - 2 * j - 1), IsUnit (qInt R δ k)) :
    jonesWenzlHom δ (a + b - 2 * j) ≫ fusionIncl δ a b j = fusionIncl δ a b j := by
  simpa only [dagger_comp, dagger_fusionProj, dagger_jonesWenzlHom] using
    congrArg dagger (fusionProj_comp_jonesWenzlHom j h)

/-! ### Morphisms into and out of the tensor product -/

/-- **The morphisms from `f_(a+b-2j)` to `f_a ⊗ f_b` are the multiples of `i_j`**, when
`[1], …, [a]`, `[1], …, [b]` and `[1], …, [a + b - 2 j]` are units. This holds also when `i_j ≫ p_j`
is zero. If `a ≠ b`, then the only such morphism for `j > min a b` is zero. If `a = b`, then `j` has
to be at most `a`: for `j > a` the source is still `f_0`, and `i_j = 0`, but `i_a` is a morphism
from `f_0` to `f_a ⊗ f_a`. -/
theorem exists_jonesWenzlHom_comp_comp_tensorHom_eq_smul_fusionIncl (hj : a = b → j ≤ a)
    (ha : ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 b, IsUnit (qInt R δ k))
    (h : ∀ k ∈ Finset.Icc 1 (a + b - 2 * j), IsUnit (qInt R δ k))
    (g : (of (a + b - 2 * j) : TLCat R δ) ⟶ of (a + b)) :
    ∃ r : R, jonesWenzlHom δ (a + b - 2 * j) ≫ g ≫
      (jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ b : (of (a + b) : TLCat R δ) ⟶ of a ⊗ of b) =
        r • fusionIncl δ a b j := by
  induction j generalizing a b with
  | zero =>
    refine ⟨aug ((presentedTLEquiv R δ (a + b)).symm (End.of g)), ?_⟩
    rw [← Category.assoc]
    refine (congrArg (· ≫ _) (jonesWenzlHom_comp h g)).trans ?_
    rw [Linear.smul_comp, fusionIncl_zero]
    exact congrArg (_ • ·) (jonesWenzlHom_comp_tensorHom_jonesWenzlHom h)
  | succ j ih =>
    obtain rfl | ha0 := Nat.eq_zero_or_pos a
    · have h0 := comp_jonesWenzlHom_eq_zero (a := 0 + b - 2 * (j + 1)) (b := 0 + b)
        (isUnit_qInt_of_le (by omega) hb) (by omega) g
      refine ⟨0, ?_⟩
      rw [zero_smul, ← jonesWenzlHom_zero_add]
      exact (congrArg (_ ≫ ·) h0).trans comp_zero
    obtain rfl | hb0 := Nat.eq_zero_or_pos b
    · have h0 := comp_jonesWenzlHom_eq_zero (a := a + 0 - 2 * (j + 1)) (b := a) ha (by omega) g
      refine ⟨0, ?_⟩
      rw [zero_smul, jonesWenzlHom_zero, tensorHom_id]
      -- `of a ⊗ of 0` is `of a` by definition (`TLCat.tensorObj_of`).
      exact (congrArg (fun x ↦ _ ≫ g ≫ x) (whiskerRight_of_zero _)).trans
        ((congrArg (_ ≫ ·) h0).trans comp_zero)
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha0
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb0
    have ha' := isUnit_qInt_of_le a.le_succ ha
    have hb' := isUnit_qInt_of_le b.le_succ hb
    have hc := (fusionIndex_eq a b j).symm
    obtain ⟨y, hy⟩ := exists_comp_tensorHom_jonesWenzlHom_eq (by omega) ha hb g
    obtain ⟨r, hr⟩ := ih (a := a) (b := b) (by omega) ha' hb'
      (isUnit_qInt_of_le (by omega) h) (eqToHom (congrArg of hc.symm) ≫ y)
    refine ⟨r, ?_⟩
    rw [hy, fusionIncl_succ, ← Linear.comp_smul, ← Linear.smul_comp, ← hr]
    simp only [Category.assoc, tensorHom_jonesWenzlHom_comp_fusionCupMid
      (isUnit_qInt_of_le (Nat.sub_le _ _) ha') hb]
    rw [← eqToHom_naturality_assoc (jonesWenzlHom δ) hc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]

/-- **The morphisms from `f_a ⊗ f_b` to `f_(a+b-2j)` are the multiples of `p_j`**, when
`[1], …, [a]`, `[1], …, [b]` and `[1], …, [a + b - 2 j]` are units, and `j ≤ a` if `a = b`. This is
`exists_jonesWenzlHom_comp_comp_tensorHom_eq_smul_fusionIncl` upside down. -/
theorem exists_tensorHom_comp_comp_jonesWenzlHom_eq_smul_fusionProj (hj : a = b → j ≤ a)
    (ha : ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 b, IsUnit (qInt R δ k))
    (h : ∀ k ∈ Finset.Icc 1 (a + b - 2 * j), IsUnit (qInt R δ k))
    (g : (of (a + b) : TLCat R δ) ⟶ of (a + b - 2 * j)) :
    ∃ r : R, (jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ b : of a ⊗ of b ⟶ (of (a + b) : TLCat R δ)) ≫
      g ≫ jonesWenzlHom δ (a + b - 2 * j) = r • fusionProj δ a b j := by
  obtain ⟨r, hr⟩ :=
    exists_jonesWenzlHom_comp_comp_tensorHom_eq_smul_fusionIncl hj ha hb h (dagger g)
  have h' := congrArg dagger hr
  rw [dagger_comp, dagger_comp, dagger_dagger, dagger_smul_eq_smul_dagger, dagger_fusionIncl,
    Category.assoc] at h'
  exact ⟨r, (congrArg₂ (· ≫ g ≫ ·) (dagger_tensorHom_jonesWenzlHom _ _).symm
    (dagger_jonesWenzlHom _).symm).trans h'⟩

/-! ### The decomposition in the idempotent completion -/

section Summand

variable (a b j : ℕ) (ha : ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k))
  (hb : ∀ k ∈ Finset.Icc 1 b, IsUnit (qInt R δ k))
  (h : ∀ k ∈ Finset.Icc 1 (a + b - 2 * j), IsUnit (qInt R δ k))

/-- The morphism `X_a ⊗ X_b ⟶ X_(a+b-2j)` with underlying morphism `fusionProj δ a b j`. It is the
projection onto a summand when `θ_j` is a unit, by `fusionIncl_comp_fusionProj`. -/
noncomputable def fusionπ :
    jonesWenzlObj a ha ⊗ jonesWenzlObj b hb ⟶
      jonesWenzlObj (a + b - 2 * j) h where
  f := fusionProj δ a b j
  comm := by
    rw [Karoubi.tensorObj_p, jonesWenzlObj_p, jonesWenzlObj_p, jonesWenzlObj_p]
    dsimp only [jonesWenzlObj_X, Karoubi.tensorObj_X]
    rw [fusionProj_comp_jonesWenzlHom j (isUnit_qInt_of_le (Nat.sub_le _ _) h),
      tensorHom_jonesWenzlHom_comp_fusionProj j (isUnit_qInt_of_le (Nat.sub_le _ _) ha)
        (isUnit_qInt_of_le (Nat.sub_le _ _) hb) fun hj ↦ isUnit_qInt_of_le (by omega) h]

/-- The morphism `X_(a+b-2j) ⟶ X_a ⊗ X_b` with underlying morphism `θ_j⁻¹ fusionIncl δ a b j`. It is
the inclusion of a summand when `θ_j` is a unit, by `fusionIncl_comp_fusionProj`, and it is zero
when `θ_j = 0`. -/
noncomputable def fusionι :
    jonesWenzlObj (a + b - 2 * j) h ⟶
      jonesWenzlObj a ha ⊗ jonesWenzlObj b hb where
  f := Ring.inverse (fusionScalar δ a b j) • fusionIncl δ a b j
  comm := by
    rw [Karoubi.tensorObj_p, jonesWenzlObj_p, jonesWenzlObj_p, jonesWenzlObj_p]
    dsimp only [jonesWenzlObj_X, Karoubi.tensorObj_X]
    rw [Linear.smul_comp, Linear.comp_smul, fusionIncl_comp_tensorHom_jonesWenzlHom j
        (isUnit_qInt_of_le (Nat.sub_le _ _) ha) (isUnit_qInt_of_le (Nat.sub_le _ _) hb)
        fun hj ↦ isUnit_qInt_of_le (by omega) h,
      jonesWenzlHom_comp_fusionIncl j (isUnit_qInt_of_le (Nat.sub_le _ _) h)]

@[simp]
theorem fusionπ_f : (fusionπ a b j ha hb h).f = fusionProj δ a b j :=
  (rfl)

@[simp]
theorem fusionι_f :
    (fusionι a b j ha hb h).f = Ring.inverse (fusionScalar δ a b j) • fusionIncl δ a b j :=
  (rfl)

variable {a b j}

/-- `X_(a+b-2j)` is a retract of `X_a ⊗ X_b` when `θ_j` is a unit. By `isUnit_fusionScalar` this
applies for `j ≤ min a b` when `[1], …, [a + b]` are units. -/
@[reassoc (attr := simp)]
theorem fusionι_comp_fusionπ_self (hθ : IsUnit (fusionScalar δ a b j)) :
    fusionι a b j ha hb h ≫ fusionπ a b j ha hb h = 𝟙 _ := by
  rw [Karoubi.hom_ext_iff, Karoubi.comp_f, fusionι_f, fusionπ_f, Karoubi.id_f, jonesWenzlObj_p]
  dsimp only [jonesWenzlObj_X, Karoubi.tensorObj_X]
  rw [smul_fusionIncl_comp_fusionProj j (isUnit_qInt_of_le (min_le_left _ _) h) hθ]

end Summand

section Generic

variable (a b : ℕ) (h : ∀ k ∈ Finset.Icc 1 (a + b), IsUnit (qInt R δ k))

/-- The retracts `X_(a+b-2j)`, for `0 ≤ j ≤ min a b`, add up to `X_a ⊗ X_b`, when
`[1], …, [a + b]` are units. -/
theorem sum_fusionπ_comp_fusionι :
    ∑ j : Fin (min a b + 1),
      fusionπ a b j (isUnit_qInt_of_le (Nat.le_add_right a b) h)
          (isUnit_qInt_of_le (Nat.le_add_left b a) h) (isUnit_qInt_of_le (Nat.sub_le _ _) h) ≫
        fusionι a b j _ _ (isUnit_qInt_of_le (Nat.sub_le _ _) h) = 𝟙 _ := by
  have hs := sum_smul_fusionProj_comp_fusionIncl a b h
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ Ring.inverse (fusionScalar δ a b j) •
    (fusionProj δ a b j ≫ fusionIncl δ a b j))] at hs
  rw [Karoubi.hom_ext_iff, Karoubi.sum_hom, Karoubi.id_f, Karoubi.tensorObj_p, jonesWenzlObj_p,
    jonesWenzlObj_p]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hs
  rw [Karoubi.comp_f, fusionπ_f, fusionι_f]
  dsimp only [jonesWenzlObj_X, Karoubi.tensorObj_X]
  rw [Linear.comp_smul]

/-- The bicone on the objects `X_(a+b-2j)`, for `0 ≤ j ≤ min a b`, with point `X_a ⊗ X_b`, when
`[1], …, [a + b]` are units. It is exposed because the types of its structure morphisms mention its
point. -/
@[expose, simps]
noncomputable def fusionBicone :
    Bicone fun j : Fin (min a b + 1) ↦
      jonesWenzlObj (a + b - 2 * j) (isUnit_qInt_of_le (Nat.sub_le _ _) h) where
  pt := jonesWenzlObj a (isUnit_qInt_of_le (Nat.le_add_right a b) h) ⊗
    jonesWenzlObj b (isUnit_qInt_of_le (Nat.le_add_left b a) h)
  π j := fusionπ a b j _ _ (isUnit_qInt_of_le (Nat.sub_le _ _) h)
  ι j := fusionι a b j _ _ (isUnit_qInt_of_le (Nat.sub_le _ _) h)
  ι_π i j := by
    split_ifs with hij
    · subst hij
      rw [eqToHom_refl]
      exact fusionι_comp_fusionπ_self _ _ _
        (isUnit_fusionScalar (by omega) (by omega) (isUnit_qInt_of_le (Nat.sub_le _ _) h))
    · exact jonesWenzlObj_hom_eq_zero (by omega) _

/-- **The fusion rule in the idempotent completion**: `X_a ⊗ X_b` is a biproduct of the objects
`X_(a+b-2j)` for `0 ≤ j ≤ min a b`, when `[1], …, [a + b]` are units. -/
noncomputable def fusionIsBilimit : (fusionBicone a b h).IsBilimit :=
  isBilimitOfTotal _ <| by
    simp only [fusionBicone_π, fusionBicone_ι]
    -- The point of the bicone, in the types of the summands and in the identity on the right, is
    -- `X_a ⊗ X_b` by definition (`fusionBicone_pt`).
    exact sum_fusionπ_comp_fusionι a b h

/-! ### The decomposition in the additive and idempotent envelope -/

open Karoubi (toEnvelope)

/-- **The fusion rule**: in the additive and idempotent envelope, `X_a ⊗ X_b` is isomorphic to the
biproduct of the objects `X_(a+b-2j)` over `0 ≤ j ≤ min a b`, when `[1], …, [a + b]` are units. The
numbers `a + b - 2 j` are `|a - b|, |a - b| + 2, …, a + b`. -/
noncomputable def fusionIso :
    (toEnvelope (TLCat R δ)).obj
        (jonesWenzlObj a (isUnit_qInt_of_le (Nat.le_add_right a b) h)) ⊗
      (toEnvelope (TLCat R δ)).obj
        (jonesWenzlObj b (isUnit_qInt_of_le (Nat.le_add_left b a) h)) ≅
    ⨁ fun j : Fin (min a b + 1) ↦ (toEnvelope (TLCat R δ)).obj
      (jonesWenzlObj (a + b - 2 * j) (isUnit_qInt_of_le (Nat.sub_le _ _) h)) :=
  Functor.Monoidal.μIso (toEnvelope (TLCat R δ)) _ _ ≪≫
    biproduct.uniqueUpToIso _
      (isBilimitOfPreserves (toEnvelope (TLCat R δ)) (fusionIsBilimit a b h))

/-- The component of `fusionIso` at `X_(a+b-2j)` is the image of `fusionπ`. -/
@[reassoc (attr := simp)]
theorem fusionIso_hom_comp_π (j : Fin (min a b + 1)) :
    (fusionIso a b h).hom ≫ biproduct.π _ j =
      Functor.LaxMonoidal.μ (toEnvelope (TLCat R δ)) _ _ ≫
        (toEnvelope (TLCat R δ)).map
          (fusionπ a b j _ _ (isUnit_qInt_of_le (Nat.sub_le _ _) h)) := by
  have hj : (biproduct.uniqueUpToIso _ (isBilimitOfPreserves (toEnvelope (TLCat R δ))
      (fusionIsBilimit a b h))).hom ≫ biproduct.π _ j =
        (toEnvelope (TLCat R δ)).map
          (fusionπ a b j _ _ (isUnit_qInt_of_le (Nat.sub_le _ _) h)) := by
    rw [biproduct.uniqueUpToIso_hom, biproduct.lift_π, Functor.mapBicone_π, fusionBicone_π]
    -- The two sides differ only in the source `(fusionBicone a b h).pt` or `X_a ⊗ X_b` of the
    -- morphism, which agree by definition (`fusionBicone_pt`).
    rfl
  rw [fusionIso, ← hj, ← Functor.Monoidal.μIso_hom]
  -- `μIso` ends at `F (X_a ⊗ X_b)` and the second isomorphism starts at the point of the mapped
  -- bicone. These agree by definition (`Functor.mapBicone_pt`, `fusionBicone_pt`), but they type
  -- the composite, so rewriting with `Iso.trans_hom` and `Category.assoc` does not apply.
  exact (congrArg (· ≫ _) (Iso.trans_hom _ _)).trans (Category.assoc _ _ _)

/-- The inverse of `fusionIso` on `X_(a+b-2j)` is the image of `fusionι`. -/
@[reassoc (attr := simp)]
theorem ι_comp_fusionIso_inv (j : Fin (min a b + 1)) :
    biproduct.ι _ j ≫ (fusionIso a b h).inv =
      (toEnvelope (TLCat R δ)).map (fusionι a b j _ _ (isUnit_qInt_of_le (Nat.sub_le _ _) h)) ≫
        Functor.OplaxMonoidal.δ (toEnvelope (TLCat R δ)) _ _ := by
  have hj : biproduct.ι _ j ≫ (biproduct.uniqueUpToIso _ (isBilimitOfPreserves
      (toEnvelope (TLCat R δ)) (fusionIsBilimit a b h))).inv =
        (toEnvelope (TLCat R δ)).map
          (fusionι a b j _ _ (isUnit_qInt_of_le (Nat.sub_le _ _) h)) := by
    rw [biproduct.uniqueUpToIso_inv, biproduct.ι_desc, Functor.mapBicone_ι, fusionBicone_ι]
    -- As in `fusionIso_hom_comp_π`, only the form of the target differs (`fusionBicone_pt`).
    rfl
  rw [fusionIso, ← hj, ← Functor.Monoidal.μIso_inv]
  -- As in `fusionIso_hom_comp_π`, the middle object has two forms, equal by definition
  -- (`Functor.mapBicone_pt`, `fusionBicone_pt`), so rewriting does not apply.
  exact (congrArg (_ ≫ ·) (Iso.trans_inv _ _)).trans (Category.assoc _ _ _).symm

end Generic

end TauCeti.TLCat
