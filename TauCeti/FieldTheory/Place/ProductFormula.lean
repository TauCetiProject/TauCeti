/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.FieldTheory.AlgebraicClosure
public import TauCeti.Analysis.AbsoluteValue.ResidueField
public import TauCeti.FieldTheory.Place.Basic

import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Analysis.AbsoluteValue.FiniteOrder
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.FieldTheory.Place.Rat
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Product formula families

A *product formula family* on a field `K` is a family `v : ι → AbsoluteValue K ℝ` of pairwise
inequivalent nontrivial absolute values together with positive real exponents `e : ι → ℝ`, such
that every nonzero `x : K` has `v i x = 1` for all but finitely many `i` and
`∏ᶠ i, v i x ^ e i = 1`. Writing `|x|_i = v i x ^ e i`, the functions `|·|_i` are the
*valuations* of Artin and Whaples: positive powers of absolute values, which need not satisfy the
triangle inequality themselves (the square of the usual absolute value at a complex place of a
number field does not). The family is the same thing as a set of places of `K`
(`TauCeti.Field.Place`) with one such valuation chosen in each, and the product formula is Axiom 1
of Artin and Whaples. The global fields are the fields carrying a product formula family one of
whose members is archimedean or discrete with finite residue field. The notion differs from Tau
Ceti's `Height.GeneralizedGlobalField`, which extends Mathlib's `Height.AdmissibleAbsValues`: there
the family is chosen data, each valuation has exponent `1` or is repeated, and the nonarchimedean
members are required to be discrete.

This file develops the elementary theory of these families, uniformly for all fields: their
invariance under reindexing and under the changes of representative `(v i, e i) ↦ (w i, f i)`
with `w i` equivalent to `v i` and `w i ^ f i = v i ^ e i`, the field of constants of a family of
nonarchimedean absolute values, which is finite when some member has finite residue field, the
finiteness of the set of archimedean members, and the restriction of a family to a subfield,
which is how the characterization of global fields reduces to the rational function fields `ℚ`
and `𝔽_p(t)`.

## Main definitions

* `TauCeti.IsProductFormulaFamily v e`: the family `(v, e)` is a product formula family.
* `TauCeti.IsProductFormulaFamily.constants`: the field of constants `{x | ∀ i, v i x ≤ 1}` of a
  product formula family all of whose members are nonarchimedean.

## Main results

* `TauCeti.IsProductFormulaFamily.of_isEquiv`: replacing each member by an equivalent absolute
  value and its exponent so that the valuations `v i ^ e i` do not change gives a product formula
  family; `TauCeti.isProductFormulaFamily_rpow_iff` is the case `w i = v i ^ c i`.
* `TauCeti.isProductFormulaFamily_smul_iff`: multiplying all exponents by one positive constant.
* `TauCeti.isProductFormulaFamily_comp_equiv_iff`: reindexing along a bijection.
* `TauCeti.IsProductFormulaFamily.infinite`: a field with a nonempty product formula family is
  infinite.
* `TauCeti.IsProductFormulaFamily.apply_eq_one_of_forall_apply_le_one`: a nonzero element at
  which every member is at most `1` is a unit for every member.
* `TauCeti.IsProductFormulaFamily.mem_constants_iff_eq_zero_or`: the field of constants is
  `{0} ∪ {x | ∀ i, v i x = 1}`, and `TauCeti.IsProductFormulaFamily.constants_eq_top_iff`: it is
  all of `K` only for the empty family.
* `TauCeti.IsProductFormulaFamily.finite_constants`: the field of constants is finite as soon as
  one member has finite residue field (`AbsoluteValue.HasFiniteResidueField`), and
  `TauCeti.IsProductFormulaFamily.constants_eq_algebraicClosure`: it is then the algebraic closure
  in `K` of any finite subfield.
* `TauCeti.IsProductFormulaFamily.mem_constants_iff_isIntegral`: a finite field of constants is the
  integral closure of `ℤ` in `K`, that is, the relative algebraic closure of the prime field in
  `K`; it is also the integral closure of every finite ring
  (`TauCeti.IsProductFormulaFamily.mem_constants_iff_isIntegral_of_finite`).
* `TauCeti.IsProductFormulaFamily.exists_not_isNonarchimedean`: in characteristic zero, a family
  with a member of finite residue field has an archimedean member.
* `TauCeti.IsProductFormulaFamily.finite_setOf_not_isNonarchimedean`: a product formula family has
  only finitely many archimedean members.
* `TauCeti.IsProductFormulaFamily.exists_isProductFormulaFamily_comap`: the restriction of a
  product formula family on `K` to a field `K₀ → K`. Its members are the places `p` of `K₀` below
  some member, and the valuation at `p` is the product of the valuations of the members above `p`;
  there are finitely many of these (`TauCeti.IsProductFormulaFamily.finite_setOf_isEquiv_comp`).
* `TauCeti.IsProductFormulaFamily.finite_setOf_not_isNonarchimedean`: a product formula family has
  only finitely many archimedean members.

## References

* E. Artin and G. Whaples, *Axiomatic characterization of fields by the product formula for
  valuations*, Bull. Amer. Math. Soc. 51 (1945), 469–492, §§1–2.
* E. Artin, *Algebraic Numbers and Algebraic Functions*, Gordon and Breach, 1967, Chapter 12.
-/

public section

open Function

namespace TauCeti

variable {K : Type*} [Field K] {ι κ : Type*} {v : ι → AbsoluteValue K ℝ} {e : ι → ℝ}

/-- A **product formula family** on a field `K`: pairwise inequivalent nontrivial absolute values
`v i` with positive exponents `e i`, such that for every nonzero `x` only finitely many `v i x`
differ from `1` and the product formula `∏ᶠ i, v i x ^ e i = 1` holds. This is Axiom 1 of Artin
and Whaples, with the valuation `v i ^ e i` encoded by an absolute value and an exponent. -/
structure IsProductFormulaFamily (v : ι → AbsoluteValue K ℝ) (e : ι → ℝ) : Prop where
  /-- Every member is a nontrivial absolute value. -/
  isNontrivial (i : ι) : (v i).IsNontrivial
  /-- Distinct members are not equivalent: they define distinct places. -/
  not_isEquiv : Pairwise fun i j ↦ ¬ (v i).IsEquiv (v j)
  /-- Every exponent is positive. -/
  exponent_pos (i : ι) : 0 < e i
  /-- A nonzero element has absolute value `1` at all but finitely many members. -/
  hasFiniteMulSupport {x : K} (hx : x ≠ 0) : HasFiniteMulSupport fun i ↦ v i x
  /-- The product formula. -/
  finprod_rpow_eq_one {x : K} (hx : x ≠ 0) : ∏ᶠ i, v i x ^ e i = 1

namespace IsProductFormulaFamily

/-- The empty family is a product formula family on every field. -/
theorem of_isEmpty [IsEmpty ι] : IsProductFormulaFamily v e where
  isNontrivial i := isEmptyElim i
  not_isEquiv i := isEmptyElim i
  exponent_pos i := isEmptyElim i
  hasFiniteMulSupport _ := Set.toFinite _
  finprod_rpow_eq_one _ := finprod_of_isEmpty _

variable (h : IsProductFormulaFamily v e)
include h

/-- The valuation `v i x ^ e i` of a product formula family is `1` exactly when `v i x` is. -/
theorem rpow_eq_one_iff {i : ι} {x : K} : v i x ^ e i = 1 ↔ v i x = 1 := by
  conv_lhs => rw [← Real.one_rpow (e i)]
  exact Real.rpow_left_inj ((v i).nonneg x) zero_le_one (h.exponent_pos i).ne'

/-- The valuations of a nonzero element differ from `1` at only finitely many members. -/
theorem hasFiniteMulSupport_rpow {x : K} (hx : x ≠ 0) :
    HasFiniteMulSupport fun i ↦ v i x ^ e i :=
  (h.hasFiniteMulSupport hx).subset fun _ hi ↦ mt h.rpow_eq_one_iff.2 hi

/-- **Change of representatives.** Replacing every member `v i` of a product formula family by an
equivalent absolute value `w i`, and its exponent by an `f i` with `w i x ^ f i = v i x ^ e i`,
gives a product formula family. The new exponents are automatically positive. -/
theorem of_isEquiv {w : ι → AbsoluteValue K ℝ} {f : ι → ℝ} (hvw : ∀ i, (v i).IsEquiv (w i))
    (hwf : ∀ i x, w i x ^ f i = v i x ^ e i) : IsProductFormulaFamily w f where
  isNontrivial i := (hvw i).isNontrivial (h.isNontrivial i)
  not_isEquiv i j hij hw := h.not_isEquiv hij ((hvw i).trans (hw.trans (hvw j).symm))
  exponent_pos i := by
    obtain ⟨x, hx⟩ := (h.isNontrivial i).exists_abv_gt_one
    have hwx : 1 < w i x := (hvw i).one_lt_iff.1 hx
    have hv : 1 < w i x ^ f i := hwf i x ▸ Real.one_lt_rpow hx (h.exponent_pos i)
    rcases (Real.one_lt_rpow_iff ((w i).nonneg x)).1 hv with ⟨-, hf⟩ | ⟨-, hlt, -⟩
    exacts [hf, absurd hwx hlt.not_gt]
  hasFiniteMulSupport hx := (h.hasFiniteMulSupport hx).subset fun i hi ↦
    mt (hvw i).eq_one_iff.1 hi
  finprod_rpow_eq_one hx := by simpa only [hwf] using h.finprod_rpow_eq_one hx

/-- Multiplying all exponents of a product formula family by one positive constant gives a
product formula family. -/
theorem smul {c : ℝ} (hc : 0 < c) : IsProductFormulaFamily v (c • e) where
  isNontrivial := h.isNontrivial
  not_isEquiv := h.not_isEquiv
  exponent_pos i := mul_pos hc (h.exponent_pos i)
  hasFiniteMulSupport := h.hasFiniteMulSupport
  finprod_rpow_eq_one {x} hx := by
    calc ∏ᶠ i, v i x ^ (c • e) i = ∏ᶠ i, (v i x ^ e i) ^ c := finprod_congr fun i ↦ by
          rw [Pi.smul_apply, smul_eq_mul, mul_comm, Real.rpow_mul ((v i).nonneg x)]
      _ = (∏ᶠ i, v i x ^ e i) ^ c :=
          (Real.finprod_rpow (h.hasFiniteMulSupport_rpow hx) (fun i ↦ by positivity) c).symm
      _ = 1 := by rw [h.finprod_rpow_eq_one hx, Real.one_rpow]

/-- Reindexing a product formula family along a bijection gives a product formula family. -/
theorem comp_equiv (σ : κ ≃ ι) : IsProductFormulaFamily (v ∘ σ) (e ∘ σ) where
  isNontrivial k := h.isNontrivial (σ k)
  not_isEquiv _ _ hkl := h.not_isEquiv (σ.injective.ne hkl)
  exponent_pos k := h.exponent_pos (σ k)
  hasFiniteMulSupport hx := (h.hasFiniteMulSupport hx).preimage σ.injective.injOn
  finprod_rpow_eq_one hx := (finprod_comp_equiv σ).trans (h.finprod_rpow_eq_one hx)

/-- A field with a nonempty product formula family is infinite: a finite field has no nontrivial
absolute value. -/
theorem infinite [Nonempty ι] : Infinite K := by
  by_contra hK
  have := not_infinite_iff_finite.1 hK
  exact (Field.Place.isEmpty_of_finite (K := K)).false
    (Field.Place.mk _ (h.isNontrivial (Classical.arbitrary ι)))

/-! ### Elements bounded at every member -/

/-- A nonzero element at which every member of a product formula family is at least `1` has
absolute value exactly `1` at every member. -/
theorem apply_eq_one_of_forall_one_le_apply {x : K} (hx : x ≠ 0) (hle : ∀ i, 1 ≤ v i x)
    (i : ι) : v i x = 1 := by
  refine (hle i).eq_or_lt.elim Eq.symm fun hlt ↦ absurd (h.finprod_rpow_eq_one hx) ?_
  have hone (j : ι) : 1 ≤ v j x ^ e j := Real.one_le_rpow (hle j) (h.exponent_pos j).le
  rw [← mul_finprod_cond_ne i (h.hasFiniteMulSupport_rpow hx)]
  refine (lt_of_lt_of_le ?_ (le_mul_of_one_le_right (by positivity) ?_)).ne'
  · exact Real.one_lt_rpow hlt (h.exponent_pos i)
  · exact one_le_finprod fun j ↦ one_le_finprod fun _ ↦ hone j

/-- A nonzero element at which every member of a product formula family is at most `1` has
absolute value exactly `1` at every member. -/
theorem apply_eq_one_of_forall_apply_le_one {x : K} (hx : x ≠ 0) (hle : ∀ i, v i x ≤ 1)
    (i : ι) : v i x = 1 := by
  have hinv (j : ι) : v j x⁻¹ = (v j x)⁻¹ := map_inv₀ (v j) x
  have hge (j : ι) : 1 ≤ v j x⁻¹ := by
    rw [hinv]
    exact one_le_inv₀ ((v j).pos hx) |>.2 (hle j)
  have := h.apply_eq_one_of_forall_one_le_apply (inv_ne_zero hx) hge i
  rwa [hinv, inv_eq_one] at this

/-! ### The field of constants -/

/-- The **field of constants** of a product formula family all of whose members are
nonarchimedean: the elements `x` with `v i x ≤ 1` for every member. It is closed under inverses
by the product formula, which also shows that its nonzero elements have absolute value `1` at
every member (`TauCeti.IsProductFormulaFamily.mem_constants_iff_eq_zero_or`). -/
def constants (hv : ∀ i, IsNonarchimedean (v i)) : Subfield K where
  carrier := {x | ∀ i, v i x ≤ 1}
  mul_mem' {x y} hx hy i := by
    rw [map_mul]
    exact (mul_le_of_le_one_left ((v i).nonneg y) (hx i)).trans (hy i)
  one_mem' i := (map_one (v i)).le
  add_mem' {x y} hx hy i := (hv i x y).trans (max_le (hx i) (hy i))
  zero_mem' i := by simp
  neg_mem' {x} hx i := by simpa only [map_neg_eq_map] using hx i
  inv_mem' x hx i := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    rw [map_inv₀, h.apply_eq_one_of_forall_apply_le_one hx0 hx i, inv_one]

variable (hv : ∀ i, IsNonarchimedean (v i))

/-- An element lies in the field of constants exactly when every member is at most `1` there. -/
@[simp]
theorem mem_constants_iff {x : K} : x ∈ h.constants hv ↔ ∀ i, v i x ≤ 1 :=
  Iff.rfl

/-- A nonzero constant has absolute value `1` at every member. -/
theorem apply_eq_one_of_mem_constants {x : K} (hx : x ∈ h.constants hv) (hx0 : x ≠ 0) (i : ι) :
    v i x = 1 :=
  h.apply_eq_one_of_forall_apply_le_one hx0 hx i

/-- The field of constants is `{0} ∪ {x | ∀ i, v i x = 1}`. -/
theorem mem_constants_iff_eq_zero_or {x : K} :
    x ∈ h.constants hv ↔ x = 0 ∨ ∀ i, v i x = 1 := by
  refine ⟨fun hx ↦ or_iff_not_imp_left.2 (h.apply_eq_one_of_mem_constants hv hx), ?_⟩
  rintro (rfl | hx)
  · exact zero_mem _
  · exact fun i ↦ (hx i).le

/-- Two distinct constants are at distance `1` for every member: the field of constants maps
injectively to the residue field of every member. -/
theorem apply_sub_eq_one_of_mem_constants {x y : K} (hx : x ∈ h.constants hv)
    (hy : y ∈ h.constants hv) (hxy : x ≠ y) (i : ι) : v i (x - y) = 1 :=
  h.apply_eq_one_of_mem_constants hv (sub_mem hx hy) (sub_ne_zero.2 hxy) i

/-- The field of constants is all of `K` exactly when the family is empty. -/
theorem constants_eq_top_iff : h.constants hv = ⊤ ↔ IsEmpty ι := by
  refine ⟨fun htop ↦ isEmpty_iff.2 fun i ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := (h.isNontrivial i).exists_abv_gt_one
    exact (((h.mem_constants_iff hv).1 (htop ▸ Subfield.mem_top x)) i).not_gt hx
  · exact eq_top_iff.2 fun x _ ↦ (h.mem_constants_iff hv).2 isEmptyElim

/-- If some member of a product formula family has finite residue field, the field of constants
is finite: distinct constants are at distance `1` for that member
(`TauCeti.IsProductFormulaFamily.apply_sub_eq_one_of_mem_constants`), so they lie in distinct
residue classes. -/
theorem finite_constants {i : ι} (hi : (v i).HasFiniteResidueField) :
    Finite (h.constants hv) := by
  obtain ⟨s, hs⟩ := AbsoluteValue.hasFiniteResidueField_iff.1 hi
  choose g hgs hg using fun c : h.constants hv ↦ hs c ((h.mem_constants_iff hv).1 c.property i)
  refine Finite.of_injective (fun c ↦ (⟨g c, hgs c⟩ : s)) fun c d hcd ↦ ?_
  have hcd : g c = g d := congrArg Subtype.val hcd
  by_contra hne
  -- `c - d = (c - g c) + (g d - d)` is a sum of two elements of value less than `1`.
  have hlt : v i ((c : K) - d) < 1 := by
    calc v i ((c : K) - d) = v i (((c : K) - g c) + (g d - d)) := by
          rw [hcd, sub_add_sub_cancel]
      _ ≤ max (v i ((c : K) - g c)) (v i (g d - d)) := hv i _ _
      _ < 1 := max_lt (hg c) (by rw [AbsoluteValue.map_sub]; exact hg d)
  exact hlt.ne (h.apply_sub_eq_one_of_mem_constants hv c.property d.property
    (Subtype.coe_ne_coe.2 hne) i)

/-- An element of `K` algebraic over a finite subfield `F` is a constant: it is `0` or has finite
order (`IsIntegral.isOfFinOrder`), and every absolute value is `1` at an element of finite
order. -/
theorem mem_constants_of_isAlgebraic (F : Type*) [Field F] [Finite F] [Algebra F K] {x : K}
    (hx : IsAlgebraic F x) : x ∈ h.constants hv := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact zero_mem _
  · exact (h.mem_constants_iff hv).2 fun i ↦
      ((v i).map_eq_one_of_isOfFinOrder (hx.isIntegral.isOfFinOrder hx0)).le

/-- **The field of constants is the algebraic closure of a finite subfield.** If `F` is a finite
subfield of `K` and some member of a product formula family has finite residue field, the field
of constants consists of the elements of `K` algebraic over `F`. Indeed it is then a finite field
(`TauCeti.IsProductFormulaFamily.finite_constants`), so its nonzero elements have finite order and
are algebraic over `F`; the converse is
`TauCeti.IsProductFormulaFamily.mem_constants_of_isAlgebraic`. -/
theorem constants_eq_algebraicClosure (F : Type*) [Field F] [Finite F] [Algebra F K] {i : ι}
    (hi : (v i).HasFiniteResidueField) :
    h.constants hv = (algebraicClosure F K).toSubfield := by
  have := h.finite_constants hv hi
  ext x
  rw [IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
  refine ⟨fun hx ↦ ?_, h.mem_constants_of_isAlgebraic hv F⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · exact isAlgebraic_zero
  · have hfin : IsOfFinOrder (⟨x, hx⟩ : h.constants hv) :=
      (isUnit_iff_ne_zero.2 fun h0 ↦ hx0 (congrArg Subtype.val h0)).isOfFinOrder
    exact ((h.constants hv).subtype.toMonoidHom.isOfFinOrder hfin).isAlgebraic F

/-- An element integral over `ℤ` lies in the field of constants. -/
theorem mem_constants_of_isIntegral {x : K} (hx : IsIntegral ℤ x) : x ∈ h.constants hv :=
  (h.mem_constants_iff hv).2 fun i ↦ AbsoluteValue.apply_le_one_of_isIntegral_int (hv i) hx

/-- **A finite field of constants is the integral closure of `ℤ`**: in characteristic `p` it is
the relative algebraic closure of the prime field in `K`. The field of constants is finite as soon
as one member has finite residue field (`TauCeti.IsProductFormulaFamily.finite_constants`). -/
theorem mem_constants_iff_isIntegral [Finite (h.constants hv)] {x : K} :
    x ∈ h.constants hv ↔ IsIntegral ℤ x :=
  ⟨fun hx ↦ (Algebra.IsIntegral.isIntegral (R := ℤ) (⟨x, hx⟩ : h.constants hv)).algebraMap,
    h.mem_constants_of_isIntegral hv⟩

/-- **A finite field of constants is the integral closure of every finite ring**, for instance of
the prime field `ZMod p` or of the field of constants itself. The field of constants is finite as
soon as one member has finite residue field
(`TauCeti.IsProductFormulaFamily.finite_constants`). -/
theorem mem_constants_iff_isIntegral_of_finite (R : Type*) [CommRing R] [Finite R] [Algebra R K]
    [Finite (h.constants hv)] {x : K} : x ∈ h.constants hv ↔ IsIntegral R x := by
  rw [h.mem_constants_iff_isIntegral hv]
  exact ⟨IsIntegral.tower_top, isIntegral_trans x⟩

/-- In characteristic zero, a product formula family with a member of finite residue field has
an archimedean member. Otherwise every member is at most `1` at the natural numbers, which would
then all lie in the field of constants, a finite field
(`TauCeti.IsProductFormulaFamily.finite_constants`). -/
theorem exists_not_isNonarchimedean [CharZero K] {i : ι} (hi : (v i).HasFiniteResidueField) :
    ∃ j, ¬ IsNonarchimedean (v j) := by
  by_contra! hv
  have := h.finite_constants hv hi
  have hmem (n : ℕ) : (n : K) ∈ h.constants hv := (h.mem_constants_iff hv).2 fun j ↦
    AbsoluteValue.isNonarchimedean_iff_forall_natCast_le_one.1 (hv j) n
  have : Finite ℕ := Finite.of_injective (fun n ↦ (⟨n, hmem n⟩ : h.constants hv))
    fun m n hmn ↦ Nat.cast_injective (congrArg Subtype.val hmn)
  exact not_finite ℕ

/-! ### Restriction to a subfield -/

section Comap

variable {K₀ : Type*} [Field K₀] (σ : K₀ →+* K)

/-- Only finitely many members of a product formula family on `K` lie above a given place of a
field `K₀ → K`. -/
theorem finite_setOf_isEquiv_comp (p : Field.Place K₀) :
    {i | ((v i).comp σ.injective).IsEquiv p.rep}.Finite := by
  obtain ⟨a, ha0, ha⟩ := p.isNontrivial_rep
  refine (h.hasFiniteMulSupport (σ.injective.ne ha0 |>.trans_eq (map_zero σ))).subset
    fun i (hi : ((v i).comp σ.injective).IsEquiv p.rep) ↦ ?_
  exact mt (hi.eq_one_iff (x := a)).1 ha

/-- The product formula of a product formula family on `K`, at an element of a field `K₀ → K`,
regrouped by the places of `K₀` below the members: members trivial on `K₀` contribute `1`. -/
private theorem finprod_finprod_mem_isEquiv_comp_eq_one {x : K₀} (hx : x ≠ 0) :
    ∏ᶠ p : {p : Field.Place K₀ // ∃ i, ((v i).comp σ.injective).IsEquiv p.rep},
      ∏ᶠ i ∈ {i | ((v i).comp σ.injective).IsEquiv p.val.rep}, v i (σ x) ^ e i = 1 := by
  classical
  have hσx : σ x ≠ 0 := (map_ne_zero σ).2 hx
  -- `g i` is the place of `K₀` below the member `i`, if `v i` is nontrivial on `K₀`.
  let g : ι → Option (Field.Place K₀) := fun i ↦
    if hi : ((v i).comp σ.injective).IsNontrivial then some (Field.Place.mk _ hi) else none
  have hg (i : ι) (q : Field.Place K₀) :
      g i = some q ↔ ((v i).comp σ.injective).IsEquiv q.rep := by
    by_cases hi : ((v i).comp σ.injective).IsNontrivial
    · simp [g, hi, Field.Place.mk_eq_iff]
    · simp only [g, hi, dite_false, reduceCtorEq, false_iff]
      exact fun hq ↦ hi (hq.isNontrivial_congr.2 q.isNontrivial_rep)
  have hfib (q : Field.Place K₀) : ∏ᶠ a : {a // g a = some q}, v a (σ x) ^ e a =
      ∏ᶠ i ∈ {i | ((v i).comp σ.injective).IsEquiv q.rep}, v i (σ x) ^ e i := by
    exact (finprod_subtype_eq_finprod_cond (f := fun a ↦ v a (σ x) ^ e a) _).trans <|
      finprod_congr fun i ↦ finprod_congr_Prop (propext (hg i q)) fun _ ↦ rfl
  have hnone : ∏ᶠ a : {a // g a = none}, v a (σ x) ^ e a = 1 :=
    finprod_eq_one_of_forall_eq_one fun ⟨i, hi⟩ ↦ by
      have hi' : ¬ ((v i).comp σ.injective).IsNontrivial := fun hnt ↦ by simp [g, hnt] at hi
      have hvi : v i (σ x) = 1 := (AbsoluteValue.not_isNontrivial_iff _).1 hi' x hx
      simp [hvi]
  have hfin := h.hasFiniteMulSupport_rpow hσx
  have hsupp : HasFiniteMulSupport fun q : Field.Place K₀ ↦
      ∏ᶠ a : {a // g a = some q}, v a (σ x) ^ e a := by
    refine ((hfin.image g).preimage (Option.some_injective _).injOn).subset fun q hq ↦ ?_
    obtain ⟨⟨a, ha⟩, hne⟩ := exists_ne_one_of_finprod_ne_one hq
    exact ⟨a, hne, ha⟩
  -- Places of `K₀` below no member contribute `1`.
  have hbelow := finprod_comp_eq_of_injective
    (Subtype.val_injective (p := fun p : Field.Place K₀ ↦
      ∃ i, ((v i).comp σ.injective).IsEquiv p.rep))
    (fun q ↦ ∏ᶠ a : {a // g a = some q}, v a (σ x) ^ e a) fun q hq ↦ by
      rw [hfib]
      exact finprod_mem_of_eqOn_one fun i hi ↦ absurd ⟨⟨q, i, hi⟩, rfl⟩ hq
  rw [← h.finprod_rpow_eq_one hσx, ← finprod_fiberwise g _ hfin, finprod_option hsupp, hnone,
    one_mul, ← hbelow]
  exact finprod_congr fun p ↦ (hfib p.val).symm

/-- **Restriction of a product formula family** to a field `K₀ → K`, such as a subfield. Its
members are the places `p` of `K₀` below some member of the family, that is, on whose
representative some member restricts to an equivalent absolute value; members trivial on `K₀`
are dropped. The valuation of the restricted family at `p` is the product of the valuations of
the finitely many members above `p` (`TauCeti.IsProductFormulaFamily.finite_setOf_isEquiv_comp`),
and the restricted family is again a product formula family. -/
theorem exists_isProductFormulaFamily_comap :
    ∃ e' : {p : Field.Place K₀ // ∃ i, ((v i).comp σ.injective).IsEquiv p.rep} → ℝ,
      IsProductFormulaFamily (fun p ↦ p.val.rep) e' ∧ ∀ p x, p.val.rep x ^ e' p =
        ∏ᶠ i ∈ {i | ((v i).comp σ.injective).IsEquiv p.val.rep}, v i (σ x) ^ e i := by
  classical
  -- The members above `p` are powers of the representative of `p`; `c p i` is the exponent.
  have hc (p : Field.Place K₀) (i : ι) (hi : ((v i).comp σ.injective).IsEquiv p.rep) :=
    AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 hi.symm
  let c (p : Field.Place K₀) (i : ι) : ℝ :=
    if hi : ((v i).comp σ.injective).IsEquiv p.rep then (hc p i hi).choose else 0
  have hc_pos {p i} (hi : ((v i).comp σ.injective).IsEquiv p.rep) : 0 < c p i := by
    simpa [c, hi] using (hc p i hi).choose_spec.1
  have hc_eq {p i} (hi : ((v i).comp σ.injective).IsEquiv p.rep) (x : K₀) :
      p.rep x ^ c p i = v i (σ x) := by
    simpa [c, hi] using congrFun (hc p i hi).choose_spec.2 x
  let F (p : Field.Place K₀) : Set ι := {i | ((v i).comp σ.injective).IsEquiv p.rep}
  have hF (p : Field.Place K₀) : (F p).Finite := h.finite_setOf_isEquiv_comp σ p
  have hval (p : Field.Place K₀) (x : K₀) :
      p.rep x ^ (∑ᶠ i ∈ F p, c p i * e i) = ∏ᶠ i ∈ F p, v i (σ x) ^ e i := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (hF p), finprod_mem_eq_finite_toFinset_prod _ (hF p),
      Real.rpow_sum_of_nonneg (p.rep.nonneg x) fun i hi ↦
        (mul_pos (hc_pos ((hF p).mem_toFinset.1 hi)) (h.exponent_pos i)).le]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Real.rpow_mul (p.rep.nonneg x), hc_eq ((hF p).mem_toFinset.1 hi)]
  -- Distinct places of `K₀` have disjoint sets of members above them.
  have hinj : Injective fun p : {p : Field.Place K₀ // ∃ i, ((v i).comp σ.injective).IsEquiv
      p.rep} ↦ p.property.choose := fun p q hpq ↦ by
    have hq := q.property.choose_spec
    beta_reduce at hpq
    rw [← hpq] at hq
    exact Subtype.ext (Field.Place.eq_iff_isEquiv_rep.2 (p.property.choose_spec.symm.trans hq))
  refine ⟨fun p ↦ ∑ᶠ i ∈ F p.val, c p.val i * e i, ⟨fun p ↦ p.val.isNontrivial_rep, ?_, fun p ↦ ?_,
    fun {x} hx ↦ ?_, fun {x} hx ↦ ?_⟩, fun p x ↦ hval p.val x⟩
  · exact fun p q hpq hrep ↦ hpq (Subtype.ext (Field.Place.eq_iff_isEquiv_rep.2 hrep))
  · rw [finsum_mem_eq_finite_toFinset_sum _ (hF p.val)]
    exact Finset.sum_pos (fun i hi ↦ mul_pos (hc_pos ((hF p.val).mem_toFinset.1 hi))
      (h.exponent_pos i)) ⟨_, (hF p.val).mem_toFinset.2 p.property.choose_spec⟩
  · refine Set.Finite.of_finite_image ((h.hasFiniteMulSupport ((map_ne_zero σ).2 hx)).subset ?_)
      hinj.injOn
    rintro _ ⟨p, hp, rfl⟩
    exact mt (p.property.choose_spec.eq_one_iff (x := x)).1 hp
  · simp_rw [hval]
    exact h.finprod_finprod_mem_isEquiv_comp_eq_one σ hx

end Comap

/-! ### Archimedean members -/

/-- A product formula family has only finitely many archimedean members. In characteristic zero
these are the members whose restriction to `ℚ` is equivalent to the real absolute value
(`AbsoluteValue.not_isNonarchimedean_iff_under_isEquiv_real`), that is, the members above the real
place of `ℚ`, of which there are finitely many
(`TauCeti.IsProductFormulaFamily.finite_setOf_isEquiv_comp`). In positive characteristic every
absolute value is nonarchimedean. -/
theorem finite_setOf_not_isNonarchimedean : {i | ¬ IsNonarchimedean (v i)}.Finite := by
  by_cases hK : CharZero K
  · refine (h.finite_setOf_isEquiv_comp (algebraMap ℚ K) Field.Place.realPlace).subset
      fun i hi ↦ ?_
    exact (AbsoluteValue.not_isNonarchimedean_iff_under_isEquiv_real.1 hi).trans
      Field.Place.isEquiv_rep_realPlace.symm
  · exact Set.finite_empty.subset fun i hi ↦ hK (AbsoluteValue.charZero_of_not_isNonarchimedean hi)

end IsProductFormulaFamily

/-- Multiplying all exponents by one positive constant does not change whether a family is a
product formula family. -/
theorem isProductFormulaFamily_smul_iff {c : ℝ} (hc : 0 < c) :
    IsProductFormulaFamily v (c • e) ↔ IsProductFormulaFamily v e := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul hc⟩
  simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using h.smul (inv_pos.2 hc)

/-- Reindexing along a bijection does not change whether a family is a product formula family. -/
theorem isProductFormulaFamily_comp_equiv_iff (σ : κ ≃ ι) :
    IsProductFormulaFamily (v ∘ σ) (e ∘ σ) ↔ IsProductFormulaFamily v e := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_equiv σ⟩
  simpa [Function.comp_def] using h.comp_equiv σ.symm

/-- Replacing every member `v i` by a power `v i ^ c i` that is again an absolute value, and its
exponent `e i` by `e i / c i`, does not change whether a family is a product formula family. By
`AbsoluteValue.rpow_add_le_of_le_one` the power is an absolute value whenever `0 < c i ≤ 1`. -/
theorem isProductFormulaFamily_rpow_iff {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hadd : ∀ i x y, v i (x + y) ^ c i ≤ v i x ^ c i + v i y ^ c i) :
    IsProductFormulaFamily (fun i ↦ (v i).rpow (hc i) (hadd i)) (fun i ↦ e i / c i) ↔
      IsProductFormulaFamily v e := by
  have hval (i : ι) (x : K) : (v i).rpow (hc i) (hadd i) x ^ (e i / c i) = v i x ^ e i := by
    rw [AbsoluteValue.rpow_apply, ← Real.rpow_mul ((v i).nonneg x),
      mul_div_cancel₀ _ (hc i).ne']
  exact ⟨fun h ↦ h.of_isEquiv (fun i ↦ ((v i).isEquiv_rpow _ _).symm) fun i x ↦ (hval i x).symm,
    fun h ↦ h.of_isEquiv (fun i ↦ (v i).isEquiv_rpow _ _) hval⟩

end TauCeti
