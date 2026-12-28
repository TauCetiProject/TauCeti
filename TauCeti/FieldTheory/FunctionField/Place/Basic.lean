/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Valuation.Integral
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import TauCeti.RingTheory.Valuation.Discrete.UnitPart
public import TauCeti.RingTheory.Valuation.IsTrivialOn
import Mathlib.FieldTheory.Finiteness
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.Valuation.Surjective
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Places of an algebraic function field

A *place* of a field extension `F/k` is a normalized discrete valuation of `F` that is trivial
on `k`: a valuation `v : Valuation F ℤᵐ⁰` which is surjective and satisfies `v c = 1` for every
nonzero constant `c`. This is the object Stichtenoth introduces in
*Algebraic Function Fields and Codes*, Definitions 1.1.4 and 1.1.9, presented here in the
normalized form: because the valuation is pinned to be onto `ℤᵐ⁰`, so that its value group is
all of `ℤᵐ⁰ˣ`, no quotient by valuation equivalence is needed and equality of places *is*
equality of valuations (`TauCeti.Place.eq_of_isEquiv`).

## Main definitions

* `TauCeti.Place k F`: a place of `F/k`.
* `TauCeti.Place.integers`: the valuation ring `𝒪_P ⊆ F` of a place.
* `TauCeti.Place.integersAlgebra`: the `R`-algebra structure on `𝒪_P` induced by `R ⊆ 𝒪_P`, with
  `TauCeti.Place.coe_algebraMap_integersAlgebra`, `TauCeti.Place.isScalarTower_integers`, and
  `TauCeti.Place.isScalarTower_integers_extension`.
* `TauCeti.Place.ord`: the additive order function `ord_P : F → ℤ`, normalized so that a prime
  element has order `1`. It has the junk value `ord_P 0 = 0`.
* `TauCeti.Place.ResidueField`: the residue field `F_P = 𝒪_P / 𝔪_P`, a `k`-algebra.
* `TauCeti.Place.residueFieldEquivValuationSubring`: `F_P` is the residue field of the valuation
  subring of `v_P`, where constructions for a general valuation take values.
* `TauCeti.Place.degree`: the degree `deg P = [F_P : k]` of a place.
* `TauCeti.Place.IsRational`: degree one, characterized by a `k`-algebra equivalence
  `F_P ≃ₐ[k] k` in `TauCeti.Place.isRational_iff_residueFieldEquiv`.
* `TauCeti.Place.eval`: evaluation of regular functions by reduction into `F_P`,
  using the scalar tower `k → 𝒪_P → F_P`.
* `TauCeti.Place.ordAddMonoidHom`: `ord_P` bundled as an additive homomorphism on `Additive Fˣ`.
  Restricting to units is what makes it additive, since `ord_P 0 = 0` is a junk value.
* `TauCeti.Place.ord_mul_eq_zero`, `ord_inv_eq_zero` and `ord_div_eq_zero`:
  the units of order zero form a subgroup of `Fˣ`, read off that homomorphism. Its identity is
  `ord_one` itself, since `((1 : Fˣ) : F)` is `1` definitionally.

## Main results

* `TauCeti.Place.instIsDiscreteValuationRing`: `𝒪_P` is a discrete valuation ring
  (Stichtenoth, Theorem 1.1.6), with `TauCeti.Place.isUniformizer_iff_ord_eq_one` identifying
  Mathlib's uniformizers as the elements of order one — Stichtenoth's prime elements — and
  `TauCeti.Place.exists_eq_zpow_mul_unit` writing every nonzero `f : F` as `t ^ (ord_P f)` times
  a unit of `𝒪_P`.
* `TauCeti.Place.natCard_residueField`: over `q` constants, a residue field finite over the
  constants has `q ^ deg P` elements.
* `TauCeti.Place.ord_add_eq_min_of_ord_ne`: the strict triangle inequality (Stichtenoth,
  Lemma 1.1.11), together with the finite-sum estimates
  `TauCeti.Place.sum_ne_zero_of_forall_ord_lt`, `TauCeti.Place.ord_sum_eq_of_forall_lt`,
  `TauCeti.Place.sum_ne_zero_of_ord_eq_mul_add_natCast`, and
  `TauCeti.Place.ord_sum_le_of_ord_eq_mul_add_natCast`.
* `TauCeti.Place.valuation_eq_one_of_isAlgebraic`: every nonzero element that is algebraic over
  `k` is a unit of `𝒪_P`; equivalently, an element of nonzero order is transcendental over `k`
  (`TauCeti.Place.transcendental_of_ord_ne_zero`). In particular the constant field
  `algebraicClosure k F` is contained in `𝒪_P`
  (`TauCeti.Place.mem_integers_of_mem_algebraicClosure`).
* `TauCeti.Place.eq_of_valuation_sub_lt_one`: a function agrees with at most one constant to first
  order at a place. If that constant is nonzero, the function is a unit there
  (`TauCeti.Place.ord_eq_zero_of_valuation_sub_algebraMap_lt_one`). In terms of orders, `f + a`
  vanishes at `P` for at most one constant `a` (`TauCeti.Place.eq_of_ord_add_pos`), and adding a
  constant does not remove a pole (`TauCeti.Place.ord_add_algebraMap_neg`).
* `TauCeti.Place.integers_injective`: a place is determined by its valuation ring
  (Stichtenoth, Theorem 1.1.13), and `TauCeti.Place.eq_of_integers_le`: the valuation ring of a
  place is a maximal proper subring of `F`, so a place whose valuation ring contains that of
  another place is that place (Stichtenoth, Theorem 1.1.13(d)).
* `TauCeti.Place.isCoatom_integers_toSubring`: the valuation ring of a place is maximal among
  proper subrings by `ValuationSubring.isCoatom_toSubring`.
* `TauCeti.Place.mem_integers_of_isIntegral`: the valuation ring of a place is integrally closed
  in `F`.
* `TauCeti.Place.isTrivialOn_iff_integers_comap_eq_top`: a place is trivial on a subfield `R`
  precisely when its valuation ring contains the image of `R`.
* `TauCeti.Place.degree_eq_one_iff_algebraMap_surjective` and
  `TauCeti.Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one`: the rational places are
  those whose residue field is exhausted by the constants, equivalently those at which every
  integral function agrees with a constant to first order;
  `TauCeti.Place.residueFieldEquivOfDegreeEqOne` identifies the residue field of such a place
  with `k`, and `TauCeti.Place.exists_eq_map_algebraMap_of_degree_eq_one` writes each of its units
  as a constant.

## Implementation notes

Mathlib's multiplicative convention is used throughout: `𝒪_P` is `{f | v_P f ≤ 1}` and a prime
element `t` has `v_P t = WithZero.exp (-1)`, so that `ord_P t = 1`. The translation between the
two views is `TauCeti.Place.valuation_eq_exp_neg_ord`. Because `WithZero.log 0 = 0`, the order
function has the junk value `ord_P 0 = 0`; statements about `ord_P f` therefore carry `f ≠ 0`
whenever the junk value would falsify them, and the junk-free multiplicative form is stated
alongside where both are useful.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section I.1.
-/

public section

open scoped WithZero

open MonoidWithZeroHom Valuation

namespace TauCeti

universe u v

variable (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F]

/-- A **place** of the field extension `F/k` is a normalized discrete valuation of `F` that is
trivial on the constants: a `ℤᵐ⁰`-valued valuation which is surjective — so that its value
group is all of `ℤᵐ⁰ˣ`, a copy of `ℤ` — and which takes the value `1` on every nonzero element
of `k`.

Normalization removes the need to quotient by valuation equivalence: two places are equal as
soon as their valuations are equivalent (`TauCeti.Place.eq_of_isEquiv`). -/
structure Place where
  /-- The normalized valuation of the place. Following Mathlib's multiplicative convention,
  the elements of the valuation ring are those with `valuation f ≤ 1`, and a prime element `t`
  satisfies `valuation t = WithZero.exp (-1)`. -/
  valuation : Valuation F ℤᵐ⁰
  /-- The valuation is surjective, i.e. normalized: it is onto `ℤᵐ⁰`, so its value group is all
  of `ℤᵐ⁰ˣ`. -/
  valuation_surjective : Function.Surjective valuation
  /-- The valuation is trivial on the constants. -/
  isTrivialOn : valuation.IsTrivialOn k

namespace Place

variable {k F}

instance (P : Place k F) : P.valuation.IsTrivialOn k := P.isTrivialOn

variable (P : Place k F)

@[ext]
theorem ext {P Q : Place k F} (h : P.valuation = Q.valuation) : P = Q := by
  cases P
  cases Q
  congr

theorem valuation_injective : Function.Injective (valuation : Place k F → Valuation F ℤᵐ⁰) :=
  fun _ _ h => ext h

/-- The valuation ring `𝒪_P = {f : F | v_P f ≤ 1}` of a place (Stichtenoth,
Definition 1.1.4). -/
def integers : ValuationSubring F := P.valuation.valuationSubring

/-- The defining equation of `Place.integers`: the valuation ring of a place is Mathlib's valuation
subring of its underlying valuation. The body of `Place.integers` is not exposed to importing
modules, so this is how generic valuation-subring constructions are transported to it. -/
theorem integers_def : P.integers = P.valuation.valuationSubring :=
  (rfl)

@[simp]
theorem mem_integers_iff {f : F} : f ∈ P.integers ↔ P.valuation f ≤ 1 := (Iff.rfl)

/-- The additive order function `ord_P : F → ℤ` of a place, normalized so that a prime element
has order `1`. It has the junk value `ord_P 0 = 0`. -/
noncomputable def ord (f : F) : ℤ := Valuation.ord P.valuation f

theorem ord_def (f : F) : P.ord f = -WithZero.log (P.valuation f) :=
  Valuation.ord_def P.valuation f

/-- The order function of a place is the order function of its underlying valuation. The body of
`Place.ord` is not exposed to importing modules, so this is how generic `Valuation.ord` results
are transported to it. -/
@[simp]
theorem ord_valuation (f : F) : Valuation.ord P.valuation f = P.ord f :=
  (rfl)

/-- The translation between the multiplicative and additive views of a place. -/
theorem valuation_eq_exp_neg_ord {f : F} (hf : f ≠ 0) :
    P.valuation f = WithZero.exp (-P.ord f) :=
  Valuation.valuation_eq_exp_neg_ord P.valuation (P.valuation.ne_zero_iff.mpr hf)

theorem ord_eq_iff_valuation_eq_exp_neg {f : F} (hf : f ≠ 0) {n : ℤ} :
    P.ord f = n ↔ P.valuation f = WithZero.exp (-n) :=
  Valuation.ord_eq_iff_valuation_eq_exp_neg P.valuation (P.valuation.ne_zero_iff.mpr hf)

@[simp]
theorem ord_zero : P.ord 0 = 0 := Valuation.ord_zero P.valuation

@[simp]
theorem ord_one : P.ord 1 = 0 := Valuation.ord_one P.valuation

theorem ord_mul {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) : P.ord (f * g) = P.ord f + P.ord g :=
  Valuation.ord_mul P.valuation (P.valuation.ne_zero_iff.mpr hf) (P.valuation.ne_zero_iff.mpr hg)

theorem ord_prod {ι : Type*} (s : Finset ι) {f : ι → F} (hf : ∀ i ∈ s, f i ≠ 0) :
    P.ord (∏ i ∈ s, f i) = ∑ i ∈ s, P.ord (f i) :=
  Valuation.ord_prod P.valuation s fun i hi ↦ P.valuation.ne_zero_iff.mpr (hf i hi)

@[simp]
theorem ord_inv (f : F) : P.ord f⁻¹ = -P.ord f := Valuation.ord_inv P.valuation f

@[simp]
theorem ord_zpow (f : F) (n : ℤ) : P.ord (f ^ n) = n * P.ord f :=
  Valuation.ord_zpow P.valuation f n

@[simp]
theorem ord_pow (f : F) (n : ℕ) : P.ord (f ^ n) = n * P.ord f :=
  Valuation.ord_pow P.valuation f n

theorem ord_div {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.ord (f / g) = P.ord f - P.ord g := Valuation.ord_div P.valuation hf hg

/-- The order of vanishing at a place, as a homomorphism out of the additivized group of units
`Additive Fˣ`.  Restricting to units is what makes it additive: `ord_P` is only additive away
from the junk value `ord_P 0 = 0`. -/
noncomputable def ordAddMonoidHom (P : Place k F) : Additive Fˣ →+ ℤ :=
  AddMonoidHom.mk' (fun z => P.ord ((Additive.toMul z : Fˣ) : F)) fun z w => by
    simpa only [toMul_add, Units.val_mul] using
      P.ord_mul (Units.ne_zero _) (Units.ne_zero _)

@[simp]
theorem ordAddMonoidHom_apply (P : Place k F) (z : Fˣ) :
    P.ordAddMonoidHom (Additive.ofMul z) = P.ord (z : F) := by
  simp [ordAddMonoidHom]

-- The units of order zero are the kernel of `ordAddMonoidHom`, so these four are `map_add`,
-- `map_neg`, `map_sub` and `map_zero` read through `ordAddMonoidHom_apply` rather than four fresh
-- order calculations. They are named rather than inlined because `TauCeti.Place.residueUnit`
-- carries its admissibility proof as an argument, so each of its group laws has to name a proof
-- for the composite function inside its own left-hand side.
-- The `_root_` prefixes below only disambiguate against `Valuation.map_neg` / `Valuation.map_sub`,
-- which this file has open.
/-- **A product of order-zero units has order zero.** -/
theorem ord_mul_eq_zero {P : Place k F} {f g : Fˣ} (hf : P.ord (f : F) = 0)
    (hg : P.ord (g : F) = 0) : P.ord ((f * g : Fˣ) : F) = 0 := by
  rw [← P.ordAddMonoidHom_apply] at hf hg ⊢
  rw [ofMul_mul, map_add, hf, hg, add_zero]

/-- **The inverse of an order-zero unit has order zero.** -/
theorem ord_inv_eq_zero {P : Place k F} {f : Fˣ} (hf : P.ord (f : F) = 0) :
    P.ord ((f⁻¹ : Fˣ) : F) = 0 := by
  rw [← P.ordAddMonoidHom_apply] at hf ⊢
  rw [ofMul_inv, _root_.map_neg, hf, neg_zero]

/-- **A power of an order-zero unit has order zero.** -/
theorem ord_zpow_eq_zero {P : Place k F} {f : Fˣ} (hf : P.ord (f : F) = 0) (n : ℤ) :
    P.ord ((f ^ n : Fˣ) : F) = 0 := by
  rw [← P.ordAddMonoidHom_apply] at hf ⊢
  rw [ofMul_zpow, map_zsmul, hf, smul_zero]

/-- A finite product of order-zero units has order zero. -/
theorem ord_prod_eq_zero {ι : Type*} {P : Place k F} {s : Finset ι} {f : ι → Fˣ}
    (h : ∀ i ∈ s, P.ord (f i) = 0) : P.ord ((∏ i ∈ s, f i : Fˣ) : F) = 0 := by
  rw [Units.coe_prod, ord_prod _ _ (fun i _ ↦ (f i).ne_zero)]
  exact Finset.sum_eq_zero h

/-- **A quotient of order-zero units has order zero.** -/
theorem ord_div_eq_zero {P : Place k F} {f g : Fˣ} (hf : P.ord (f : F) = 0)
    (hg : P.ord (g : F) = 0) : P.ord ((f / g : Fˣ) : F) = 0 := by
  rw [← P.ordAddMonoidHom_apply] at hf hg ⊢
  rw [ofMul_div, _root_.map_sub, hf, hg, sub_zero]

@[simp]
theorem ord_neg (f : F) : P.ord (-f) = P.ord f := Valuation.ord_neg P.valuation f

/-- The order of a quotient by an integral power. -/
theorem ord_div_zpow {f t : F} (hf : f ≠ 0) (ht : t ≠ 0) (n : ℤ) :
    P.ord (f / t ^ n) = P.ord f - n * P.ord t :=
  Valuation.ord_div_zpow P.valuation hf ht n

theorem ord_surjective : Function.Surjective P.ord :=
  Valuation.ord_surjective P.valuation P.valuation_surjective

/-- Every integer is the order of a *nonzero* function: the sharpening of
`TauCeti.Place.ord_surjective` that the junk value `ord_P 0 = 0` makes necessary, since the
element `ord_surjective` produces at `0` may itself be `0`. -/
theorem exists_ne_zero_ord_eq (n : ℤ) : ∃ t : F, t ≠ 0 ∧ P.ord t = n := by
  obtain ⟨t, ht⟩ := P.ord_surjective n
  rcases eq_or_ne t 0 with rfl | ht0
  · exact ⟨1, one_ne_zero, by rw [P.ord_one, ← ht, P.ord_zero]⟩
  · exact ⟨t, ht0, ht⟩

theorem mem_integers_iff_ord_nonneg {f : F} : f ∈ P.integers ↔ 0 ≤ P.ord f :=
  Valuation.mem_valuationSubring_iff_ord_nonneg P.valuation

/-- The ultrametric inequality, in additive form. The hypothesis `f + g ≠ 0` guards the junk
value `ord_P 0 = 0`. -/
theorem min_ord_le_ord_add {f g : F} (h : f + g ≠ 0) :
    min (P.ord f) (P.ord g) ≤ P.ord (f + g) :=
  Valuation.min_ord_le_ord_add P.valuation (P.valuation.ne_zero_iff.mpr h)

/-- The **strict triangle inequality** (Stichtenoth, Lemma 1.1.11): if two nonzero elements
have distinct orders, the order of their sum is the smaller of the two. -/
theorem ord_add_eq_min_of_ord_ne {f g : F} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : P.ord f ≠ P.ord g) : P.ord (f + g) = min (P.ord f) (P.ord g) :=
  Valuation.ord_add_eq_min_of_ord_ne P.valuation
    (P.valuation.ne_zero_iff.mpr hf) (P.valuation.ne_zero_iff.mpr hg) h

/-- A finite sum with a nonzero summand of strictly least order at `P` does not vanish. -/
theorem sum_ne_zero_of_forall_ord_lt {ι : Type*} {s : Finset ι} {f : ι → F} {j : ι} (hj : j ∈ s)
    (hfj : f j ≠ 0) (hlt : ∀ i ∈ s, i ≠ j → P.ord (f j) < P.ord (f i)) :
    ∑ i ∈ s, f i ≠ 0 :=
  P.valuation.ne_zero_iff.mp <| Valuation.map_sum_ne_zero_of_forall_ord_lt P.valuation hj
    (P.valuation.ne_zero_iff.mpr hfj) fun i hi hij _ ↦ hlt i hi hij

/-- The **strict triangle inequality for a finite sum**: a summand of strictly least order at `P`
dictates the order of the sum. -/
theorem ord_sum_eq_of_forall_lt {ι : Type*} {s : Finset ι} {f : ι → F} {j : ι} (hj : j ∈ s)
    (hfj : f j ≠ 0) (hlt : ∀ i ∈ s, i ≠ j → P.ord (f j) < P.ord (f i)) :
    P.ord (∑ i ∈ s, f i) = P.ord (f j) :=
  Valuation.ord_sum_eq_of_forall_lt P.valuation hj
    (P.valuation.ne_zero_iff.mpr hfj) fun i hi hij _ ↦ hlt i hi hij

/-- **A sum with a nonzero term whose nonzero terms have orders congruent to their indices modulo
`e` is nonzero**: if `A j₁ ≠ 0` and each nonzero `A j` satisfies `P.ord (A j) = e * m + j` for
some `m : ℤ`, then the nonzero terms have pairwise distinct orders and cannot cancel. -/
theorem sum_ne_zero_of_ord_eq_mul_add_natCast {e : ℕ} (A : Fin e → F)
    (hAord : ∀ j, A j ≠ 0 → ∃ m : ℤ, P.ord (A j) = (e : ℤ) * m + (j : ℕ))
    {j₁ : Fin e} (hj₁ : A j₁ ≠ 0) : ∑ j, A j ≠ 0 :=
  P.valuation.ne_zero_iff.mp <| Valuation.map_sum_ne_zero_of_ord_eq_mul_add_natCast P.valuation A
    (fun j hj ↦ hAord j (P.valuation.ne_zero_iff.mp hj)) (P.valuation.ne_zero_iff.mpr hj₁)

/-- **Upper bound on the order of a sum whose nonzero terms have orders congruent to their indices
modulo `e`**: if `A j₁ ≠ 0` and each nonzero `A j` satisfies `P.ord (A j) = e * m + j` for some
`m : ℤ`, then `P.ord (∑ j, A j) ≤ P.ord (A j₁)`. -/
theorem ord_sum_le_of_ord_eq_mul_add_natCast {e : ℕ} (A : Fin e → F)
    (hAord : ∀ j, A j ≠ 0 → ∃ m : ℤ, P.ord (A j) = (e : ℤ) * m + (j : ℕ))
    {j₁ : Fin e} (hj₁ : A j₁ ≠ 0) : P.ord (∑ j, A j) ≤ P.ord (A j₁) :=
  Valuation.ord_sum_le_of_ord_eq_mul_add_natCast P.valuation A
    (fun j hj ↦ hAord j (P.valuation.ne_zero_iff.mp hj)) (P.valuation.ne_zero_iff.mpr hj₁)

/-- **Functions of pairwise distinct orders are linearly independent over the constants**: a
family of nonzero functions whose orders at `P` are pairwise distinct is `k`-linearly independent,
because the summand of least order dictates the order of any nontrivial linear combination. -/
theorem linearIndependent_of_injective_ord {ι : Type*} {f : ι → F} (hf : ∀ i, f i ≠ 0)
    (hinj : Function.Injective fun i ↦ P.ord (f i)) : LinearIndependent k f :=
  P.valuation.linearIndependent_of_injective (fun i ↦ P.valuation.ne_zero_iff.mpr (hf i))
    fun i j h ↦ hinj (by
      simp only [Function.comp_apply, P.valuation_eq_exp_neg_ord (hf i),
        P.valuation_eq_exp_neg_ord (hf j), WithZero.exp_inj, neg_inj] at h
      exact h)

/-- **Normalizing a family of coefficients.** A finite family in `F` that does not vanish
identically has a nonzero member by which the whole family can be divided without leaving `𝒪_P`;
a member of least order at `P` is one. This is what turns a relation with coefficients in `F`
into a relation with coefficients in `𝒪_P`, one of which is a unit. This is the case
`s = Finset.univ` of `ValuationSubring.exists_ne_zero_and_div_mem` for `𝒪_P`. -/
theorem exists_ne_zero_forall_div_mem_integers {ι : Type*} [Finite ι] (c : ι → F) {i₁ : ι}
    (hi₁ : c i₁ ≠ 0) : ∃ i₀, c i₀ ≠ 0 ∧ ∀ i, c i / c i₀ ∈ P.integers := by
  have := Fintype.ofFinite ι
  obtain ⟨i₀, -, hi₀, hdiv⟩ := P.integers.exists_ne_zero_and_div_mem (s := Finset.univ)
    ⟨i₁, Finset.mem_univ _, hi₁⟩
  exact ⟨i₀, hi₀, fun i ↦ hdiv i (Finset.mem_univ i)⟩

section Constants

@[simp]
theorem ord_algebraMap (c : k) : P.ord (algebraMap k F c) = 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · simp [ord_def, P.isTrivialOn.eq_one c hc]

theorem algebraMap_mem_integers (c : k) : algebraMap k F c ∈ P.integers :=
  P.mem_integers_iff.mpr (IsTrivialOn.valuation_algebraMap_le_one P.valuation c)

/-- **`k[x]` lies in the valuation ring of `P` exactly when `x` has no pole at `P`**: the
criterion selecting the places on the finite chart of `x`. Its additive form is obtained from
`TauCeti.Place.mem_integers_iff_ord_nonneg`. -/
theorem adjoin_le_integers_iff {x : F} :
    (∀ y ∈ Algebra.adjoin k ({x} : Set F), y ∈ P.integers) ↔ x ∈ P.integers :=
  ⟨fun h ↦ h x (Algebra.self_mem_adjoin_singleton k x), fun hx _ hy ↦
    Algebra.adjoin_le (S := Subalgebra.mk P.integers.toSubring.toSubsemiring
      P.algebraMap_mem_integers) (Set.singleton_subset_iff.mpr (by simpa using hx)) hy⟩

/-- **Polynomials in a regular element are regular**: if `a` is regular at `P` and equals the image
of `X` under a `k`-algebra structure of `k[X]` on `F`, then the image of every polynomial is
regular at `P`. -/
theorem algebraMap_polynomial_mem_integers [Algebra (Polynomial k) F]
    [IsScalarTower k (Polynomial k) F] {a : F} (ha : a ∈ P.integers)
    (haX : a = algebraMap (Polynomial k) F Polynomial.X) (r : Polynomial k) :
    algebraMap (Polynomial k) F r ∈ P.integers := by
  have h : algebraMap (Polynomial k) F r = Polynomial.aeval a r := by
    rw [haX, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply]
  rw [h]
  exact P.adjoin_le_integers_iff.mpr ha _ (Polynomial.aeval_mem_adjoin_singleton k a)

/-- Every nonzero element algebraic over the constants has valuation one. This is the
contrapositive of Mathlib's `Valuation.transcendental_of_ne_one`. -/
theorem valuation_eq_one_of_isAlgebraic {f : F} (hf : IsAlgebraic k f) (hf0 : f ≠ 0) :
    P.valuation f = 1 := by
  by_contra h
  exact P.valuation.transcendental_of_ne_one k f hf0 h hf

/-- Elements algebraic over the constants have order zero at every place. -/
theorem ord_eq_zero_of_isAlgebraic {f : F} (hf : IsAlgebraic k f) : P.ord f = 0 := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  · simp [ord_def, P.valuation_eq_one_of_isAlgebraic hf hf0]

/-- An element of nonzero order is transcendental over the constants. -/
theorem transcendental_of_ord_ne_zero {f : F} (hf : P.ord f ≠ 0) : Transcendental k f :=
  fun h => hf (P.ord_eq_zero_of_isAlgebraic h)

/-- The constant field `algebraicClosure k F` is contained in the valuation ring of every
place: constants are everywhere regular. -/
theorem mem_integers_of_mem_algebraicClosure {f : F} (hf : f ∈ algebraicClosure k F) :
    f ∈ P.integers := by
  rcases eq_or_ne f 0 with rfl | hf0
  · exact zero_mem _
  · exact P.mem_integers_iff.mpr
      (le_of_eq (P.valuation_eq_one_of_isAlgebraic (mem_algebraicClosure_iff.mp hf) hf0))

/-- **An algebraic function is regular at every place**: the set of places at which `x` is regular
is all of them. -/
theorem setOf_mem_integers_eq_univ_of_isAlgebraic {x : F} (hx : IsAlgebraic k x) :
    {P : Place k F | x ∈ P.integers} = Set.univ :=
  Set.eq_univ_of_forall fun P ↦
    P.mem_integers_of_mem_algebraicClosure (mem_algebraicClosure_iff.mpr hx)

/-- **A function agrees with at most one constant to first order**: if `f - a` and `f - b` both
vanish at `P` for constants `a` and `b`, then `a = b`, the difference `b - a` being a constant
that vanishes at `P`. -/
theorem eq_of_valuation_sub_lt_one {f : F} {a b : k} (ha : P.valuation (f - algebraMap k F a) < 1)
    (hb : P.valuation (f - algebraMap k F b) < 1) : a = b := by
  by_contra hne
  have h := Valuation.map_sub_lt P.valuation hb ha
  rw [sub_sub_sub_cancel_left, ← _root_.map_sub, P.isTrivialOn.eq_one _ (sub_ne_zero.mpr hne)] at h
  exact lt_irrefl _ h

/-- **A function with a nonzero constant value is a unit at `P`**: if `f - c` vanishes at `P` for a
constant `c ∈ kˣ`, then `f` has order zero at `P`. -/
theorem ord_eq_zero_of_valuation_sub_algebraMap_lt_one {f : F} (c : kˣ)
    (h : P.valuation (f - algebraMap k F c) < 1) : P.ord f = 0 := by
  have hc : P.valuation (algebraMap k F c) = 1 := P.isTrivialOn.eq_one _ c.ne_zero
  have hf : P.valuation f = 1 := (P.valuation.map_eq_of_sub_lt (hc.symm ▸ h)).trans hc
  rw [ord_def, hf, WithZero.log_one, neg_zero]

/-- A place of `F / k` is trivial on a subfield `R` precisely when its valuation ring contains the
image of `R`. -/
theorem isTrivialOn_iff_integers_comap_eq_top {R : Type*} [Field R] [Algebra R F] :
    P.valuation.IsTrivialOn R ↔ P.integers.comap (algebraMap R F) = ⊤ := by
  rw [Valuation.isTrivialOn_iff_forall_valuation_algebraMap_le_one, _root_.eq_top_iff]
  simp only [← P.mem_integers_iff]
  exact ⟨fun h x _ ↦ ValuationSubring.mem_comap.mpr (h x),
    fun h x ↦ ValuationSubring.mem_comap.mp (h (ValuationSubring.mem_top x))⟩

end Constants

section Discrete

/-- The valuation of a place is onto `ℤᵐ⁰`, so its value group is all of `ℤᵐ⁰ˣ`. -/
theorem valueGroup_eq_top : P.valuation.valueGroup = ⊤ :=
  P.valuation.valueGroup_eq_top_of_surjective P.valuation_surjective

instance : Nontrivial P.valuation.valueGroup :=
  P.valuation.nontrivial_valueGroup_of_surjective P.valuation_surjective

/-- **The valuation ring of a place is a discrete valuation ring** (Stichtenoth,
Theorem 1.1.6). -/
instance instIsDiscreteValuationRing : IsDiscreteValuationRing P.integers :=
  Valuation.valuationSubring_isDiscreteValuationRing_of_surjective
    P.valuation P.valuation_surjective

/-- The generator of the value group singled out by Mathlib's discreteness API is
`WithZero.exp (-1)`, because the valuation of a place is normalized. -/
theorem generator_eq_exp_neg_one : IsRankOneDiscrete.generator P.valuation =
    Units.mk0 (WithZero.exp (-1 : ℤ) : ℤᵐ⁰) (by simp) :=
  Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective P.valuation_surjective

/-- Mathlib's uniformizers of `v_P` are exactly the elements of order one: Stichtenoth's prime
elements for `P`. -/
@[simp]
theorem isUniformizer_iff_ord_eq_one {t : F} : P.valuation.IsUniformizer t ↔ P.ord t = 1 :=
  Valuation.isUniformizer_iff_ord_eq_one_of_valueGroup_eq_top P.valuation P.valueGroup_eq_top

/-- **Every place has a uniformizer**, hence, by `isUniformizer_iff_ord_eq_one`, an element of
order one. On a field the valuation attains the generator of its value group; for a valuation on
a ring it need not. -/
theorem exists_isUniformizer : ∃ t : F, P.valuation.IsUniformizer t :=
  let ⟨π, hπ⟩ := P.valuation.exists_isUniformizer_of_isCyclic_of_nontrivial
  ⟨π, hπ⟩

/-- A uniformizer of a place is irreducible in its valuation ring. -/
theorem irreducible_of_isUniformizer {t : P.integers}
    (ht : P.valuation.IsUniformizer (t : F)) : Irreducible t :=
  (P.valuation.irreducible_iff_isUniformizer t).2 ht

/-- A uniformizer in the field lifts to an irreducible element of the place's valuation ring. -/
theorem exists_irreducible_algebraMap_eq_mk0_of_isUniformizer {t : F}
    (ht : P.valuation.IsUniformizer t) :
    ∃ ϖ : P.integers, Irreducible ϖ ∧ algebraMap P.integers F ϖ = Units.mk0 t ht.ne_zero := by
  let ϖ : P.integers := ⟨t, P.mem_integers_iff.mpr ht.val_lt_one.le⟩
  exact ⟨ϖ, P.irreducible_of_isUniformizer ht, by
    rw [ValuationSubring.algebraMap_apply, Units.val_mk0]⟩

theorem isUnit_iff_valuation_eq_one {x : P.integers} : IsUnit x ↔ P.valuation (x : F) = 1 :=
  Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.valuationSubring.integers P.valuation)

theorem isUnit_iff_ord_eq_zero {x : P.integers} (hx : (x : F) ≠ 0) :
    IsUnit x ↔ P.ord (x : F) = 0 :=
  Valuation.isUnit_iff_ord_eq_zero P.valuation hx

/-- A nonzero function lies in the unit group of `𝒪_P` exactly when it has order zero at `P`. -/
theorem mem_unitGroup_iff_ord_eq_zero (f : Fˣ) : f ∈ P.integers.unitGroup ↔ P.ord (f : F) = 0 :=
  Valuation.mem_unitGroup_iff_ord_eq_zero P.valuation f

/-- **Existence half of Stichtenoth, Theorem 1.1.6(b)**: relative to a prime element `t` for
`P`, every nonzero `f : F` is `t ^ (ord_P f)` times a unit of `𝒪_P`. -/
theorem exists_eq_zpow_mul_unit {t : F} (ht : P.valuation.IsUniformizer t) {f : F} (hf : f ≠ 0) :
    ∃ u : P.integersˣ, f = t ^ P.ord f * (u : F) := by
  have ht1 : P.ord t = 1 := P.isUniformizer_iff_ord_eq_one.mp ht
  have ht0 : t ≠ 0 := fun h ↦ by simp [h] at ht1
  have htv : P.valuation.ord ((Units.mk0 t ht0 : Fˣ) : F) = 1 := by
    simpa only [Units.val_mk0, ord_valuation] using ht1
  rw [P.integers_def]
  refine ⟨P.valuation.unitPartUnits (Units.mk0 t ht0) htv (Units.mk0 f hf), ?_⟩
  simpa only [ord_valuation, Units.val_mk0] using
    (P.valuation.unitPartUnits_eq_iff (Units.mk0 t ht0) htv (Units.mk0 f hf) _).mp rfl

end Discrete

section IntegersOrder

theorem mem_maximalIdeal_iff_valuation_lt_one {f : P.integers} :
    f ∈ IsLocalRing.maximalIdeal P.integers ↔ P.valuation (f : F) < 1 :=
  Valuation.mem_maximalIdeal_iff (v := P.valuation)

/-- The nonzero elements of positive order are exactly the nonzero elements of valuation less than
one: the nonzero elements of the maximal ideal of `𝒪_P`, read at the level of `F`. -/
theorem valuation_lt_one_iff_ord_pos {f : F} (hf : f ≠ 0) :
    P.valuation f < 1 ↔ 0 < P.ord f := by
  rw [P.valuation_eq_exp_neg_ord hf, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

theorem mem_maximalIdeal_iff_ord_pos {f : P.integers} (hf : (f : F) ≠ 0) :
    f ∈ IsLocalRing.maximalIdeal P.integers ↔ 0 < P.ord (f : F) :=
  Valuation.mem_maximalIdeal_iff_ord_pos P.valuation hf

/-- If `f + a` and `f + a'` both vanish at `P`, for constants `a` and `a'`, then `a = a'`. This is
`TauCeti.Place.eq_of_valuation_sub_lt_one`, stated with orders. -/
theorem eq_of_ord_add_pos {f : F} {a a' : k} (ha : 0 < P.ord (f + algebraMap k F a))
    (ha' : 0 < P.ord (f + algebraMap k F a')) : a = a' := by
  have hv {b : k} (hb : 0 < P.ord (f + algebraMap k F b)) :
      P.valuation (f - algebraMap k F (-b)) < 1 := by
    rw [_root_.map_neg, sub_neg_eq_add]
    exact (P.valuation_lt_one_iff_ord_pos fun h0 ↦ by simp [h0] at hb).mpr hb
  exact neg_inj.mp (P.eq_of_valuation_sub_lt_one (hv ha) (hv ha'))

/-- Adding a constant to a function with a pole at `P` leaves a function with a pole at `P`. -/
theorem ord_add_algebraMap_neg {f : F} (hf : P.ord f < 0) (a : k) :
    P.ord (f + algebraMap k F a) < 0 := by
  refine not_le.mp fun hfa ↦ ?_
  have := P.mem_integers_iff_ord_nonneg.mp
    (sub_mem (P.mem_integers_iff_ord_nonneg.mpr hfa) (P.algebraMap_mem_integers a))
  rw [add_sub_cancel_right] at this
  omega

/-- Multiplying by a function `s` of order `d` at `P` clears exactly the poles of order at most
`d`: `s * x ∈ 𝒪_P` if and only if `v_P(x) ≤ exp d`. -/
theorem mul_mem_integers_iff {P : Place k F} {s x : F} {d : ℤ} (hs0 : s ≠ 0)
    (hs : P.ord s = d) : s * x ∈ P.integers ↔ P.valuation x ≤ WithZero.exp d := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [P.mem_integers_iff_ord_nonneg, P.ord_mul hs0 hx, P.valuation_eq_exp_neg_ord hx,
    WithZero.exp_le_exp, hs]
  omega

/-- The valuation ring of a place is a proper subring of `F` (Stichtenoth,
Definition 1.1.4). -/
theorem integers_ne_top : P.integers ≠ ⊤ :=
  Valuation.valuationSubring_ne_top_of_surjective P.valuation P.valuation_surjective

/-- A place is determined by its valuation: two places whose valuations are equivalent are
equal. This is the payoff of normalizing the value group, and half of Stichtenoth's
Theorem 1.1.13. -/
theorem eq_of_isEquiv {P Q : Place k F} (h : P.valuation.IsEquiv Q.valuation) : P = Q :=
  ext (Valuation.eq_of_isEquiv_of_surjective
    P.valuation_surjective Q.valuation_surjective h)

@[simp]
theorem valuation_isEquiv_iff {P Q : Place k F} : P.valuation.IsEquiv Q.valuation ↔ P = Q := by
  refine ⟨eq_of_isEquiv, ?_⟩
  rintro rfl
  exact Valuation.IsEquiv.refl

/-- A place is determined by its valuation ring (Stichtenoth, Theorem 1.1.13). -/
theorem integers_injective : Function.Injective (integers : Place k F → ValuationSubring F) :=
  fun _ _ h => eq_of_isEquiv ((Valuation.isEquiv_iff_valuationSubring _ _).mpr h)

/-- **The valuation ring of a place is a maximal proper subring of `F`** (Stichtenoth,
Theorem 1.1.13(d)), in the form used to recognize a place from a containment of valuation
rings: a place whose valuation ring contains the valuation ring of another place is that
place.

This is Mathlib's `ValuationSubring.eq_of_le_of_ne_top` for `𝒪_P`, which applies because a
discrete valuation ring has Krull dimension at most one; properness of `𝒪_Q` is what rules out
the other case. -/
theorem eq_of_integers_le {P Q : Place k F} (h : P.integers ≤ Q.integers) : P = Q :=
  integers_injective (P.integers.eq_of_le_of_ne_top h Q.integers_ne_top)

/-- The valuation ring of a place is a maximal proper subring of the ambient field:
any strict overring of `P.integers.toSubring` is all of `F` (Stichtenoth, Theorem 1.1.13(d)). -/
theorem isCoatom_integers_toSubring (P : Place k F) : IsCoatom P.integers.toSubring :=
  P.integers.isCoatom_toSubring P.integers_ne_top

/-- The valuation ring of a place is integrally closed in `F`: an element of `F` integral over a
`k`-algebra whose image lies in `𝒪_P` lies in `𝒪_P`. -/
theorem mem_integers_of_isIntegral {R : Type*} [CommRing R] [Algebra R F]
    (hR : ∀ r : R, algebraMap R F r ∈ P.integers) {y : F} (hy : IsIntegral R y) :
    y ∈ P.integers := by
  have hR' : ∀ r : R, algebraMap R F r ∈ P.valuation.valuationSubring :=
    fun r ↦ P.mem_integers_iff.mp (hR r)
  let : Algebra R P.valuation.valuationSubring := ((algebraMap R F).codRestrict _ hR').toAlgebra
  have : IsScalarTower R P.valuation.valuationSubring F := .of_algebraMap_eq fun _ ↦ rfl
  exact P.mem_integers_iff.mpr
    ((Valuation.valuationSubring.integers P.valuation).isIntegral_iff_v_le_one.mp hy.tower_top)

end IntegersOrder

section ResidueField

/-- Constants are integral at every place, so `𝒪_P` is a `k`-algebra. -/
noncomputable instance : Algebra k P.integers :=
  ((algebraMap k F).codRestrict P.integers P.algebraMap_mem_integers).toAlgebra

instance : IsScalarTower k P.integers F :=
  .of_algebraMap_eq fun _ => rfl

/-- A module over the function field that is compatible with the constants is compatible with them
as a module over the valuation ring of a place. -/
instance isScalarTower_integers_module {V : Type*} [AddCommGroup V] [Module F V] [Module k V]
    [IsScalarTower k F V] : IsScalarTower k P.integers V :=
  IsScalarTower.to₁₂₄ k P.integers F V

/-- A constant, viewed in `𝒪_P` and then back in `F`, is that constant.  The name says
`constants` rather than `integers` because `TauCeti.Place.coe_algebraMap_integers` is the
corresponding statement for the algebra map between the valuation rings of two places. -/
@[simp, norm_cast]
theorem coe_algebraMap_constants (c : k) :
    ((algebraMap k P.integers c : P.integers) : F) = algebraMap k F c := by
  rw [IsScalarTower.algebraMap_apply k P.integers F, ValuationSubring.algebraMap_apply]

/-- The `R`-algebra structure on `𝒪_P` induced by `R ⊆ 𝒪_P`. -/
@[instance_reducible]
noncomputable def integersAlgebra {R : Type*} [CommRing R] [Algebra R F]
    (hR : ∀ r : R, algebraMap R F r ∈ P.integers) :
    Algebra R P.integers :=
  ((algebraMap R F).codRestrict P.integers hR).toAlgebra

/-- The `R`-algebra `TauCeti.Place.integersAlgebra` on `𝒪_P` sends `r` to `algebraMap R F r`
in `F`. -/
@[simp]
theorem coe_algebraMap_integersAlgebra {R : Type*} [CommRing R] [Algebra R F]
    (hR : ∀ r : R, algebraMap R F r ∈ P.integers) (r : R) :
    letI := P.integersAlgebra hR
    ((algebraMap R P.integers r : P.integers) : F) = algebraMap R F r := by
  rw [RingHom.algebraMap_toAlgebra, RingHom.codRestrict_apply]

/-- The `R`-algebra `TauCeti.Place.integersAlgebra` on `𝒪_P` is compatible with the inclusion into
`F`. -/
theorem isScalarTower_integers {R : Type*} [CommRing R] [Algebra R F]
    (hR : ∀ r : R, algebraMap R F r ∈ P.integers) :
    letI := P.integersAlgebra hR
    IsScalarTower R P.integers F :=
  letI := P.integersAlgebra hR
  .of_algebraMap_eq fun r ↦ by
    rw [ValuationSubring.algebraMap_apply, coe_algebraMap_integersAlgebra]

/-- The `R`-algebra `TauCeti.Place.integersAlgebra` on `𝒪_P` is compatible with any field
extension `F' / F` over `R` and `𝒪_P`. -/
theorem isScalarTower_integers_extension {R F' : Type*} [CommRing R] [Field F']
    [Algebra F F'] [Algebra R F] [Algebra R F'] [IsScalarTower R F F']
    [Algebra P.integers F'] [IsScalarTower P.integers F F']
    (hR : ∀ r : R, algebraMap R F r ∈ P.integers) :
    letI := P.integersAlgebra hR
    IsScalarTower R P.integers F' :=
  letI := P.integersAlgebra hR
  have := P.isScalarTower_integers hR
  IsScalarTower.to₁₂₄ R P.integers F F'

/-- The residue field `F_P = 𝒪_P / 𝔪_P` of a place (Stichtenoth, Definition 1.1.14). The
evaluation map `f ↦ f(P)` is `Place.eval P`. -/
noncomputable abbrev ResidueField : Type v := IsLocalRing.ResidueField P.integers

/-- The residue field of a place is the residue field of the valuation subring of its valuation.
Constructions attached to a general valuation `F → ℤᵐ⁰`, such as reduced unit parts, tame symbols
and the residues and specializations of Milnor K-theory, take values in the latter. -/
noncomputable def residueFieldEquivValuationSubring :
    P.ResidueField ≃+* IsLocalRing.ResidueField P.valuation.valuationSubring :=
  RingEquiv.refl _

@[simp]
theorem residueFieldEquivValuationSubring_residue (x : P.integers) :
    P.residueFieldEquivValuationSubring (IsLocalRing.residue P.integers x) =
      IsLocalRing.residue P.valuation.valuationSubring ⟨x, P.integers_def ▸ x.property⟩ :=
  (rfl)

@[simp]
theorem residueFieldEquivValuationSubring_symm_residue (x : P.valuation.valuationSubring) :
    P.residueFieldEquivValuationSubring.symm (IsLocalRing.residue P.valuation.valuationSubring x) =
      IsLocalRing.residue P.integers ⟨x, P.integers_def.symm ▸ x.property⟩ :=
  (rfl)

/-- The canonical map from an algebra acting compatibly on the valuation ring to the residue
field is reduction after the map to the valuation ring. -/
theorem algebraMap_residueField {R : Type*} [CommSemiring R] [Algebra R P.integers]
    [Algebra R P.ResidueField] [IsScalarTower R P.integers P.ResidueField] (r : R) :
    algebraMap R P.ResidueField r =
      IsLocalRing.residue P.integers (algebraMap R P.integers r) := by
  rw [IsScalarTower.algebraMap_apply R P.integers _, IsLocalRing.ResidueField.algebraMap_eq]

/-- Evaluation `f ↦ f(P)` on the valuation ring of `P` is reduction to the residue field,
as a `k`-algebra homomorphism (Stichtenoth, Definition 1.1.14). -/
noncomputable def eval : P.integers →ₐ[k] P.ResidueField :=
  IsScalarTower.toAlgHom k P.integers P.ResidueField

/-- Evaluating `f` at `P` gives its residue modulo the maximal ideal of the valuation ring. -/
@[simp]
theorem eval_apply (f : P.integers) : P.eval f = IsLocalRing.residue P.integers f := by
  rw [eval, IsScalarTower.toAlgHom_apply, IsLocalRing.ResidueField.algebraMap_eq]

/-- Evaluation at a place vanishes exactly on the elements of valuation less than one. -/
theorem residue_eq_zero_iff_valuation_lt_one {f : P.integers} :
    IsLocalRing.residue P.integers f = 0 ↔ P.valuation (f : F) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, P.mem_maximalIdeal_iff_valuation_lt_one]

/-- Evaluation at a place vanishes on a nonzero function exactly when that function has
positive order: the additive form of `TauCeti.Place.residue_eq_zero_iff_valuation_lt_one`. -/
theorem residue_eq_zero_iff_ord_pos {f : P.integers} (hf : (f : F) ≠ 0) :
    IsLocalRing.residue P.integers f = 0 ↔ 0 < P.ord (f : F) := by
  rw [IsLocalRing.residue_eq_zero_iff, P.mem_maximalIdeal_iff_ord_pos hf]

/-- Evaluating a polynomial over `k` commutes with the inclusion of the valuation ring. -/
@[simp, norm_cast]
theorem coe_aeval_integers (p : Polynomial k) (y : P.integers) :
    ((Polynomial.aeval y p : P.integers) : F) = Polynomial.aeval (y : F) p := by
  rw [← ValuationSubring.algebraMap_apply, ← Polynomial.aeval_algebraMap_apply,
    ValuationSubring.algebraMap_apply]

/-- Evaluating a polynomial over `k` commutes with evaluation at a place. The low simp priority
lets `TauCeti.Place.residue_aeval_of_residue_eq_zero` fire first when it applies. -/
@[simp low]
theorem residue_aeval (p : Polynomial k) (y : P.integers) :
    IsLocalRing.residue P.integers (Polynomial.aeval y p) =
      Polynomial.aeval (IsLocalRing.residue P.integers y) p := by
  rw [← IsLocalRing.ResidueField.algebraMap_eq, Polynomial.aeval_algebraMap_apply]

/-- **A function is regular wherever a nonconstant polynomial in it is**: if `q(y) ∈ 𝒪_P` for a
nonconstant `q ∈ k[X]`, then `y ∈ 𝒪_P`, since `y` is a root of the monic polynomial
`(q(X) - q(y)) / lc(q)` with coefficients in `𝒪_P`. -/
theorem mem_integers_of_aeval_mem_integers {q : Polynomial k} (hq : q.natDegree ≠ 0) {y : F}
    (hy : Polynomial.aeval y q ∈ P.integers) : y ∈ P.integers := by
  have hq0 : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hq)
  have hm : (Polynomial.C q.leadingCoeff⁻¹ * q).Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hq0)
  refine P.mem_integers_of_isIntegral (R := P.integers) (fun r ↦ r.property)
    (IsIntegral.of_aeval_monic (hm.map (algebraMap k P.integers)) ?_ ?_)
  · rwa [hm.natDegree_map, Polynomial.natDegree_C_mul (inv_ne_zero hq0)]
  · rw [Polynomial.aeval_map_algebraMap, map_mul, Polynomial.aeval_C]
    have h := mul_mem (P.algebraMap_mem_integers q.leadingCoeff⁻¹) hy
    simpa using isIntegral_algebraMap (R := P.integers) (A := F) (x := ⟨_, h⟩)

/-- The **degree** `deg P = [F_P : k]` of a place (Stichtenoth, Definition 1.1.14). Its
finiteness, which guards the junk value of `Module.finrank`, holds whenever `F/k` is a function
field: see `TauCeti.Place.finiteDimensional_residueField` (Stichtenoth,
Proposition 1.1.15). -/
noncomputable def degree : ℕ := Module.finrank k P.ResidueField

theorem degree_eq_finrank : P.degree = Module.finrank k P.ResidueField := (rfl)

theorem one_le_degree [Module.Finite k P.ResidueField] : 1 ≤ P.degree := by
  rw [degree_eq_finrank]
  exact Module.finrank_pos

/-- The residue field at a place of degree `d` has `q ^ d` elements, where `q` is the number of
constants. For an infinite constant field both sides are `0`, as `d` is positive. -/
theorem natCard_residueField [Module.Finite k P.ResidueField] :
    Nat.card P.ResidueField = Nat.card k ^ P.degree := by
  rw [Module.natCard_eq_pow_finrank (K := k), degree_eq_finrank]

/-- A place has degree one exactly when every residue is the residue of a constant: the
**rational** places (Stichtenoth, Definition 1.1.14). -/
theorem degree_eq_one_iff_algebraMap_surjective :
    P.degree = 1 ↔ Function.Surjective (algebraMap k P.ResidueField) := by
  rw [degree_eq_finrank, Algebra.finrank_eq_one_iff_bijective_algebraMap]
  exact ⟨And.right, fun h ↦ ⟨FaithfulSMul.algebraMap_injective k _, h⟩⟩

/-- A place is rational exactly when every function integral at `P` agrees with a constant to
first order: this is the sense in which the value `f(P)` of a function at a rational place is
an element of `k`. The multiplicative form avoids the junk value `ord_P 0 = 0`, which occurs
here whenever `f` is itself a constant. -/
theorem degree_eq_one_iff_forall_exists_valuation_sub_lt_one :
    P.degree = 1 ↔
      ∀ f ∈ P.integers, ∃ c : k, P.valuation (f - algebraMap k F c) < 1 := by
  have hsub : ∀ (a : P.integers) (c : k),
      ((a - algebraMap k P.integers c : P.integers) : F) = (a : F) - algebraMap k F c :=
    fun a c ↦ by
      rw [← ValuationSubring.algebraMap_apply P.integers (a - algebraMap k P.integers c),
        _root_.map_sub, ← IsScalarTower.algebraMap_apply k P.integers F,
        ValuationSubring.algebraMap_apply]
  have key : ∀ (a : P.integers) (c : k),
      P.valuation ((a : F) - algebraMap k F c) < 1 ↔
        IsLocalRing.residue P.integers a = algebraMap k P.ResidueField c := by
    intro a c
    rw [← hsub a c, ← P.residue_eq_zero_iff_valuation_lt_one, _root_.map_sub, sub_eq_zero]
    rw [P.algebraMap_residueField]
  rw [degree_eq_one_iff_algebraMap_surjective]
  constructor
  · intro h f hf
    obtain ⟨c, hc⟩ := h (IsLocalRing.residue P.integers ⟨f, hf⟩)
    exact ⟨c, (key ⟨f, hf⟩ c).mpr hc.symm⟩
  · intro h y
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨c, hc⟩ := h (a : F) a.property
    exact ⟨c, ((key a c).mp hc).symm⟩

/-- **A rational place has residue field `k`**: at a place of degree one the constants map
isomorphically onto the residue field, so `f(P)` really is an element of `k`. -/
noncomputable def residueFieldEquivOfDegreeEqOne (h : P.degree = 1) : k ≃ₐ[k] P.ResidueField :=
  AlgEquiv.ofBijective (Algebra.ofId k P.ResidueField)
    ⟨(algebraMap k P.ResidueField).injective,
      (degree_eq_one_iff_algebraMap_surjective P).mp h⟩

@[simp]
theorem residueFieldEquivOfDegreeEqOne_apply (h : P.degree = 1) (c : k) :
    residueFieldEquivOfDegreeEqOne P h c = algebraMap k P.ResidueField c :=
  AlgEquiv.ofBijective_apply _ _ _

/-- **At a place of degree one every residue is a constant**: a unit of the residue field is the
image of a constant `c ∈ kˣ`. -/
theorem exists_eq_map_algebraMap_of_degree_eq_one {P : Place k F} (hP : P.degree = 1)
    (u : P.ResidueFieldˣ) :
    ∃ c : kˣ, u = Units.map (algebraMap k P.ResidueField : k →* P.ResidueField) c := by
  refine ⟨Units.map ((P.residueFieldEquivOfDegreeEqOne hP).symm : _ →* k) u, ?_⟩
  ext
  simp [← P.residueFieldEquivOfDegreeEqOne_apply hP]

/-- A place `P` is rational if its degree is one (Stichtenoth, Definition 1.1.14). -/
def IsRational : Prop := P.degree = 1

/-- Rationality of a place is equivalent to its degree being one. -/
theorem isRational_iff_degree_eq_one : P.IsRational ↔ P.degree = 1 := Iff.rfl

/-- A place `P` is rational exactly when its residue field is isomorphic to `k`
as a `k`-algebra (Stichtenoth, Remark 1.1.17). The canonical equivalence is the inverse
of `Place.residueFieldEquivOfDegreeEqOne`. -/
theorem isRational_iff_residueFieldEquiv : P.IsRational ↔ Nonempty (P.ResidueField ≃ₐ[k] k) := by
  constructor
  · intro h
    exact ⟨(P.residueFieldEquivOfDegreeEqOne (P.isRational_iff_degree_eq_one.mp h)).symm⟩
  · rintro ⟨e⟩
    exact P.isRational_iff_degree_eq_one.mpr <|
      P.degree_eq_finrank.trans (e.toLinearEquiv.finrank_eq.trans (Module.finrank_self k))

/-- If the residue field of a place is algebraic over an algebraically closed field of constants,
then the place is rational (Stichtenoth, Remark 1.1.17). -/
theorem degree_eq_one_of_isAlgClosed_of_isIntegral [IsAlgClosed k]
    [Algebra.IsIntegral k P.ResidueField] : P.degree = 1 :=
  (degree_eq_one_iff_algebraMap_surjective P).mpr
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2

end ResidueField

end Place

end TauCeti
