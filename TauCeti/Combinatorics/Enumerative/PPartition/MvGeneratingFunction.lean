/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.LinearExtension.Basic
public import TauCeti.Combinatorics.Enumerative.PPartition
public import TauCeti.RingTheory.MvPowerSeries.Basic
public import TauCeti.RingTheory.MvPowerSeries.Rational
import TauCeti.Combinatorics.Enumerative.PPartition.Cone
import TauCeti.RingTheory.MvPowerSeries.Inverse

/-!
# The generating function of P-partitions in variables indexed by the poset

For a finite poset `P` with a labelling `γ : P → L`, the natural-number valued `(P, γ)`-partitions
have the generating function

`F_(P,γ) = ∑_f ∏_t x_t^(f t)`

in variables indexed by the elements of `P` (`TauCeti.pPartitionMvGenFun R γ`). It records every
`(P, γ)`-partition; setting every `x_t` to `q` gives the enumerator by size
(`TauCeti.pPartitionGenFun`).

**Stanley's theorem** expresses it as a sum of explicit fractions over the linear extensions of `P`.
For a listing `w : Fin n ≃ P` of the elements of `P`, let
`s_i = x_(w i) x_(w (i + 1)) ⋯ x_(w (n - 1))` (`TauCeti.suffixMonomial`), and put

`N_w = ∏_(j ∈ Des(γ ∘ w)) s_(j + 1)` and `D_w = ∏_(i < n) (1 - s_i)`

(`TauCeti.pPartitionConeNum` and `TauCeti.pPartitionConeDenom`). The generating function `F_w` of
the cone of `w`, the functions that are partitions of the chain `w 0 < w 1 < ⋯` labelled by `γ`,
satisfies `F_w D_w = N_w`, because in the coordinates `a` of the cone
(`TauCeti.pPartitionConeEquiv`) the monomial of a function is `N_w ∏_i s_i^(a i)`. For an injective
labelling the `(P, γ)`-partitions are the disjoint union of the cones of the linear extensions, so
`F_(P,γ) = ∑_w N_w / D_w`.

The numerators and denominators are polynomials, so `F_(P,γ)` is a rational power series
(`TauCeti.isRational_pPartitionMvGenFun`). This holds also for a labelling with repeated labels:
breaking the ties along a linear extension of `P` gives an injective labelling with the same
P-partitions.

## Main definitions

* `TauCeti.pPartitionMvGenFun R γ`: the generating function of the `(P, γ)`-partitions.
* `TauCeti.pPartitionConeMvGenFun R γ w`: the generating function of the cone of `w`.
* `TauCeti.suffixMonomial R w i`: the monomial `s_i`.
* `TauCeti.pPartitionConeNum R γ w`, `TauCeti.pPartitionConeDenom R w`: the polynomials `N_w` and
  `D_w`.

## Main results

* `TauCeti.pPartitionConeMvGenFun_mul_pPartitionConeDenom`: `F_w D_w = N_w`.
* `TauCeti.pPartitionMvGenFun_eq_sum_pPartitionConeMvGenFun`: `F_(P,γ) = ∑_w F_w`.
* `TauCeti.pPartitionMvGenFun_eq_sum_mul_invOfUnit`: `F_(P,γ) = ∑_w N_w D_w⁻¹`.
* `TauCeti.pPartitionMvGenFun_mul_prod_pPartitionConeDenom`: the same with the denominators
  cleared.
* `TauCeti.isRational_pPartitionConeMvGenFun`, `TauCeti.isRational_pPartitionMvGenFun`: `F_w` and
  `F_(P,γ)` are rational, for every labelling `γ`.
* `TauCeti.suffixMonomial_zero_mul_pPartitionConeNum_mul`: `s_0 N_w N'_w = ∏_(i < n) s_i`, where
  `N'_w` is the numerator for the labels in the reversed order.
* `TauCeti.pPartitionMvGenFun_congr_label`: `F_(P,γ)` depends on `γ` only through the covering pairs
  that it labels decreasingly.
* `Monotone.coeff_pPartitionMvGenFun`, `StrictAnti.coeff_pPartitionMvGenFun`: for these labellings,
  `F_(P,γ)` is the generating function of the monotone and of the strictly monotone maps.

## References

* R. P. Stanley, *Ordered structures and partitions*, Memoirs of the AMS 119 (1972).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.15, Lemma 3.15.4 and
  Theorem 3.15.5, where the P-partitions are order-reversing.
* I. M. Gessel, *A historical survey of P-partitions*, arXiv:1506.03508, §8.5.
* AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache 2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`,
  `EnumerativeCombinatorics/PPartition/Reciprocity.lean`: the rationality of the generating
  functions follows `isPresentation_compatGF` and `exists_isPresentation_pOmegaGF` there, which are
  over `ℤ`, for bijective labellings and order-reversing P-partitions.
-/

public section

namespace TauCeti

open Finset MvPowerSeries

variable {P L : Type*} {n : ℕ}

section Semiring

variable (R : Type*) [CommSemiring R]

open Classical in
/-- The **generating function of the P-partitions in variables indexed by `P`**: the power series
`∑_f ∏_t x_t^(f t)` over the `(P, γ)`-partitions `f : P → ℕ`, for a finite poset `P`. Its
coefficient at an exponent `d` is `1` if `d` is a `(P, γ)`-partition and `0` otherwise. -/
noncomputable def pPartitionMvGenFun [PartialOrder P] [LT L] (γ : P → L) : MvPowerSeries P R :=
  fun d => if IsPPartition γ ⇑d then 1 else 0

/-- The coefficient of the generating function of the P-partitions at `d` is `1` if `d` is a
`(P, γ)`-partition and `0` otherwise. -/
@[simp]
theorem coeff_pPartitionMvGenFun [PartialOrder P] [LT L] (γ : P → L) (d : P →₀ ℕ)
    [Decidable (IsPPartition γ ⇑d)] :
    coeff d (pPartitionMvGenFun R γ) = if IsPPartition γ ⇑d then 1 else 0 := by
  rw [coeff_apply, pPartitionMvGenFun]
  congr

/-- For a monotone labelling, the generating function of the P-partitions is that of the monotone
maps `P → ℕ`. -/
theorem _root_.Monotone.coeff_pPartitionMvGenFun [PartialOrder P] [Preorder L] {γ : P → L}
    (hγ : Monotone γ) (d : P →₀ ℕ) [Decidable (Monotone ⇑d)] :
    coeff d (pPartitionMvGenFun R γ) = if Monotone ⇑d then 1 else 0 := by
  classical
  simp only [TauCeti.coeff_pPartitionMvGenFun, isPPartition_iff_monotone hγ]

/-- For a strictly antitone labelling, the generating function of the P-partitions is that of the
strictly monotone maps `P → ℕ`. -/
theorem _root_.StrictAnti.coeff_pPartitionMvGenFun [PartialOrder P] [Preorder L] {γ : P → L}
    (hγ : StrictAnti γ) (d : P →₀ ℕ) [Decidable (StrictMono ⇑d)] :
    coeff d (pPartitionMvGenFun R γ) = if StrictMono ⇑d then 1 else 0 := by
  classical
  simp only [TauCeti.coeff_pPartitionMvGenFun, isPPartition_iff_strictMono hγ]

open Classical in
/-- The **generating function of the cone of `w`**, for a listing `w : Fin n ≃ P` of the elements of
`P`: the power series `∑_f ∏_t x_t^(f t)` over the `f : P → ℕ` that are partitions of the chain
`w 0 < w 1 < ⋯` labelled by `γ`. -/
noncomputable def pPartitionConeMvGenFun [LT L] (γ : P → L) (w : Fin n ≃ P) : MvPowerSeries P R :=
  fun d => if IsPPartition (γ ∘ w) (⇑d ∘ w) then 1 else 0

/-- The coefficient of the generating function of the cone of `w` at `d` is `1` if `d` lies in the
cone and `0` otherwise. -/
@[simp]
theorem coeff_pPartitionConeMvGenFun [LT L] (γ : P → L) (w : Fin n ≃ P) (d : P →₀ ℕ)
    [Decidable (IsPPartition (γ ∘ w) (⇑d ∘ w))] :
    coeff d (pPartitionConeMvGenFun R γ w) = if IsPPartition (γ ∘ w) (⇑d ∘ w) then 1 else 0 := by
  rw [coeff_apply, pPartitionConeMvGenFun]
  congr

/-- For a chain `Fin n` listed in its own order, the cone consists of all P-partitions. -/
@[simp]
theorem pPartitionConeMvGenFun_refl [LT L] (γ : Fin n → L) :
    pPartitionConeMvGenFun R γ (Equiv.refl _) = pPartitionMvGenFun R γ := by
  classical
  ext d
  simp

/-- The monomial `s_i = x_(w i) x_(w (i + 1)) ⋯ x_(w (n - 1))` of the elements that `w` lists from
the position `i` on. -/
noncomputable def suffixMonomial (w : Fin n → P) (i : ℕ) : MvPolynomial P R :=
  ∏ k : Fin n with i ≤ k.val, MvPolynomial.X (w k)

/-- `suffixMonomial R w i` is the product of the variables `x_(w k)` for `k ≥ i`. -/
theorem suffixMonomial_def (w : Fin n → P) (i : ℕ) :
    suffixMonomial R w i = ∏ k : Fin n with i ≤ k.val, MvPolynomial.X (w k) := by
  rfl

/-- `suffixMonomial R w i` as a monomial: its exponent is the sum of the unit vectors at `w k` for
`k ≥ i`. -/
theorem suffixMonomial_eq_monomial (w : Fin n → P) (i : ℕ) :
    suffixMonomial R w i =
      MvPolynomial.monomial (∑ k : Fin n with i ≤ k.val, Finsupp.single (w k) 1) 1 := by
  rw [suffixMonomial, MvPolynomial.monomial_sum_one]
  simp only [MvPolynomial.X]

/-- For a listing `w` of the elements of `P`, `s_0` is the product of all the variables. -/
@[simp]
theorem suffixMonomial_zero [Fintype P] (w : Fin n ≃ P) :
    suffixMonomial R w 0 = ∏ t, MvPolynomial.X t := by
  simpa [suffixMonomial] using Equiv.prod_comp w fun t => (MvPolynomial.X t : MvPolynomial P R)

/-- From the position `n` on there are no elements left. -/
theorem suffixMonomial_eq_one_of_le (w : Fin n → P) {i : ℕ} (hi : n ≤ i) :
    suffixMonomial R w i = 1 :=
  prod_eq_one fun k hk => by
    have := (mem_filter.mp hk).2
    omega

/-- `s_i = x_(w i) s_(i + 1)`. -/
theorem suffixMonomial_eq_X_mul (w : Fin n → P) (i : Fin n) :
    suffixMonomial R w i = MvPolynomial.X (w i) * suffixMonomial R w (i + 1) := by
  classical
  have : ({k : Fin n | (i : ℕ) ≤ k} : Finset (Fin n)) =
      insert i ({k : Fin n | (i : ℕ) + 1 ≤ k} : Finset (Fin n)) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [suffixMonomial, this, prod_insert (by simp), suffixMonomial]

/-- The numerator `N_w = ∏_(j ∈ Des(γ ∘ w)) s_(j + 1)` of the generating function of the cone
of `w`. -/
noncomputable def pPartitionConeNum [LT L] [DecidableLT L] (γ : P → L) (w : Fin n → P) :
    MvPolynomial P R :=
  ∏ j ∈ descentSet (γ ∘ w), suffixMonomial R w (j + 1)

/-- `N_w` is the product of the monomials `s_(j + 1)` over the descents `j` of `γ ∘ w`. -/
theorem pPartitionConeNum_def [LT L] [DecidableLT L] (γ : P → L) (w : Fin n → P) :
    pPartitionConeNum R γ w = ∏ j ∈ descentSet (γ ∘ w), suffixMonomial R w (j + 1) := by
  rfl

/-- `N_w` as a monomial: its exponent is the sum over the descents `j` of `γ ∘ w` of the exponents
of the `s_(j + 1)`. -/
theorem pPartitionConeNum_eq_monomial [LT L] [DecidableLT L] (γ : P → L) (w : Fin n → P) :
    pPartitionConeNum R γ w = MvPolynomial.monomial
      (∑ j ∈ descentSet (γ ∘ w), ∑ k : Fin n with j + 1 ≤ k.val, Finsupp.single (w k) 1) 1 := by
  simp only [pPartitionConeNum_def, suffixMonomial_eq_monomial, MvPolynomial.monomial_sum_one]

/-- The exponent of `s_i`. -/
private noncomputable def suffixExponent (w : Fin n → P) (i : ℕ) : P →₀ ℕ :=
  ∑ k : Fin n with i ≤ k.val, Finsupp.single (w k) 1

private theorem coe_suffixMonomial (w : Fin n → P) (i : ℕ) :
    (suffixMonomial R w i : MvPowerSeries P R) = monomial (suffixExponent w i) 1 := by
  rw [suffixMonomial_eq_monomial, suffixExponent, MvPolynomial.coe_monomial]

private theorem suffixExponent_apply (w : Fin n ≃ P) (i : ℕ) (k : Fin n) :
    suffixExponent w i (w k) = if i ≤ (k : ℕ) then 1 else 0 := by
  classical
  simp [suffixExponent, sum_apply, Finsupp.single_apply]

private theorem coe_pPartitionConeNum [LT L] [DecidableLT L] (γ : P → L) (w : Fin n → P) :
    (pPartitionConeNum R γ w : MvPowerSeries P R) =
      monomial (∑ j ∈ descentSet (γ ∘ w), suffixExponent w (j + 1)) 1 := by
  simp only [pPartitionConeNum_eq_monomial, MvPolynomial.coe_monomial, suffixExponent]

/-- The monomials `s_i` are nonzero. -/
theorem suffixMonomial_ne_zero [Nontrivial R] (w : Fin n → P) (i : ℕ) :
    suffixMonomial R w i ≠ 0 := by
  simp [suffixMonomial_eq_monomial]

/-- The numerator `N_w`, a monomial, is nonzero. -/
theorem pPartitionConeNum_ne_zero [Nontrivial R] [LT L] [DecidableLT L] (γ : P → L)
    (w : Fin n → P) : pPartitionConeNum R γ w ≠ 0 := by
  simp [pPartitionConeNum_eq_monomial]

/-- **The numerators of a cone for a labelling and for the reversed labels are complementary**:
for a word `w : Fin n → P` with distinct labels, `s_0 N_w N'_w = ∏_(i < n) s_i`, where `N'_w` is the
numerator for `γ` with the order of the labels reversed. -/
theorem suffixMonomial_zero_mul_pPartitionConeNum_mul [LinearOrder L] {γ : P → L} {w : Fin n → P}
    (h : Function.Injective (γ ∘ w)) :
    suffixMonomial R w 0 *
        (pPartitionConeNum R γ w * pPartitionConeNum R (OrderDual.toDual ∘ γ) w) =
      ∏ i : Fin n, suffixMonomial R w i := by
  -- the descents for the two labellings partition the positions `j < n - 1`
  have hN : pPartitionConeNum R γ w * pPartitionConeNum R (OrderDual.toDual ∘ γ) w =
      ∏ j ∈ range (n - 1), suffixMonomial R w (j + 1) := by
    simp only [pPartitionConeNum_def, Function.comp_assoc, descentSet_toDual_comp h]
    exact mul_comm _ _ |>.trans (prod_sdiff (descentSet_subset_range _))
  rw [hN, Fin.prod_univ_eq_prod_range (fun i => suffixMonomial R w i)]
  cases n with
  | zero => simp [suffixMonomial_eq_one_of_le]
  | succ k => simp [prod_range_succ', mul_comm]

end Semiring

section Ring

variable (R : Type*) [CommRing R]

/-- The denominator `D_w = ∏_(i < n) (1 - s_i)` of the generating function of the cone of `w`. It
does not depend on the labelling. -/
noncomputable def pPartitionConeDenom (w : Fin n → P) : MvPolynomial P R :=
  ∏ i : Fin n, (1 - suffixMonomial R w i)

/-- `D_w` is the product of the `1 - s_i` for `i < n`. -/
theorem pPartitionConeDenom_def (w : Fin n → P) :
    pPartitionConeDenom R w = ∏ i : Fin n, (1 - suffixMonomial R w i) := by
  rfl

/-- As a power series, `D_w` is the product of the `1 - s_i` for `i < n`. -/
theorem coe_pPartitionConeDenom (w : Fin n → P) :
    (pPartitionConeDenom R w : MvPowerSeries P R) =
      ∏ i : Fin n, (1 - (suffixMonomial R w i : MvPowerSeries P R)) := by
  rw [pPartitionConeDenom, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod]
  simp only [map_sub, map_one, MvPolynomial.coeToMvPowerSeries.ringHom_apply]

/-- The constant coefficient of `D_w` is `1`. With `MvPolynomial.constantCoeff_coe`, `simp` uses it
also for `D_w` as a power series, as `MvPowerSeries.mul_invOfUnit` requires. -/
@[simp]
theorem constantCoeff_pPartitionConeDenom (w : Fin n → P) :
    MvPolynomial.constantCoeff (pPartitionConeDenom R w) = 1 := by
  rw [pPartitionConeDenom, map_prod]
  refine prod_eq_one fun i _ => ?_
  rw [suffixMonomial_eq_X_mul]
  simp

/-- The denominator `D_w` is nonzero. -/
theorem pPartitionConeDenom_ne_zero [Nontrivial R] (w : Fin n → P) :
    pPartitionConeDenom R w ≠ 0 :=
  fun h => by simpa [h] using constantCoeff_pPartitionConeDenom R w

/-- `D_w` is a unit in the ring of power series. -/
theorem isUnit_coe_pPartitionConeDenom (w : Fin n → P) :
    IsUnit (pPartitionConeDenom R w : MvPowerSeries P R) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPolynomial.constantCoeff_coe,
    constantCoeff_pPartitionConeDenom]
  exact isUnit_one

/-- In the coordinates `a` of the cone of `w`, the exponent of the monomial of a function is
that of `N_w ∏_i s_i^(a i)`. -/
private theorem coe_exponent_eq_pPartitionConeEquiv [LinearOrder L] (γ : P → L) (w : Fin n ≃ P)
    (a : Fin n → ℕ) :
    ⇑(∑ j ∈ descentSet (γ ∘ w), suffixExponent w (j + 1) + ∑ i, a i • suffixExponent w i) =
      (pPartitionConeEquiv γ w a).val := by
  ext t
  obtain ⟨k, rfl⟩ := w.surjective t
  simp [sum_apply, suffixExponent_apply, ← sum_filter, filter_ge_eq_Iic]

variable [LinearOrder L]

/-- An exponent lies in the cone of `w` exactly when it is that of some `N_w ∏_i s_i^(a i)`. -/
private theorem isPPartition_comp_iff_exists_add_sum_eq (γ : P → L) (w : Fin n ≃ P) (d : P →₀ ℕ) :
    IsPPartition (γ ∘ w) (⇑d ∘ w) ↔ ∃ a : Fin n → ℕ,
      ∑ j ∈ descentSet (γ ∘ w), suffixExponent w (j + 1) + ∑ i, a i • suffixExponent w i = d := by
  refine ⟨fun hd => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := (pPartitionConeEquiv γ w).surjective ⟨⇑d, hd⟩
    exact ⟨a, DFunLike.coe_injective
      ((coe_exponent_eq_pPartitionConeEquiv γ w a).trans (congrArg Subtype.val ha))⟩
  · rintro ⟨a, rfl⟩
    rw [coe_exponent_eq_pPartitionConeEquiv]
    exact (pPartitionConeEquiv γ w a).property

/-- The exponents of the `s_i` are independent. -/
private theorem injective_sum_smul_suffixExponent (w : Fin n ≃ P) :
    Function.Injective fun a : Fin n → ℕ => ∑ i, a i • suffixExponent w i := fun a b hab =>
  -- the labelling does not matter here, and a constant one has no descents
  (pPartitionConeEquiv (fun _ => ()) w).injective <| Subtype.ext <| by
    rw [← coe_exponent_eq_pPartitionConeEquiv, ← coe_exponent_eq_pPartitionConeEquiv]
    exact congrArg (fun d : P →₀ ℕ => ⇑(_ + d)) hab

/-- **The generating function of a cone** [Stanley, Lemma 3.15.4]: for a labelling `γ` and a listing
`w : Fin n ≃ P` of the elements of `P`, `F_w D_w = N_w`, where
`N_w = ∏_(j ∈ Des(γ ∘ w)) s_(j + 1)`, `D_w = ∏_(i < n) (1 - s_i)` and
`s_i = x_(w i) ⋯ x_(w (n - 1))`. -/
theorem pPartitionConeMvGenFun_mul_pPartitionConeDenom (γ : P → L) (w : Fin n ≃ P) :
    pPartitionConeMvGenFun R γ w * (pPartitionConeDenom R w : MvPowerSeries P R) =
      (pPartitionConeNum R γ w : MvPowerSeries P R) := by
  classical
  have he (i : Fin n) : suffixExponent w i ≠ 0 := fun h => by
    simpa [suffixExponent_apply] using DFunLike.congr_fun h (w i)
  -- `G = ∏_i (1 - s_i)⁻¹`, whose coefficients count the families of multiplicities of the `s_i`
  let G : MvPowerSeries P R := fun t =>
    Nat.card {a : Fin n → ℕ // ∑ i, a i • suffixExponent w i = t}
  have hGc (t : P →₀ ℕ) :
      coeff t G = Nat.card {a : Fin n → ℕ // ∑ i, a i • suffixExponent w i = t} :=
    coeff_apply G t
  have hG : G * ∏ i : Fin n, (1 - monomial (suffixExponent w i) 1) = 1 :=
    (mul_prod_one_sub_monomial_eq_one_iff he).mpr hGc
  have hF : pPartitionConeMvGenFun R γ w =
      monomial (∑ j ∈ descentSet (γ ∘ w), suffixExponent w (j + 1)) 1 * G := by
    ext d
    rw [coeff_pPartitionConeMvGenFun, coeff_monomial_mul, one_mul]
    split_ifs with hd hle hle
    · obtain ⟨a, rfl⟩ := (isPPartition_comp_iff_exists_add_sum_eq γ w d).mp hd
      -- a point of the cone has exactly one family of multiplicities
      have : Unique {b : Fin n → ℕ //
          ∑ i, b i • suffixExponent w i = ∑ i, a i • suffixExponent w i} :=
        { default := ⟨a, rfl⟩
          uniq := fun b => Subtype.ext (injective_sum_smul_suffixExponent w b.property) }
      rw [add_tsub_cancel_left, hGc, Nat.card_unique, Nat.cast_one]
    · obtain ⟨a, rfl⟩ := (isPPartition_comp_iff_exists_add_sum_eq γ w d).mp hd
      exact absurd le_self_add hle
    · have : IsEmpty {a : Fin n → ℕ // ∑ i, a i • suffixExponent w i =
          d - ∑ j ∈ descentSet (γ ∘ w), suffixExponent w (j + 1)} :=
        ⟨fun a => hd <| (isPPartition_comp_iff_exists_add_sum_eq γ w d).mpr
          ⟨a.val, by rw [a.property, add_tsub_cancel_of_le hle]⟩⟩
      rw [hGc, Nat.card_of_isEmpty, Nat.cast_zero]
    · rfl
  simp only [hF, coe_pPartitionConeDenom, coe_suffixMonomial, mul_assoc, hG, mul_one,
    coe_pPartitionConeNum]

/-- **The generating function of a cone as a fraction**: `F_w = N_w D_w⁻¹`. -/
theorem pPartitionConeMvGenFun_eq_mul_invOfUnit (γ : P → L) (w : Fin n ≃ P) :
    pPartitionConeMvGenFun R γ w =
      (pPartitionConeNum R γ w : MvPowerSeries P R) *
        invOfUnit (pPartitionConeDenom R w : MvPowerSeries P R) 1 := by
  rw [← pPartitionConeMvGenFun_mul_pPartitionConeDenom, mul_assoc, mul_invOfUnit, mul_one]
  -- the constant coefficient of `D_w` is `1`
  rw [MvPolynomial.constantCoeff_coe, constantCoeff_pPartitionConeDenom, Units.val_one]

/-- The generating function of the cone of a listing `w` of the elements of `P` is rational. -/
@[simp]
theorem isRational_pPartitionConeMvGenFun (γ : P → L) (w : Fin n ≃ P) :
    IsRational (pPartitionConeMvGenFun R γ w) :=
  isRational_of_constantCoeff_mem_nonZeroDivisors (Q := pPartitionConeDenom R w) (by simp)
    (by rw [mul_comm, pPartitionConeMvGenFun_mul_pPartitionConeDenom])

end Ring

section Poset

variable [PartialOrder P] [LinearOrder L] {γ : P → L}

/-- **The generating function depends on the labelling only through its descents along covering
pairs**: if two labellings label the same covering pairs `s ⋖ t` decreasingly, then they have the
same generating function. -/
theorem pPartitionMvGenFun_congr_label (R : Type*) [CommSemiring R] [LocallyFiniteOrder P]
    {L' : Type*} [LinearOrder L'] {γ' : P → L'}
    (h : ∀ ⦃s t⦄, s ⋖ t → (γ t < γ s ↔ γ' t < γ' s)) :
    pPartitionMvGenFun R γ = pPartitionMvGenFun R γ' := by
  classical
  ext d
  simp only [coeff_pPartitionMvGenFun, isPPartition_congr_label h]

variable [Fintype P]

open Classical in
/-- **The decomposition into cones**: for an injective labelling and `n = |P|`, the generating
function of the `(P, γ)`-partitions is the sum of those of the cones of the linear extensions
of `P`. -/
theorem pPartitionMvGenFun_eq_sum_pPartitionConeMvGenFun (R : Type*) [CommSemiring R]
    (hγ : Function.Injective γ) (hn : Fintype.card P = n) :
    pPartitionMvGenFun R γ = ∑ w : LinExt P n, pPartitionConeMvGenFun R γ w.val := by
  subst hn
  ext d
  have h := sum_filter_isPPartition_eq_sum_comp hγ {⇑d} fun _ => (1 : R)
  simp only [sum_filter, sum_singleton] at h
  simp only [coeff_pPartitionMvGenFun, map_sum, coeff_pPartitionConeMvGenFun, h]

variable (R : Type*) [CommRing R]

open Classical in
/-- **Stanley's theorem on the generating function of P-partitions** [Stanley, Theorem 3.15.5]: for
a finite poset `P` with an injective labelling `γ` and `n = |P|`, `F_(P,γ) = ∑_w N_w D_w⁻¹`, the sum
over the linear extensions `w` of `P`. -/
theorem pPartitionMvGenFun_eq_sum_mul_invOfUnit (hγ : Function.Injective γ)
    (hn : Fintype.card P = n) :
    pPartitionMvGenFun R γ =
      ∑ w : LinExt P n, (pPartitionConeNum R γ w.val : MvPowerSeries P R) *
        invOfUnit (pPartitionConeDenom R w.val : MvPowerSeries P R) 1 := by
  simp only [pPartitionMvGenFun_eq_sum_pPartitionConeMvGenFun R hγ hn,
    pPartitionConeMvGenFun_eq_mul_invOfUnit]

open Classical in
/-- **Stanley's theorem with the denominators cleared**: for a finite poset `P` with an injective
labelling `γ` and `n = |P|`, `F_(P,γ) ∏_w D_w = ∑_w N_w ∏_(w' ≠ w) D_(w')`, the sum and the products
over the linear extensions of `P`. -/
theorem pPartitionMvGenFun_mul_prod_pPartitionConeDenom (hγ : Function.Injective γ)
    (hn : Fintype.card P = n) :
    pPartitionMvGenFun R γ *
        ∏ w : LinExt P n, (pPartitionConeDenom R w.val : MvPowerSeries P R) =
      ∑ w : LinExt P n, (pPartitionConeNum R γ w.val : MvPowerSeries P R) *
        ∏ w' ∈ univ.erase w, (pPartitionConeDenom R w'.val : MvPowerSeries P R) := by
  rw [pPartitionMvGenFun_eq_sum_pPartitionConeMvGenFun R hγ hn, sum_mul]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_prod_erase univ _ (mem_univ w), ← mul_assoc,
    pPartitionConeMvGenFun_mul_pPartitionConeDenom]

omit [Fintype P] in
/-- **The generating function of the P-partitions is rational**, for every labelling of a finite
poset. -/
@[simp]
theorem isRational_pPartitionMvGenFun [Finite P] (γ : P → L) :
    IsRational (pPartitionMvGenFun R γ) := by
  classical
  let _ := Fintype.ofFinite P
  let _ : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
  -- breaking ties between labels along a linear extension `v` does not change the P-partitions
  let v : LinExt P (Fintype.card P) := Classical.arbitrary _
  let γ' : P → L ×ₗ Fin (Fintype.card P) := fun t => toLex (γ t, v.val.symm t)
  have hinj : Function.Injective γ' := fun s t hst =>
    v.val.symm.injective (Prod.ext_iff.mp (toLex_inj.mp hst)).2
  have hcov ⦃s t : P⦄ (hst : s ⋖ t) : γ t < γ s ↔ γ' t < γ' s := by
    simp [γ', Prod.Lex.toLex_lt_toLex, (v.property hst.lt).not_gt]
  rw [pPartitionMvGenFun_congr_label R hcov,
    pPartitionMvGenFun_eq_sum_pPartitionConeMvGenFun R hinj rfl]
  exact .sum fun w _ => isRational_pPartitionConeMvGenFun R γ' w.val

end Poset

end TauCeti
