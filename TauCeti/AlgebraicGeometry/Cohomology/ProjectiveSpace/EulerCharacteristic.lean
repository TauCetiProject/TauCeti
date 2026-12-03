/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Binomial
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import Mathlib.Data.Sym.NatCard
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf

/-!
# Euler characteristics of the twisting sheaves on projective space

Let `M` be a vector space over a field `k` with a basis of `n + 2` elements, so that
`ℙ = Proj (Sym M)` is projective space of dimension `n + 1 ≥ 1`. For every integer `m`,

`χ(ℙ, 𝒪(m)) = Ring.choose (m + n + 1) (n + 1)`,

the binomial coefficient `binom(m + n + 1, n + 1)` extended to all integers `m`. For `m ≥ 0` the
only contribution is `H⁰`, of dimension the number of monomials of degree `m`. For `m ≤ -n - 2`
the only contribution is the top cohomology `H^{n+1}`, whose dimension is the number of Laurent
monomials of degree `m` all of whose exponents are negative; subtracting each exponent from `-1`
identifies these with the ordinary monomials of degree `-m - n - 2`. All the cohomology vanishes
in between. On the projective plane this is the quadratic formula
`2 χ(ℙ², 𝒪(m)) = (m + 1)(m + 2)`.

## Main declarations

* `TauCeti.SymmetricAlgebra.negativeExponentsEquivSym`: the Laurent monomials of degree
  `-j - card κ` with all exponents negative correspond to the monomials of degree `j`.
* `Module.Basis.finrank_cohomology_top_twistingSheaf_eq_multichoose`: the top cohomology of
  `𝒪(-j - n - 2)` on `ℙ^{n+1}` has rank `(n + 2).multichoose j`.
* `Module.Basis.eulerCharBelow_twistingSheaf`: `χ(ℙ^{n+1}, 𝒪(m)) = Ring.choose (m + n + 1) (n + 1)`.
* `Module.Basis.two_mul_eulerCharBelow_twistingSheaf_of_card_eq_three`:
  `2 χ(ℙ², 𝒪(m)) = (m + 1)(m + 2)`.

## References

* R. Hartshorne, *Algebraic Geometry*, Theorem III.5.1 and Exercise III.5.2.
* [The Stacks Project, Lemma 30.8.1, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT).
-/

public section

open AlgebraicGeometry Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.SymmetricAlgebra

variable (κ : Type*) [Fintype κ]

/-- Subtracting each exponent from `-1` identifies the Laurent monomials of degree
`-j - card κ` all of whose exponents are negative with the monomials of degree `j`. -/
noncomputable def negativeExponentsEquivSym [DecidableEq κ] (j : ℕ) :
    negativeExponents κ (-(j : ℤ) - Fintype.card κ) ≃ Sym κ j :=
  let complement : negativeExponents κ (-(j : ℤ) - Fintype.card κ) ≃
      {s : κ → ℕ // ∑ i, s i = j} :=
    { toFun := fun e ↦ ⟨fun i ↦ (-1 - e.val i).toNat, by
        have he := mem_negativeExponents.mp e.property
        have hcast (i : κ) : ((-1 - e.val i).toNat : ℤ) = -1 - e.val i :=
          Int.toNat_of_nonneg (by have := he.2 i; omega)
        have h : ((∑ i, (-1 - e.val i).toNat : ℕ) : ℤ) = j := by
          simp only [Nat.cast_sum, hcast, Finset.sum_sub_distrib, he.1, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, mul_neg, mul_one]
          ring
        exact_mod_cast h⟩
      invFun := fun s ↦ ⟨fun i ↦ -1 - (s.val i : ℤ), mem_negativeExponents.mpr ⟨by
        have hs : (∑ i, (s.val i : ℤ)) = j := by exact_mod_cast s.property
        simp only [Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_neg, mul_one]
        ring, fun i ↦ by omega⟩⟩
      left_inv := fun e ↦ Subtype.ext <| funext fun i ↦ by
        have hi := (mem_negativeExponents.mp e.property).2 i
        dsimp
        omega
      right_inv := fun s ↦ Subtype.ext <| funext fun i ↦ by
        dsimp
        omega }
  complement.trans (Sym.equivNatSumOfFintype κ j).symm

/-- The multiplicity of a coordinate in the monomial attached to a Laurent monomial with
negative exponents `e` is `-1 - eᵢ`. -/
@[simp]
theorem count_negativeExponentsEquivSym [DecidableEq κ] (j : ℕ)
    (e : negativeExponents κ (-(j : ℤ) - Fintype.card κ)) (i : κ) :
    Multiset.count i (negativeExponentsEquivSym κ j e) = (-1 - e.val i).toNat := by
  rw [← Sym.coe_equivNatSumOfFintype_apply_apply]
  simp [negativeExponentsEquivSym]

/-- A coordinate of multiplicity `a` in a monomial has exponent `-1 - a` in the corresponding
Laurent monomial. -/
@[simp]
theorem negativeExponentsEquivSym_symm_apply_coe [DecidableEq κ] (j : ℕ) (s : Sym κ j) (i : κ) :
    ((negativeExponentsEquivSym κ j).symm s).val i = -1 - (Multiset.count i s : ℤ) := by
  simp [negativeExponentsEquivSym]

end TauCeti.SymmetricAlgebra

namespace Module.Basis

open TauCeti.SymmetricAlgebra

/-- On projective space of dimension `n + 1`, the top cohomology of `𝒪(-j - n - 2)` has rank
the number `(n + 2).multichoose j` of monomials of degree `j` in the homogeneous coordinates. -/
theorem finrank_cohomology_top_twistingSheaf_eq_multichoose
    {R M : Type u} [CommRing R] [Nontrivial R] [AddCommMonoid M] [Module R M]
    {κ : Type*} [Fintype κ] (b : Basis κ R M) (j : ℕ) {n : ℕ} (hn : Fintype.card κ = n + 2) :
    Module.finrank R (Cohomology
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-(j : ℤ) - Fintype.card κ)) (n + 1)) =
      (Fintype.card κ).multichoose j := by
  classical
  rw [b.finrank_cohomology_top_twistingSheaf _ hn, Nat.card_congr (negativeExponentsEquivSym κ j),
    Sym.natCard_sym_eq_multichoose, Nat.card_eq_fintype_card]

variable {k M : Type u} [Field k] [AddCommMonoid M] [Module k M] {κ : Type*} [Fintype κ]

local notation "𝒜" => homogeneousSubmodule k M

/-- On projective space of dimension `n + 1`, only `H⁰` and the top cohomology `H^{n+1}` of a
twisting sheaf contribute to its Euler characteristic. -/
private theorem eulerCharBelow_twistingSheaf_eq_endpoints
    (b : Basis κ k M) (m : ℤ) {n : ℕ} (hn : Fintype.card κ = n + 2) :
    eulerCharBelow k (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) (n + 2) =
      (Module.finrank k (Cohomology (Proj.twistingSheaf 𝒜 m) 0) : ℤ) +
        (-1) ^ (n + 1) * (Module.finrank k (Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) : ℤ) := by
  have hbelow (q : ℕ) (hq : q ≤ n) :
      eulerCharBelow k (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) (q + 1) =
        (Module.finrank k (Cohomology (Proj.twistingSheaf 𝒜 m) 0) : ℤ) := by
    induction q with
    | zero => simp
    | succ q ih =>
      have := b.subsingleton_cohomology_twistingSheaf_of_lt_card m (Nat.succ_pos q)
        (by rw [hn]; omega)
      rw [eulerCharBelow_succ, ih (by omega)]
      simp [Module.finrank_zero_of_subsingleton]
  rw [eulerCharBelow_succ, hbelow n le_rfl]

/-- **The Euler characteristic of the twisting sheaves on projective space.** On projective space
`Proj (Sym M)` of dimension `n + 1 ≥ 1` over a field `k`, the Euler characteristic of `𝒪(m)` is
the integer binomial coefficient `Ring.choose (m + n + 1) (n + 1)`, for every `m : ℤ`. The
cohomology vanishes in degrees above `n + 1`, so the truncation at `n + 2` is the whole Euler
characteristic. -/
theorem eulerCharBelow_twistingSheaf (b : Basis κ k M) (m : ℤ) {n : ℕ}
    (hn : Fintype.card κ = n + 2) :
    eulerCharBelow k (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) (n + 2) =
      Ring.choose (m + ((n + 1 : ℕ) : ℤ)) (n + 1) := by
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hn]; omega)
  have hcount (j : ℕ) : (n + 2).multichoose j = (j + (n + 1)).choose (n + 1) := by
    have h : n + 2 + j - 1 = j + (n + 1) := by omega
    rw [Nat.multichoose_eq, h, Nat.choose_symm_add]
  rw [eulerCharBelow_twistingSheaf_eq_endpoints b m hn]
  rcases le_or_gt 0 m with hm | hm
  · -- For `m ≥ 0` only `H⁰` contributes, and it has a basis of monomials of degree `m`.
    have := b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt (m := m) (q := n + 1)
      (by rw [hn]; omega) (Nat.succ_pos n)
    lift m to ℕ using hm
    rw [Module.finrank_zero_of_subsingleton (M := Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)),
      Nat.cast_zero, mul_zero, add_zero, finrank_cohomology_zero_twistingSheaf m b, hn, hcount,
      ← Nat.cast_add, Ring.choose_natCast]
  have := subsingleton_cohomology_zero_twistingSheaf_of_neg hm b
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, zero_add]
  by_cases hnear : -((n + 1 : ℕ) : ℤ) ≤ m
  · -- For `-n - 1 ≤ m < 0` all the cohomology vanishes, and so does the binomial coefficient.
    have := b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt (m := m) (q := n + 1)
      (by rw [hn]; omega) (Nat.succ_pos n)
    have hnonneg : 0 ≤ m + ((n + 1 : ℕ) : ℤ) := by omega
    let j := (m + ((n + 1 : ℕ) : ℤ)).toNat
    have hjcast : (j : ℤ) = m + ((n + 1 : ℕ) : ℤ) := Int.toNat_of_nonneg hnonneg
    have hjlt : j < n + 1 := by omega
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero, ← hjcast,
      Ring.choose_natCast, Nat.choose_eq_zero_of_lt hjlt, Nat.cast_zero]
  · -- For `m ≤ -n - 2` only the top cohomology contributes; write `m = -j - n - 2`.
    let j := (-m - ((n + 2 : ℕ) : ℤ)).toNat
    have hj : (j : ℤ) = -m - ((n + 2 : ℕ) : ℤ) := Int.toNat_of_nonneg (by omega)
    have htop : m = -(j : ℤ) - Fintype.card κ := by rw [hn]; omega
    have hbinom : m + ((n + 1 : ℕ) : ℤ) = -((j : ℤ) + 1) := by omega
    rw [hbinom, Ring.choose_neg, Units.smul_def, Int.coe_negOnePow_natCast, zsmul_eq_mul]
    have hadd : (j : ℤ) + 1 + ((n + 1 : ℕ) : ℤ) - 1 = ((j + (n + 1) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hadd, Ring.choose_natCast, htop, b.finrank_cohomology_top_twistingSheaf_eq_multichoose
      j hn, hn, hcount, Int.cast_id]

/-- **The Euler characteristic of the twisting sheaves on the projective plane.** On the
projective plane `Proj (Sym M)` over a field `k`, with `M` of dimension three,
`2 χ(𝒪(m)) = (m + 1)(m + 2)` for every `m : ℤ`. -/
theorem two_mul_eulerCharBelow_twistingSheaf_of_card_eq_three (b : Basis κ k M)
    (hκ : Fintype.card κ = 3) (m : ℤ) :
    2 * eulerCharBelow k (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) 3 = (m + 1) * (m + 2) := by
  rw [b.eulerCharBelow_twistingSheaf m (n := 1) hκ]
  have h := Ring.descPochhammer_eq_factorial_smul_choose (m + 2) 2
  rw [← Polynomial.eval_eq_smeval] at h
  norm_num [descPochhammer_succ_right] at h
  linear_combination -h

end Module.Basis
