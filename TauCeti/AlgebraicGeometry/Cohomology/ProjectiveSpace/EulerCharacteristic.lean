/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Binomial
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Length
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
public import TauCeti.AlgebraicGeometry.LineBundle.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TopDual
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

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

* `Module.Basis.eulerCharBelow_twistingSheaf`: `χ(ℙ^{n+1}, 𝒪(m)) = Ring.choose (m + n + 1) (n + 1)`.
* `Module.Basis.eulerCharBelow_twistingSheaf_of_le`: the same value for every truncation degree
  above the dimension.
* `Module.Basis.lengthEulerChar_twistingSheaf_natCast`: `χ(ℙⁿ, 𝒪(m)) = binom(m + n, n)` for
  `m ≥ 0`, including `n = 0`.
* `Module.Basis.two_mul_eulerCharBelow_twistingSheaf_of_card_eq_three`:
  `2 χ(ℙ², 𝒪(m)) = (m + 1)(m + 2)`.
* `TauCeti.SymmetricAlgebra.two_mul_eulerCharBelow_zpow_twistingSheaf_one`: the same formula
  for the `m`-th power `hᵐ` of the hyperplane class `h = [𝒪(1)]` in the group of line-bundle
  classes.

## References

* R. Hartshorne, *Algebraic Geometry*, Theorem III.5.1 and Exercise III.5.2.
* [The Stacks Project, Lemma 30.8.1, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT).
* Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/AlgebraicGeometry/Cohomology/ProjectiveSpace/EulerCharacteristic.lean`
  (`Module.Basis.eulerCharBelow_twistingSheaf` and
  `QPainleve.eulerCharBelow_twistingSheaf_projectivePlane`).
-/

public section

open AlgebraicGeometry Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace Module.Basis

open TauCeti.SymmetricAlgebra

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

/-- The cohomology of projective space of dimension `n + 1` vanishes above degree `n + 1`, so
truncating the Euler characteristic of a twisting sheaf at any `q ≥ n + 2` still gives
`Ring.choose (m + n + 1) (n + 1)`. -/
theorem eulerCharBelow_twistingSheaf_of_le (b : Basis κ k M) (m : ℤ) {n q : ℕ}
    (hn : Fintype.card κ = n + 2) (hq : n + 2 ≤ q) :
    eulerCharBelow k (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) q =
      Ring.choose (m + ((n + 1 : ℕ) : ℤ)) (n + 1) := by
  induction q, hq using Nat.le_induction with
  | base => exact b.eulerCharBelow_twistingSheaf m hn
  | succ q hq ih =>
    have := b.subsingleton_cohomology_proj_of_card_le (Proj.twistingSheaf 𝒜 m) q (by omega)
    rw [eulerCharBelow_succ, ih, Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero,
      add_zero]

/-- **The Euler characteristic of the nonnegative twists on projective space.** On projective
space `Proj (Sym M)` of dimension `n` over a field `k`, the Euler characteristic of `𝒪(m)` for
`m ≥ 0` is `binom(m + n, n)`, the number of monomials of degree `m` in `n + 1` variables: only `H⁰`
contributes. Unlike `Module.Basis.eulerCharBelow_twistingSheaf`, this includes the point `ℙ⁰`. -/
theorem lengthEulerChar_twistingSheaf_natCast (b : Basis κ k M) (m : ℕ) {n : ℕ}
    (hn : Fintype.card κ = n + 1) :
    lengthEulerChar k (Proj.twistingSheaf 𝒜 m) = (m + n).choose n := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  rw [lengthEulerChar_eq_eulerCharBelow k _ (n := 1) fun i hi ↦
    b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt (by rw [hn]; omega) hi]
  simp only [eulerCharBelow_succ, eulerCharBelow_zero, pow_zero, one_mul, zero_add]
  rw [finrank_cohomology_zero_twistingSheaf m b, hn, Nat.multichoose_eq,
    show n + 1 + m - 1 = m + n by omega, Nat.choose_symm_add]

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

namespace TauCeti.SymmetricAlgebra

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

local notation "𝒮" => homogeneousSubmodule k V

/-- On the projective plane, twice the Euler characteristic of the `m`-th power of the
hyperplane class is `(m + 1)(m + 2)`. -/
theorem two_mul_eulerCharBelow_zpow_twistingSheaf_one (hV : Module.finrank k V = 3)
    (m : ℤ) :
    2 * TauCeti.AlgebraicGeometry.LineBundleClass.eulerCharBelow k
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩ ^ m) 3 =
      (m + 1) * (m + 2) := by
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  rw [← lineBundleClass_twistingSheaf_eq_zpow k V,
    TauCeti.AlgebraicGeometry.LineBundleClass.eulerCharBelow_mk]
  exact (Module.finBasisOfFinrankEq k V hV).two_mul_eulerCharBelow_twistingSheaf_of_card_eq_three
    (Fintype.card_fin 3) m

end TauCeti.SymmetricAlgebra
