/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.ModEq
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Data.ZMod.Periodic

/-!
# Quasipolynomials

Let `R` be a commutative ring and `N ≥ 1`. A function `g : ℤ → R` is a *quasipolynomial* of
*quasiperiod* `N` if there are polynomials `c r ∈ R[X]`, one for each residue class `r` modulo `N`
and called the *constituents* of `g`, with `g n = (c (n mod N)).eval n` for all `n ∈ ℤ`.
Equivalently `g` is a polynomial expression in `n` whose coefficients are periodic functions of `n`
of period `N`. For instance `n ↦ ⌊n / 2⌋` is a quasipolynomial of quasiperiod `2` over `ℚ`.

The quasiperiod is not unique, as every multiple of a quasiperiod is one. Over a domain of
characteristic zero the constituents at a given quasiperiod are unique, and the quasiperiods are
exactly the multiples of the least one. The uniqueness fails in positive characteristic: over
`ZMod 2` the function `n ↦ n` is given by the constituents `X, X` and also by `0, 1`.

## Main definitions

* `TauCeti.quasipolynomials R N`: the subalgebra of `ℤ → R` of quasipolynomials of quasiperiod `N`.
* `TauCeti.IsQuasipolynomial g`: `g` is a quasipolynomial of some nonzero quasiperiod.
* `TauCeti.quasipolynomialSubalgebra R`: the subalgebra of all quasipolynomials.
* `TauCeti.leastQuasiperiod g`: the least nonzero quasiperiod of `g`.

## Main results

* `TauCeti.mem_quasipolynomials_iff_exists_periodic_coeff`: the form `g n = ∑ j ≤ e, a j n * n ^ j`
  with periodic coefficients `a j`.
* `TauCeti.quasipolynomials_mono`: if `N ∣ M`, then `N` being a quasiperiod implies that `M` is one.
* `TauCeti.comp_mul_add_mem_quasipolynomials`: if `g` has quasiperiod `N` and `N ∣ k * M`, then
  `n ↦ g (k * n + m)` has quasiperiod `M`.
* `TauCeti.quasipolynomials.constituent_unique`: uniqueness of the constituents, over a domain of
  characteristic zero.
* `TauCeti.IsQuasipolynomial.eq_of_eventually_eq`: over a domain of characteristic zero, two
  quasipolynomials that agree at all large natural numbers are equal.
* `TauCeti.mem_quasipolynomials_iff_leastQuasiperiod_dvd`: over a domain of
  characteristic zero, the quasiperiods are the multiples of the least one.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition (2012), Section 4.4.
* C. Defant / Axiom Math, *Enumerative Combinatorics in Lean 4*,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0),
  `EnumerativeCombinatorics/RationalSeries/Quasipolynomial.lean`. The form with periodic
  coefficients, the case of quasiperiod `1`, the multiples of a quasiperiod and the uniqueness of
  the constituents are adapted from `isQuasipolynomial_iff_exists_periodic_coeffs`,
  `isQuasipolynomial_one_iff`, `IsQuasipolynomial.mul_quasiperiod` and
  `constituents_eq_of_forall_eval_mod_eq` there, which treat functions on `ℕ`. That a
  quasipolynomial on `ℤ` is determined by its values on `ℕ` is the uniqueness in
  `IsQuasipolynomial.existsUnique_isQuasipolynomialInt` there.
-/

public section

open Filter Function Polynomial

namespace TauCeti

section CommRing

variable {R : Type*} [CommRing R]

variable (R) in
/-- The quasipolynomials of quasiperiod `N` over `R`: the functions `g : ℤ → R` with
`g n = (c n).eval n` for some constituents `c : ZMod N → R[X]`, where the index `n` of `c` is taken
modulo `N`. They form a subalgebra of `ℤ → R`. For `N = 0` this is every function
(`TauCeti.quasipolynomials_zero`), so
`TauCeti.IsQuasipolynomial` and `TauCeti.leastQuasiperiod` only consider `N ≠ 0`. -/
def quasipolynomials (N : ℕ) : Subalgebra R (ℤ → R) where
  carrier := {g | ∃ c : ZMod N → R[X], ∀ n : ℤ, g n = (c n).eval (n : R)}
  mul_mem' := by
    rintro f g ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c * d, fun n ↦ by simp [hc n, hd n]⟩
  add_mem' := by
    rintro f g ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, fun n ↦ by simp [hc n, hd n]⟩
  algebraMap_mem' r := ⟨fun _ ↦ C r, fun n ↦ by simp⟩

variable {f g : ℤ → R} {N M : ℕ}

/-- `g` is a quasipolynomial of quasiperiod `N` if and only if it has constituents indexed by
`ZMod N`. -/
theorem mem_quasipolynomials_iff :
    g ∈ quasipolynomials R N ↔ ∃ c : ZMod N → R[X], ∀ n : ℤ, g n = (c n).eval (n : R) :=
  Iff.rfl

/-- `g` is a quasipolynomial of quasiperiod `N` if and only if `g n = (p n).eval n` for a family of
polynomials `p` indexed by `ℤ` that is periodic of period `N`. -/
theorem mem_quasipolynomials_iff_exists_periodic :
    g ∈ quasipolynomials R N ↔
      ∃ p : ℤ → R[X], Periodic p N ∧ ∀ n : ℤ, g n = (p n).eval (n : R) := by
  rw [mem_quasipolynomials_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun n ↦ c n, periodic_natCast_iff_exists_zmod.2 ⟨c, fun _ ↦ rfl⟩, hc⟩
  · rintro ⟨p, hp, hg⟩
    obtain ⟨c, hc⟩ := periodic_natCast_iff_exists_zmod.1 hp
    exact ⟨c, fun n ↦ by rw [hg, hc]⟩

/-- Every function on `ℤ` has constituents indexed by `ZMod 0 = ℤ`. -/
@[simp]
theorem quasipolynomials_zero : quasipolynomials R 0 = ⊤ :=
  eq_top_iff.2 fun g _ ↦ mem_quasipolynomials_iff_exists_periodic.2
    ⟨fun n ↦ C (g n), by simp, fun n ↦ by simp⟩

/-- The quasipolynomials of quasiperiod `1` are the polynomial functions on `ℤ`. -/
@[simp]
theorem mem_quasipolynomials_one_iff :
    g ∈ quasipolynomials R 1 ↔ ∃ p : R[X], ∀ n : ℤ, g n = p.eval (n : R) := by
  rw [mem_quasipolynomials_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, fun n ↦ by rw [hc, Subsingleton.elim (n : ZMod 1) 0]⟩,
    fun ⟨p, hp⟩ ↦ ⟨fun _ ↦ p, hp⟩⟩

/-- A multiple of a quasiperiod is a quasiperiod. -/
@[gcongr]
theorem quasipolynomials_mono (h : N ∣ M) : quasipolynomials R N ≤ quasipolynomials R M := by
  intro g hg
  obtain ⟨c, hc⟩ := mem_quasipolynomials_iff.1 hg
  exact mem_quasipolynomials_iff.2 ⟨c ∘ ZMod.castHom h _, fun n ↦ by simp [hc]⟩

/-- The sum of quasipolynomials of quasiperiods `N` and `M` has quasiperiod `lcm N M`. -/
theorem add_mem_quasipolynomials_lcm (hf : f ∈ quasipolynomials R N)
    (hg : g ∈ quasipolynomials R M) : f + g ∈ quasipolynomials R (N.lcm M) :=
  add_mem (quasipolynomials_mono (Nat.dvd_lcm_left N M) hf)
    (quasipolynomials_mono (Nat.dvd_lcm_right N M) hg)

/-- The product of quasipolynomials of quasiperiods `N` and `M` has quasiperiod `lcm N M`. -/
theorem mul_mem_quasipolynomials_lcm (hf : f ∈ quasipolynomials R N)
    (hg : g ∈ quasipolynomials R M) : f * g ∈ quasipolynomials R (N.lcm M) :=
  mul_mem (quasipolynomials_mono (Nat.dvd_lcm_left N M) hf)
    (quasipolynomials_mono (Nat.dvd_lcm_right N M) hg)

/-- A polynomial function on `ℤ` is a quasipolynomial of every quasiperiod. -/
theorem _root_.Polynomial.eval_intCast_mem_quasipolynomials (p : R[X]) (N : ℕ) :
    (fun n : ℤ ↦ p.eval (n : R)) ∈ quasipolynomials R N :=
  mem_quasipolynomials_iff.2 ⟨fun _ ↦ p, fun _ ↦ rfl⟩

/-- A function on `ℤ` of period `N` is a quasipolynomial of quasiperiod `N`. -/
theorem _root_.Function.Periodic.mem_quasipolynomials (h : Periodic g (N : ℤ)) :
    g ∈ quasipolynomials R N :=
  mem_quasipolynomials_iff_exists_periodic.2 ⟨fun n ↦ C (g n), h.comp C, fun n ↦ by simp⟩

/-- `g` is a quasipolynomial of quasiperiod `N` if and only if it is a polynomial expression
`g n = ∑ j ≤ e, a j n * n ^ j` whose coefficients `a j : ℤ → R` are periodic of period `N`. -/
theorem mem_quasipolynomials_iff_exists_periodic_coeff :
    g ∈ quasipolynomials R N ↔ ∃ (e : ℕ) (a : ℕ → ℤ → R), (∀ j, Periodic (a j) N) ∧
      ∀ n : ℤ, g n = ∑ j ∈ Finset.range (e + 1), a j n * (n : R) ^ j := by
  constructor
  · intro hg
    rcases eq_or_ne N 0 with rfl | hN
    · exact ⟨0, fun _ ↦ g, by simp, by simp⟩
    have : NeZero N := ⟨hN⟩
    obtain ⟨c, hc⟩ := mem_quasipolynomials_iff.1 hg
    refine ⟨Finset.univ.sup fun r ↦ (c r).natDegree, fun j n ↦ (c n).coeff j,
      fun j n ↦ by simp, fun n ↦ ?_⟩
    rw [hc, eval_eq_sum_range' (Nat.lt_succ_of_le
      (Finset.le_sup (f := fun r ↦ (c r).natDegree) (Finset.mem_univ (n : ZMod N))))]
  · rintro ⟨e, a, ha, hg⟩
    have hsum : g = ∑ j ∈ Finset.range (e + 1), a j * (fun n : ℤ ↦ (n : R)) ^ j :=
      funext fun n ↦ by simp [hg]
    have hX : (fun n : ℤ ↦ (n : R)) ∈ quasipolynomials R N := by
      simpa using (X : R[X]).eval_intCast_mem_quasipolynomials N
    exact hsum ▸ sum_mem fun j _ ↦ mul_mem (ha j).mem_quasipolynomials (pow_mem hX j)

/-- If `g` has quasiperiod `N` and `N ∣ k * M`, then `n ↦ g (k * n + m)` has quasiperiod `M`. For
instance `n ↦ g (N * n + m)` is a polynomial function. -/
theorem comp_mul_add_mem_quasipolynomials (hg : g ∈ quasipolynomials R N) {k : ℤ}
    (h : (N : ℤ) ∣ k * M) (m : ℤ) : (fun n ↦ g (k * n + m)) ∈ quasipolynomials R M := by
  obtain ⟨p, hp, hg⟩ := mem_quasipolynomials_iff_exists_periodic.1 hg
  obtain ⟨j, hj⟩ := h
  refine mem_quasipolynomials_iff_exists_periodic.2
    ⟨fun n ↦ (p (k * n + m)).comp (C (k : R) * X + C (m : R)), fun n ↦ ?_, fun n ↦ by simp [hg]⟩
  have h : k * (n + M) + m = k * n + m + j • (N : ℤ) := by
    rw [smul_eq_mul]
    linear_combination hj
  simp only [h, hp.zsmul j _]

/-- A translate of a quasipolynomial of quasiperiod `N` has quasiperiod `N`. -/
theorem comp_add_const_mem_quasipolynomials (hg : g ∈ quasipolynomials R N) (k : ℤ) :
    (fun n ↦ g (n + k)) ∈ quasipolynomials R N := by
  simpa using comp_mul_add_mem_quasipolynomials hg (dvd_mul_left _ 1) k

/-- If `g` has quasiperiod `N`, so does `n ↦ g (k * n)`. -/
theorem comp_const_mul_mem_quasipolynomials (hg : g ∈ quasipolynomials R N) (k : ℤ) :
    (fun n ↦ g (k * n)) ∈ quasipolynomials R N := by
  simpa using comp_mul_add_mem_quasipolynomials hg (dvd_mul_left _ k) 0

/-- If `g` has quasiperiod `N`, so does `n ↦ g (-n)`. -/
theorem comp_neg_mem_quasipolynomials (hg : g ∈ quasipolynomials R N) :
    (fun n ↦ g (-n)) ∈ quasipolynomials R N := by
  simpa using comp_const_mul_mem_quasipolynomials hg (-1)

/-- The image of a quasipolynomial of quasiperiod `N` under a ring homomorphism has quasiperiod
`N`. -/
theorem map_mem_quasipolynomials {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (hg : g ∈ quasipolynomials R N) : (fun n ↦ f (g n)) ∈ quasipolynomials S N := by
  obtain ⟨c, hc⟩ := mem_quasipolynomials_iff.1 hg
  refine mem_quasipolynomials_iff.2 ⟨fun r ↦ (c r).map (f : R →+* S), fun n ↦ ?_⟩
  rw [eval_intCast_map, hc, RingHom.coe_coe]

/-! ### Quasipolynomials of unspecified quasiperiod -/

/-- A function on `ℤ` is a quasipolynomial if it has some nonzero quasiperiod. -/
def IsQuasipolynomial (g : ℤ → R) : Prop :=
  ∃ N ≠ 0, g ∈ quasipolynomials R N

/-- `g` is a quasipolynomial if and only if it has some nonzero quasiperiod. -/
theorem isQuasipolynomial_iff : IsQuasipolynomial g ↔ ∃ N ≠ 0, g ∈ quasipolynomials R N :=
  Iff.rfl

/-- A polynomial function on `ℤ` is a quasipolynomial. -/
theorem _root_.Polynomial.isQuasipolynomial_eval_intCast (p : R[X]) :
    IsQuasipolynomial fun n : ℤ ↦ p.eval (n : R) :=
  ⟨1, one_ne_zero, p.eval_intCast_mem_quasipolynomials 1⟩

/-- A function on `ℤ` with a nonzero period is a quasipolynomial. -/
theorem _root_.Function.Periodic.isQuasipolynomial (h : Periodic g (N : ℤ)) (hN : N ≠ 0) :
    IsQuasipolynomial g :=
  ⟨N, hN, h.mem_quasipolynomials⟩

/-- The sum of two quasipolynomials is a quasipolynomial. -/
theorem IsQuasipolynomial.add (hf : IsQuasipolynomial f) (hg : IsQuasipolynomial g) :
    IsQuasipolynomial (f + g) :=
  let ⟨_, hN, hf⟩ := hf
  let ⟨_, hM, hg⟩ := hg
  ⟨_, Nat.lcm_ne_zero hN hM, add_mem_quasipolynomials_lcm hf hg⟩

/-- The product of two quasipolynomials is a quasipolynomial. -/
theorem IsQuasipolynomial.mul (hf : IsQuasipolynomial f) (hg : IsQuasipolynomial g) :
    IsQuasipolynomial (f * g) :=
  let ⟨_, hN, hf⟩ := hf
  let ⟨_, hM, hg⟩ := hg
  ⟨_, Nat.lcm_ne_zero hN hM, mul_mem_quasipolynomials_lcm hf hg⟩

variable (R) in
/-- The functions that are quasipolynomials of some nonzero quasiperiod, as a subalgebra of
`ℤ → R`. -/
def quasipolynomialSubalgebra : Subalgebra R (ℤ → R) where
  carrier := {g | IsQuasipolynomial g}
  mul_mem' := IsQuasipolynomial.mul
  add_mem' := IsQuasipolynomial.add
  algebraMap_mem' r := ⟨1, one_ne_zero, algebraMap_mem _ r⟩

/-- Membership in `TauCeti.quasipolynomialSubalgebra` is being a quasipolynomial. -/
@[simp]
theorem mem_quasipolynomialSubalgebra : g ∈ quasipolynomialSubalgebra R ↔ IsQuasipolynomial g :=
  Iff.rfl

/-- The negative of a quasipolynomial is a quasipolynomial. -/
theorem IsQuasipolynomial.neg (hg : IsQuasipolynomial g) : IsQuasipolynomial (-g) :=
  mem_quasipolynomialSubalgebra.1 (neg_mem (mem_quasipolynomialSubalgebra.2 hg))

/-- The difference of two quasipolynomials is a quasipolynomial. -/
theorem IsQuasipolynomial.sub (hf : IsQuasipolynomial f) (hg : IsQuasipolynomial g) :
    IsQuasipolynomial (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- The quasipolynomials of a nonzero quasiperiod are quasipolynomials. -/
theorem quasipolynomials_le_quasipolynomialSubalgebra (hN : N ≠ 0) :
    quasipolynomials R N ≤ quasipolynomialSubalgebra R :=
  fun _ hg ↦ ⟨N, hN, hg⟩

/-- An affine substitution in the argument of a quasipolynomial gives a quasipolynomial. -/
theorem IsQuasipolynomial.comp_mul_add (hg : IsQuasipolynomial g) (k m : ℤ) :
    IsQuasipolynomial fun n ↦ g (k * n + m) :=
  let ⟨N, hN, h⟩ := hg
  ⟨N, hN, comp_mul_add_mem_quasipolynomials h (dvd_mul_left _ k) m⟩

/-- A translate of a quasipolynomial is a quasipolynomial. -/
theorem IsQuasipolynomial.comp_add_const (hg : IsQuasipolynomial g) (k : ℤ) :
    IsQuasipolynomial fun n ↦ g (n + k) := by
  simpa using hg.comp_mul_add 1 k

/-- If `g` is a quasipolynomial, so is `n ↦ g (k * n)`. -/
theorem IsQuasipolynomial.comp_const_mul (hg : IsQuasipolynomial g) (k : ℤ) :
    IsQuasipolynomial fun n ↦ g (k * n) := by
  simpa using hg.comp_mul_add k 0

/-- If `g` is a quasipolynomial, so is `n ↦ g (-n)`. -/
theorem IsQuasipolynomial.comp_neg (hg : IsQuasipolynomial g) :
    IsQuasipolynomial fun n ↦ g (-n) := by
  simpa using hg.comp_const_mul (-1)

/-- The image of a quasipolynomial under a ring homomorphism is a quasipolynomial. -/
theorem IsQuasipolynomial.map {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (hg : IsQuasipolynomial g) (f : F) : IsQuasipolynomial fun n ↦ f (g n) :=
  let ⟨N, hN, h⟩ := hg
  ⟨N, hN, map_mem_quasipolynomials f h⟩

/-- The least nonzero quasiperiod of a quasipolynomial `g`. It is `0` if `g` is not a
quasipolynomial. -/
noncomputable def leastQuasiperiod (g : ℤ → R) : ℕ :=
  sInf {N | N ≠ 0 ∧ g ∈ quasipolynomials R N}

/-- The least quasiperiod of `g` is `0` if and only if `g` is not a quasipolynomial. -/
@[simp]
theorem leastQuasiperiod_eq_zero_iff : leastQuasiperiod g = 0 ↔ ¬ IsQuasipolynomial g := by
  rw [leastQuasiperiod, Nat.sInf_eq_zero, or_iff_right (by simp),
    Set.eq_empty_iff_forall_notMem, isQuasipolynomial_iff]
  simp only [Set.mem_ofPred_eq, not_exists]

/-- The least quasiperiod is at most every nonzero quasiperiod. -/
theorem leastQuasiperiod_le (hN : N ≠ 0) (hg : g ∈ quasipolynomials R N) :
    leastQuasiperiod g ≤ N :=
  Nat.sInf_le ⟨hN, hg⟩

/-- The least quasiperiod of `g` is a quasiperiod. If `g` is not a quasipolynomial this is the
quasiperiod `0` of every function. -/
theorem mem_quasipolynomials_leastQuasiperiod (g : ℤ → R) :
    g ∈ quasipolynomials R (leastQuasiperiod g) := by
  by_cases hg : IsQuasipolynomial g
  · exact (Nat.sInf_mem (s := {N | N ≠ 0 ∧ g ∈ quasipolynomials R N}) hg).2
  · simp [leastQuasiperiod_eq_zero_iff.2 hg]

/-- The least quasiperiod of `g` is `1` if and only if `g` is a polynomial function. -/
theorem leastQuasiperiod_eq_one_iff :
    leastQuasiperiod g = 1 ↔ ∃ p : R[X], ∀ n : ℤ, g n = p.eval (n : R) := by
  rw [← mem_quasipolynomials_one_iff]
  refine ⟨fun h ↦ h ▸ mem_quasipolynomials_leastQuasiperiod g, fun h ↦
    le_antisymm (leastQuasiperiod_le one_ne_zero h) (Nat.one_le_iff_ne_zero.2 ?_)⟩
  simpa using ⟨1, one_ne_zero, h⟩

/-- The least quasiperiod of the zero function is `1`. -/
@[simp]
theorem leastQuasiperiod_zero : leastQuasiperiod (0 : ℤ → R) = 1 :=
  leastQuasiperiod_eq_one_iff.2 ⟨0, by simp⟩

end CommRing

/-! ### Uniqueness of the constituents -/

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {f g : ℤ → R} {N M : ℕ}

/-- Over a domain of characteristic zero, if two quasipolynomials, possibly of different
quasiperiods, agree at all large natural numbers, then their constituents at the residue classes of
every integer `n` are equal. -/
theorem quasipolynomials.constituent_apply_eq_of_eventually [NeZero N] [NeZero M]
    {c : ZMod N → R[X]} {d : ZMod M → R[X]}
    (h : ∀ᶠ n : ℕ in atTop, (c n).eval (n : R) = (d n).eval (n : R)) (n : ℤ) : c n = d n := by
  have hL : N.lcm M ≠ 0 := Nat.lcm_ne_zero (NeZero.ne N) (NeZero.ne M)
  have : NeZero (N.lcm M) := ⟨hL⟩
  obtain ⟨m, hm⟩ := ZMod.natCast_zmod_surjective (n : ZMod (N.lcm M))
  by_contra hne
  -- some large `k` in the class of `n` modulo `lcm N M` is not a root of `c n - d n`
  obtain ⟨k, hk, hcd, hroot⟩ := ((Nat.frequently_modEq hL m).and_eventually
    (h.and (eventually_atTop_not_isRoot_natCast (sub_ne_zero.2 hne)))).exists
  have hkn : (k : ZMod (N.lcm M)) = n := ((ZMod.natCast_eq_natCast_iff _ _ _).2 hk).trans hm
  have hN : (k : ZMod N) = n := by
    simpa using congrArg (ZMod.castHom (Nat.dvd_lcm_left N M) (ZMod N)) hkn
  have hM : (k : ZMod M) = n := by
    simpa using congrArg (ZMod.castHom (Nat.dvd_lcm_right N M) (ZMod M)) hkn
  exact hroot (by simpa [hN, hM, sub_eq_zero] using hcd)

/-- Over a domain of characteristic zero, constituents at the same quasiperiod whose values agree at
all large natural numbers are equal. -/
theorem quasipolynomials.constituent_unique_of_eventually [NeZero N] {c d : ZMod N → R[X]}
    (h : ∀ᶠ n : ℕ in atTop, (c n).eval (n : R) = (d n).eval (n : R)) : c = d :=
  funext <| ZMod.intCast_surjective.forall.2 <|
    quasipolynomials.constituent_apply_eq_of_eventually h

/-- Over a domain of characteristic zero, the constituents of a quasipolynomial of a given
quasiperiod are unique. -/
theorem quasipolynomials.constituent_unique [NeZero N] {c d : ZMod N → R[X]}
    (h : ∀ n : ℤ, (c n).eval (n : R) = (d n).eval (n : R)) : c = d :=
  quasipolynomials.constituent_unique_of_eventually (.of_forall fun n ↦ by simpa using h n)

/-- Over a domain of characteristic zero, two quasipolynomials that agree at all large natural
numbers are equal. In particular a quasipolynomial is determined by its restriction to `ℕ`. -/
theorem IsQuasipolynomial.eq_of_eventually_eq (hf : IsQuasipolynomial f)
    (hg : IsQuasipolynomial g) (h : ∀ᶠ n : ℕ in atTop, f n = g n) : f = g := by
  obtain ⟨N, hN, hf⟩ := hf
  obtain ⟨M, hM, hg⟩ := hg
  have : NeZero N := ⟨hN⟩
  have : NeZero M := ⟨hM⟩
  obtain ⟨c, hc⟩ := mem_quasipolynomials_iff.1 hf
  obtain ⟨d, hd⟩ := mem_quasipolynomials_iff.1 hg
  have hcd := quasipolynomials.constituent_apply_eq_of_eventually (c := c) (d := d)
    (h.mono fun n hn ↦ by simpa [hc, hd] using hn)
  exact funext fun n ↦ by rw [hc, hd, hcd]

/-- Over a domain of characteristic zero, the greatest common divisor of two quasiperiods is a
quasiperiod. -/
theorem mem_quasipolynomials_gcd (hN : g ∈ quasipolynomials R N) (hM : g ∈ quasipolynomials R M) :
    g ∈ quasipolynomials R (N.gcd M) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simpa using hM
  rcases eq_or_ne M 0 with rfl | hM0
  · simpa using hN
  have : NeZero N := ⟨hN0⟩
  have : NeZero M := ⟨hM0⟩
  obtain ⟨c, hc⟩ := mem_quasipolynomials_iff.1 hN
  obtain ⟨d, hd⟩ := mem_quasipolynomials_iff.1 hM
  -- the constituents at both quasiperiods agree, so `n ↦ c n` has the periods `N` and `M`
  have hcd := quasipolynomials.constituent_apply_eq_of_eventually (c := c) (d := d)
    (.of_forall fun n ↦ by simpa [hc] using hd n)
  have hpN : Periodic (fun n : ℤ ↦ c n) N := periodic_natCast_iff_exists_zmod.2 ⟨c, fun _ ↦ rfl⟩
  have hpM : Periodic (fun n : ℤ ↦ c n) M := periodic_natCast_iff_exists_zmod.2 ⟨d, hcd⟩
  refine mem_quasipolynomials_iff_exists_periodic.2 ⟨fun n ↦ c n, ?_, hc⟩
  simpa [Nat.gcd_eq_gcd_ab, mul_comm] using hpN.int_mul_add_int_mul hpM (N.gcdA M) (N.gcdB M)

/-- Over a domain of characteristic zero, the quasiperiods of a function are the multiples of its
least quasiperiod. If the function is not a quasipolynomial, then both conditions hold only for
`N = 0`. -/
theorem mem_quasipolynomials_iff_leastQuasiperiod_dvd :
    g ∈ quasipolynomials R N ↔ leastQuasiperiod g ∣ N := by
  have hL := mem_quasipolynomials_leastQuasiperiod g
  refine ⟨fun hN ↦ ?_, fun h ↦ quasipolynomials_mono h hL⟩
  rcases eq_or_ne N 0 with rfl | hN0
  · exact dvd_zero _
  have h0 : leastQuasiperiod g ≠ 0 := by simpa using ⟨N, hN0, hN⟩
  exact Nat.gcd_eq_left_iff_dvd.1 (le_antisymm (Nat.gcd_le_left _ (Nat.pos_of_ne_zero h0))
    (leastQuasiperiod_le (Nat.gcd_ne_zero_left h0) (mem_quasipolynomials_gcd hL hN)))

end Domain

end TauCeti
