/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.Order.Lattice.Nat
public import TauCeti.Algebra.Polynomial.Quasipolynomial.ForwardDiff
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Data.ZMod.Periodic

/-!
# The degree of a quasipolynomial

The degree of a quasipolynomial `g : ℤ → R` is the largest degree of its constituents, and `⊥` for
`g = 0`. If `R` has additive torsion, then `g` can have several families of constituents, even at
the same quasiperiod, and the degree is the least bound that one of them achieves. If `R` has no
additive torsion, for instance if `R` is a `ℚ`-algebra or a domain of characteristic zero, then
every family of constituents, at every nonzero quasiperiod, gives the same value.

The degree measures the growth of counting functions: for `n ≥ 0`, the number of lattice points in
the `n`-th dilate of a nonempty rational polytope is the value at `n` of a quasipolynomial, and the
degree of this quasipolynomial is the dimension of the polytope.

## Main definitions

* `TauCeti.quasipolynomialDegree g`: the degree of a quasipolynomial `g`, in `WithBot ℕ`.

## Main results

* `TauCeti.IsQuasipolynomial.quasipolynomialDegree_le_iff`: the degree is at most `d` if and only if
  `g` has constituents of degree at most `d` at some nonzero quasiperiod.
* `TauCeti.quasipolynomialDegree_eq_bot_iff`: the degree is `⊥` only for the zero function.
* `TauCeti.IsQuasipolynomial.quasipolynomialDegree_le_zero_iff`: the degree is at most `0` exactly
  for the periodic functions.
* `TauCeti.IsQuasipolynomial.quasipolynomialDegree_add_le`,
  `TauCeti.IsQuasipolynomial.quasipolynomialDegree_mul_le`: the degrees of sums and products.
* `TauCeti.quasipolynomialDegree_eq_sup`: over a ring without additive torsion, the degree is the
  largest degree of the constituents, for every choice of constituents at every nonzero quasiperiod.
* `TauCeti.quasipolynomialDegree_eq_max`: over such a ring, the degree of
  `n ↦ ∑ j ∈ s, a j n * n ^ j`, with periodic coefficients `a j`, is the largest `j ∈ s` with
  `a j ≠ 0`, or `⊥` if there is none.
* `TauCeti.quasipolynomialDegree_lt_iff_fwdDiff`: over such a ring, a function of nonzero
  quasiperiod `N` has degree less than `k` if and only if `Δ_[N]^[k]` annihilates it.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition (2012), Section 4.4.
* M. Beck and S. Robins, *Computing the Continuous Discretely*, Theorem 3.23, for the lattice points
  in dilates of a rational polytope.
-/

public section

open Function Polynomial
open scoped fwdDiff

namespace TauCeti

section CommRing

variable {R : Type*} [CommRing R] {f g : ℤ → R} {N : ℕ}

/-- The degree of a quasipolynomial `g : ℤ → R`: the least `d` such that `g` has constituents of
degree at most `d` at some nonzero quasiperiod. It is `⊥` if `g = 0`, and it is `0` if `g` is not a
quasipolynomial. Over a ring without additive torsion it is the largest degree of the constituents
of `g` at any nonzero quasiperiod (`TauCeti.quasipolynomialDegree_eq_sup`). -/
noncomputable def quasipolynomialDegree (g : ℤ → R) : WithBot ℕ :=
  sInf {d | ∃ N ≠ 0, ∃ c : ZMod N → R[X],
    (∀ a, (c a).degree ≤ d) ∧ ∀ n : ℤ, g n = (c n).eval (n : R)}

/-- The defining formula for `TauCeti.quasipolynomialDegree`. -/
theorem quasipolynomialDegree_def (g : ℤ → R) :
    quasipolynomialDegree g = sInf {d | ∃ N ≠ 0, ∃ c : ZMod N → R[X],
      (∀ a, (c a).degree ≤ d) ∧ ∀ n : ℤ, g n = (c n).eval (n : R)} :=
  (rfl)

/-- If `g` has constituents of degree at most `d` at a nonzero quasiperiod, then its degree is at
most `d`. -/
theorem quasipolynomialDegree_le (hN : N ≠ 0) {c : ZMod N → R[X]}
    (hg : ∀ n : ℤ, g n = (c n).eval (n : R)) {d : WithBot ℕ} (hc : ∀ a, (c a).degree ≤ d) :
    quasipolynomialDegree g ≤ d :=
  csInf_le (OrderBot.bddBelow _) ⟨N, hN, c, hc, hg⟩

/-- A quasipolynomial has constituents, at some nonzero quasiperiod, whose degrees are at most its
degree. -/
theorem IsQuasipolynomial.exists_degree_constituent_le (hg : IsQuasipolynomial g) :
    ∃ N ≠ 0, ∃ c : ZMod N → R[X], (∀ a, (c a).degree ≤ quasipolynomialDegree g) ∧
      ∀ n : ℤ, g n = (c n).eval (n : R) := by
  refine csInf_mem (s := {d | ∃ N ≠ 0, ∃ c : ZMod N → R[X],
    (∀ a, (c a).degree ≤ d) ∧ ∀ n : ℤ, g n = (c n).eval (n : R)}) ?_
  obtain ⟨N, hN, hg⟩ := isQuasipolynomial_iff.1 hg
  have : NeZero N := ⟨hN⟩
  obtain ⟨c, hc⟩ := mem_quasipolynomials_iff.1 hg
  exact ⟨Finset.univ.sup fun a ↦ (c a).degree, N, hN, c,
    fun a ↦ Finset.le_sup (f := fun a ↦ (c a).degree) (Finset.mem_univ a), hc⟩

/-- The degree of a quasipolynomial is at most `d` if and only if it has constituents of degree at
most `d` at some nonzero quasiperiod. -/
theorem IsQuasipolynomial.quasipolynomialDegree_le_iff (hg : IsQuasipolynomial g)
    {d : WithBot ℕ} : quasipolynomialDegree g ≤ d ↔ ∃ N ≠ 0, ∃ c : ZMod N → R[X],
      (∀ a, (c a).degree ≤ d) ∧ ∀ n : ℤ, g n = (c n).eval (n : R) := by
  refine ⟨fun h ↦ ?_, fun ⟨N, hN, c, hc, hgc⟩ ↦ quasipolynomialDegree_le hN hgc hc⟩
  obtain ⟨N, hN, c, hc, hgc⟩ := hg.exists_degree_constituent_le
  exact ⟨N, hN, c, fun a ↦ (hc a).trans h, hgc⟩

/-- The degree of a function that is not a quasipolynomial is `0`. -/
theorem quasipolynomialDegree_of_not_isQuasipolynomial (hg : ¬ IsQuasipolynomial g) :
    quasipolynomialDegree g = 0 := by
  have h : {d : WithBot ℕ | ∃ N ≠ 0, ∃ c : ZMod N → R[X],
      (∀ a, (c a).degree ≤ d) ∧ ∀ n : ℤ, g n = (c n).eval (n : R)} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun d ⟨N, hN, c, _, hgc⟩ ↦
      hg <| isQuasipolynomial_iff.2 ⟨N, hN, mem_quasipolynomials_iff.2 ⟨c, hgc⟩⟩
  rw [quasipolynomialDegree_def, h, WithBot.sInf_eq (by simp) (by simp)]
  simp

/-- The degree of the zero function is `⊥`. -/
@[simp]
theorem quasipolynomialDegree_zero : quasipolynomialDegree (0 : ℤ → R) = ⊥ :=
  le_bot_iff.1 <| quasipolynomialDegree_le one_ne_zero (c := 0) (by simp) (by simp)

/-- The degree of a function is `⊥` if and only if the function is zero. -/
@[simp]
theorem quasipolynomialDegree_eq_bot_iff : quasipolynomialDegree g = ⊥ ↔ g = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ quasipolynomialDegree_zero⟩
  have hg : IsQuasipolynomial g := by
    by_contra hg
    simp [quasipolynomialDegree_of_not_isQuasipolynomial hg] at h
  obtain ⟨N, -, c, hc, hgc⟩ := hg.exists_degree_constituent_le
  ext n
  simp [hgc, show c n = 0 by simpa [h] using hc n]

/-- The degree of a polynomial function on `ℤ` is at most the degree of the polynomial. Equality can
fail if `R` has additive torsion: over `ZMod 2` the polynomial `X ^ 2 + X` gives the zero
function. -/
theorem _root_.Polynomial.quasipolynomialDegree_eval_intCast_le (p : R[X]) :
    quasipolynomialDegree (fun n : ℤ ↦ p.eval (n : R)) ≤ p.degree :=
  quasipolynomialDegree_le one_ne_zero (c := fun _ ↦ p) (fun _ ↦ rfl) fun _ ↦ le_rfl

/-- The degree of a nonzero constant function is `0`. -/
@[simp]
theorem quasipolynomialDegree_const {r : R} (hr : r ≠ 0) :
    quasipolynomialDegree (fun _ : ℤ ↦ r) = 0 := by
  refine le_antisymm (by simpa using (C r).quasipolynomialDegree_eval_intCast_le.trans degree_C_le)
    (not_lt.1 fun h ↦ hr ?_)
  exact congrFun (quasipolynomialDegree_eq_bot_iff.1 (Nat.WithBot.lt_zero_iff.1 h)) 0

/-- The degree of a quasipolynomial is at most `0` if and only if the function is periodic, with
some nonzero period. -/
theorem IsQuasipolynomial.quasipolynomialDegree_le_zero_iff (hg : IsQuasipolynomial g) :
    quasipolynomialDegree g ≤ 0 ↔ ∃ N : ℕ, N ≠ 0 ∧ Periodic g N := by
  rw [hg.quasipolynomialDegree_le_iff]
  refine exists_congr fun N ↦ and_congr_right fun _ ↦ ⟨fun ⟨c, hc, hgc⟩ ↦ ?_, fun h ↦ ?_⟩
  · refine periodic_natCast_iff_exists_zmod.2 ⟨fun a ↦ (c a).coeff 0, fun n ↦ ?_⟩
    rw [hgc, eq_C_of_degree_le_zero (hc n)]
    simp
  · obtain ⟨b, hb⟩ := periodic_natCast_iff_exists_zmod.1 h
    exact ⟨fun a ↦ C (b a), fun _ ↦ degree_C_le, fun n ↦ by simp [hb]⟩

/-! ### Degrees of sums, products and compositions -/

/-- Two quasipolynomials have constituents at a common quasiperiod whose degrees are at most their
degrees. -/
private theorem IsQuasipolynomial.exists_common_constituents (hf : IsQuasipolynomial f)
    (hg : IsQuasipolynomial g) : ∃ N ≠ 0, ∃ c d : ZMod N → R[X],
      (∀ a, (c a).degree ≤ quasipolynomialDegree f) ∧
      (∀ a, (d a).degree ≤ quasipolynomialDegree g) ∧
      (∀ n : ℤ, f n = (c n).eval (n : R)) ∧ ∀ n : ℤ, g n = (d n).eval (n : R) := by
  obtain ⟨N, hN, c, hc, hfc⟩ := hf.exists_degree_constituent_le
  obtain ⟨M, hM, d, hd, hgd⟩ := hg.exists_degree_constituent_le
  exact ⟨N.lcm M, Nat.lcm_ne_zero hN hM, c ∘ ZMod.castHom (Nat.dvd_lcm_left N M) _,
    d ∘ ZMod.castHom (Nat.dvd_lcm_right N M) _, fun _ ↦ hc _, fun _ ↦ hd _,
    fun n ↦ by simp [hfc], fun n ↦ by simp [hgd]⟩

/-- A scalar multiple of a quasipolynomial has at most the same degree. The scalar `r` can come from
any type that acts on `R` compatibly with the multiplication of `R`. -/
theorem IsQuasipolynomial.quasipolynomialDegree_const_smul_le {S : Type*} [SMul S R]
    [IsScalarTower S R R] (hg : IsQuasipolynomial g) (r : S) :
    quasipolynomialDegree (r • g) ≤ quasipolynomialDegree g := by
  obtain ⟨N, hN, c, hc, hgc⟩ := hg.exists_degree_constituent_le
  -- `r` acts on `R` as multiplication by `r • 1`
  exact quasipolynomialDegree_le hN (c := (r • (1 : R)) • c) (by simp [hgc, smul_eq_C_mul])
    fun a ↦ (degree_smul_le _ (c a)).trans (hc a)

/-- Negation preserves the degree. -/
@[simp]
theorem quasipolynomialDegree_neg (g : ℤ → R) :
    quasipolynomialDegree (-g) = quasipolynomialDegree g := by
  have h {g : ℤ → R} (hg : IsQuasipolynomial g) :
      quasipolynomialDegree (-g) ≤ quasipolynomialDegree g := by
    simpa using hg.quasipolynomialDegree_const_smul_le (-1 : R)
  by_cases hg : IsQuasipolynomial g
  · exact (h hg).antisymm (by simpa using h hg.neg)
  · rw [quasipolynomialDegree_of_not_isQuasipolynomial hg,
      quasipolynomialDegree_of_not_isQuasipolynomial fun h ↦ hg (by simpa using h.neg)]

/-- The degree of a sum is at most the larger of the two degrees. Only one of the two functions has
to be a quasipolynomial. -/
theorem IsQuasipolynomial.quasipolynomialDegree_add_le (hf : IsQuasipolynomial f) (g : ℤ → R) :
    quasipolynomialDegree (f + g) ≤ max (quasipolynomialDegree f) (quasipolynomialDegree g) := by
  by_cases hg : IsQuasipolynomial g
  · obtain ⟨N, hN, c, d, hc, hd, hfc, hgd⟩ := hf.exists_common_constituents hg
    exact quasipolynomialDegree_le hN (c := c + d) (by simp [hfc, hgd])
      fun a ↦ (degree_add_le _ _).trans (max_le_max (hc a) (hd a))
  · rw [quasipolynomialDegree_of_not_isQuasipolynomial hg,
      quasipolynomialDegree_of_not_isQuasipolynomial fun h ↦ hg (by simpa using h.sub hf)]
    exact le_max_right _ _

/-- The degree of a difference is at most the larger of the two degrees. Only the first function has
to be a quasipolynomial. -/
theorem IsQuasipolynomial.quasipolynomialDegree_sub_le (hf : IsQuasipolynomial f) (g : ℤ → R) :
    quasipolynomialDegree (f - g) ≤ max (quasipolynomialDegree f) (quasipolynomialDegree g) := by
  simpa [sub_eq_add_neg] using hf.quasipolynomialDegree_add_le (-g)

/-- The degree of a product is at most the sum of the degrees. The inequality can be strict, since
the product of two nonzero quasipolynomials can be zero. -/
theorem IsQuasipolynomial.quasipolynomialDegree_mul_le (hf : IsQuasipolynomial f)
    (hg : IsQuasipolynomial g) :
    quasipolynomialDegree (f * g) ≤ quasipolynomialDegree f + quasipolynomialDegree g := by
  obtain ⟨N, hN, c, d, hc, hd, hfc, hgd⟩ := hf.exists_common_constituents hg
  exact quasipolynomialDegree_le hN (c := c * d) (by simp [hfc, hgd])
    fun a ↦ (degree_mul_le _ _).trans (add_le_add (hc a) (hd a))

/-- The image of a quasipolynomial under a ring homomorphism has at most the same degree. -/
theorem IsQuasipolynomial.quasipolynomialDegree_map_le {S F : Type*} [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (hg : IsQuasipolynomial g) (f : F) :
    quasipolynomialDegree (fun n ↦ f (g n)) ≤ quasipolynomialDegree g := by
  obtain ⟨N, hN, c, hc, hgc⟩ := hg.exists_degree_constituent_le
  refine quasipolynomialDegree_le hN (c := fun a ↦ (c a).map (f : R →+* S)) (fun n ↦ ?_)
    fun a ↦ degree_map_le.trans (hc a)
  rw [eval_intCast_map, hgc, RingHom.coe_coe]

/-- An affine substitution `n ↦ k * n + m` does not raise the degree of a quasipolynomial. -/
theorem IsQuasipolynomial.quasipolynomialDegree_comp_mul_add_le (hg : IsQuasipolynomial g)
    (k m : ℤ) : quasipolynomialDegree (fun n ↦ g (k * n + m)) ≤ quasipolynomialDegree g := by
  obtain ⟨N, hN, c, hc, hgc⟩ := hg.exists_degree_constituent_le
  refine quasipolynomialDegree_le hN
    (c := fun a ↦ (c (k * a + m)).comp (C (k : R) * X + C (m : R))) (by simp [hgc])
    fun a ↦ le_trans ?_ (hc (k * a + m))
  rcases eq_or_ne (c (k * a + m)) 0 with h | h
  · simp [h]
  · rw [degree_eq_natDegree h]
    exact degree_le_of_natDegree_le (natDegree_comp_le_of_natDegree_le_one natDegree_linear_le)

/-- The substitution `n ↦ k * n + m`, for `k = 1` or `k = -1`, preserves the degree. -/
theorem quasipolynomialDegree_comp_mul_add_of_isUnit (g : ℤ → R) {k : ℤ} (hk : IsUnit k) (m : ℤ) :
    quasipolynomialDegree (fun n ↦ g (k * n + m)) = quasipolynomialDegree g := by
  -- the inverse substitution is `n ↦ k * n - k * m`
  have hinv : (fun n ↦ g (k * (k * n + -(k * m)) + m)) = g := by
    simp [mul_add, ← mul_assoc, Int.isUnit_mul_self hk]
  by_cases hg : IsQuasipolynomial g
  · refine (hg.quasipolynomialDegree_comp_mul_add_le k m).antisymm ?_
    simpa only [hinv] using
      (hg.comp_mul_add k m).quasipolynomialDegree_comp_mul_add_le k (-(k * m))
  · rw [quasipolynomialDegree_of_not_isQuasipolynomial hg,
      quasipolynomialDegree_of_not_isQuasipolynomial fun h ↦
        hg (by simpa only [hinv] using h.comp_mul_add k (-(k * m)))]

/-- Translation preserves the degree. -/
@[simp]
theorem quasipolynomialDegree_comp_add_const (g : ℤ → R) (k : ℤ) :
    quasipolynomialDegree (fun n ↦ g (n + k)) = quasipolynomialDegree g := by
  simpa using quasipolynomialDegree_comp_mul_add_of_isUnit g isUnit_one k

/-- The reflection `n ↦ -n` preserves the degree. -/
@[simp]
theorem quasipolynomialDegree_comp_neg (g : ℤ → R) :
    quasipolynomialDegree (fun n ↦ g (-n)) = quasipolynomialDegree g := by
  simpa using quasipolynomialDegree_comp_mul_add_of_isUnit g isUnit_one.neg 0

end CommRing

/-! ### Independence of the constituents -/

section HasUniqueDiv

variable {R : Type*} [CommRing R] [HasUniqueDiv R] {g : ℤ → R} {N : ℕ}

/-- Over a ring without additive torsion, the degree of a quasipolynomial is the largest degree of
its constituents, for every choice of constituents at every nonzero quasiperiod. -/
theorem quasipolynomialDegree_eq_sup [NeZero N] {c : ZMod N → R[X]}
    (hg : ∀ n : ℤ, g n = (c n).eval (n : R)) :
    quasipolynomialDegree g = Finset.univ.sup fun a ↦ (c a).degree := by
  refine (quasipolynomialDegree_le (NeZero.ne N) hg fun a ↦
    Finset.le_sup (f := fun a ↦ (c a).degree) (Finset.mem_univ a)).antisymm
      (Finset.sup_le fun a _ ↦ le_of_forall_gt fun k hk ↦ ?_)
  lift k to ℕ using (bot_le.trans_lt hk).ne'
  have hq : IsQuasipolynomial g :=
    isQuasipolynomial_iff.2 ⟨N, NeZero.ne N, mem_quasipolynomials_iff.2 ⟨c, hg⟩⟩
  obtain ⟨M, hM, d, hd, hgd⟩ := hq.exists_degree_constituent_le
  have hL : N.lcm M ≠ 0 := Nat.lcm_ne_zero (NeZero.ne N) hM
  -- because of `d`, `Δ_[lcm N M]^[k]` annihilates `g`; this bounds the degree of `c`
  have hΔ : Δ_[((N.lcm M : ℕ) : ℤ)]^[k] g = 0 := by
    simpa [← hgd] using (fwdDiff_iter_eval_constituent_eq_zero_iff hL
      (c := d ∘ ZMod.castHom (Nat.dvd_lcm_right N M) _)).2 fun _ ↦ (hd _).trans_lt hk
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
  have hn := (fwdDiff_iter_eval_constituent_eq_zero_iff hL
    (c := c ∘ ZMod.castHom (Nat.dvd_lcm_left N M) _)).1 (by simpa [← hg] using hΔ) n
  rw [comp_apply, map_intCast] at hn
  exact hn

/-- Over a ring without additive torsion, a function of nonzero quasiperiod `N` has degree less than
`k` if and only if the `k`-th iterate of the difference with step `N` annihilates it. -/
theorem quasipolynomialDegree_lt_iff_fwdDiff (hN : N ≠ 0) (hg : g ∈ quasipolynomials R N)
    {k : ℕ} : quasipolynomialDegree g < k ↔ Δ_[(N : ℤ)]^[k] g = 0 := by
  have : NeZero N := ⟨hN⟩
  obtain ⟨c, hc⟩ := mem_quasipolynomials_iff.1 hg
  rw [quasipolynomialDegree_eq_sup hc, Finset.sup_lt_iff (WithBot.natCast_ne_bot k).bot_lt,
    funext hc, fwdDiff_iter_eval_constituent_eq_zero_iff hN]
  simp

/-- Over a ring without additive torsion, a function has constituents of degree at most `d` at the
nonzero quasiperiod `N` if and only if it has quasiperiod `N` and its degree is at most `d`. -/
theorem exists_degree_constituent_le_iff (hN : N ≠ 0) {d : WithBot ℕ} :
    (∃ c : ZMod N → R[X], (∀ a, (c a).degree ≤ d) ∧ ∀ n : ℤ, g n = (c n).eval (n : R)) ↔
      g ∈ quasipolynomials R N ∧ quasipolynomialDegree g ≤ d := by
  have : NeZero N := ⟨hN⟩
  rw [mem_quasipolynomials_iff, ← exists_and_right]
  refine exists_congr fun c ↦ and_comm.trans <| and_congr_right fun hc ↦ ?_
  simp [quasipolynomialDegree_eq_sup hc]

/-- Over a ring without additive torsion, the degree of a polynomial function on `ℤ` is the degree
of the polynomial. -/
@[simp]
theorem _root_.Polynomial.quasipolynomialDegree_eval_intCast (p : R[X]) :
    quasipolynomialDegree (fun n : ℤ ↦ p.eval (n : R)) = p.degree := by
  simp [quasipolynomialDegree_eq_sup (N := 1) (c := fun _ ↦ p) fun _ ↦ rfl]

/-- Over a ring without additive torsion, the degree of a quasipolynomial
`n ↦ ∑ j ∈ s, a j n * n ^ j` with periodic coefficients `a j` is the largest `j ∈ s` with
`a j ≠ 0`, and `⊥` if there is none. -/
theorem quasipolynomialDegree_eq_max (hN : N ≠ 0) {s : Finset ℕ} {a : ℕ → ℤ → R}
    [DecidablePred fun j ↦ a j ≠ 0] (ha : ∀ j ∈ s, Periodic (a j) N)
    (hg : ∀ n : ℤ, g n = ∑ j ∈ s, a j n * (n : R) ^ j) :
    quasipolynomialDegree g = (s.filter fun j ↦ a j ≠ 0).max := by
  have : NeZero N := ⟨hN⟩
  choose! b hb using fun j hj ↦ periodic_natCast_iff_exists_zmod.1 (ha j hj)
  let c (r : ZMod N) : R[X] := ∑ j ∈ s, monomial j (b j r)
  have hc (n : ℤ) (m : ℕ) : (c n).coeff m = if m ∈ s then a m n else 0 := by
    simp only [c, finsetSum_coeff, coeff_monomial_apply, Finset.sum_ite_eq]
    simp +contextual [hb]
  rw [quasipolynomialDegree_eq_sup (c := c) fun n ↦ by
    simp +contextual [c, hg, eval_finsetSum, hb]]
  refine le_antisymm (Finset.sup_le fun r _ ↦ ?_) (Finset.max_le fun j hj ↦ ?_)
  · obtain ⟨n, rfl⟩ := ZMod.intCast_surjective r
    refine (degree_le_iff_coeff_zero _ _).2 fun m hm ↦ ?_
    have h (hms : m ∈ s) : a m = 0 :=
      by_contra fun ham ↦ hm.not_ge <| Finset.le_max <| Finset.mem_filter.2 ⟨hms, ham⟩
    simp +contextual [hc, h]
  · obtain ⟨hjs, hj⟩ := Finset.mem_filter.1 hj
    obtain ⟨n, hn⟩ := Function.ne_iff.1 hj
    exact (le_degree_of_ne_zero (by simpa [hc, hjs] using hn)).trans
      (Finset.le_sup (f := fun r ↦ (c r).degree) (Finset.mem_univ (n : ZMod N)))

end HasUniqueDiv

end TauCeti
