/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.Additive.GowersNorm.Cubes

/-!
# Gowers norms relative to a finite set

Let `Q` be a finite subset of an abelian group `A`, which need not be finite. The *Gowers inner
product* on `Q` of a family `F : (Fin k → Bool) → A → ℂ` is the average of
`∏ ω, C^{|ω|} F ω (x + ω · h)` over the cubes `(x, h)` of dimension `k` in `Q`, where `C` is
complex conjugation and `|ω|` the weight of `ω`. The *Gowers `U^k` norm on `Q`* of `f : A → ℂ` is
the `2 ^ k`-th root of the inner product of the constant family `f`. Both
depend only on the values of the functions on `Q`.

The normalisation by the number of cubes in `Q` makes these norms intrinsic: they are invariant
under Freiman isomorphisms of order `2` (`IsAddFreimanIso.relGowersNorm_eq`). In particular the
Gowers norms of a function on the integer interval `{0, …, N - 1}` are the same in every cyclic
group `ZMod M` with `M ≥ 2 * N` (`Finset.relGowersNorm_image_intCast`), so that no cyclic group
needs to be chosen to define them.

## Main results

* `Finset.relGowersNorm_one_eq_norm_expect`: in dimension one the norm is the absolute value of the
  average;
* `Finset.re_relGowersInner_const_nonneg`, `Finset.im_relGowersInner_const`,
  `Finset.relGowersNorm_pow_eq_re_relGowersInner`: in positive dimension the inner product of a
  constant family is real and nonnegative, and the `2 ^ k`-th power of the norm is this inner
  product;
* `Finset.card_cubes_mul_relGowersNorm_pow_succ`: the **derivative formula**, which computes the
  norm of `f` in dimension `k + 1` from the norms in dimension `k` of its derivatives
  `x ↦ f x * conj (f (x + h))` on the sets `{x ∈ Q | x + h ∈ Q}`;
* `IsAddFreimanIso.relGowersNorm_eq`, `Finset.relGowersNorm_vadd`: invariance under Freiman
  isomorphisms of order `2` and under translations.

## References

* B. Green and T. Tao, *Linear equations in primes*, Ann. of Math. 171 (2010) 1753–1850,
  Appendix B: the discussion of (B.14), and Lemma B.5.
-/

public section

open ComplexConjugate TauCeti.DiscreteCube
open scoped Pointwise BigOperators

namespace Finset

variable {A : Type*} [AddCommGroup A] [DecidableEq A] {k : ℕ} {Q : Finset A}

/-- The Gowers inner product on a finite set `Q` of a family of functions indexed by the vertices
of the discrete cube: the average of `∏ ω, conjPow ω (F ω (x + ω · h))` over the cubes `(x, h)`
in `Q`. It is `0` when `Q` is empty. -/
noncomputable def relGowersInner (k : ℕ) (Q : Finset A) (F : (Fin k → Bool) → A → ℂ) : ℂ :=
  (∑ p ∈ Q.cubes k, ∏ ω, conjPow ω (F ω (p.1 + shift ω p.2))) / #(Q.cubes k)

/-- The Gowers `U^k` norm of a function on a finite set `Q`: the `2 ^ k`-th root of the real part
of the Gowers inner product on `Q` of the constant family. In dimension `0`, where this inner
product is the average of `f` over `Q`, it is the real part of that average and not a norm. -/
noncomputable def relGowersNorm (k : ℕ) (Q : Finset A) (f : A → ℂ) : ℝ :=
  (relGowersInner k Q fun _ ↦ f).re ^ ((2 ^ k : ℝ)⁻¹)

theorem relGowersInner_def (F : (Fin k → Bool) → A → ℂ) :
    relGowersInner k Q F =
      (∑ p ∈ Q.cubes k, ∏ ω, conjPow ω (F ω (p.1 + shift ω p.2))) / #(Q.cubes k) :=
  (rfl)

theorem relGowersNorm_def (f : A → ℂ) :
    relGowersNorm k Q f = (relGowersInner k Q fun _ ↦ f).re ^ ((2 ^ k : ℝ)⁻¹) :=
  (rfl)

/-- The Gowers inner product on `Q` times the number of cubes of `Q` is the sum over these cubes,
also when `Q` is empty. -/
theorem card_cubes_mul_relGowersInner (F : (Fin k → Bool) → A → ℂ) :
    #(Q.cubes k) * relGowersInner k Q F =
      ∑ p ∈ Q.cubes k, ∏ ω, conjPow ω (F ω (p.1 + shift ω p.2)) := by
  refine mul_div_cancel_of_imp' fun h ↦ ?_
  rw [card_eq_zero.1 (Nat.cast_eq_zero.1 h), sum_empty]

/-! ### Dependence on the values on `Q`, and first values -/

/-- The Gowers inner product on `Q` depends only on the values of the functions on `Q`. -/
theorem relGowersInner_congr {F G : (Fin k → Bool) → A → ℂ} (h : ∀ ω, Set.EqOn (F ω) (G ω) Q) :
    relGowersInner k Q F = relGowersInner k Q G := by
  rw [relGowersInner, relGowersInner]
  congr 1
  exact sum_congr rfl fun p hp ↦ prod_congr rfl fun ω _ ↦ by rw [h ω (mem_cubes.1 hp ω)]

/-- The Gowers norm on `Q` depends only on the values of the function on `Q`. -/
theorem relGowersNorm_congr {f g : A → ℂ} (h : Set.EqOn f g Q) :
    relGowersNorm k Q f = relGowersNorm k Q g := by
  rw [relGowersNorm, relGowersNorm, relGowersInner_congr fun _ ↦ h]

@[simp]
theorem relGowersInner_empty (F : (Fin k → Bool) → A → ℂ) : relGowersInner k ∅ F = 0 := by
  simp [relGowersInner]

@[simp]
theorem relGowersNorm_empty (f : A → ℂ) : relGowersNorm k ∅ f = 0 := by
  simp [relGowersNorm]

/-- On a nonempty set, the Gowers norm of a constant in positive dimension is its absolute
value. -/
@[simp]
theorem relGowersNorm_const (hk : k ≠ 0) (hQ : Q.Nonempty) (c : ℂ) :
    relGowersNorm k Q (fun _ ↦ c) = ‖c‖ := by
  have := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hk)
  have hc : (#(Q.cubes k) : ℂ) ≠ 0 := by simpa using hQ.ne_empty
  rw [relGowersNorm, relGowersInner, sum_const, prod_conjPow, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hc, Fintype.card_fin, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact mod_cast Real.pow_rpow_inv_natCast (norm_nonneg c) (pow_ne_zero k two_ne_zero)

/-- On a nonempty set, the Gowers norms of the constant function `1` are `1`, in every
dimension. -/
@[simp]
theorem relGowersNorm_one (hQ : Q.Nonempty) : relGowersNorm k Q 1 = 1 := by
  have : (#(Q.cubes k) : ℂ) ≠ 0 := by simpa using hQ.ne_empty
  simp [relGowersNorm, relGowersInner, this]

/-- In dimension one, the Gowers inner product on `Q` of two functions is the product of the
average over `Q` of the first and the conjugate of the average over `Q` of the second. -/
theorem relGowersInner_one_eq_expect_mul_conj_expect (F : (Fin 1 → Bool) → A → ℂ) :
    relGowersInner 1 Q F = (𝔼 x ∈ Q, F 0 x) * conj (𝔼 x ∈ Q, F (fun _ ↦ true) x) := by
  have hprod (G : (Fin 1 → Bool) → ℂ) : ∏ ω, G ω = G 0 * G fun _ ↦ true := by
    rw [show (univ : Finset (Fin 1 → Bool)) = {0, fun _ ↦ true} by decide, prod_pair (by decide)]
  have hodd : Odd (hammingNorm fun _ : Fin 1 ↦ true) := by decide
  simp [relGowersInner, sum_cubes_one, hprod, hodd, expect_eq_sum_div_card, ← sum_mul_sum,
    div_mul_div_comm, sq]

/-- In dimension one, the Gowers norm on `Q` is the absolute value of the average over `Q`. -/
theorem relGowersNorm_one_eq_norm_expect (f : A → ℂ) :
    relGowersNorm 1 Q f = ‖𝔼 x ∈ Q, f x‖ := by
  rw [relGowersNorm, relGowersInner_one_eq_expect_mul_conj_expect, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

/-! ### Splitting off the first direction, and positivity -/

/-- **Splitting off the first direction** in the Gowers inner product on `Q`. The directions `h`
run over `Q - Q`, and the inner product along `h` is taken on `{x ∈ Q | x + h ∈ Q}`. -/
theorem card_cubes_mul_relGowersInner_succ (F : (Fin (k + 1) → Bool) → A → ℂ) :
    #(Q.cubes (k + 1)) * relGowersInner (k + 1) Q F =
      ∑ h ∈ Q - Q, #({x ∈ Q | x + h ∈ Q}.cubes k) * relGowersInner k {x ∈ Q | x + h ∈ Q}
        fun ω x ↦ F (Fin.cons false ω) x * conj (F (Fin.cons true ω) (x + h)) := by
  simp only [card_cubes_mul_relGowersInner, sum_cubes_succ, TauCeti.DiscreteCube.prod_cons,
    shift_cons, conjPow_cons, Bool.false_eq_true, ↓reduceIte, zero_add, map_mul, conjPow_conj,
    prod_mul_distrib, add_assoc, add_comm (shift (_ : Fin k → Bool) _)]

private theorem exists_nonneg_relGowersInner_const_eq_ofReal_succ (k : ℕ) (Q : Finset A)
    (f : A → ℂ) : ∃ r : ℝ, 0 ≤ r ∧ (relGowersInner (k + 1) Q fun _ ↦ f) = r := by
  induction k generalizing Q f with
  | zero => exact ⟨‖𝔼 x ∈ Q, f x‖ ^ 2, by positivity,
      by rw [relGowersInner_one_eq_expect_mul_conj_expect, Complex.mul_conj', Complex.ofReal_pow]⟩
  | succ k ih =>
    choose r hr h using ih
    rcases Q.eq_empty_or_nonempty with rfl | hQ
    · exact ⟨0, le_rfl, by simp⟩
    have hc : (#(Q.cubes (k + 2)) : ℂ) ≠ 0 := by simpa using hQ.ne_empty
    refine ⟨(∑ h ∈ Q - Q, #({x ∈ Q | x + h ∈ Q}.cubes (k + 1)) *
      r {x ∈ Q | x + h ∈ Q} fun x ↦ f x * conj (f (x + h))) / #(Q.cubes (k + 2)),
      div_nonneg (sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hr _ _))
        (Nat.cast_nonneg _), ?_⟩
    rw [eq_div_of_mul_eq hc ((mul_comm _ _).trans (card_cubes_mul_relGowersInner_succ _))]
    simp [h]

/-- In positive dimension, the Gowers inner product on `Q` of a constant family has nonnegative
real part. -/
theorem re_relGowersInner_const_nonneg (hk : k ≠ 0) (f : A → ℂ) :
    0 ≤ (relGowersInner k Q fun _ ↦ f).re := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  obtain ⟨r, hr, h⟩ := exists_nonneg_relGowersInner_const_eq_ofReal_succ k Q f
  rwa [h, Complex.ofReal_re]

/-- In positive dimension, the Gowers inner product on `Q` of a constant family is real. -/
theorem im_relGowersInner_const (hk : k ≠ 0) (f : A → ℂ) :
    (relGowersInner k Q fun _ ↦ f).im = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  obtain ⟨r, -, h⟩ := exists_nonneg_relGowersInner_const_eq_ofReal_succ k Q f
  rw [h, Complex.ofReal_im]

/-- In positive dimension, the Gowers norm on `Q` is nonnegative. -/
theorem relGowersNorm_nonneg (hk : k ≠ 0) (f : A → ℂ) : 0 ≤ relGowersNorm k Q f :=
  Real.rpow_nonneg (re_relGowersInner_const_nonneg hk f) _

/-- The `2 ^ k`-th power of the Gowers norm on `Q` is the real part of the inner product of the
constant family. In dimension `0` the root is the first power, so no positivity is needed
there. -/
theorem relGowersNorm_pow_eq_re_relGowersInner (f : A → ℂ) :
    relGowersNorm k Q f ^ 2 ^ k = (relGowersInner k Q fun _ ↦ f).re := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [relGowersNorm]
  rw [relGowersNorm, ← Real.rpow_mul_natCast (re_relGowersInner_const_nonneg hk f)]
  simp

/-- In positive dimension, the `2 ^ k`-th power of the Gowers norm on `Q` is the inner product of
the constant family. -/
theorem ofReal_relGowersNorm_pow_eq_relGowersInner (hk : k ≠ 0) (f : A → ℂ) :
    ((relGowersNorm k Q f ^ 2 ^ k : ℝ) : ℂ) = relGowersInner k Q fun _ ↦ f := by
  rw [relGowersNorm_pow_eq_re_relGowersInner, Complex.ext_iff]
  simp [im_relGowersInner_const hk f]

/-- The **derivative formula** for Gowers norms on a finite set: weighted by the numbers of cubes,
the power `2 ^ (k + 1)` of the norm of `f` in dimension `k + 1` is the sum over `h ∈ Q - Q` of the
powers `2 ^ k` of the norms in dimension `k` of the derivatives `x ↦ f x * conj (f (x + h))` on
the sets `{x ∈ Q | x + h ∈ Q}`. -/
theorem card_cubes_mul_relGowersNorm_pow_succ (f : A → ℂ) :
    #(Q.cubes (k + 1)) * relGowersNorm (k + 1) Q f ^ 2 ^ (k + 1) =
      ∑ h ∈ Q - Q, #({x ∈ Q | x + h ∈ Q}.cubes k) *
        relGowersNorm k {x ∈ Q | x + h ∈ Q} (fun x ↦ f x * conj (f (x + h))) ^ 2 ^ k := by
  simpa [relGowersNorm_pow_eq_re_relGowersInner, ← Complex.ofReal_natCast] using
    congrArg Complex.re (card_cubes_mul_relGowersInner_succ (Q := Q) (k := k) fun _ ↦ f)

/-! ### Freiman invariance -/

section Freiman

variable {B : Type*} [AddCommGroup B] [DecidableEq B] {R : Finset B} {φ : A → B}

/-- Gowers inner products on finite sets are invariant under Freiman isomorphisms of order `2`. -/
theorem _root_.IsAddFreimanIso.relGowersInner_eq (hφ : IsAddFreimanIso 2 (Q : Set A) R φ) (k : ℕ)
    (G : (Fin k → Bool) → B → ℂ) :
    relGowersInner k R G = relGowersInner k Q fun ω ↦ G ω ∘ φ := by
  have hb := hφ.bijOn_cubes k
  rw [relGowersInner, relGowersInner, hφ.card_cubes_eq]
  congr 1
  refine (sum_nbij _ hb.mapsTo hb.injOn hb.surjOn fun p hp ↦ prod_congr rfl fun ω _ ↦ ?_).symm
  rw [Function.comp_apply, hφ.isAddFreimanHom.map_add_shift fun ω ↦ mem_coe.2 (mem_cubes.1 hp ω)]

/-- **Freiman invariance of Gowers norms.** Gowers norms on finite sets are invariant under
Freiman isomorphisms of order `2`: if `φ` is one from `Q` to `R`, then the norm on `R` of `g` is
the norm on `Q` of `g ∘ φ`. -/
theorem _root_.IsAddFreimanIso.relGowersNorm_eq (hφ : IsAddFreimanIso 2 (Q : Set A) R φ) (k : ℕ)
    (g : B → ℂ) :
    relGowersNorm k R g = relGowersNorm k Q (g ∘ φ) := by
  rw [relGowersNorm, relGowersNorm, hφ.relGowersInner_eq]

/-- Gowers norms on finite sets are invariant under translation. -/
theorem relGowersNorm_vadd (k : ℕ) (a : A) (Q : Finset A) (f : A → ℂ) :
    relGowersNorm k (a +ᵥ Q) f = relGowersNorm k Q fun x ↦ f (a + x) :=
  IsAddFreimanIso.relGowersNorm_eq (by simpa using (Q : Set A).isAddFreimanIso_vadd 2 a) k f

/-- The Gowers norms on a set of integers contained in `[a, b]` may be computed after casting to
any group of characteristic `p` with `2 * (b - a) < p`, such as `ZMod p`. For the interval
`{0, …, N - 1}` this holds as soon as `p ≥ 2 * N`. -/
theorem relGowersNorm_image_intCast {R : Type*} [AddCommGroupWithOne R] [DecidableEq R] (k : ℕ)
    {p : ℕ} [CharP R p] {a b : ℤ} (hp : 2 * (b - a) < p) {Q : Finset ℤ} (hQ : Q ⊆ Icc a b)
    (g : R → ℂ) :
    relGowersNorm k (Q.image Int.cast) g = relGowersNorm k Q fun x ↦ g x := by
  have := CharP.isAddFreimanIso_intCast R two_ne_zero (mod_cast hp)
    (coe_Icc a b ▸ coe_subset.2 hQ)
  exact IsAddFreimanIso.relGowersNorm_eq (by simpa using this) k g

end Freiman

end Finset
