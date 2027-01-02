/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import TauCeti.Algebra.Group.Hom.Lift
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.Pi

/-!
# Products of coordinates and sums against `Pi.single`

A product `∏ j, f j ^ e j` whose exponent vector `e` is `Pi.single i a` is the single power
`f i ^ a`. For exponent vectors `α : ι → ℕ` over a finite type, this file records how the total
degree `∑ j, α j` controls the decomposition of `α` into unit vectors `Pi.single i 1`, and proves
an induction principle over the exponent vectors of a fixed degree `d`: starting from the pure
power `Pi.single i d`, every such vector is reached by moving one unit at a time from the
coordinate `i` to another coordinate.

## Main results

* `Fintype.prodMonoidHom` takes the product of the coordinates. It is surjective when the
  index type is nonempty.

* `Function.Injective.extend_zero_eq_sum_single`: extending by zero along an injection from a
  finite type is the sum of the one-hot vectors of the values.
* `Finset.univ_prod_mulSingle_mulSingle`, `Finset.univ_sum_single_single`: double dependent product
  or sum of `Pi.mulSingle i (Pi.mulSingle j (f i j))` / `Pi.single i (Pi.single j (f i j))` equals
  `f`.
* `Equiv.sum_single_mul_single_apply` evaluates a double sum of products of single-coordinate
  functions. At `x`, only the pair `(σ.symm x, x)` contributes.
* `Fintype.prod_pow_pi_single`: `∏ j, f j ^ Pi.single i a j = f i ^ a`.
* `Fintype.sum_intCast_sub_pi_single_mul`: lowering the integer weight at `i` by `c` lowers
  `∑ j, χ j g j` by `c g i`.
* `Nat.sum_sub_pi_single_one`: lowering a nonzero entry `f i` by `1` lowers the sum of `f` over a
  finset containing `i` by `1`.
* `Fintype.sum_add_pi_single_sq`: adding `a` at coordinate `j` changes `∑ i, f i ^ 2` by
  `2 a f j + a²`.
* `Pi.exists_eq_add_single_one`: an exponent vector with a positive `i`-th entry is `γ + e_i`.
* `Pi.eq_single_of_apply_eq_sum`: a nonnegative vector of sum `d` with `i`-th entry `d` is
  `Pi.single i d`.
* `Fintype.exists_ne_pos_of_apply_lt_sum`: an exponent vector whose `i`-th entry is less than its
  degree has another positive entry.
* `Pi.induction_on_single_of_sum_eq`: induction over the exponent vectors of degree `d`, starting
  from `Pi.single i d` and moving one unit at a time from the coordinate `i` to another coordinate.
* `Pi.monoidHomMulEquiv_symm_apply`: the inverse of `Pi.monoidHomMulEquiv` is `a ↦ ∏ i, ψ i (a i)`.
* `MonoidHom.existsUnique_forall_eq_prod_iff_ker_le`: a homomorphism out of a group factors
  uniquely as `g ↦ ∏ i, ψ i (f g i)` through a surjection `f` onto a finite product of commutative
  groups exactly when it kills the kernel of `f`; `MonoidHom.eq_of_forall_prod_eq`: such a family
  `ψ` is determined by its products.
* `TauCeti.multiIndex_induction_add_single`: induction on exponent vectors by adding unit vectors.
* `TauCeti.sum_abs_eq_one_iff`: an integer vector of `ℓ¹` norm `1` is `± Pi.single i 1`.
* `TauCeti.sum_abs_pi_single_sub_pi_single`: the `ℓ¹` norm of `Pi.single i a - Pi.single j b`
  with `i ≠ j` is `|a| + |b|`.
* `TauCeti.eq_sum_units_smul_single_of_support_subset`: a function on a monoid that vanishes off
  the units, which are finite, is `∑ y ∈ Aˣ, f(y) • Pi.single y 1`. For `A` the `n × n` matrices
  over a finite ring, the units are `GL_n`.

## Attribution

`TauCeti.eq_sum_units_smul_single_of_support_subset` is adapted from the proof of
`New.Rows.detPeriod_eq_stdClassSum_sum` in `src/New/OneLift/HeckeValues/PeriodAtOne.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where it is the step for `χ ∘ det` on
`GL_n`.
-/

public section

open Finset

variable {ι : Type*}

/-- At coordinate `x`, the product of singles indexed by `σ i` and `j` contributes only
when `i = σ.symm x` and `j = x`. -/
theorem Equiv.sum_single_mul_single_apply {κ R : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [NonUnitalNonAssocSemiring R] (σ : ι ≃ κ) (c e : ι → κ → R) (x : κ) :
    (∑ i, ∑ j, (Pi.single (σ i) (c i j) : κ → R) * (Pi.single j (e i j) : κ → R) : κ → R) x =
      c (σ.symm x) x * e (σ.symm x) x := by
  classical
  rw [Finset.sum_apply, Finset.sum_eq_single (σ.symm x)]
  · rw [Finset.sum_apply, Finset.sum_eq_single x]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · simp
  · intro i _ hi
    have h : x ≠ σ i := fun hx ↦ hi (σ.eq_symm_apply.mpr hx.symm)
    simp [h]
  · simp

/-- Decomposing a dependent two-argument function `f : ∀ i j, M i j` as the iterated product of
pointwise `Pi.mulSingle` factors. -/
@[to_additive /-- Decomposing a dependent two-argument function `f : ∀ i j, M i j` as the iterated
sum of pointwise `Pi.single` terms. -/]
theorem Finset.univ_prod_mulSingle_mulSingle [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {M : ∀ i, κ i → Type*} [∀ i j, CommMonoid (M i j)] (f : ∀ i j, M i j) :
    (∏ i, ∏ j, Pi.mulSingle i (Pi.mulSingle j (f i j))) = f := by
  conv_rhs => rw [← Finset.univ_prod_mulSingle f]
  refine Finset.prod_congr rfl fun i _ => ?_
  conv_rhs => rw [← Finset.univ_prod_mulSingle (f i), ← MonoidHom.mulSingle_apply, map_prod]
  simp only [MonoidHom.mulSingle_apply]

/-- Extending a function on a finite type by zero along an injection `s` is the sum of the
one-hot vectors `Pi.single (s c) (f c)` of its values. -/
theorem Function.Injective.extend_zero_eq_sum_single [Fintype ι] {κ M : Type*} [DecidableEq κ]
    [AddCommMonoid M] {s : ι → κ} (hs : Function.Injective s) (f : ι → M) :
    Function.extend s f 0 = ∑ c, Pi.single (s c) (f c) := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single f]
  exact (map_sum (Function.ExtendByZero.hom M s) _ _).trans
    (Finset.sum_congr rfl fun c _ ↦ hs.extend_single c (f c))

/-- Summing one-hot vectors counts the occurrences of each label in the finite sample. -/
theorem Finset.sum_pi_single_one_eq_card_filter {J : Type*} [DecidableEq ι]
    (s : Finset J) (x : J → ι) :
    ∑ j ∈ s, Pi.single (x j) (1 : ℕ) = fun i => (s.filter fun j => x j = i).card := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply, eq_comm]

/-- The monomial with exponent vector `Pi.single i a` is the power `f i ^ a`. -/
theorem Fintype.prod_pow_pi_single [Fintype ι] [DecidableEq ι] {M : Type*} [CommMonoid M]
    (f : ι → M) (i : ι) (a : ℕ) : ∏ j, f j ^ Pi.single (M := fun _ ↦ ℕ) i a j = f i ^ a := by
  rw [prod_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp

/-- If `∑_j ∏_{i ≠ j} R i = ∏_i R i`, then `∏_i R i ^ a i`, for positive exponents, is the sum over
`j` of the same product with `a j` lowered by one. -/
theorem Finset.prod_pow_eq_sum_sub_single [DecidableEq ι] {K : Type*}
    [CommSemiring K] {s : Finset ι} {R : ι → K}
    (hR : ∑ j ∈ s, ∏ i ∈ s.erase j, R i = ∏ i ∈ s, R i) {a : ι → ℕ} (ha : ∀ i ∈ s, a i ≠ 0) :
    ∏ i ∈ s, R i ^ a i = ∑ j ∈ s, ∏ i ∈ s, R i ^ (a - Pi.single j 1 : ι → ℕ) i := by
  have h (j : ι) (hj : j ∈ s) : ∏ i ∈ s, R i ^ (a - Pi.single j 1 : ι → ℕ) i =
      (∏ i ∈ s, R i ^ (a i - 1)) * ∏ i ∈ s.erase j, R i := by
    rw [← mul_prod_erase _ _ hj, ← mul_prod_erase _ (fun i ↦ R i ^ (a i - 1))
      hj, Pi.sub_apply, Pi.single_eq_same, mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i hi ↦ ?_
    rw [Pi.sub_apply, Pi.single_eq_of_ne (ne_of_mem_erase hi), tsub_zero,
      pow_sub_one_mul (ha i (mem_of_mem_erase hi))]
  rw [sum_congr rfl h]
  rw [← mul_sum, hR, ← prod_mul_distrib]
  exact prod_congr rfl fun i hi ↦ (pow_sub_one_mul (ha i hi) _).symm

/-- Pairing `f` with the difference of two unit vectors is the difference of two values of `f`. -/
theorem Fintype.sum_pi_single_sub_pi_single_mul [Fintype ι] [DecidableEq ι] {R : Type*}
    [NonAssocRing R] (a b : ι) (f : ι → R) :
    ∑ i, (Pi.single a 1 - Pi.single b 1 : ι → R) i * f i = f a - f b := by
  simp [Pi.single_apply, sub_mul]

/-- Lowering the integer weight `χ i` by `c` lowers the weighted sum `∑ j, χ j g j` by `c g i`. -/
theorem Fintype.sum_intCast_sub_pi_single_mul [Fintype ι] [DecidableEq ι] {R : Type*} [Ring R]
    (χ : ι → ℤ) (i : ι) (c : ℤ) (g : ι → R) :
    ∑ j, ((χ j - Pi.single (M := fun _ ↦ ℤ) i c j : ℤ) : R) * g j =
      ∑ j, (χ j : R) * g j - c * g i := by
  simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

/-- Lowering a nonzero entry `f i` by `1` lowers the sum of `f` over a finset containing `i`
by `1`. -/
theorem Nat.sum_sub_pi_single_one [DecidableEq ι] {s : Finset ι} {f : ι → ℕ} {i : ι}
    (his : i ∈ s) (hi : f i ≠ 0) :
    ∑ j ∈ s, (f - Pi.single i 1 : ι → ℕ) j = ∑ j ∈ s, f j - 1 := by
  simp only [Pi.sub_apply]
  rw [Finset.sum_tsub_distrib _ fun j _ =>
    Pi.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi) j, Finset.sum_pi_single', ite_eq_left his]

/-- Adding `a` at coordinate `j` changes a sum of squares by `2 a f j + a²`. -/
theorem Fintype.sum_add_pi_single_sq [Fintype ι] [DecidableEq ι] {R : Type*} [CommSemiring R]
    (f : ι → R) (j : ι) (a : R) :
    ∑ i, (f i + Pi.single (M := fun _ ↦ R) j a i) ^ 2 = ∑ i, f i ^ 2 + (2 * a * f j + a ^ 2) := by
  have h (i : ι) : (f i + Pi.single (M := fun _ ↦ R) j a i) ^ 2 =
      f i ^ 2 + Pi.single (M := fun _ ↦ R) j (2 * a * f j + a ^ 2) i := by
    by_cases hi : i = j
    · subst hi
      simp only [Pi.single_eq_same]
      ring
    · simp [Pi.single_eq_of_ne hi]
  simp only [h, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true]

/-- An exponent vector with a positive `i`-th entry is of the form `γ + e_i`. -/
theorem Pi.exists_eq_add_single_one [DecidableEq ι] {β : ι → ℕ} {i : ι} (h : 0 < β i) :
    ∃ γ : ι → ℕ, β = γ + Pi.single i 1 := by
  refine ⟨Function.update β i (β i - 1), funext fun k ↦ ?_⟩
  by_cases hk : k = i
  · subst hk; simp; omega
  · simp [hk]

/-- A nonnegative vector whose sum equals its `i`-th entry is supported at `i`. -/
theorem Pi.eq_single_of_apply_eq_sum [Fintype ι] [DecidableEq ι] {M : Type*}
    [AddCommMonoid M] [PartialOrder M] [IsOrderedCancelAddMonoid M] {α : ι → M} {d : M}
    (hα₀ : 0 ≤ α) (hα : ∑ j, α j = d) {i : ι} (hi : α i = d) : α = Pi.single i d := by
  have h0 : ∀ j ∈ univ.erase i, α j = 0 := by
    rw [← sum_eq_zero_iff_of_nonneg (fun j _ ↦ hα₀ j), ← add_right_cancel_iff (a := α i),
      sum_erase_add _ _ (mem_univ i), zero_add, hα, hi]
  ext j
  by_cases hj : j = i
  · subst hj; simp [hi]
  · simp [hj, h0 j (mem_erase.mpr ⟨hj, mem_univ j⟩)]

/-- An exponent vector whose `i`-th entry is less than its degree has another positive entry. -/
theorem Fintype.exists_ne_pos_of_apply_lt_sum [Fintype ι] {α : ι → ℕ} {i : ι}
    (hi : α i < ∑ j, α j) : ∃ j, j ≠ i ∧ 0 < α j := by
  classical
  by_contra! h
  have : ∑ j, α j = α i := by
    rw [← sum_erase_add _ _ (mem_univ i), sum_eq_zero fun j hj ↦
      Nat.le_zero.mp (h j (ne_of_mem_erase hj)), zero_add]
  omega

/-- Induction over the exponent vectors of degree `d`, starting from the pure power `d e_i` and
moving one unit at a time from the coordinate `i` to another coordinate `j`: a property of `d e_i`
which transfers from `β + e_i` to `β + e_j` holds for every exponent vector of degree `d`. -/
theorem Pi.induction_on_single_of_sum_eq [Fintype ι] [DecidableEq ι] {d : ℕ} (i : ι)
    {P : (ι → ℕ) → Prop}
    (hsingle : P (Pi.single i d))
    (step : ∀ (β : ι → ℕ) (j : ι), j ≠ i → ∑ k, β k + 1 = d →
      P (β + Pi.single i 1) → P (β + Pi.single j 1))
    {α : ι → ℕ} (hα : ∑ j, α j = d) : P α := by
  induction hm : d - α i generalizing α with
  | zero =>
    have hi : α i ≤ d := hα ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    rwa [Pi.eq_single_of_apply_eq_sum (i := i) (fun _ ↦ Nat.zero_le _) hα (by omega)]
  | succ m ih =>
    obtain ⟨j, hji, hj⟩ := Fintype.exists_ne_pos_of_apply_lt_sum (α := α) (i := i) (by omega)
    obtain ⟨β, rfl⟩ := Pi.exists_eq_add_single_one hj
    simp only [Pi.add_apply, sum_add_distrib, Fintype.sum_pi_single'] at hα
    refine step β j hji hα (ih (by simp [sum_add_distrib, hα]) ?_)
    simp [hji.symm] at hm ⊢
    omega

/-- `Pi.monoidHomMulEquiv` restricts a homomorphism to each coordinate axis. -/
@[to_additive (attr := simp) /-- `Pi.addMonoidHomAddEquiv` restricts an additive homomorphism
to each coordinate axis. -/]
theorem Pi.monoidHomMulEquiv_apply {ι M : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, CommMonoid (A i)] [CommMonoid M] (φ : ((i : ι) → A i) →* M) (i : ι) (x : A i) :
    Pi.monoidHomMulEquiv A M φ i x = φ (Pi.mulSingle i x) := by
  simp [Pi.monoidHomMulEquiv]

/-- The inverse of `Pi.monoidHomMulEquiv` sends a family `ψ` to `a ↦ ∏ i, ψ i (a i)`. -/
@[to_additive (attr := simp) /-- The inverse of `Pi.addMonoidHomAddEquiv` sends a family `ψ` to
`a ↦ ∑ i, ψ i (a i)`. -/]
theorem Pi.monoidHomMulEquiv_symm_apply {ι M : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, CommMonoid (A i)] [CommMonoid M] (ψ : (i : ι) → A i →* M) (a : (i : ι) → A i) :
    (Pi.monoidHomMulEquiv A M).symm ψ a = ∏ i, ψ i (a i) := by
  -- The inverse function of `Pi.monoidHomMulEquiv` has no apply lemma; unfold it.
  change (∏ i, (ψ i).comp (Pi.evalMonoidHom A i)) a = _
  simp only [prod_apply, MonoidHom.comp_apply, Pi.evalMonoidHom_apply]

namespace MonoidHom

variable {G M : Type*} {A : ι → Type*} [Fintype ι] [CommMonoid M]

/-- Through a surjection onto a finite product, a family of homomorphisms on the factors is
determined by the products `g ↦ ∏ i, ψ i (f g i)`. -/
@[to_additive /-- Through a surjection onto a finite product, a family of additive
homomorphisms on the factors is determined by the sums `g ↦ ∑ i, ψ i (f g i)`. -/]
theorem eq_of_forall_prod_eq [MulOneClass G] [∀ i, CommMonoid (A i)]
    (f : G →* (i : ι) → A i) (hf : Function.Surjective f) {ψ ψ' : (i : ι) → A i →* M}
    (h : ∀ g, ∏ i, ψ i (f g i) = ∏ i, ψ' i (f g i)) : ψ = ψ' := by
  classical
  refine (Pi.monoidHomMulEquiv A M).symm.injective
    ((cancel_right hf).mp (MonoidHom.ext fun g ↦ ?_))
  simpa only [comp_apply, Pi.monoidHomMulEquiv_symm_apply] using h g

/-- A homomorphism `χ` out of a group factors uniquely as `g ↦ ∏ i, ψ i (f g i)` through a
surjection `f` onto a finite product of commutative groups if and only if it kills the kernel of
`f`. The target may be any commutative monoid. -/
@[to_additive /-- An additive homomorphism `χ` out of an additive group factors uniquely as
`g ↦ ∑ i, ψ i (f g i)` through a surjection `f` onto a finite product of additive commutative
groups if and only if it kills the kernel of `f`. The target may be any additive commutative
monoid. -/]
theorem existsUnique_forall_eq_prod_iff_ker_le [Group G] [∀ i, CommGroup (A i)]
    (χ : G →* M) (f : G →* (i : ι) → A i) (hf : Function.Surjective f) :
    (∃! ψ : (i : ι) → A i →* M, ∀ g, χ g = ∏ i, ψ i (f g i)) ↔ f.ker ≤ χ.ker := by
  classical
  let e := Pi.monoidHomMulEquiv A M
  have key (ψ : (i : ι) → A i →* M) :
      (∀ g, χ g = ∏ i, ψ i (f g i)) ↔ (e.symm ψ).comp f = χ := by
    simp only [MonoidHom.ext_iff, comp_apply, e, Pi.monoidHomMulEquiv_symm_apply, eq_comm]
  exact (existsUnique_congr key).trans <|
    (e.toEquiv.existsUnique_congr_left (p := fun φ ↦ φ.comp f = χ)).symm.trans
      (existsUnique_comp_eq_iff_ker_le χ f hf)

end MonoidHom

namespace TauCeti

/-- **Induction on multi-indices.** To prove a property of every multi-index `α : ι → ℕ`, it
suffices to prove it for `0` and to show that it passes from `α` to `α + eᵢ`. -/
@[elab_as_elim]
theorem multiIndex_induction_add_single [Finite ι] [DecidableEq ι] {P : (ι → ℕ) → Prop}
    (zero : P 0) (add_single : ∀ α i, P α → P (α + Pi.single i 1)) (α : ι → ℕ) : P α := by
  have := Fintype.ofFinite ι
  induction h : ∑ i, α i generalizing α with
  | zero =>
    obtain rfl : α = 0 := funext fun i ↦ (sum_eq_zero_iff.1 h) i (mem_univ i)
    exact zero
  | succ n ih =>
    obtain ⟨i, hi⟩ : ∃ i, 0 < α i := by
      by_contra! h'
      simp [Nat.le_zero.mp (h' _)] at h
    obtain ⟨β, rfl⟩ := Pi.exists_eq_add_single_one hi
    refine add_single β i (ih β ?_)
    simpa [sum_add_distrib] using h

/-- An integer vector has `ℓ¹` norm `1` exactly when it is a unit vector or the negative of one. -/
theorem sum_abs_eq_one_iff [Fintype ι] [DecidableEq ι] {z : ι → ℤ} :
    ∑ i, |z i| = 1 ↔ ∃ i, z = Pi.single i 1 ∨ z = -Pi.single i 1 := by
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
    have hsplit := add_sum_erase univ (fun j => |z j|) (mem_univ i)
    have hrest : 0 ≤ ∑ j ∈ univ.erase i, |z j| := sum_nonneg fun j _ => abs_nonneg _
    have hzi : |z i| = 1 := by
      have := abs_pos.2 (abs_ne_zero.1 hi)
      omega
    have hzero : ∀ j ≠ i, z j = 0 := fun j hj => abs_eq_zero.1 <|
      (sum_eq_zero_iff_of_nonneg fun j _ => abs_nonneg (z j)).1 (by omega) j
        (mem_erase.2 ⟨hj, mem_univ j⟩)
    refine ⟨i, eq_or_eq_neg_of_abs_eq hzi |>.imp (fun h => ?_) fun h => ?_⟩ <;>
      ext j <;> obtain rfl | hj := eq_or_ne j i <;> simp [*]
  · rintro ⟨i, rfl | rfl⟩ <;>
      simp [Pi.single_apply, apply_ite, abs_one]

/-- The `ℓ¹` norm of the difference `Pi.single i a - Pi.single j b` of two one-hot vectors at
distinct coordinates is `|a| + |b|`. -/
theorem sum_abs_pi_single_sub_pi_single [Fintype ι] [DecidableEq ι] {R : Type*}
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] {i j : ι} (hij : i ≠ j) (a b : R) :
    ∑ p, |Pi.single (M := fun _ ↦ R) i a p - Pi.single (M := fun _ ↦ R) j b p| = |a| + |b| := by
  rw [sum_eq_add i j hij (fun p _ hp ↦ by simp [Pi.single_eq_of_ne hp.1, Pi.single_eq_of_ne hp.2])
    (by simp) (by simp)]
  simp [hij, hij.symm]

/-- A function on a monoid whose support lies in the units, of which there are finitely many, is
the sum over the units `y` of its value at `y` times the indicator of `y`. -/
theorem eq_sum_units_smul_single_of_support_subset {A M : Type*} [Monoid A] [Fintype Aˣ]
    [DecidableEq A] [NonAssocSemiring M] (f : A → M)
    (hf : Function.support f ⊆ {x | IsUnit x}) :
    f = ∑ y : Aˣ, f y • Pi.single (y : A) 1 := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    simp only [Units.val_inj]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  · rw [Function.notMem_support.1 fun h ↦ hx (hf h)]
    refine (Finset.sum_eq_zero fun y _ ↦ ite_eq_right ?_).symm
    rintro rfl
    exact hx y.isUnit

end TauCeti

namespace Fintype

variable {ι M : Type*} [Fintype ι] [CommMonoid M]

/-- Multiplication of all coordinates as a monoid homomorphism. -/
@[to_additive /-- Summation of all coordinates as an additive homomorphism. -/]
def prodMonoidHom : (ι → M) →* M :=
  ∏ i, Pi.evalMonoidHom (fun _ : ι ↦ M) i

@[to_additive (attr := simp)]
theorem prodMonoidHom_apply (u : ι → M) : prodMonoidHom u = ∏ i, u i := by
  simp [prodMonoidHom]

@[to_additive]
theorem prodMonoidHom_surjective [Nonempty ι] :
    Function.Surjective (prodMonoidHom (ι := ι) (M := M)) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact fun x ↦ ⟨Pi.mulSingle i x, by simp⟩

end Fintype
