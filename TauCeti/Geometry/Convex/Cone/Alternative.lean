/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Matrix.DotProduct
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Theorems of the alternative for nonnegative vectors

This file proves the classical theorems of the alternative of Gordan, Stiemke and Tucker over an
arbitrary linearly ordered field, and Tucker's theorem for free `ℤ`-modules.

For a finite family of vectors `a j` in a vector space over a linearly ordered field `K`,
*Gordan's theorem* says that either some linear functional is strictly positive on every `a j`,
or the family admits a nontrivial linear relation with nonnegative coefficients, and not both.
Applied to the images of the coordinate vectors in a quotient `(ι → K) ⧸ S`, it becomes
*Stiemke's theorem*: a subspace `S` contains no nonzero nonnegative vector exactly when some
strictly positive vector is orthogonal to all of `S`. Both are consequences of *Tucker's key
lemma*, which for each index `k` produces a nonnegative relation `x` and a functional `y` that is
nonnegative on the family, one of them strictly positive at `k`. Summing these over all `k` gives
*Tucker's theorem*: a single nonnegative relation `x` and a single functional `y`, nonnegative on
the family, such that `x j + y (a j) > 0` for every `j`. Unlike Mathlib's separation-based Farkas
lemma `ProperCone.hyperplane_separation`, these results apply over `ℚ`.

Clearing denominators in rational coordinates turns Tucker's theorem into a statement about a
finite family in a free `ℤ`-module, with a relation with natural-number coefficients and an
integer-valued functional. In toric geometry this integral form produces the character separating
two cones along their common face.

The integer-lattice form of Stiemke's theorem is proved in
`TauCeti.Algebra.Group.AddSubgroup.PositiveWeights`. The equivalent finiteness condition for
nonnegative vectors in cosets is proved in `TauCeti.Algebra.Group.AddSubgroup.NonnegativeCoset`.

These results supply the field-level alternative needed for the integer-lattice admissibility
lemmas of Heegaard Floer theory.

## Main declarations

* `TauCeti.exists_nonneg_sum_smul_eq_zero_and_coeff_add_dual_pos_at`: Tucker's key lemma.
* `TauCeti.exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_dual_pos`: Tucker's theorem.
* `TauCeti.exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_apply_pos`: Tucker's theorem for
  a finite family of linear functionals, with the functional on the dual realized as evaluation
  at a vector.
* `TauCeti.exists_nat_sum_nsmul_eq_zero_and_forall_coeff_add_dual_pos`: Tucker's theorem for a
  finite family in a free `ℤ`-module.
* `TauCeti.exists_addMonoidHom_int_forall_mem_closure`: on a finitely generated submonoid of a free
  `ℤ`-module, a nonnegative homomorphism to an ordered group has an integral approximation with the
  same signs.
* `TauCeti.exists_forall_dual_pos_iff`: Gordan's theorem.
* `TauCeti.span_eq_top_and_exists_pos_sum_smul_eq_iff`: a finite family spans and `a` is a strictly
  positive combination of it exactly when every nonzero functional nonnegative on the family is
  strictly positive at `a`.
* `Submodule.exists_pos_dotProduct_eq_zero_iff`: Stiemke's theorem for a subspace of
  `ι → K`.

## References

* A. W. Tucker, *Dual systems of homogeneous linear relations*, in *Linear Inequalities and
  Related Systems*, Annals of Mathematics Studies 38, 1956, Lemma 1.
* C. G. Broyden, *A simple algebraic proof of Farkas's lemma and related theorems*, Optimization
  Methods and Software 8 (1998).
* P. Ozsváth, Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. 159 (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), Lemmas 4.12 and 4.13.
-/

public section

namespace TauCeti

variable {ι K V : Type*}

section Field

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V] [Module K V]

/-- Tucker's key lemma for the vectors indexed by `insert k s`. -/
private theorem exists_nonneg_sum_smul_eq_zero_and_coeff_add_dual_pos_at_of_finset [DecidableEq ι]
    (k : ι)
    (s : Finset ι) (a : ι → V) :
    ∃ x : ι → K, ∃ y : Module.Dual K V, (∀ j ∈ insert k s, 0 ≤ x j ∧ 0 ≤ y (a j)) ∧
      ∑ j ∈ insert k s, x j • a j = 0 ∧ 0 < x k + y (a k) := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    by_cases ha : a k = 0
    · exact ⟨Pi.single k 1, 0, by simp, by simp [ha], by simp⟩
    · obtain ⟨y, hy⟩ := Module.Projective.exists_dual_eq_one K ha
      exact ⟨0, y, by simp [hy], by simp, by simp [hy]⟩
  | insert n s hn ih =>
    by_cases hnk : n = k
    · subst hnk
      simpa only [Finset.insert_idem] using ih a
    have hn' : n ∉ insert k s := by simp [hn, hnk]
    have hne : ∀ j ∈ insert k s, j ≠ n := fun j hj h => hn' (h ▸ hj)
    rw [Finset.insert_comm]
    obtain ⟨x, y, hxy, hsum, hpos⟩ := ih a
    by_cases hy : 0 ≤ y (a n)
    · -- `y` is already nonnegative on the new vector: extend `x` by zero.
      refine ⟨Function.update x n 0, y, Finset.forall_mem_insert _ _ _ |>.2 ⟨by simp [hy],
        fun j hj => by simpa [Function.update_of_ne (hne j hj)] using hxy j hj⟩, ?_, ?_⟩
      · rw [Finset.sum_insert hn', Function.update_self, zero_smul, zero_add, ← hsum]
        exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (hne j hj)]
      · rwa [Function.update_of_ne (Ne.symm hnk)]
    · -- Otherwise project the old vectors along `a n` onto `ker y` and apply the induction
      -- hypothesis to the projected family `b j = a j + c j • a n`, where `y (b j) = 0`.
      push Not at hy
      set d := y (a n)
      have hd : d ≠ 0 := hy.ne
      set c : ι → K := fun j => -y (a j) / d
      have hc : ∀ j ∈ insert k s, 0 ≤ c j := fun j hj =>
        div_nonneg_of_nonpos (neg_nonpos.2 (hxy j hj).2) hy.le
      obtain ⟨u, z, huz, hsum', hpos'⟩ := ih fun j => a j + c j • a n
      set w : Module.Dual K V := z + (-z (a n) / d) • y
      have hw : ∀ j, w (a j) = z (a j + c j • a n) := fun j => by
        simp only [w, c, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
          smul_eq_mul]
        field_simp
      refine ⟨Function.update u n (∑ j ∈ insert k s, c j * u j), w, ?_, ?_, ?_⟩
      · refine Finset.forall_mem_insert _ _ _ |>.2 ⟨⟨?_, by simp [w, d, hd]⟩, fun j hj => ?_⟩
        · simpa using Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (huz i hi).1
        · simpa only [Function.update_of_ne (hne j hj), hw] using huz j hj
      · rw [Finset.sum_insert hn', Function.update_self, ← hsum', Finset.sum_smul]
        simp only [smul_add, smul_smul, Finset.sum_add_distrib]
        rw [add_comm]
        congr 1
        · exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (hne j hj)]
        · exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
      · simpa only [Function.update_of_ne (Ne.symm hnk), hw] using hpos'

/-- **Tucker's key lemma.** For a finite family of vectors `a j` and an index `k`, there are a
nonnegative linear relation `x` among the `a j` and a linear functional `y` that is nonnegative on
every `a j`, such that `x k + y (a k) > 0`: either `a k` occurs in a nonnegative relation, or some
functional nonnegative on the family is strictly positive on `a k`. -/
theorem exists_nonneg_sum_smul_eq_zero_and_coeff_add_dual_pos_at [Fintype ι] (a : ι → V) (k : ι) :
    ∃ x : ι → K, ∃ y : Module.Dual K V, 0 ≤ x ∧ ∑ j, x j • a j = 0 ∧ (∀ j, 0 ≤ y (a j)) ∧
      0 < x k + y (a k) := by
  classical
  obtain ⟨x, y, hxy, hsum, hpos⟩ :=
    exists_nonneg_sum_smul_eq_zero_and_coeff_add_dual_pos_at_of_finset (K := K) k
      (Finset.univ.erase k) a
  rw [Finset.insert_erase (Finset.mem_univ k)] at hxy hsum
  exact ⟨x, y, fun j => (hxy j (Finset.mem_univ j)).1, hsum,
    fun j => (hxy j (Finset.mem_univ j)).2, hpos⟩

/-- **Tucker's theorem.** For a finite family of vectors `a j` there are a nonnegative linear
relation `x` among the `a j` and a linear functional `y` that is nonnegative on every `a j`, such
that `x j + y (a j) > 0` for every `j`: each vector either occurs in the relation or is strictly
positive under `y`. -/
theorem exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_dual_pos [Fintype ι] (a : ι → V) :
    ∃ x : ι → K, ∃ y : Module.Dual K V, 0 ≤ x ∧ ∑ j, x j • a j = 0 ∧ (∀ j, 0 ≤ y (a j)) ∧
      ∀ j, 0 < x j + y (a j) := by
  -- Add up the relations and functionals given by Tucker's key lemma at every index.
  choose x y hx hsum hy hpos using
    exists_nonneg_sum_smul_eq_zero_and_coeff_add_dual_pos_at (K := K) a
  refine ⟨∑ k, x k, ∑ k, y k, Finset.sum_nonneg fun k _ ↦ hx k, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · simp only [Finset.sum_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ ↦ hsum k
  · rw [LinearMap.sum_apply]
    exact Finset.sum_nonneg fun k _ ↦ hy k j
  · rw [Finset.sum_apply, LinearMap.sum_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_pos' (fun k _ ↦ add_nonneg (hx k j) (hy k j)) ⟨j, Finset.mem_univ j, hpos j⟩

/-- **Tucker's theorem for linear functionals.** For a finite family of linear functionals `a j`
on `V` there are a nonnegative linear relation `x` among the `a j` and a vector `v` at which every
`a j` is nonnegative, such that `x j + a j v > 0` for every `j`. This is Tucker's theorem in the
dual of `V`, whose functional on the dual is realized as evaluation at a vector; `V` need not be
finite-dimensional. -/
theorem exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_apply_pos [Fintype ι]
    (a : ι → Module.Dual K V) :
    ∃ x : ι → K, ∃ v : V, 0 ≤ x ∧ ∑ j, x j • a j = 0 ∧ (∀ j, 0 ≤ a j v) ∧
      ∀ j, 0 < x j + a j v := by
  -- Apply Tucker's theorem in the finite-dimensional span `W` of the `a j`, every linear
  -- functional on which is evaluation at a vector of `V`.
  set W := Submodule.span K (Set.range a)
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range a)
  let a' : ι → W := fun j ↦ ⟨a j, Submodule.subset_span (Set.mem_range_self j)⟩
  obtain ⟨x, y, hx, hsum, hy, hpos⟩ :=
    exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_dual_pos (K := K) a'
  obtain ⟨q, hq⟩ := (Subspace.quotDualCoannihilatorToDual_bijective W).2 y
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hyv (j : ι) : y (a' j) = a j v := by
    rw [← hq, Submodule.quotDualCoannihilatorToDual_apply]
  refine ⟨x, v, hx, ?_, fun j ↦ hyv j ▸ hy j, fun j ↦ hyv j ▸ hpos j⟩
  simpa [a'] using congrArg Subtype.val hsum

/-- **Gordan's theorem.** Some linear functional is strictly positive on every vector of a finite
family exactly when the only nonnegative linear relation among the vectors is the trivial one. -/
theorem exists_forall_dual_pos_iff [Fintype ι] (a : ι → V) :
    (∃ y : Module.Dual K V, ∀ j, 0 < y (a j)) ↔
      ∀ x : ι → K, 0 ≤ x → ∑ j, x j • a j = 0 → x = 0 := by
  constructor
  · rintro ⟨y, hy⟩ x hx hsum
    refine (dotProduct_eq_zero_iff_of_pos hy hx).1 ?_
    simpa [dotProduct, mul_comm] using congrArg y hsum
  · intro h
    obtain ⟨x, y, hx, hsum, -, hpos⟩ :=
      exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_dual_pos (K := K) a
    exact ⟨y, fun j => by simpa [h x hx hsum] using hpos j⟩

/-- **Positive combinations and positive functionals.** A finite family `v` spans `V` and `a` is a
linear combination of `v` with strictly positive coefficients if and only if every nonzero linear
functional that is nonnegative on `v` is strictly positive at `a`.

In a finite-dimensional real space both sides say that `a` lies in the interior of the convex cone
generated by `v`. -/
theorem span_eq_top_and_exists_pos_sum_smul_eq_iff [Fintype ι] (v : ι → V) (a : V) :
    (Submodule.span K (Set.range v) = ⊤ ∧ ∃ c : ι → K, (∀ i, 0 < c i) ∧ ∑ i, c i • v i = a) ↔
      ∀ f : Module.Dual K V, f ≠ 0 → (∀ i, 0 ≤ f (v i)) → 0 < f a := by
  constructor
  · rintro ⟨hspan, c, hc, rfl⟩ f hf hfv
    -- A nonzero functional does not vanish on the spanning family `v`.
    obtain ⟨i, hi⟩ : ∃ i, f (v i) ≠ 0 := by
      by_contra! h
      exact hf (LinearMap.ext_on_range hspan h)
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hc j).le (hfv j))
      ⟨i, Finset.mem_univ i, mul_pos (hc i) ((hfv i).lt_of_ne' hi)⟩
  · intro h
    refine ⟨?_, ?_⟩
    · -- If `v` does not span, both `f` and `-f` are nonnegative on `v` for some `f ≠ 0`.
      by_contra hspan
      obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hspan)
      have hv (i : ι) : f (v i) = 0 :=
        LinearMap.mem_ker.1 (hle (Submodule.subset_span (Set.mem_range_self i)))
      have h₁ := h f hf fun i ↦ (hv i).ge
      have h₂ := h (-f) (neg_ne_zero.2 hf) fun i ↦ by simp [hv i]
      rw [LinearMap.neg_apply] at h₂
      linarith
    · -- Apply Tucker's theorem to `-a` and the vectors `v i`: the functional it gives is zero,
      -- so all coefficients of the relation are positive.
      obtain ⟨x, y, -, hsum, hy, hpos⟩ :=
        exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_dual_pos (K := K)
          (fun j : Option ι ↦ j.elim (-a) v)
      have hy0 : y = 0 := by
        by_contra hy0
        have h₁ := h y hy0 fun i ↦ by simpa only [Option.elim_some] using hy (some i)
        have h₂ := hy none
        simp only [Option.elim_none, map_neg] at h₂
        linarith
      simp only [hy0, LinearMap.zero_apply, add_zero] at hpos
      refine ⟨fun i ↦ (x none)⁻¹ * x (some i),
        fun i ↦ mul_pos (inv_pos.2 (hpos none)) (hpos (some i)), ?_⟩
      rw [Fintype.sum_option, Option.elim_none, smul_neg, neg_add_eq_zero] at hsum
      simp only [Option.elim_some] at hsum
      simp only [mul_smul, ← Finset.smul_sum]
      rw [← hsum, inv_smul_smul₀ (hpos none).ne']

end Field

section Field

variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Stiemke's theorem.** A subspace `S` of `ι → K` contains no nonzero nonnegative vector
exactly when some vector with strictly positive coordinates is orthogonal to all of `S`. -/
theorem _root_.Submodule.exists_pos_dotProduct_eq_zero_iff (S : Submodule K (ι → K)) :
    (∃ c : ι → K, (∀ i, 0 < c i) ∧ ∀ x ∈ S, c ⬝ᵥ x = 0) ↔ ∀ x ∈ S, 0 ≤ x → x = 0 := by
  classical
  constructor
  · rintro ⟨c, hc, hS⟩ x hx hx0
    exact (dotProduct_eq_zero_iff_of_pos hc hx0).1 (hS x hx)
  · intro h
    -- Apply Gordan's theorem to the images of the coordinate vectors in `(ι → K) ⧸ S`.
    have hmk : ∀ x : ι → K, ∑ j, x j • S.mkQ (Pi.single j 1) = S.mkQ x := fun x => by
      conv_rhs => rw [pi_eq_sum_univ' x]
      simp only [map_sum, map_smul]
    obtain ⟨y, hy⟩ := (exists_forall_dual_pos_iff fun j => S.mkQ (Pi.single j 1)).2
      fun x hx hsum => h x ((Submodule.Quotient.mk_eq_zero S).1 ((hmk x).symm.trans hsum)) hx
    refine ⟨fun j => y (S.mkQ (Pi.single j 1)), hy, fun x hx => ?_⟩
    have := congrArg y (hmk x)
    simp only [map_sum, map_smul, smul_eq_mul, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero S).2 hx, map_zero] at this
    simpa [dotProduct, mul_comm] using this

end Field

section Int

variable {N : Type*} [AddCommGroup N] [Module.Free ℤ N]

/-- **Tucker's theorem over the integers.** For a finite family of vectors `a j` in a free
`ℤ`-module there are a linear relation `∑ j, x j • a j = 0` with natural-number coefficients and an
integer-valued additive functional `m` that is nonnegative on every `a j`, such that
`x j + m (a j) > 0` for every `j`. -/
theorem exists_nat_sum_nsmul_eq_zero_and_forall_coeff_add_dual_pos [Fintype ι]
    (a : ι → N) :
    ∃ (x : ι → ℕ) (m : N →+ ℤ), ∑ j, x j • a j = 0 ∧ (∀ j, 0 ≤ m (a j)) ∧
      ∀ j, 0 < (x j : ℤ) + m (a j) := by
  classical
  let b := Module.Free.chooseBasis ℤ N
  -- A finite set of basis indices carrying the coordinates of all the vectors `a j`.
  let S : Finset (Module.Free.ChooseBasisIndex ℤ N) :=
    Finset.univ.biUnion fun j ↦ (b.repr (a j)).support
  have hS : ∀ j k, k ∉ S → b.repr (a j) k = 0 := fun j k hk ↦ by
    by_contra h
    exact hk (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩)
  -- Rational coordinates (on `S`) of lattice vectors with respect to an integral basis.
  let e : N →+ (S → ℚ) := AddMonoidHom.mk' (fun n k ↦ (b.repr n k.val : ℚ)) fun n n' ↦ by
    ext k
    simp
  obtain ⟨X, Y, hX, hsum, hY, hpos⟩ :=
    exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_dual_pos (K := ℚ) fun j ↦ e (a j)
  -- Clear the denominators of the relation and of the values of the functional on the
  -- coordinate vectors, by positive integers `D` and `E`.
  obtain ⟨⟨D, hD⟩, hDX⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.pos ℤ) X
  obtain ⟨⟨E, hE⟩, hEY⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.pos ℤ)
    fun k ↦ Y (Pi.single k 1)
  choose z hz using hDX
  choose w hw using hEY
  simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at hz hw
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have hE' : (0 : ℚ) < E := by exact_mod_cast hE
  let x : ι → ℕ := fun j ↦ (z j).toNat
  have hx : ∀ j, (x j : ℚ) = D * X j := fun j ↦ by
    have : (0 : ℚ) ≤ z j := by rw [hz]; exact mul_nonneg hD'.le (hX j)
    rw [← hz]
    exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast this)
  let m : N →+ ℤ := (∑ k : S, w k • b.coord k.val).toAddMonoidHom
  have hm : ∀ n, (m n : ℚ) = E * Y (e n) := fun n ↦ by
    conv_rhs => rw [pi_eq_sum_univ' (e n)]
    simp only [m, LinearMap.toAddMonoidHom_coe, LinearMap.sum_apply, LinearMap.smul_apply,
      Int.cast_sum, Int.cast_mul, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hw k]
    simp only [e, AddMonoidHom.mk'_apply, Module.Basis.coord_apply]
    ring
  refine ⟨x, m, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · apply b.repr.injective
    ext k
    by_cases hk : k ∈ S
    · have h := congrFun hsum ⟨k, hk⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      have : ((b.repr (∑ j, x j • a j) k : ℤ) : ℚ) = 0 := by
        rw [← mul_zero (D : ℚ), ← h]
        simp [Finset.mul_sum, e, ← mul_assoc, hx]
      simpa using (by exact_mod_cast this : b.repr (∑ j, x j • a j) k = 0)
    · simp [hS _ _ hk]
  · have : (0 : ℚ) ≤ m (a j) := by
      rw [hm]
      exact mul_nonneg hE'.le (hY j)
    exact_mod_cast this
  · have : (0 : ℚ) < x j + m (a j) := by
      rw [hm, hx]
      rcases (hX j).lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos hD' h) (mul_nonneg hE'.le (hY j))
      · simpa [← h] using mul_pos hE' (by simpa [← h] using hpos j)
    exact_mod_cast this

/-- **Integral approximation of a homomorphism to an ordered group.** Let `f` be a homomorphism from
a free `ℤ`-module to an ordered commutative group, and let `f` be nonnegative on a finite set `S`.
Then there is a homomorphism `m` to `ℤ` that is nonnegative on the submonoid generated by `S`, and
that is positive at each element of this submonoid at which `f` is positive. -/
theorem exists_addMonoidHom_int_forall_mem_closure {G : Type*} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] (f : N →+ G) {S : Set N} (hS : S.Finite) (hf : ∀ s ∈ S, 0 ≤ f s) :
    ∃ m : N →+ ℤ, ∀ n ∈ AddSubmonoid.closure S, 0 ≤ m n ∧ (0 < f n → 0 < m n) := by
  have : Fintype S := hS.fintype
  obtain ⟨x, m, hx, hm, hpos⟩ :=
    exists_nat_sum_nsmul_eq_zero_and_forall_coeff_add_dual_pos ((↑) : S → N)
  -- The relation forces `f` to vanish at the members of `S` with a positive coefficient.
  have hzero (s : S) (hs : m s = 0) : f s = 0 := by
    have hxs : x s ≠ 0 := fun h ↦ by simpa [h, hs] using hpos s
    have hsum : ∑ j, x j • f j = 0 := by simpa using congrArg f hx
    have hxf : x s • f s = 0 := (Finset.sum_eq_zero_iff_of_nonneg
      fun (j : S) _ ↦ nsmul_nonneg (hf j j.property) (x j)).mp hsum s (Finset.mem_univ s)
    exact (hf s s.property).antisymm' (hxf ▸ le_self_nsmul (hf s s.property) hxs)
  have key (n : N) (hn : n ∈ AddSubmonoid.closure S) : 0 ≤ m n ∧ (m n = 0 → f n = 0) := by
    induction hn using AddSubmonoid.closure_induction with
    | mem s hs => exact ⟨hm ⟨s, hs⟩, hzero ⟨s, hs⟩⟩
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add, map_add]
      refine ⟨add_nonneg ha.1 hb.1, fun h ↦ ?_⟩
      obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg_left ha.1 hb.1).mp h
      rw [ha.2 h₁, hb.2 h₂, add_zero]
  exact ⟨m, fun n hn ↦ ⟨(key n hn).1, fun h ↦
    (key n hn).1.lt_of_ne fun h₀ ↦ h.ne' ((key n hn).2 h₀.symm)⟩⟩

end Int

end TauCeti
