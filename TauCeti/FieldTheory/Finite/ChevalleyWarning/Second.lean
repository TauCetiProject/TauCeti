/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.ChevalleyWarning
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.Algebra.MvPolynomial.AffineMap
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Warning's second theorem

Let `K = 𝔽_q` and let `fᵢ`, `i ∈ s`, be polynomials in `n` variables over `K` with
`d = ∑ deg fᵢ` (total degrees). Mathlib's `char_dvd_card_solutions_of_sum_lt` is Warning's first
theorem: for `d < n` the characteristic `p` divides the number `N` of common zeros. This file
proves Warning's second theorem `N ≥ q^(n - d)` when `N ≥ 1`, together with the lemma on
parallel affine subspaces on which it rests: two parallel affine subspaces of dimension at least
`d` meet the common zero set in numbers of points that are congruent modulo `p`.

No `fᵢ` need be nonzero: a zero polynomial has total degree `0` and vanishes everywhere. For
`d ≥ n` the bound is `N ≥ 1`.

## Main results

* `MvPolynomial.card_inter_modEq_of_parallel`: parallel affine subspaces of dimension at
  least `d = ∑ deg fᵢ` meet the common zero set in congruent numbers of points modulo the
  characteristic (Lidl–Niederreiter, Lemma 6.10, for dimension `d`). The number of variables may
  be infinite.
* `MvPolynomial.card_pow_le_card_solutions` (**Warning's second theorem**): if the `fᵢ` have a
  common zero, they have at least `q^(n - d)` common zeros (Lidl–Niederreiter, Theorem 6.11).

## Implementation notes

An affine subspace `a + span(v)` with `v : Fin m → (σ → K)` is parametrized by the affine map
`y ↦ a + ∑ⱼ yⱼ vⱼ`, and the zeros of the system on it are counted through the polynomials pulled
back along this map with Tau Ceti's `AffineMap.compMvPolynomial`, which does not raise total
degrees. Mathlib's `MvPolynomial.sum_eval_eq_zero` applied to
`∏ᵢ (1 - fᵢ^(q-1)) · (y₀^(q-1) - (y₀ - 1)^(q-1))` gives the congruence of the counts on two
parallel slices. For the theorem, take `m ≤ d` maximal such that some parametrized subspace
`U = a + span(v₁, …, vₘ)` has count prime to `p` (then the `vⱼ` are linearly independent, but this
is not needed). If `m = d`, all `q^(n-d)` translates of `U` meet the zero set. If `m < d`, every
affine subspace `a + span(u, v₁, …, vₘ)` larger than `U` meets the zero set outside `U`, and there
are at least `q^(n-m-1) ≥ q^(n-d)` of them, meeting pairwise only in `U`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1997,
  Lemma 6.10, p. 273, and Theorem 6.11 with its proof, p. 274.
* The proof is adapted from B. Braams, `lean-POLY`, file `POLY/FiniteField/ChevalleyWarning.lean`,
  <https://github.com/bjbraams/lean-POLY>.
-/

public section

open Finset

namespace MvPolynomial

section AffineZeroCount

variable {K σ ι : Type*} [Field K]

/-- The affine parametrization `y ↦ a + ∑ⱼ yⱼ vⱼ` of `a + span(v)`. -/
private noncomputable def affineParam {m : ℕ} (a : σ → K) (v : Fin m → σ → K) :
    (Fin m → K) →ᵃ[K] (σ → K) :=
  (Fintype.linearCombination K v).toAffineMap + AffineMap.const K (Fin m → K) a

/-- The value of the affine parametrization. -/
private theorem affineParam_apply {m : ℕ} (a : σ → K) (v : Fin m → σ → K) (y : Fin m → K) :
    affineParam a v y = a + ∑ j, y j • v j := by
  simp [affineParam, Fintype.linearCombination_apply, add_comm]

/-- Pulling a polynomial back along the parametrization of `a + span(v)` does not raise its total
degree. -/
private theorem totalDegree_compMvPolynomial_affineParam_le {m : ℕ} (a : σ → K)
    (v : Fin m → σ → K) (f : MvPolynomial σ K) :
    ((affineParam a v).compMvPolynomial f).totalDegree ≤ f.totalDegree := by
  rw [aeval_unique ((affineParam a v).compMvPolynomial)]
  refine (totalDegree_aeval_le (D := 1) f fun t _ ↦ ?_).trans_eq (mul_one _)
  rw [Function.comp_apply, AffineMap.compMvPolynomial_X]
  exact AffineMap.totalDegree_toMvPolynomial_le _

variable [Fintype K] [DecidableEq K]

/-- The number of `y ∈ K^m` at which all `fᵢ`, `i ∈ s`, vanish at `a + ∑ⱼ yⱼ vⱼ`. -/
private noncomputable def affineZeroCount (s : Finset ι) (f : ι → MvPolynomial σ K) {m : ℕ}
    (a : σ → K) (v : Fin m → σ → K) : ℕ :=
  #{y : Fin m → K | ∀ i ∈ s, eval (affineParam a v y) (f i) = 0}

/-- If the zero count on `a + span(v)` is nonzero, some `a + ∑ⱼ yⱼ vⱼ` is a common zero. -/
private theorem exists_eval_eq_zero_of_affineZeroCount_ne_zero {s : Finset ι}
    {f : ι → MvPolynomial σ K} {m : ℕ} {a : σ → K} {v : Fin m → σ → K}
    (h : affineZeroCount s f a v ≠ 0) :
    ∃ y : Fin m → K, ∀ i ∈ s, eval (a + ∑ j, y j • v j) (f i) = 0 := by
  obtain ⟨y, hy⟩ := card_ne_zero.mp h
  exact ⟨y, by simpa only [affineParam_apply] using (mem_filter.mp hy).2⟩

/-- The zero count on `a + span(v)`, cast to `K`, as a sum of products of `1 - fᵢ^(q-1)`. -/
private theorem cast_affineZeroCount (s : Finset ι) (f : ι → MvPolynomial σ K) {m : ℕ}
    (a : σ → K) (v : Fin m → σ → K) :
    (affineZeroCount s f a v : K) = ∑ y : Fin m → K,
      ∏ i ∈ s, (1 - eval (affineParam a v y) (f i) ^ (Fintype.card K - 1)) := by
  have hq : Fintype.card K - 1 ≠ 0 := by have := Fintype.one_lt_card (α := K); omega
  have h1 (x : K) : 1 - x ^ (Fintype.card K - 1) = if x = 0 then 1 else 0 := by
    split_ifs with hx
    · rw [hx, zero_pow hq, sub_zero]
    · rw [FiniteField.pow_card_sub_one_eq_one x hx, sub_self]
  rw [affineZeroCount, natCast_card_filter]
  refine sum_congr rfl fun y _ ↦ ?_
  simp_rw [h1]
  rw [prod_ite_zero]
  simp

/-- Splitting the zero count of `a + span(u, v)` along the parallel slices `a + c u + span(v)`. -/
private theorem cast_affineZeroCount_cons (s : Finset ι) (f : ι → MvPolynomial σ K) {m : ℕ}
    (a u : σ → K) (v : Fin m → σ → K) :
    (affineZeroCount s f a (Fin.cons u v : Fin (m + 1) → σ → K) : K) =
      ∑ c : K, (affineZeroCount s f (a + c • u) v : K) := by
  simp_rw [cast_affineZeroCount]
  rw [← (Fin.consEquiv fun _ ↦ K).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ ↦ sum_congr rfl fun y _ ↦ ?_
  simp [Fin.consEquiv, affineParam_apply, Fin.sum_univ_succ, add_assoc]

/-- The polynomial `y₀^(q-1) - (y₀ - 1)^(q-1)` in `m + 1` variables over `𝔽_q`: at a point with
first coordinate `c` it is `1` for `c = 1`, `-1` for `c = 0` and `0` otherwise. -/
private noncomputable def sliceIndicator (K : Type*) [Field K] [Fintype K] (m : ℕ) :
    MvPolynomial (Fin (m + 1)) K :=
  X 0 ^ (Fintype.card K - 1) - (X 0 - 1) ^ (Fintype.card K - 1)

omit [DecidableEq K] in
/-- The leading terms of `y₀^(q-1)` and `(y₀ - 1)^(q-1)` cancel. -/
private theorem totalDegree_sliceIndicator_le (m : ℕ) :
    (sliceIndicator K m).totalDegree ≤ Fintype.card K - 2 := by
  set k := Fintype.card K - 2
  have hk : Fintype.card K - 1 = k + 1 := by have := Fintype.one_lt_card (α := K); omega
  have h := add_pow (X 0 : MvPolynomial (Fin (m + 1)) K) (-1) (k + 1)
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
    mul_one, ← sub_eq_add_neg] at h
  have h' : sliceIndicator K m =
      -∑ j ∈ range (k + 1), X 0 ^ j * C ((-1) ^ (k + 1 - j) * ((k + 1).choose j : K)) := by
    rw [sliceIndicator, hk, h]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, mul_assoc]
    ring
  rw [h', totalDegree_neg]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, totalDegree_X_pow, add_zero]
  exact Nat.lt_succ_iff.mp (mem_range.mp hj)

/-- The values of `sliceIndicator`. -/
private theorem eval_sliceIndicator {m : ℕ} (c : K) (y : Fin m → K) :
    eval (Fin.cons c y : Fin (m + 1) → K) (sliceIndicator K m) =
      (if c = 1 then 1 else 0) - (if c = 0 then 1 else 0) := by
  have h1 (x : K) : x ^ (Fintype.card K - 1) = 1 - if x = 0 then 1 else 0 := by
    split_ifs with hx
    · rw [hx, zero_pow (by have := Fintype.one_lt_card (α := K); omega), sub_self]
    · rw [FiniteField.pow_card_sub_one_eq_one x hx, sub_zero]
  simp only [sliceIndicator, map_sub, map_pow, eval_X, map_one, Fin.cons_zero, h1, sub_eq_zero]
  ring

/-- **Parallel slices**: if `∑ deg fᵢ ≤ m`, the zero counts of the `fᵢ` on the parallel affine
subspaces `a + span(v)` and `a + u + span(v)` agree in `K`. -/
private theorem cast_affineZeroCount_add {s : Finset ι} {f : ι → MvPolynomial σ K} {m : ℕ}
    (h : ∑ i ∈ s, (f i).totalDegree ≤ m) (a u : σ → K) (v : Fin m → σ → K) :
    (affineZeroCount s f (a + u) v : K) = affineZeroCount s f a v := by
  set q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  set w : Fin (m + 1) → σ → K := Fin.cons u v
  set P := ∏ i ∈ s, (1 - (affineParam a w).compMvPolynomial (f i) ^ (q - 1))
  set H := sliceIndicator K m
  have hP : P.totalDegree ≤ (q - 1) * m := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc _ ≤ ∑ i ∈ s, (q - 1) * (f i).totalDegree := sum_le_sum fun i _ ↦
          (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_pow _ _).trans
            (Nat.mul_le_mul_left _ (totalDegree_compMvPolynomial_affineParam_le a w _))))
      _ = (q - 1) * ∑ i ∈ s, (f i).totalDegree := (mul_sum ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ h
  have hdeg : (P * H).totalDegree < (q - 1) * Fintype.card (Fin (m + 1)) := by
    refine (totalDegree_mul _ _).trans_lt ?_
    have hH : H.totalDegree ≤ q - 2 := totalDegree_sliceIndicator_le m
    rw [Fintype.card_fin, mul_add, mul_one]
    have : q - 2 < q - 1 := by omega
    omega
  have hsum := sum_eval_eq_zero (P * H) hdeg
  have key (c : K) : ∑ y : Fin m → K, eval (Fin.cons c y : Fin (m + 1) → K) P =
      (affineZeroCount s f (a + c • u) v : K) := by
    rw [cast_affineZeroCount]
    simp [P, w, q, AffineMap.eval_compMvPolynomial, affineParam_apply, Fin.sum_univ_succ,
      add_assoc]
  rw [← (Fin.consEquiv fun _ ↦ K).sum_comp, Fintype.sum_prod_type] at hsum
  have hsplit (c : K) : ∑ y : Fin m → K, eval (Fin.consEquiv (fun _ ↦ K) (c, y)) (P * H) =
      (affineZeroCount s f (a + c • u) v : K) *
        ((if c = 1 then 1 else 0) - (if c = 0 then 1 else 0)) := by
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, map_mul, H, eval_sliceIndicator]
    rw [← sum_mul, key]
  simp only [hsplit, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq',
    mem_univ, ite_true, one_smul, zero_smul, add_zero] at hsum
  exact sub_eq_zero.mp hsum

/-- If every translate `a + u + span(v)` of an affine subspace of dimension at most `m` contains a
common zero of the `fᵢ`, there are at least `q^(n - m)` common zeros. -/
private theorem pow_le_card_of_forall_affineZeroCount_ne_zero [Fintype σ]
    {s : Finset ι} {f : ι → MvPolynomial σ K} {m : ℕ} (a : σ → K) {v : Fin m → σ → K}
    (h : ∀ u, affineZeroCount s f (a + u) v ≠ 0) :
    Fintype.card K ^ (Fintype.card σ - m) ≤
      Nat.card {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} := by
  set W := Submodule.span K (Set.range v)
  have hW : Fintype.card σ - m ≤ Module.finrank K ((σ → K) ⧸ W) := by
    have h := Submodule.finrank_quotient_add_finrank W
    have hr : Module.finrank K W ≤ m := (finrank_range_le_card v).trans_eq (Fintype.card_fin m)
    rw [Module.finrank_fintype_fun_eq_card] at h
    omega
  let F : {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} → (σ → K) ⧸ W := fun z ↦ W.mkQ (z.val - a)
  have hF : Function.Surjective F := by
    intro x
    obtain ⟨u, rfl⟩ := W.mkQ_surjective x
    obtain ⟨y, hy⟩ := exists_eval_eq_zero_of_affineZeroCount_ne_zero (h u)
    have hsub : a + u + ∑ j, y j • v j - a - u = ∑ j, y j • v j := by abel
    refine ⟨⟨a + u + ∑ j, y j • v j, hy⟩, ?_⟩
    simp only [F, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq, hsub]
    exact W.sum_mem fun j _ ↦ W.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  refine (Nat.pow_le_pow_right Fintype.card_pos hW).trans ?_
  rw [← Nat.card_eq_fintype_card (α := K), ← Module.natCard_eq_pow_finrank]
  exact Nat.card_le_card_of_surjective F hF

/-- Let `v` have `m` members and let `a + span(v)` have a zero count not divisible by the
characteristic, while the zero count of every larger affine subspace `a + span(u, v)` is. Then
there are at least `q^(n - m - 1)` common zeros: every such larger subspace contains a zero outside
`a + span(v)`, and these subspaces are the points of the projective space of
`(σ → K) ⧸ span(v)`. -/
private theorem pow_le_card_of_forall_cast_affineZeroCount_cons_eq_zero [Fintype σ]
    {s : Finset ι} {f : ι → MvPolynomial σ K} {m : ℕ} (a : σ → K)
    {v : Fin m → σ → K} (h0 : (affineZeroCount s f a v : K) ≠ 0)
    (h : ∀ u, u ∉ Submodule.span K (Set.range v) →
      (affineZeroCount s f a (Fin.cons u v : Fin (m + 1) → σ → K) : K) = 0) :
    Fintype.card K ^ (Fintype.card σ - (m + 1)) ≤
      Nat.card {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} := by
  set W := Submodule.span K (Set.range v)
  set Z := {x : σ → K // ∀ i ∈ s, eval x (f i) = 0}
  rcases le_or_gt (Fintype.card σ) m with hm | hm
  · obtain ⟨y, hy⟩ := exists_eval_eq_zero_of_affineZeroCount_ne_zero
      fun h' ↦ h0 (by rw [h', Nat.cast_zero])
    have : Nonempty Z := ⟨⟨_, hy⟩⟩
    rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]
    exact Nat.card_pos
  obtain ⟨k, hk, hW⟩ : ∃ k, Fintype.card σ - (m + 1) ≤ k ∧
      Module.finrank K ((σ → K) ⧸ W) = k + 1 := by
    have h := Submodule.finrank_quotient_add_finrank W
    have hr : Module.finrank K W ≤ m := (finrank_range_le_card v).trans_eq (Fintype.card_fin m)
    rw [Module.finrank_fintype_fun_eq_card] at h
    exact ⟨Module.finrank K ((σ → K) ⧸ W) - 1, by omega, by omega⟩
  let F : {z : Z // W.mkQ (z.val - a) ≠ 0} → Projectivization K ((σ → K) ⧸ W) :=
    fun z ↦ Projectivization.mk K _ z.property
  have hF : Function.Surjective F := by
    intro p
    induction p using Projectivization.ind with | h x hx =>
    obtain ⟨u, rfl⟩ := W.mkQ_surjective x
    have hu : u ∉ W := fun hu ↦ hx ((Submodule.Quotient.mk_eq_zero W).mpr hu)
    have h1 := h u hu
    rw [cast_affineZeroCount_cons, ← add_sum_erase _ _ (mem_univ 0), zero_smul,
      add_zero] at h1
    obtain ⟨c, hc, hc0⟩ : ∃ c ∈ (univ : Finset K).erase 0,
        (affineZeroCount s f (a + c • u) v : K) ≠ 0 := by
      by_contra! hall
      rw [sum_eq_zero hall, add_zero] at h1
      exact h0 h1
    obtain ⟨y, hy⟩ := exists_eval_eq_zero_of_affineZeroCount_ne_zero
      fun h' ↦ hc0 (by rw [h', Nat.cast_zero])
    have hsub : a + c • u + ∑ j, y j • v j - a - c • u = ∑ j, y j • v j := by abel
    have hz : W.mkQ (a + c • u + ∑ j, y j • v j - a) = c • W.mkQ u := by
      rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, hsub]
      exact W.sum_mem fun j _ ↦ W.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
    refine ⟨⟨⟨a + c • u + ∑ j, y j • v j, hy⟩, ?_⟩, ?_⟩
    · rw [hz]
      exact smul_ne_zero (ne_of_mem_erase hc) hx
    · exact (Projectivization.mk_eq_mk_iff' ..).mpr ⟨c, hz.symm⟩
  have hP := Projectivization.card_of_finrank K ((σ → K) ⧸ W) hW
  calc Fintype.card K ^ (Fintype.card σ - (m + 1))
      ≤ ∑ i ∈ range (k + 1), Nat.card K ^ i := by
        rw [Nat.card_eq_fintype_card]
        exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range_succ_iff.mpr hk)
    _ = Nat.card (Projectivization K ((σ → K) ⧸ W)) := hP.symm
    _ ≤ Nat.card {z : Z // W.mkQ (z.val - a) ≠ 0} := Nat.card_le_card_of_surjective F hF
    _ ≤ Nat.card Z := Finite.card_subtype_le _

/-- The common zeros of the `fᵢ` on an affine subspace `W` through `a` whose direction is
spanned by the linearly independent family `v` are counted by the parametrization of
`a + span(v)`. -/
private theorem natCard_inter_eq_affineZeroCount {s : Finset ι} {f : ι → MvPolynomial σ K}
    {W : AffineSubspace K (σ → K)} {a : σ → K} (ha : a ∈ W) {m : ℕ} {v : Fin m → σ → K}
    (hv : LinearIndependent K v) (hW : Submodule.span K (Set.range v) = W.direction) :
    Nat.card ↥((W : Set (σ → K)) ∩ {x | ∀ i ∈ s, eval x (f i) = 0}) =
      affineZeroCount s f a v := by
  rw [affineZeroCount, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have hmem (y : Fin m → K) : affineParam a v y ∈ W := by
    rw [affineParam_apply, add_comm, ← vadd_eq_add]
    refine AffineSubspace.vadd_mem_of_mem_direction ?_ ha
    rw [← hW]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine (Nat.card_congr (Equiv.ofBijective
    (fun y ↦ ⟨affineParam a v y.val, hmem y.val, y.property⟩)
    ⟨fun y y' hyy' ↦ Subtype.ext ?_, fun x ↦ ?_⟩)).symm
  · have h := congrArg Subtype.val hyy'
    simp only [affineParam_apply, add_right_inj] at h
    simp_rw [← Fintype.linearCombination_apply K] at h
    exact hv.fintypeLinearCombination_injective h
  · have hx : x.val - a ∈ Submodule.span K (Set.range v) := by
      rw [hW, ← vsub_eq_sub]
      exact AffineSubspace.vsub_mem_direction x.property.1 ha
    obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
    have hxy : affineParam a v y = x.val := by rw [affineParam_apply, hy, add_sub_cancel]
    exact ⟨⟨y, by rw [hxy]; exact x.property.2⟩, Subtype.ext hxy⟩

end AffineZeroCount

variable {K σ ι : Type*} [Field K]

/-- Parallel affine subspaces meet the common zero set of constant polynomials in equally many
points: the zero set is everything or empty, so it is invariant under the translation. -/
private theorem natCard_inter_eq_of_parallel_of_totalDegree_eq_zero {s : Finset ι}
    {f : ι → MvPolynomial σ K} {W₁ W₂ : AffineSubspace K (σ → K)} (hW : W₁.Parallel W₂)
    (hf : ∀ i ∈ s, (f i).totalDegree = 0) :
    Nat.card ↥((W₁ : Set (σ → K)) ∩ {x | ∀ i ∈ s, eval x (f i) = 0}) =
      Nat.card ↥((W₂ : Set (σ → K)) ∩ {x | ∀ i ∈ s, eval x (f i) = 0}) := by
  obtain ⟨u, rfl⟩ := hW
  set S := {x : σ → K | ∀ i ∈ s, eval x (f i) = 0}
  set e := AffineEquiv.constVAdd K (σ → K) u
  have hS : e ⁻¹' S = S := by
    ext x
    refine forall₂_congr fun i hi ↦ ?_
    rw [totalDegree_eq_zero_iff_eq_C.mp (hf i hi), eval_C, eval_C]
  rw [AffineSubspace.coe_map, AffineEquiv.coe_toAffineMap, ← Set.image_inter_preimage, hS,
    Nat.card_image_of_injective e.injective]

variable [Finite K]

/-- **Parallel affine subspaces** (Lidl–Niederreiter, Lemma 6.10, for dimension `d`): if
`W₁ ∥ W₂` are affine subspaces of `𝔽_qⁿ` of dimension at least `d = ∑ deg fᵢ`, they meet the
common zero set of the `fᵢ` in numbers of points that are congruent modulo the characteristic.
Here dimension `n` is allowed, and then `W₁ = W₂` is the whole space or both are empty. The set `σ`
of variables may be infinite; if the `Wᵢ` are infinite-dimensional, their `Module.finrank` is `0`,
so that the hypothesis says that the `fᵢ` are constant, and an infinite set has `Nat.card` equal
to `0`. -/
theorem card_inter_modEq_of_parallel {s : Finset ι} {f : ι → MvPolynomial σ K}
    {W₁ W₂ : AffineSubspace K (σ → K)} (hW : W₁.Parallel W₂)
    (hd : ∑ i ∈ s, (f i).totalDegree ≤ Module.finrank K W₁.direction) :
    Nat.card ↥((W₁ : Set (σ → K)) ∩ {x | ∀ i ∈ s, eval x (f i) = 0}) ≡
      Nat.card ↥((W₂ : Set (σ → K)) ∩ {x | ∀ i ∈ s, eval x (f i) = 0})
        [MOD ringChar K] := by
  classical
  have := Fintype.ofFinite K
  by_cases hfin : Module.Finite K W₁.direction
  swap
  · rw [Module.finrank_of_not_finite hfin, Nat.le_zero, sum_eq_zero_iff] at hd
    rw [natCard_inter_eq_of_parallel_of_totalDegree_eq_zero hW hd]
  rcases (W₁ : Set (σ → K)).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · have h₂ : (W₂ : Set (σ → K)) = ∅ := by
      rw [AffineSubspace.coe_eq_bot_iff] at h ⊢
      rw [h] at hW
      exact AffineSubspace.bot_parallel_iff_eq_bot.mp hW
    rw [h, h₂]
  set m := Module.finrank K W₁.direction
  let b := Module.finBasisOfFinrankEq K W₁.direction (rfl : m = m)
  set v : Fin m → σ → K := fun j ↦ b j
  have hv : LinearIndependent K v := b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hspan : Submodule.span K (Set.range v) = W₁.direction := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
    · rintro _ ⟨j, rfl⟩
      exact (b j).property
    · have h2 : ∑ j, b.equivFun ⟨x, hx⟩ j • v j = x := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using
          congrArg Subtype.val (b.sum_equivFun ⟨x, hx⟩)
      exact (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨_, h2⟩
  have hdir : W₂.direction = W₁.direction := hW.direction_eq.symm
  obtain ⟨u, hu₂⟩ := hW
  have hu : u + a ∈ W₂ := by
    rw [hu₂, AffineSubspace.mem_map]
    exact ⟨a, ha, by simp [vadd_eq_add]⟩
  refine (CharP.natCast_eq_natCast K (ringChar K)).mp ?_
  rw [natCard_inter_eq_affineZeroCount ha hv hspan,
    natCard_inter_eq_affineZeroCount hu hv (hspan.trans hdir.symm), add_comm u a,
    cast_affineZeroCount_add hd]

/-- **Warning's second theorem** (Lidl–Niederreiter, Theorem 6.11): if the polynomials `fᵢ` in
`n` variables over `𝔽_q` have a common zero, they have at least `q^(n - d)` common zeros,
`d = ∑ deg fᵢ`. No `fᵢ` need be nonzero, and for `d ≥ n` the bound is `1`. -/
theorem card_pow_le_card_solutions [Finite σ] {s : Finset ι} {f : ι → MvPolynomial σ K}
    (hN : ∃ x : σ → K, ∀ i ∈ s, eval x (f i) = 0) :
    Nat.card K ^ (Nat.card σ - ∑ i ∈ s, (f i).totalDegree) ≤
      Nat.card {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} := by
  classical
  have := Fintype.ofFinite K
  have := Fintype.ofFinite σ
  obtain ⟨x₀, hx₀⟩ := hN
  set d := ∑ i ∈ s, (f i).totalDegree
  rw [Nat.card_eq_fintype_card (α := K), Nat.card_eq_fintype_card (α := σ)]
  rcases le_or_gt (Fintype.card σ) d with hdn | hdn
  · rw [Nat.sub_eq_zero_of_le hdn, pow_zero]
    have : Nonempty {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} := ⟨⟨x₀, hx₀⟩⟩
    exact Nat.card_pos
  let good : ℕ → Prop := fun m ↦ ∃ (a : σ → K) (v : Fin m → σ → K),
    (affineZeroCount s f a v : K) ≠ 0
  have hgood0 : good 0 := ⟨x₀, Fin.elim0, by
    rw [affineZeroCount, filter_true_of_mem fun y _ ↦ by simpa [affineParam_apply] using hx₀]
    simp⟩
  set m := Nat.findGreatest good d
  obtain ⟨a, v, hav⟩ := Nat.findGreatest_spec (Nat.zero_le d) hgood0
  have hmd : m ≤ d := Nat.findGreatest_le d
  rcases hmd.lt_or_eq with hlt | heq
  · refine (Nat.pow_le_pow_right Fintype.card_pos (by omega)).trans
      (pow_le_card_of_forall_cast_affineZeroCount_cons_eq_zero a hav fun u _ ↦ ?_)
    by_contra hne
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self m) hlt ⟨a, Fin.cons u v, hne⟩
  · rw [← heq]
    refine pow_le_card_of_forall_affineZeroCount_ne_zero a (v := v) fun u h0 ↦ hav ?_
    rw [← cast_affineZeroCount_add heq.ge a u v, h0, Nat.cast_zero]

end MvPolynomial
