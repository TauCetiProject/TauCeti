/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.MDS
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
import TauCeti.InformationTheory.Hamming
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# Generalized Reed–Solomon codes

For a commutative semiring `F`, evaluation points `a : ι → F`, multipliers `v : ι → F` and
`k : ℕ`, the generalized Reed–Solomon code `grsCode a v k` is the image of the polynomials of
degree less than `k` under `p ↦ (v i * p(a i))_i`. The Reed–Solomon code is the case `v = 1`.

Let `F` be a domain. If the points are distinct and the multipliers nonzero, a nonzero polynomial
of degree less than `k` vanishes at fewer than `k` of the points. So the evaluation is injective
on these polynomials when some `k` coordinates have distinct points and nonzero multipliers, and
for `1 ≤ k ≤ n` every nonzero word of the code has weight at least `n - k + 1`. With the Singleton
bound the code is then MDS, of minimum distance exactly `n - k + 1`. Over a field the code with
`n ≤ k` is the whole space.

Over a field, with distinct points and nonzero multipliers, the Euclidean dual of `grsCode a v k`
is the generalized Reed–Solomon code on the same points with parameter `n - k` and multipliers
`u i = (v i * ∏_{j ≠ i} (a i - a j))⁻¹`, that is `(v i)⁻¹` times the nodal weight
`Lagrange.nodalWeight univ a i`. For `p` of degree less than `k` and `r` of degree less than
`n - k` the coefficient of `X ^ (n - 1)` in `p * r` vanishes, and by Lagrange interpolation
(`Lagrange.coeff_eq_sum`) it is the dot product of the two words; the dimensions then agree.

## Main results

* `TauCeti.grsEval a v`: the evaluation map `p ↦ (v i * p(a i))_i`.
* `TauCeti.grsCode a v k`: the generalized Reed–Solomon code.
* `TauCeti.eq_zero_of_grsEval_eq_zero`: a polynomial of degree less than `k` whose word vanishes
  on a set of at least `k` coordinates with distinct points and nonzero multipliers is zero.
* `TauCeti.injOn_grsEval`: under the same hypotheses the evaluation map is injective on the
  polynomials of degree less than `k`.
* `TauCeti.card_filter_grsEval_eq_zero_lt`: the word of a nonzero polynomial of degree less than
  `k` vanishes at fewer than `k` coordinates of such a set.
* `TauCeti.grsCode_zero`: with parameter `0` the code is zero.
* `TauCeti.grsCode_mono`: the code grows with the parameter `k`.
* `TauCeti.finrank_grsCode_of_injOn`: the code has dimension `k` when a set of at least `k`
  coordinates has distinct points and nonzero multipliers.
* `TauCeti.finrank_grsCode`: for `k ≤ n` the code has dimension `k`.
* `TauCeti.card_sub_hammingNorm_grsEval_lt`: the word of a nonzero polynomial of degree less than
  `k` has fewer than `k` zero coordinates, so for `k ≤ n` weight greater than `n - k`.
* `TauCeti.le_hammingMinDist_grsCode`: for `1 ≤ k ≤ n` the minimum distance is at least
  `n - k + 1`.
* `TauCeti.isMDS_grsCode`: for `1 ≤ k ≤ n` the code is MDS.
* `TauCeti.hammingMinDist_grsCode`: for `1 ≤ k ≤ n` the minimum distance is `n - k + 1`.
* `TauCeti.grsCode_eq_top`: over a field, for `n ≤ k` the code is the whole space.
* `TauCeti.grsCode_le_euclideanDual`: the code with parameter `n - k` and the dual multipliers is
  orthogonal to the code with parameter `k`.
* `TauCeti.euclideanDual_grsCode`: the Euclidean dual of a generalized Reed–Solomon code is the
  generalized Reed–Solomon code on the same points with parameter `n - k` and the dual
  multipliers.

## References

* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, Definition 5.2.1,
  Theorem 5.2.4 and Exercise 5.10 (part 1 for the distance, part 2 for the dual).
-/

public section

open Polynomial

namespace TauCeti

section CommSemiring

variable {F ι : Type*} [CommSemiring F]

/-- The evaluation map `p ↦ (v i * p(a i))_i` of the generalized Reed–Solomon code. -/
noncomputable def grsEval (a v : ι → F) : F[X] →ₗ[F] ι → F :=
  LinearMap.pi fun i ↦ v i • leval (a i)

/-- The coordinate `i` of the word of `p` is `v i * p(a i)`. -/
@[simp]
theorem grsEval_apply (a v : ι → F) (p : F[X]) (i : ι) :
    grsEval a v p i = v i * p.eval (a i) := by
  simp only [grsEval, LinearMap.pi_apply, LinearMap.smul_apply, leval_apply, smul_eq_mul]

/-- The generalized Reed–Solomon code with evaluation points `a`, multipliers `v` and dimension
parameter `k`: the words `(v i * p(a i))_i` for the polynomials `p` of degree less than `k`. -/
noncomputable def grsCode (a v : ι → F) (k : ℕ) : LinearCode F ι :=
  (degreeLT F k).map (grsEval a v)

/-- The code is the image of the polynomials of degree less than `k` under `grsEval a v`. -/
theorem grsCode_def (a v : ι → F) (k : ℕ) : grsCode a v k = (degreeLT F k).map (grsEval a v) :=
  (rfl)

variable {a v : ι → F}

/-- A word is in the code if and only if it is the word of a polynomial of degree less than
`k`. -/
@[simp]
theorem mem_grsCode_iff {k : ℕ} {x : ι → F} :
    x ∈ grsCode a v k ↔ ∃ p ∈ degreeLT F k, grsEval a v p = x := by
  rw [grsCode_def, Submodule.mem_map]

/-- With parameter `0` the code is zero: the only polynomial of degree less than `0` is `0`. -/
@[simp]
theorem grsCode_zero (a v : ι → F) : grsCode a v 0 = ⊥ := by
  ext x; simp [mem_degreeLT, eq_comm (a := (0 : ι → F))]

/-- The code grows with the parameter `k`. -/
@[gcongr]
theorem grsCode_mono {k l : ℕ} (h : k ≤ l) : grsCode a v k ≤ grsCode a v l :=
  Submodule.map_mono (degreeLT_mono h)

end CommSemiring

section IsDomain

variable {F ι : Type*} [CommRing F] [IsDomain F] {a v : ι → F}

/-- A polynomial of degree less than `k` is zero if its word vanishes on a set `s` of at least `k`
coordinates with distinct points and nonzero multipliers. -/
theorem eq_zero_of_grsEval_eq_zero {s : Finset ι} (ha : Set.InjOn a s) (hv : ∀ i ∈ s, v i ≠ 0)
    {k : ℕ} {p : F[X]} (hp : p ∈ degreeLT F k) (hk : k ≤ s.card)
    (h : ∀ i ∈ s, grsEval a v p i = 0) : p = 0 := by
  refine eq_zero_of_degree_lt_of_eval_index_eq_zero s ha
    ((mem_degreeLT.1 hp).trans_le (by exact_mod_cast hk)) fun i hi ↦ ?_
  have := h i hi
  rw [grsEval_apply] at this
  exact (mul_eq_zero.1 this).resolve_left (hv i hi)

/-- The evaluation map is injective on the polynomials of degree less than `k`, when a set `s` of
at least `k` coordinates has distinct points and nonzero multipliers. -/
theorem injOn_grsEval {s : Finset ι} (ha : Set.InjOn a s) (hv : ∀ i ∈ s, v i ≠ 0) {k : ℕ}
    (hk : k ≤ s.card) : Set.InjOn (grsEval a v) (degreeLT F k) := by
  intro p hp q hq hpq
  have hks : (k : WithBot ℕ) ≤ s.card := by exact_mod_cast hk
  exact eq_of_degrees_lt_of_eval_index_eq s ha ((mem_degreeLT.1 hp).trans_le hks)
    ((mem_degreeLT.1 hq).trans_le hks) fun i hi ↦ mul_left_cancel₀ (hv i hi) <| by
      simpa only [grsEval_apply] using congrFun hpq i

/-- The word of a nonzero polynomial of degree less than `k` vanishes at fewer than `k`
coordinates of a set `s` with distinct points and nonzero multipliers. -/
theorem card_filter_grsEval_eq_zero_lt [DecidableEq F] {s : Finset ι} (ha : Set.InjOn a s)
    (hv : ∀ i ∈ s, v i ≠ 0) {k : ℕ} {p : F[X]} (hp : p ∈ degreeLT F k) (hp0 : p ≠ 0) :
    Finset.card {i ∈ s | grsEval a v p i = 0} < k :=
  not_le.1 fun hk ↦ hp0 <| eq_zero_of_grsEval_eq_zero
    (ha.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))
    (fun i hi ↦ hv i (Finset.mem_filter.1 hi).1) hp hk fun _ hi ↦ (Finset.mem_filter.1 hi).2

/-- The generalized Reed–Solomon code has dimension `k`, when a set `s` of at least `k` coordinates
has distinct points and nonzero multipliers. -/
theorem finrank_grsCode_of_injOn {s : Finset ι} (ha : Set.InjOn a s) (hv : ∀ i ∈ s, v i ≠ 0)
    {k : ℕ} (hk : k ≤ s.card) : Module.finrank F (grsCode a v k) = k := by
  rw [grsCode_def, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj, finrank_degreeLT]
  exact fun p q hpq ↦ Subtype.ext (injOn_grsEval ha hv hk p.property q.property hpq)

variable [Fintype ι]

/-- For `k ≤ n` the generalized Reed–Solomon code has dimension `k`, when the points are distinct
and the multipliers nonzero. -/
theorem finrank_grsCode (ha : Function.Injective a) (hv : ∀ i, v i ≠ 0) {k : ℕ}
    (hk : k ≤ Fintype.card ι) : Module.finrank F (grsCode a v k) = k :=
  finrank_grsCode_of_injOn (s := Finset.univ) ha.injOn (fun i _ ↦ hv i) hk

/-- The word of a nonzero polynomial of degree less than `k` has fewer than `k` zero coordinates,
that is `n - wt < k` where `wt` is its weight, when the points are distinct and the multipliers
nonzero. So for `k ≤ n` its weight is greater than `n - k`. -/
theorem card_sub_hammingNorm_grsEval_lt [DecidableEq F] (ha : Function.Injective a)
    (hv : ∀ i, v i ≠ 0) {k : ℕ} {p : F[X]} (hp : p ∈ degreeLT F k) (hp0 : p ≠ 0) :
    Fintype.card ι - hammingNorm (grsEval a v p) < k := by
  -- The word vanishes at fewer than `k` coordinates.
  have hz := card_filter_grsEval_eq_zero_lt (s := Finset.univ) ha.injOn (fun i _ ↦ hv i) hp hp0
  have h := card_filter_eq_add_hammingDist (grsEval a v p) 0
  simp only [Pi.zero_apply, hammingDist_zero_right] at h
  omega

/-- For `1 ≤ k ≤ n` every nonzero word of the generalized Reed–Solomon code has weight at least
`n - k + 1`, so its minimum distance is at least `n - k + 1`, when the points are distinct and the
multipliers nonzero. -/
theorem le_hammingMinDist_grsCode [DecidableEq F] (ha : Function.Injective a)
    (hv : ∀ i, v i ≠ 0) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card ι) :
    Fintype.card ι - k + 1 ≤ (grsCode a v k : Set (ι → F)).hammingMinDist := by
  -- The code has dimension `k ≥ 1`, so it is not zero.
  have hne : (grsCode a v k).toAddSubgroup ≠ ⊥ := fun h ↦ by
    have hk' := finrank_grsCode ha hv hkn
    rw [Submodule.toAddSubgroup_injective (h.trans Submodule.bot_toAddSubgroup.symm),
      finrank_bot] at hk'
    omega
  rw [← Submodule.coe_toAddSubgroup]
  refine (Set.le_hammingMinDist_iff_hammingNorm hne).2 fun x hx hx0 ↦ ?_
  obtain ⟨p, hp, rfl⟩ := mem_grsCode_iff.1 (Submodule.mem_toAddSubgroup _ |>.1 hx)
  have := card_sub_hammingNorm_grsEval_lt ha hv hp fun h ↦ hx0 (by rw [h, map_zero])
  omega

/-- For `1 ≤ k ≤ n` the generalized Reed–Solomon code is MDS, when the points are distinct and the
multipliers nonzero. -/
theorem isMDS_grsCode [DecidableEq F] (ha : Function.Injective a) (hv : ∀ i, v i ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ Fintype.card ι) : IsMDS (grsCode a v k) := by
  have := le_hammingMinDist_grsCode ha hv hk hkn
  rw [isMDS_iff_card_add_one_le, finrank_grsCode ha hv hkn]
  omega

/-- For `1 ≤ k ≤ n` the minimum distance of the generalized Reed–Solomon code is `n - k + 1`, when
the points are distinct and the multipliers nonzero. -/
theorem hammingMinDist_grsCode [DecidableEq F] (ha : Function.Injective a) (hv : ∀ i, v i ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card ι) :
    (grsCode a v k : Set (ι → F)).hammingMinDist = Fintype.card ι - k + 1 := by
  rw [(isMDS_grsCode ha hv hk hkn).hammingMinDist_eq, finrank_grsCode ha hv hkn]
  omega

end IsDomain

/-- Over a field, for `n ≤ k` the generalized Reed–Solomon code is the whole space, when the
points are distinct and the multipliers nonzero. -/
theorem grsCode_eq_top {F ι : Type*} [Field F] [Fintype ι] {a v : ι → F}
    (ha : Function.Injective a) (hv : ∀ i, v i ≠ 0) {k : ℕ} (hk : Fintype.card ι ≤ k) :
    grsCode a v k = ⊤ := by
  have hn : grsCode a v (Fintype.card ι) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    rw [finrank_grsCode ha hv le_rfl, Module.finrank_fintype_fun_eq_card]
  rw [eq_top_iff, ← hn]
  exact grsCode_mono hk

section Dual

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] {a v : ι → F}

/-- The generalized Reed–Solomon code with points `a`, parameter `n - k` and multipliers
`u i = (v i)⁻¹ * Lagrange.nodalWeight univ a i = (v i * ∏_{j ≠ i} (a i - a j))⁻¹` is orthogonal
to the code with points `a`, parameter `k` and multipliers `v`, when the points are distinct and
the multipliers `v i` nonzero. -/
theorem grsCode_le_euclideanDual (ha : Function.Injective a) (hv : ∀ i, v i ≠ 0) (k : ℕ) :
    grsCode a (fun i ↦ (v i)⁻¹ * Lagrange.nodalWeight Finset.univ a i) (Fintype.card ι - k) ≤
      (grsCode a v k).euclideanDual := by
  rintro _ hx
  obtain ⟨r, hr, rfl⟩ := mem_grsCode_iff.1 hx
  refine Submodule.mem_euclideanDual.2 fun _ hy ↦ ?_
  obtain ⟨p, hp, rfl⟩ := mem_grsCode_iff.1 hy
  -- The product `p * r` has degree less than `n - 1`.
  have hpr : p * r ∈ degreeLT F (Fintype.card ι - 1) := by
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hpk := (natDegree_lt_iff_degree_lt hp0).2 (mem_degreeLT.1 hp)
    have hrk := (natDegree_lt_iff_degree_lt hr0).2 (mem_degreeLT.1 hr)
    exact mul_mem_degreeLT_of_natDegree_le (k := k - 1) (by omega) (by omega)
      (by rwa [show Fintype.card ι - 1 - (k - 1) = Fintype.card ι - k by omega])
  -- By Lagrange interpolation at the `n` distinct points, its coefficient of `X ^ (n - 1)`, which
  -- is `0`, is the dot product of the two words.
  have hcoeff := Lagrange.coeff_eq_sum (s := Finset.univ) ha.injOn
    ((mem_degreeLT.1 hpr).trans_le (by exact_mod_cast Nat.sub_le _ _))
  rw [Finset.card_univ, coeff_eq_zero_of_degree_lt (mem_degreeLT.1 hpr)] at hcoeff
  rw [hcoeff, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [grsEval_apply, grsEval_apply, eval_mul, Lagrange.nodalWeight, Finset.prod_inv_distrib]
  field_simp [hv i]

/-- The Euclidean dual of the generalized Reed–Solomon code with distinct points `a`, nonzero
multipliers `v` and parameter `k` is the generalized Reed–Solomon code with the same points,
parameter `n - k` and multipliers
`u i = (v i)⁻¹ * Lagrange.nodalWeight univ a i = (v i * ∏_{j ≠ i} (a i - a j))⁻¹`. -/
theorem euclideanDual_grsCode (ha : Function.Injective a) (hv : ∀ i, v i ≠ 0) (k : ℕ) :
    (grsCode a v k).euclideanDual =
      grsCode a (fun i ↦ (v i)⁻¹ * Lagrange.nodalWeight Finset.univ a i) (Fintype.card ι - k) := by
  rcases le_total (Fintype.card ι) k with hk | hk
  · -- The code is the whole space, its dual is zero and `n - k = 0`.
    rw [grsCode_eq_top ha hv hk, Submodule.euclideanDual_top_eq_bot, Nat.sub_eq_zero_of_le hk,
      grsCode_zero]
  -- Both codes have dimension `n - k`.
  refine (Submodule.eq_of_le_of_finrank_eq (grsCode_le_euclideanDual ha hv k) ?_).symm
  have := Submodule.finrank_add_finrank_euclideanDual (grsCode a v k)
  rw [finrank_grsCode ha hv hk] at this
  rw [finrank_grsCode ha (fun i ↦ mul_ne_zero (inv_ne_zero (hv i))
    (Lagrange.nodalWeight_ne_zero ha.injOn (Finset.mem_univ i))) (Nat.sub_le _ _)]
  omega

end Dual

end TauCeti
