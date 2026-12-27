/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.CdIndex.AbIndex
public import TauCeti.Combinatorics.Enumerative.CdIndex.FlagHSpan
public import TauCeti.Combinatorics.Enumerative.CdIndex.Substitution
import TauCeti.Combinatorics.Enumerative.CdIndex.Existence
import TauCeti.Combinatorics.Enumerative.CdIndex.Join
import TauCeti.Combinatorics.Enumerative.CdIndex.Polygon
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.PolygonFace
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.PosetJoin

/-!
# The dimension of the span of the flag h-vectors of Eulerian posets

**Bayer–Billera theorem.** For `n ≥ 1` the flag h-vectors of the Eulerian posets of rank `n`,
extended by zero outside the subsets of `{1, …, n - 1}` (`TauCeti.eulerianFlagHVectors n`), span
a space of dimension the Fibonacci number `Nat.fib n` over `ℚ`, and their affine span has
dimension `Nat.fib n - 1`.

Encoding a flag vector as its ab-polynomial (`TauCeti.flagPolynomial`) is injective on vectors
extended by zero, so it suffices to identify the image of the span. It is the space of
polynomials in `c = a + b` and `d = ab + ba` that are homogeneous of degree `n - 1` in `a` and
`b`, which has dimension `Nat.fib n` (`TauCeti.finrank_range_cdSubst_inf_wordSpan`):

* by the existence of the cd-index, the ab-index of an Eulerian poset is a polynomial in `c` and
  `d`, homogeneous of degree `n - 1`;
* conversely, the ab-index of the join of two Eulerian posets is the product of their ab-indices
  (`TauCeti.PosetJoin.abIndex_eq_mul`), and joins of Eulerian posets are Eulerian. The boolean
  algebra of rank `2` has cd-index `c`, and the cd-indices `c² + d` and `c²` of the triangle and
  the digon (`TauCeti.PolygonFace.abIndex_eq`) differ by `d`. Hence the span contains every
  cd-word of weight `n - 1`, by induction on the word.

## Main results

* `TauCeti.map_flagPolynomial_span_eulerianFlagHVectors`: the ab-polynomials of the flag
  h-vectors of Eulerian posets of rank `n` span the polynomials in `c` and `d` of degree `n - 1`.
* `TauCeti.finrank_span_eulerianFlagHVectors`: the linear span has dimension `Nat.fib n`.
* `TauCeti.finrank_direction_affineSpan_eulerianFlagHVectors`: the affine span has dimension
  `Nat.fib n - 1`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Theorem 3.17.2.
* M. M. Bayer and L. J. Billera, *Generalized Dehn–Sommerville relations for polytopes,
  spheres and Eulerian partially ordered sets*, Invent. Math. 79 (1985), 143–157.
* The upper bound follows the proof in Stanley's book. For the lower bound, Stanley expands
  joins with polygons of several sizes and solves a Vandermonde system; here the difference of
  the cd-indices of two polygons gives `d` directly.
-/

public section

namespace TauCeti

open Finset FreeAlgebra
open TauCeti.GradedAlgebra (wordSpan wordSpan_le_iff)

/-- The polynomial encoding any Eulerian flag h-vector is in the image of cd-substitution. -/
theorem flagPolynomial_mem_range_cdSubst_of_mem_eulerianFlagHVectors {n : ℕ}
    {v : Finset ℕ → ℚ} (hv : v ∈ eulerianFlagHVectors n) :
    flagPolynomial ℚ n v ∈ (cdSubst ℚ).toLinearMap.range := by
  obtain ⟨P, _, _, _, _, _, _, hP, rfl, rfl⟩ := mem_eulerianFlagHVectors_iff.1 hv
  rw [flagPolynomial_ite_flagH]
  obtain ⟨Φ, hΦ⟩ := exists_lift_eq_abIndex (R := ℚ)
    (isUnit_iff_ne_zero.2 (by norm_num)) (isEulerian_def.1 hP)
  exact ⟨Φ, by simpa only [cdSubst_def, AlgHom.toLinearMap_apply] using hΦ⟩

/-- The encoding of the span of Eulerian flag h-vectors is contained in the homogeneous
part of the image of cd-substitution. -/
theorem map_flagPolynomial_span_eulerianFlagHVectors_le (n : ℕ) :
    (Submodule.span ℚ (eulerianFlagHVectors n)).map (flagPolynomial ℚ n) ≤
      (cdSubst ℚ).toLinearMap.range ⊓ wordSpan ℚ (ι ℚ) (fun _ => 1) (n - 1) := by
  rw [Submodule.map_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨flagPolynomial_mem_range_cdSubst_of_mem_eulerianFlagHVectors hv,
    flagPolynomial_mem_wordSpan ℚ n v⟩

/-- Encoding flag vectors as ab-polynomials preserves the dimension of the span of the Eulerian
flag h-vectors: the encoding is injective on vectors extended by zero. -/
theorem finrank_map_flagPolynomial_span_eulerianFlagHVectors (n : ℕ) :
    Module.finrank ℚ ((Submodule.span ℚ (eulerianFlagHVectors n)).map (flagPolynomial ℚ n)) =
      Module.finrank ℚ (Submodule.span ℚ (eulerianFlagHVectors n)) := by
  have hinj : Set.InjOn (flagPolynomial ℚ n) (Submodule.span ℚ (eulerianFlagHVectors n)) := by
    apply (flagPolynomial_injOn ℚ n).mono
    exact fun _ hv _ hS => apply_eq_zero_of_mem_span_eulerianFlagHVectors hv hS
  exact (LinearEquiv.ofBijective _ ⟨LinearMap.submoduleMap_injective_of_injOn hinj,
    LinearMap.submoduleMap_surjective _ _⟩).finrank_eq.symm

section LowerBound

/-- The image of the span of the Eulerian flag h-vectors of rank `n` under the encoding. -/
private noncomputable abbrev abSpan (n : ℕ) : Submodule ℚ (FreeAlgebra ℚ (Fin 2)) :=
  (Submodule.span ℚ (eulerianFlagHVectors n)).map (flagPolynomial ℚ n)

private theorem abIndex_mem_abSpan {P : Type*} [PartialOrder P] [DecidableEq P]
    [LocallyFiniteOrder P] [BoundedOrder P] [GradeMinOrder ℕ P] (hP : IsEulerian P) :
    abIndex P ℚ ∈ abSpan (grade ℕ (⊤ : P)) :=
  ⟨_, Submodule.subset_span (flagH_mem_eulerianFlagHVectors hP), flagPolynomial_ite_flagH P ℚ⟩

/-- The products of the ab-indices of Eulerian posets of ranks `p` and `q` are ab-indices of
Eulerian posets of rank `p - 1 + q`, namely of their joins. -/
private theorem mul_mem_abSpan {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {x y : FreeAlgebra ℚ (Fin 2)}
    (hx : x ∈ abSpan p) (hy : y ∈ abSpan q) : x * y ∈ abSpan (p - 1 + q) := by
  rw [abSpan, Submodule.map_span] at hx hy
  have hxy := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at hxy
  refine (Submodule.span_le.2 ?_) hxy
  rintro _ ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
  obtain ⟨P, _, _, _, _, _, _, hP, rfl, rfl⟩ := mem_eulerianFlagHVectors_iff.1 hv
  obtain ⟨Q, _, _, _, _, _, _, hQ, rfl, rfl⟩ := mem_eulerianFlagHVectors_iff.1 hw
  have : Nontrivial P := ⟨⊥, ⊤, fun h => by simp [← h] at hp⟩
  have : Nontrivial Q := ⟨⊥, ⊤, fun h => by simp [← h] at hq⟩
  have hJ : IsEulerian (PosetJoin P Q) := isEulerian_def.2 fun _ _ hst =>
    PosetJoin.mu_eq_neg_one_pow (fun _ _ h => isEulerian_def.1 hP h)
      (fun _ _ h => isEulerian_def.1 hQ h) hst
  have hrank : grade ℕ (⊤ : PosetJoin P Q) = grade ℕ (⊤ : P) - 1 + grade ℕ (⊤ : Q) := by
    rw [PosetJoin.top_eq_inr, PosetJoin.grade_inr]
  rw [SetLike.mem_coe, flagPolynomial_ite_flagH, flagPolynomial_ite_flagH]
  dsimp only
  rw [← PosetJoin.abIndex_eq_mul, ← hrank]
  exact abIndex_mem_abSpan hJ

/-- In ranks `n ≤ 2` the flag h-vector is constant `1`, and its encoding is `(a + b) ^ (n - 1)`. -/
private theorem add_pow_mem_abSpan {n : ℕ} (hn : n ≤ 2) :
    (ι ℚ 0 + ι ℚ 1) ^ (n - 1) ∈ abSpan n := by
  obtain ⟨v, hv⟩ := eulerianFlagHVectors_nonempty n
  refine ⟨v, Submodule.subset_span hv, ?_⟩
  rw [eulerianFlagHVectors_of_le_two hn, Set.mem_singleton_iff] at hv
  rw [hv, flagPolynomial_apply, ← abWord_empty (ι ℚ 0 + ι ℚ 1) (ι ℚ 1),
    abWord_add_self_left _ _ (empty_subset _), ← Iic_eq_powerset]
  exact sum_congr rfl fun S hS => by simp [mem_Iic.1 hS]

/-- The image of `d` is the difference of the ab-indices of the triangle and the digon. -/
private theorem cdSubst_ι_one_mem_abSpan : cdSubst ℚ (ι ℚ 1) ∈ abSpan 3 := by
  have h2 := abIndex_mem_abSpan (PolygonFace.isEulerian (m := 2) le_rfl)
  have h3 := abIndex_mem_abSpan (PolygonFace.isEulerian (m := 3) (by norm_num))
  rw [PolygonFace.grade_top, PolygonFace.abIndex_eq le_rfl] at h2
  rw [PolygonFace.grade_top, PolygonFace.abIndex_eq (by norm_num)] at h3
  convert Submodule.sub_mem _ h3 h2 using 1
  simp only [map_add, map_smul]
  norm_num

/-- The image of a cd-word of weight `w` is in the image of the span of the Eulerian flag
h-vectors of rank `w + 1`. -/
private theorem cdSubst_prod_mem_abSpan (l : List (Fin 2)) :
    cdSubst ℚ (l.map (ι ℚ)).prod ∈ abSpan ((l.map ![1, 2]).sum + 1) := by
  induction l with
  | nil => simpa using add_pow_mem_abSpan (n := 1) (by norm_num)
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, List.sum_cons]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · have h := mul_mem_abSpan two_pos (Nat.succ_pos _)
        (by simpa using add_pow_mem_abSpan (n := 2) le_rfl) ih
      rw [cdSubst_ι_zero, Matrix.cons_val_zero]
      rwa [show 2 - 1 + ((l.map ![1, 2]).sum + 1) = 1 + (l.map ![1, 2]).sum + 1 by omega] at h
    · have h := mul_mem_abSpan three_pos (Nat.succ_pos _) cdSubst_ι_one_mem_abSpan ih
      rw [Matrix.cons_val_one, Matrix.cons_val_zero]
      rwa [show 3 - 1 + ((l.map ![1, 2]).sum + 1) = 2 + (l.map ![1, 2]).sum + 1 by omega] at h

end LowerBound

/-- **The span of the Eulerian ab-indices.** The encodings as ab-polynomials of the flag
h-vectors of the Eulerian posets of rank `n` span exactly the polynomials in `a + b` and `ab + ba`
that are homogeneous of degree `n - 1` in `a` and `b`. -/
theorem map_flagPolynomial_span_eulerianFlagHVectors (n : ℕ) :
    (Submodule.span ℚ (eulerianFlagHVectors n)).map (flagPolynomial ℚ n) =
      (cdSubst ℚ).toLinearMap.range ⊓ wordSpan ℚ (ι ℚ) (fun _ => 1) (n - 1) := by
  refine le_antisymm (map_flagPolynomial_span_eulerianFlagHVectors_le n) ?_
  rw [← map_cdSubst_wordSpan, Submodule.map_le_iff_le_comap, wordSpan_le_iff]
  intro l hl
  obtain rfl | hn := n.eq_zero_or_pos
  · -- In rank `0` the only cd-word of weight `0` is the empty word.
    cases l with
    | nil => simpa using add_pow_mem_abSpan (n := 0) (by norm_num)
    | cons i l => fin_cases i <;> simp at hl
  · have h := cdSubst_prod_mem_abSpan l
    rwa [hl, Nat.sub_add_cancel hn] at h

/-- **Bayer–Billera theorem.** For `n ≥ 1`, the linear span of the flag h-vectors of the Eulerian
posets of rank `n` has dimension the Fibonacci number `Nat.fib n`. -/
theorem finrank_span_eulerianFlagHVectors {n : ℕ} (hn : 0 < n) :
    Module.finrank ℚ (Submodule.span ℚ (eulerianFlagHVectors n)) = Nat.fib n := by
  rw [← finrank_map_flagPolynomial_span_eulerianFlagHVectors,
    map_flagPolynomial_span_eulerianFlagHVectors, finrank_range_cdSubst_inf_wordSpan,
    Nat.sub_add_cancel hn]

/-- **Bayer–Billera theorem**, affine form. The affine span of the flag h-vectors of the Eulerian
posets of rank `n` has dimension `Nat.fib n - 1`. -/
theorem finrank_direction_affineSpan_eulerianFlagHVectors (n : ℕ) :
    Module.finrank ℚ (affineSpan ℚ (eulerianFlagHVectors n)).direction = Nat.fib n - 1 := by
  obtain rfl | hn := n.eq_zero_or_pos
  · rw [eulerianFlagHVectors_of_le_two (n := 0) (by omega)]
    simp
  · have h := finrank_span_eulerianFlagHVectors_eq_finrank_direction_add_one n
    rw [finrank_span_eulerianFlagHVectors hn] at h
    omega

end TauCeti
