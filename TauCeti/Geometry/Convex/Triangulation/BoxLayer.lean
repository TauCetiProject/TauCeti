/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.TopologicalCombinatorics.KuhnHeight
public import TauCeti.Geometry.Convex.Polytope.NestedDilate
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Order.Field.Pi

/-!
# Subdividing a dilated simplex through a box point

Let `Δ` be a lattice simplex and let `m = ∑ i ∈ F, m i • v i` be a non-degenerate box point of a
face `F` of `Δ`: a lattice point with `0 < m i < 1` for `i ∈ F` and `∑ i, m i` an integer. In the
barycentric coordinates `x` of a dilate `c Δ`, with `∑ i, x i = c`, consider the points for which
`x` or `x - m` has natural coordinates (`TauCeti.boxGrid`). These are lattice points. For `c` a
positive multiple of the number of vertices of `F`, this file constructs heights on them that
subdivide `c Δ` as in the index reduction of Haase, Paffenholz, Piechnik and Santos.

The nested simplices of the subdivision are cut out by the points `TauCeti.boxLayer F m k`, which
are `j s_F` for `k = 2 j` and `m + j s_F` for `k = 2 j + 1`, where `s_F` is the sum of the vertices
of `F`. A lower face lies, for some `p ∈ F`, on the facets at `p` of two consecutive simplices, and
on each of the two it consists of points of one staircase cell of the Kuhn triangulation, translated
by `boxLayer F m k`. The coordinates at `p` of the two facets differ by `m p` or `1 - m p`
(`TauCeti.boxLayer_succ_sub`), which is less than `1`. In the source, this makes the index of the
full-dimensional simplices of the subdivision smaller than that of `Δ`; indices are not treated
here.

The statement holds for all small perturbations of the heights, so they can be chosen generic, and
for all faces of `Δ` at once, so the subdivisions of the simplices around `F` in a triangulation fit
together. On a face `s` that does not contain `F` all points of `boxGrid` have natural coordinates,
and there the subdivision is the canonical one.

## Main definitions

* `TauCeti.boxLayer F m k`: the points `j s_F` and `m + j s_F`.
* `TauCeti.boxGrid m c`: the points with coordinate sum `c` in `ℕ ^ ι` or in `m + ℕ ^ ι`.

## Main statements

* `TauCeti.exists_heights_forall_isLowerFace_boxGrid`: the heights and their lower faces.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, Lemma 4.16.
-/

public section

open Finset TauCeti.TopologicalCombinatorics

namespace TauCeti

variable {𝕜 ι : Type*} [Field 𝕜]

section Layer

variable [DecidableEq ι] {F : Finset ι} {m : ι → 𝕜} {i : ι}

/-- The points `j s_F` (for `k = 2 j`) and `m + j s_F` (for `k = 2 j + 1`), where `s_F` is the
indicator vector of `F`. The coordinates off `F` are `0`. -/
def boxLayer (F : Finset ι) (m : ι → 𝕜) (k : ℕ) : ι → 𝕜 := fun i ↦
  if i ∈ F then ((k / 2 : ℕ) : 𝕜) + if Even k then 0 else m i else 0

@[simp]
theorem boxLayer_apply_of_notMem (hi : i ∉ F) (k : ℕ) : boxLayer F m k i = 0 := by
  simp [boxLayer, hi]

@[simp]
theorem boxLayer_two_mul (hi : i ∈ F) (j : ℕ) : boxLayer F m (2 * j) i = j := by
  simp [boxLayer, hi]

@[simp]
theorem boxLayer_two_mul_add_one (hi : i ∈ F) (j : ℕ) :
    boxLayer F m (2 * j + 1) i = j + m i := by
  simp [boxLayer, hi, show (2 * j + 1) / 2 = j by omega]

@[simp]
theorem boxLayer_zero : boxLayer F m 0 = 0 := by
  ext i
  simp [boxLayer]

/-- Consecutive points `boxLayer F m k` differ by `m p` or `1 - m p` at a coordinate `p ∈ F`. -/
theorem boxLayer_succ_sub (hi : i ∈ F) (k : ℕ) :
    boxLayer F m (k + 1) i - boxLayer F m k i = if Even k then m i else 1 - m i := by
  obtain ⟨j, rfl | rfl⟩ := k.even_or_odd'
  · simp [hi]
  · rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, boxLayer_two_mul hi, boxLayer_two_mul_add_one hi]
    simp only [Nat.not_even_two_mul_add_one, ite_false]
    push_cast
    ring

/-- The points `boxLayer F m k` lie in `ℕ ^ ι` or in `m + ℕ ^ ι`. -/
theorem exists_boxLayer_eq (hm₀ : ∀ i ∉ F, m i = 0) (k : ℕ) :
    ∃ z : ι → ℕ, boxLayer F m k = Nat.cast ∘ z ∨ boxLayer F m k = m + Nat.cast ∘ z := by
  obtain ⟨j, rfl | rfl⟩ := k.even_or_odd'
  · refine ⟨fun i ↦ if i ∈ F then j else 0, .inl (funext fun i ↦ ?_)⟩
    by_cases hi : i ∈ F <;> simp [hi]
  · refine ⟨fun i ↦ if i ∈ F then j else 0, .inr (funext fun i ↦ ?_)⟩
    by_cases hi : i ∈ F
    · simp only [boxLayer_two_mul_add_one hi, Pi.add_apply, Function.comp_apply, hi, ite_true]
      exact add_comm _ _
    · simp [hi, hm₀]

variable [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- The points `boxLayer F m k` increase strictly at the coordinates in `F`. -/
theorem strictMono_boxLayer (hi : i ∈ F) (hm : 0 < m i ∧ m i < 1) :
    StrictMono (boxLayer F m · i) := strictMono_nat_of_lt_succ fun k ↦ by
  rw [← sub_pos, boxLayer_succ_sub hi]
  split_ifs
  exacts [hm.1, sub_pos.2 hm.2]

end Layer

variable [Fintype ι]

/-- The points with coordinate sum `c` whose coordinates are natural numbers, or exceed those of `m`
by natural numbers. -/
def boxGrid (m : ι → 𝕜) (c : ℕ) : Set (ι → 𝕜) :=
  {x | ∑ i, x i = c ∧ ∃ z : ι → ℕ, x = Nat.cast ∘ z ∨ x = m + Nat.cast ∘ z}

/-- Membership in `boxGrid`. -/
theorem mem_boxGrid {m : ι → 𝕜} {c : ℕ} {x : ι → 𝕜} :
    x ∈ boxGrid m c ↔ ∑ i, x i = c ∧ ∃ z : ι → ℕ, x = Nat.cast ∘ z ∨ x = m + Nat.cast ∘ z :=
  Iff.rfl

/-- A point that exceeds `boxLayer F m k` by natural numbers lies in `boxGrid` if its coordinate sum
is `c`. -/
theorem boxLayer_add_mem_boxGrid [DecidableEq ι] {F : Finset ι} {m : ι → 𝕜} {c : ℕ}
    (hm₀ : ∀ i ∉ F, m i = 0) {k : ℕ} {z : ι → ℕ} (hz : ∑ i, (boxLayer F m k i + (z i : 𝕜)) = c) :
    boxLayer F m k + Nat.cast ∘ z ∈ boxGrid m c := by
  obtain ⟨y, hy | hy⟩ := exists_boxLayer_eq hm₀ k
  · exact ⟨hz, y + z, .inl (by rw [hy]; ext; simp)⟩
  · exact ⟨hz, y + z, .inr (by rw [hy]; ext; simp [add_assoc])⟩

variable [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {F : Finset ι} {m : ι → 𝕜} {c : ℕ}

omit [Fintype ι] [IsStrictOrderedRing 𝕜] in
private theorem nonneg_of_forall (hm : ∀ i ∈ F, 0 < m i ∧ m i < 1) (hm₀ : ∀ i ∉ F, m i = 0) :
    0 ≤ m := fun i ↦ by
  by_cases hi : i ∈ F
  exacts [(hm i hi).1.le, (hm₀ i hi).ge]

/-- The points of `boxGrid` have nonnegative coordinates. -/
theorem nonneg_of_mem_boxGrid (hm : 0 ≤ m) {x : ι → 𝕜} (hx : x ∈ boxGrid m c) : 0 ≤ x := by
  obtain ⟨-, z, rfl | rfl⟩ := hx
  · exact fun i ↦ Nat.cast_nonneg _
  · exact fun i ↦ add_nonneg (hm i) (Nat.cast_nonneg _)

/-- There are finitely many points in `boxGrid`. -/
theorem finite_boxGrid (hm : 0 ≤ m) (c : ℕ) : (boxGrid m c).Finite := by
  classical
  have hfin : {z : ι → ℕ | ∀ i, z i ≤ c}.Finite :=
    Set.Finite.pi' fun _ ↦ Set.finite_Iic c
  refine ((hfin.image (Nat.cast ∘ · : (ι → ℕ) → ι → 𝕜)).union
    (hfin.image fun z ↦ m + Nat.cast ∘ z)).subset fun x hx ↦ ?_
  have hle (i : ι) : x i ≤ c :=
    hx.1 ▸ single_le_sum (fun i _ ↦ nonneg_of_mem_boxGrid hm hx i) (mem_univ i)
  obtain ⟨-, z, rfl | rfl⟩ := hx
  · exact .inl ⟨z, fun i ↦ Nat.cast_le.1 (hle i), rfl⟩
  · refine .inr ⟨z, fun i ↦ ?_, rfl⟩
    have h₁ := hle i
    have h₂ := hm i
    simp only [Pi.add_apply, Function.comp_apply, Pi.zero_apply] at h₁ h₂
    exact_mod_cast (by linarith : (z i : 𝕜) ≤ c)

/-- A face `F` with a non-degenerate box point has at least two vertices. -/
private theorem nontrivial_of_sum_eq_natCast (hF : F.Nonempty) (hm : ∀ i ∈ F, 0 < m i ∧ m i < 1)
    (hm₀ : ∀ i ∉ F, m i = 0) {h : ℕ} (hh : ∑ i, m i = h) : F.Nontrivial := by
  obtain ⟨p, rfl⟩ | hF := hF.exists_eq_singleton_or_nontrivial
  · obtain ⟨h₀, h₁⟩ := hm p (mem_singleton_self p)
    rw [Fintype.sum_eq_single p fun i hi ↦ hm₀ i (by simpa using hi)] at hh
    rw [hh] at h₀ h₁
    have : 0 < h := by exact_mod_cast h₀
    have : h < 1 := by exact_mod_cast h₁
    omega
  · exact hF

variable [DecidableEq ι]

/-- Every point of `boxGrid` lies on a facet of one of the nested simplices. -/
theorem exists_mem_dilateFacet_boxLayer (hF : F.Nonempty) (hm : ∀ i ∈ F, 0 < m i ∧ m i < 1)
    (hm₀ : ∀ i ∉ F, m i = 0) (hc : #F ∣ c) {x : ι → 𝕜} (hx : x ∈ boxGrid m c) :
    ∃ p ∈ F, ∃ k ≤ 2 * (c / #F), x ∈ dilateFacet (boxLayer F m) p k := by
  obtain ⟨J, rfl⟩ := hc
  rw [Nat.mul_div_cancel_left J hF.card_pos]
  obtain ⟨hsum, z, hxz⟩ := hx
  obtain ⟨p, hp, hmin⟩ := F.exists_min_image z hF
  have hcard : #F * z p ≤ ∑ i, z i := by
    rw [← smul_eq_mul]
    exact (card_nsmul_le_sum F z _ hmin).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ F) fun _ _ _ ↦ Nat.zero_le _)
  obtain rfl | rfl := hxz
  · have hz : ∑ i, z i = #F * J := Nat.cast_injective (R := 𝕜) (by simpa using hsum)
    refine ⟨p, hp, 2 * z p, ?_, mem_dilateFacet.2 ⟨fun i ↦ ?_, by simp [hp]⟩⟩
    · have := Nat.le_of_mul_le_mul_left (hz ▸ hcard) hF.card_pos
      omega
    · by_cases hi : i ∈ F
      · simpa [hi] using hmin i hi
      · simp [hi]
  · have hz : ∑ i, z i < #F * J := by
      have hpos : 0 < ∑ i, m i :=
        sum_pos' (fun i _ ↦ nonneg_of_forall hm hm₀ i) ⟨p, mem_univ p, (hm p hp).1⟩
      simp only [Pi.add_apply, Function.comp_apply, sum_add_distrib] at hsum
      rw [← Nat.cast_lt (α := 𝕜), ← hsum, Nat.cast_sum]
      linarith
    refine ⟨p, hp, 2 * z p + 1, ?_, mem_dilateFacet.2 ⟨fun i ↦ ?_, by simp [hp, add_comm (m p)]⟩⟩
    · have := Nat.lt_of_mul_lt_mul_left (hcard.trans_lt hz)
      omega
    · by_cases hi : i ∈ F
      · simpa [hi, add_comm (m i)] using hmin i hi
      · simp [hi, hm₀]

/-- A point of `boxGrid` on the facet at `p` of the `k`-th simplex exceeds `boxLayer F m k` by a
vector of natural numbers that vanishes at `p`. -/
theorem exists_eq_boxLayer_add_of_mem_dilateFacet (hm : ∀ i ∈ F, 0 < m i ∧ m i < 1)
    (hm₀ : ∀ i ∉ F, m i = 0) {x : ι → 𝕜} (hx : x ∈ boxGrid m c) {p : ι} (hp : p ∈ F) {k : ℕ}
    (hxp : x ∈ dilateFacet (boxLayer F m) p k) :
    ∃ z : ι → ℕ, z p = 0 ∧ x = boxLayer F m k + Nat.cast ∘ z := by
  obtain ⟨hxk, hxp⟩ := mem_dilateFacet.1 hxp
  obtain ⟨-, y, hxy⟩ := hx
  -- It suffices that `x` and `boxLayer F m k` both lie in `ℕ ^ ι`, or both in `m + ℕ ^ ι`.
  suffices ∃ w : ι → ℕ, ∃ b : ι → 𝕜, boxLayer F m k = b + Nat.cast ∘ w ∧ x = b + Nat.cast ∘ y by
    obtain ⟨w, b, hw, rfl⟩ := this
    rw [hw] at hxk hxp ⊢
    have hle (i : ι) : w i ≤ y i := by simpa using hxk i
    refine ⟨y - w, ?_, funext fun i ↦ ?_⟩
    · have : y p = w p := by simpa using hxp
      simp [this]
    · simp [Nat.cast_sub (hle i)]
  -- Otherwise `m p` would be an integer.
  have hmp (a b : ℕ) (h : (a : 𝕜) = m p + b) : False := by
    obtain ⟨h₀, h₁⟩ := hm p hp
    have hba : b < a := by exact_mod_cast (by linarith : (b : 𝕜) < a)
    have hab : a < b + 1 := by exact_mod_cast (by linarith : (a : 𝕜) < b + 1)
    omega
  obtain ⟨w, hw⟩ := exists_boxLayer_eq hm₀ k
  obtain rfl | rfl := hxy <;> obtain hw | hw := hw <;> rw [hw] at hxp
  · exact ⟨w, 0, by simpa using hw, by simp⟩
  · exact (hmp _ _ hxp).elim
  · exact (hmp _ _ hxp.symm).elim
  · exact ⟨w, m, hw, rfl⟩

/-- The corners of the nested simplices lie in `boxGrid`. -/
private theorem corner_mem_boxGrid (hm : ∀ i ∈ F, 0 < m i ∧ m i < 1) (hm₀ : ∀ i ∉ F, m i = 0)
    {h : ℕ} (hh : ∑ i, m i = h) {k L : ℕ} (hk : k ≤ L) (hL : ∑ i, boxLayer F m L i = c) (q : ι) :
    boxLayer F m k + Pi.single q (∑ i, boxLayer F m L i - ∑ i, boxLayer F m k i) ∈
      boxGrid m c := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∑ i, boxLayer F m k i = M := by
    obtain ⟨z, hz | hz⟩ := exists_boxLayer_eq hm₀ k
    · exact ⟨∑ i, z i, by simp [hz]⟩
    · exact ⟨h + ∑ i, z i, by simp [hz, sum_add_distrib, hh]⟩
  have hMc : M ≤ c := by
    rw [← Nat.cast_le (α := 𝕜), ← hM, ← hL]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ F
    exacts [(strictMono_boxLayer hi (hm i hi)).monotone hk, by simp [hi]]
  have hsingle : Pi.single q (∑ i, boxLayer F m L i - ∑ i, boxLayer F m k i) =
      (Nat.cast ∘ Pi.single q (c - M) : ι → 𝕜) := by
    ext i
    by_cases hi : i = q
    · subst hi
      simp [hL, hM, Nat.cast_sub hMc]
    · simp [hi]
  rw [hsingle]
  refine boxLayer_add_mem_boxGrid hm₀ ?_
  rw [sum_add_distrib, hM, ← Nat.cast_sum, sum_pi_single']
  simp [Nat.cast_sub hMc]

/-- For some heights `Φ`, constant on the facets of each nested simplex, and for every face `s` of
the simplex, the points of a nonempty lower face for heights close to `Φ` lie on the facets at one
vertex of `F` of two consecutive nested simplices. -/
private theorem exists_heights_forall_exists_pos (hm : ∀ i ∈ F, 0 < m i ∧ m i < 1)
    (hm₀ : ∀ i ∉ F, m i = 0) {h : ℕ} (hh : ∑ i, m i = h) (hc₀ : 0 < c) (hc : #F ∣ c) :
    ∃ (a : ℕ → 𝕜) (Φ : (ι → 𝕜) → 𝕜),
      (∀ p ∈ F, ∀ k ≤ 2 * (c / #F), ∀ x ∈ dilateFacet (boxLayer F m) p k, Φ x = a k) ∧
      ∀ s : Finset ι, ∃ δ > 0, ∀ ω : (ι → 𝕜) → 𝕜,
        (∀ x ∈ {x | x ∈ boxGrid m c ∧ ∀ i ∉ s, x i = 0}, |ω x - Φ x| < δ) →
        ∀ S : Finset (ι → 𝕜), S.Nonempty →
          {x | x ∈ boxGrid m c ∧ ∀ i ∉ s, x i = 0}.IsLowerFace ω S →
          ∃ p ∈ F, ∃ l < 2 * (c / #F), ∀ x ∈ S, x ∈ dilateFacet (boxLayer F m) p l ∨
            x ∈ dilateFacet (boxLayer F m) p (l + 1) := by
  have hF : F.Nonempty := card_pos.1 (Nat.pos_of_dvd_of_pos hc hc₀)
  have hL : 0 < 2 * (c / #F) := by have := Nat.div_pos (Nat.le_of_dvd hc₀ hc) hF.card_pos; omega
  have hmono : ∀ p ∈ F, StrictMono (boxLayer F m · p) := fun p hp ↦ strictMono_boxLayer hp (hm p hp)
  have hm_nonneg := nonneg_of_forall hm hm₀
  have hsum : ∑ i, boxLayer F m (2 * (c / #F)) i = c := by
    rw [← sum_subset (subset_univ F) fun i _ hi ↦ boxLayer_apply_of_notMem hi _,
      sum_congr rfl fun i hi ↦ boxLayer_two_mul hi _, sum_const, nsmul_eq_mul, ← Nat.cast_mul,
      Nat.mul_div_cancel' hc]
  obtain ⟨a, Φ, hΦ, hδ⟩ := exists_heights_forall_isLowerFace_subset_dilateFacet
    (nontrivial_of_sum_eq_natCast hF hm hm₀ hh) hL hmono boxLayer_zero
    fun k i hi ↦ boxLayer_apply_of_notMem hi k
  refine ⟨a, Φ, hΦ, fun s ↦ ?_⟩
  by_cases hFs : F ⊆ s
  · refine hδ s _ ((finite_boxGrid hm_nonneg c).subset fun x hx ↦ hx.1) (fun x hx ↦
      ⟨nonneg_of_mem_boxGrid hm_nonneg hx.1, hx.2, hx.1.1.trans hsum.symm,
        exists_mem_dilateFacet_boxLayer hF hm hm₀ hc hx.1⟩) fun k hk q hq ↦
      ⟨corner_mem_boxGrid hm hm₀ hh hk hsum q, fun i hi ↦ ?_⟩
    have hiq : i ≠ q := fun h ↦ hi (h ▸ hq)
    simp [hiq, boxLayer_apply_of_notMem (fun h ↦ hi (hFs h))]
  · -- All points lie on the facet of the full simplex at a vertex of `F` outside `s`.
    obtain ⟨p, hp, hps⟩ := not_subset.1 hFs
    exact ⟨1, one_pos, fun ω _ S _ hS ↦ ⟨p, hp, 0, hL, fun x hx ↦ .inl <| mem_dilateFacet.2
      ⟨by simpa using nonneg_of_mem_boxGrid hm_nonneg (hS.subset hx).1,
        by simpa using (hS.subset hx).2 p hps⟩⟩⟩

section Kuhn

variable {n : ℕ} {F : Finset (Fin n)} {m : Fin n → 𝕜}

/-- Two points of a lower face on the same facet of a nested simplex lie in a common staircase
cell, for heights close to a constant plus `ε * kuhnHeight` on the points of `boxGrid` on that facet
and in the face `s` of the simplex. -/
private theorem prefixSum_eq_or_of_isLowerFace (hm₀ : ∀ i ∉ F, m i = 0) {s : Finset (Fin n)}
    {ω : (Fin n → 𝕜) → 𝕜} {S : Finset (Fin n → 𝕜)}
    (hS : {x | x ∈ boxGrid m c ∧ ∀ i ∉ s, x i = 0}.IsLowerFace ω S) {p : Fin n} {k : ℕ} {a ε : 𝕜}
    (hω : ∀ x ∈ boxGrid m c, (∀ i ∉ s, x i = 0) → x ∈ dilateFacet (boxLayer F m) p k →
      |ω x - (a + ε * kuhnHeight x)| < ε / 2) {z z' : Fin n → ℕ}
    (hz : boxLayer F m k + Nat.cast ∘ z ∈ S) (hz' : boxLayer F m k + Nat.cast ∘ z' ∈ S)
    (hzp : z p = 0) (hzp' : z' p = 0) :
    (∀ i, prefixSum i z' = prefixSum i z ∨ prefixSum i z' = prefixSum i z + 1) ∨
      ∀ i, prefixSum i z = prefixSum i z' ∨ prefixSum i z = prefixSum i z' + 1 := by
  let d : Fin n → ℤ := fun i ↦ z' i - z i
  have hd (i : ℕ) : prefixSum i d = prefixSum i z' - prefixSum i z := by
    simp [prefixSum_def, d, sum_sub_distrib]
  have hxd : boxLayer F m k + Nat.cast ∘ z + Int.cast ∘ d =
      (boxLayer F m k + Nat.cast ∘ z' : Fin n → 𝕜) := by ext; simp [d]
  obtain ⟨⟨hxc, -⟩, hxs⟩ := hS.subset hz
  obtain ⟨⟨hyc, -⟩, hys⟩ := hS.subset hz'
  simp only [Pi.add_apply, Function.comp_apply, sum_add_distrib] at hxc hyc hxs hys
  have hdsum : ∑ i, d i = 0 := by
    have : (∑ i, z' i : 𝕜) = ∑ i, (z i : 𝕜) := by linarith
    simp only [d, sum_sub_distrib, sub_eq_zero]
    exact_mod_cast this
  have key := hS.prefixSum_eq_zero_or_of_abs_sub_kuhnHeight_lt (a := a) (ε := ε) hz
    (hxd ▸ hz') hdsum fun e he hed ↦ ?_
  · refine key.imp (fun h i ↦ ?_) fun h i ↦ ?_ <;>
    · have := h i
      rw [hd] at this
      omega
  -- The points between the two given ones exceed `boxLayer F m k` by natural numbers, too.
  obtain ⟨y, hy⟩ : ∃ y : Fin n → ℕ, ∀ i, (y i : ℤ) = z i + e i :=
    ⟨fun i ↦ (z i + e i).toNat, fun i ↦ Int.toNat_of_nonneg (by have := hed i; grind)⟩
  have hxe : boxLayer F m k + Nat.cast ∘ z + Int.cast ∘ e =
      (boxLayer F m k + Nat.cast ∘ y : Fin n → 𝕜) := by
    ext i
    have : (y i : 𝕜) = z i + e i := by exact_mod_cast congrArg (Int.cast (R := 𝕜)) (hy i)
    simp [this, add_assoc]
  have hgrid : boxLayer F m k + Nat.cast ∘ y ∈ boxGrid m c := by
    refine boxLayer_add_mem_boxGrid hm₀ ?_
    have : ∑ i, (y i : ℤ) = ∑ i, (z i : ℤ) := by simp [hy, sum_add_distrib, he]
    rw [sum_add_distrib, ← hxc]
    congr 1
    exact_mod_cast this
  have hsupp (i : Fin n) (hi : i ∉ s) : (boxLayer F m k + Nat.cast ∘ y : Fin n → 𝕜) i = 0 := by
    have hzz : z i = z' i := by exact_mod_cast add_left_cancel ((hxs i hi).trans (hys i hi).symm)
    have : y i = z i := by have := hy i; have := hed i; grind
    simpa [this] using hxs i hi
  have hyp : y p = 0 := by have := hy p; have := hed p; grind
  rw [hxe]
  exact ⟨⟨hgrid, hsupp⟩, hω _ hgrid hsupp
    (mem_dilateFacet.2 ⟨fun i ↦ by simp, by simp [hyp]⟩)⟩

/-- **Heights that subdivide a dilated simplex through a box point.** Let `m` be a non-degenerate
box point of the face `F` in barycentric coordinates: `0 < m i < 1` for `i ∈ F`, the other
coordinates vanish, and `∑ i, m i` is a natural number. Let `c > 0` be a multiple of the number of
vertices of `F`. There are heights `Φ`, constant on the facets `x p = boxLayer F m k p`, `p ∈ F`, of
each nested simplex, such that the following holds for all small `ε > 0`, for all faces `s` of the
simplex, and for all heights `ω` that differ from `Φ + ε * kuhnHeight` by less than `ε / 2` at the
points of `boxGrid m c` with support in `s`.

For every nonempty lower face `S` of these points there are `p ∈ F` and two consecutive nested
simplices, the `l`-th and the next one, such that every point of `S` lies on the facet at `p` of one
of them. Moreover, the points of `S` on the same facet lie in a common staircase cell: for any two
of them, all partial sums of one exceed those of the other by `0` or `1`. -/
theorem exists_heights_forall_isLowerFace_boxGrid (hm : ∀ i ∈ F, 0 < m i ∧ m i < 1)
    (hm₀ : ∀ i ∉ F, m i = 0) {h : ℕ} (hh : ∑ i, m i = h) (hc₀ : 0 < c) (hc : #F ∣ c) :
    ∃ (a : ℕ → 𝕜) (Φ : (Fin n → 𝕜) → 𝕜),
      (∀ p ∈ F, ∀ k ≤ 2 * (c / #F), ∀ x ∈ dilateFacet (boxLayer F m) p k, Φ x = a k) ∧
      ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ (s : Finset (Fin n)) (ω : (Fin n → 𝕜) → 𝕜),
        (∀ x ∈ boxGrid m c, (∀ i ∉ s, x i = 0) → |ω x - (Φ x + ε * kuhnHeight x)| < ε / 2) →
        ∀ S : Finset (Fin n → 𝕜), S.Nonempty →
          {x | x ∈ boxGrid m c ∧ ∀ i ∉ s, x i = 0}.IsLowerFace ω S →
          ∃ p ∈ F, ∃ l < 2 * (c / #F),
            (∀ x ∈ S, ∃ z : Fin n → ℕ, z p = 0 ∧
              (x = boxLayer F m l + Nat.cast ∘ z ∨ x = boxLayer F m (l + 1) + Nat.cast ∘ z)) ∧
            ∀ k, k = l ∨ k = l + 1 → ∀ z z' : Fin n → ℕ, z p = 0 → z' p = 0 →
              boxLayer F m k + Nat.cast ∘ z ∈ S → boxLayer F m k + Nat.cast ∘ z' ∈ S →
              (∀ i, prefixSum i z' = prefixSum i z ∨ prefixSum i z' = prefixSum i z + 1) ∨
                ∀ i, prefixSum i z = prefixSum i z' ∨ prefixSum i z = prefixSum i z' + 1 := by
  obtain ⟨a, Φ, hΦ, hface⟩ := exists_heights_forall_exists_pos hm hm₀ hh hc₀ hc
  choose δ hδ₀ hδ using hface
  have := (finite_boxGrid (nonneg_of_forall hm hm₀) c).to_subtype
  obtain ⟨ε₀, hε₀, hsmall⟩ := exists_pos_forall_mul_lt
    (fun i : Finset (Fin n) × boxGrid m c ↦ |kuhnHeight (i.2 : Fin n → 𝕜)| + 1 / 2)
    (d := fun i ↦ δ i.1) fun i ↦ hδ₀ i.1
  refine ⟨a, Φ, hΦ, ε₀, hε₀, fun ε hε hε' s ω hω S hS hSl ↦ ?_⟩
  have hclose (x : Fin n → 𝕜) (hx : x ∈ {x | x ∈ boxGrid m c ∧ ∀ i ∉ s, x i = 0}) :
      |ω x - Φ x| < δ s :=
    calc |ω x - Φ x| ≤ |ω x - (Φ x + ε * kuhnHeight x)| + |ε * kuhnHeight x| := by
          simpa [sub_add_eq_sub_sub] using
            abs_add_le (ω x - (Φ x + ε * kuhnHeight x)) (ε * kuhnHeight x)
      _ < ε / 2 + ε * |kuhnHeight x| := by
          rw [abs_mul, abs_of_pos hε]
          exact add_lt_add_left (hω x hx.1 hx.2) _
      _ = ε * (|kuhnHeight x| + 1 / 2) := by ring
      _ < δ s := hsmall ε hε hε' (s, ⟨x, hx.1⟩)
  obtain ⟨p, hp, l, hl, hSp⟩ := hδ s ω hclose S hS hSl
  refine ⟨p, hp, l, hl, fun x hx ↦ ?_, fun k hk z z' hz hz' hzS hzS' ↦ ?_⟩
  · have key {k : ℕ} := exists_eq_boxLayer_add_of_mem_dilateFacet (k := k) hm hm₀
      (hSl.subset hx).1 hp
    obtain hxp | hxp := hSp x hx
    exacts [(key hxp).imp fun _ h ↦ h.imp_right .inl, (key hxp).imp fun _ h ↦ h.imp_right .inr]
  · refine prefixSum_eq_or_of_isLowerFace hm₀ hSl (a := a k) (ε := ε) (fun x hx hxs hxp ↦ ?_)
      hzS hzS' hz hz'
    rw [← hΦ p hp k (by omega) x hxp]
    exact hω x hx hxs

end Kuhn

end TauCeti
