/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.HyperplaneArrangement.Regions
public import TauCeti.Combinatorics.HyperplaneArrangement.Whitney
public import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import TauCeti.Topology.Algebra.Module.Matrix

/-!
# Zaslavsky's theorem

The number of regions of a finite real hyperplane arrangement `A` in `d → ℝ` is
`(-1) ^ d * χ_A(-1)`, where `χ_A` is the characteristic polynomial, and the number of regions
whose intersection with the span of the normals is bounded is `(-1) ^ rank A * χ_A(1)`.

## Main definitions

* `TauCeti.Arrangement.relativelyBoundedRegions`: the regions whose intersection with the span of
  the normals is bounded; when the normals span the space, these are the bounded regions.

## Main results

* `TauCeti.Arrangement.finite_regions`: a finite arrangement has finitely many regions.
* `TauCeti.Arrangement.ncard_regions`: **Zaslavsky's theorem**, `#regions = (-1) ^ d * χ_A(-1)`.
* `TauCeti.Arrangement.ncard_relativelyBoundedRegions`: the bounded part,
  `#relativelyBoundedRegions = (-1) ^ rank A * χ_A(1)`.
* `TauCeti.Arrangement.relativelyBoundedRegions_eq_of_span_eq_top`: when the normals span the
  space, the relatively bounded regions are the bounded regions.

## Implementation notes

The count goes by deletion of one hyperplane at a time, for the cells
`{x ∈ p + W | l i x < c i for i ∈ T, c i < l i x for i ∈ s \ T}` cut out of an affine subspace
`p + W` of a finite-dimensional real vector space by finitely many affine functionals.
Restricting to the hyperplane of the deleted functional replaces `p + W` by a smaller affine
subspace, so no change of ambient space is needed. The relatively bounded cells are counted the
same way: a cell meets the span of the normals in a bounded set exactly when its recession cone
lies in the common kernel of the functionals.

## References

* T. Zaslavsky, *Facing up to arrangements: face-count formulas for partitions of space by
  hyperplanes*, Mem. Amer. Math. Soc. 154 (1975).
* R. P. Stanley, *An introduction to hyperplane arrangements*, Theorem 2.5.
-/

public section

open Finset Module

namespace TauCeti.Arrangement

section Counting

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] (l : ι → Dual ℝ V) (c : ι → ℝ)

/-- `z` is on the side of `y` prescribed by `T` at the index `i`. -/
private def Side (T : Finset ι) (i : ι) (y z : ℝ) : Prop :=
  (i ∈ T → y < z) ∧ (i ∉ T → z < y)

/-- The cell of the sign pattern `T ⊆ s` inside the affine subspace `p + W`. -/
private def cell (p : V) (W : Submodule ℝ V) (s T : Finset ι) : Set V :=
  {x | x - p ∈ W ∧ ∀ i ∈ s, Side T i (l i x) (c i)}

/-- The flat of `B` inside the affine subspace `p + W`. -/
private def fl (p : V) (W : Submodule ℝ V) (B : Finset ι) : Set V :=
  {x | x - p ∈ W ∧ ∀ i ∈ B, l i x = c i}

/-- The common kernel of the functionals indexed by `B`. -/
private def kerInf (B : Finset ι) : Submodule ℝ V :=
  ⨅ i ∈ B, LinearMap.ker (l i)

variable {l c}

private lemma side_insert [DecidableEq ι] {T s : Finset ι} {a i : ι} (ha : a ∉ s) (hi : i ∈ s)
    (y z : ℝ) :
    Side (insert a T) i y z ↔ Side T i y z := by
  have : i ≠ a := by rintro rfl; exact ha hi
  simp [Side, Finset.mem_insert, this]

private lemma cell_insert [DecidableEq ι] {p : V} {W : Submodule ℝ V} {s T : Finset ι} {a : ι}
    (ha : a ∉ s) (hT : T ⊆ s) :
    cell l c p W (insert a s) T = cell l c p W s T ∩ {x | c a < l a x} := by
  have haT : a ∉ T := fun h ↦ ha (hT h)
  ext x
  simp only [cell, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.forall_mem_insert, Side, haT,
    false_imp_iff, not_false_eq_true, true_imp_iff, true_and]
  tauto

private lemma cell_insert_insert [DecidableEq ι] {p : V} {W : Submodule ℝ V} {s T : Finset ι}
    {a : ι} (ha : a ∉ s) :
    cell l c p W (insert a s) (insert a T) = cell l c p W s T ∩ {x | l a x < c a} := by
  ext x
  simp only [cell, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.forall_mem_insert]
  have h : (∀ i ∈ s, Side (insert a T) i (l i x) (c i)) ↔ ∀ i ∈ s, Side T i (l i x) (c i) :=
    forall₂_congr fun i hi ↦ side_insert ha hi _ _
  rw [h]
  simp only [Side, Finset.mem_insert_self, true_imp_iff, not_true_eq_false, false_imp_iff,
    and_true]
  tauto

private lemma fl_insert [DecidableEq ι] {p : V} {W : Submodule ℝ V} {B : Finset ι} {a : ι} :
    fl l c p W (insert a B) = fl l c p W B ∩ {x | l a x = c a} := by
  ext x
  simp only [fl, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.forall_mem_insert]
  tauto

private lemma kerInf_insert [DecidableEq ι] (B : Finset ι) (a : ι) :
    kerInf l (insert a B) = LinearMap.ker (l a) ⊓ kerInf l B := by
  simp only [kerInf, Finset.iInf_insert]

private lemma kerInf_empty : kerInf l (∅ : Finset ι) = ⊤ := by
  simp [kerInf]

/-- A nonzero functional on `W` cuts it in a subspace of codimension one. -/
private lemma finrank_inf_ker_add_one [FiniteDimensional ℝ V] {W : Submodule ℝ V} {f : Dual ℝ V}
    {w : V} (hw : w ∈ W) (hfw : f w ≠ 0) :
    finrank ℝ ↥(W ⊓ LinearMap.ker f) + 1 = finrank ℝ W := by
  have hsup : W ⊔ LinearMap.ker f = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v ↦ Submodule.mem_sup.2
      ⟨(f v / f w) • w, W.smul_mem _ hw, v - (f v / f w) • w, ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfw, sub_self]
  have hrange : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.2 fun t ↦ ⟨(t / f w) • w, by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfw]⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker f)
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  rw [hsup, finrank_top] at h1
  rw [hrange, finrank_top, finrank_self] at h2
  omega

/-- The indicator `1` or `0` of a proposition, as an integer. -/
private noncomputable def ind (P : Prop) : ℤ := by
  classical exact if P then 1 else 0

private lemma ind_pos {P : Prop} (h : P) : ind P = 1 := by
  simp [ind, h]

private lemma ind_neg {P : Prop} (h : ¬P) : ind P = 0 := by
  simp [ind, h]

private lemma card_insert_of_mem_powerset [DecidableEq ι] {s B : Finset ι} {a : ι} (ha : a ∉ s)
    (hB : B ∈ s.powerset) : #(insert a B) = #B + 1 := by
  have haB : a ∉ B := fun h ↦ ha (Finset.mem_powerset.1 hB h)
  simp [haB]

/-- Near a point of a cell, the cell contains a segment in every direction of `W`. -/
private lemma eventually_add_smul_mem_cell {p x u : V} {W : Submodule ℝ V} {s T : Finset ι}
    (hx : x ∈ cell l c p W s T) (hu : u ∈ W) :
    ∀ᶠ t in nhds (0 : ℝ), x + t • u ∈ cell l c p W s T := by
  have hcont (i : ι) : Filter.Tendsto (fun t : ℝ ↦ l i (x + t • u)) (nhds 0) (nhds (l i x)) := by
    have : Continuous fun t : ℝ ↦ l i x + t * l i u := by fun_prop
    simpa [map_add, map_smul] using this.tendsto 0
  have h : ∀ i ∈ s, ∀ᶠ t in nhds (0 : ℝ), Side T i (l i (x + t • u)) (c i) := by
    intro i hi
    obtain ⟨h1, h2⟩ := hx.2 i hi
    by_cases hiT : i ∈ T
    · filter_upwards [(hcont i).eventually (gt_mem_nhds (h1 hiT))] with t ht
      exact ⟨fun _ ↦ ht, fun h ↦ (h hiT).elim⟩
    · filter_upwards [(hcont i).eventually (lt_mem_nhds (h2 hiT))] with t ht
      exact ⟨fun h ↦ (hiT h).elim, fun _ ↦ ht⟩
  filter_upwards [(Filter.eventually_all_finset s).2 h] with t ht
  refine ⟨?_, ht⟩
  rw [add_sub_right_comm]
  exact W.add_mem hx.1 (W.smul_mem t hu)

/-- A cell meeting the hyperplane `l a = c a`, which is transverse to `W`, meets both of its open
sides. -/
private lemma exists_mem_cell_lt_and_gt {p x u : V} {W : Submodule ℝ V} {s T : Finset ι} {a : ι}
    (hx : x ∈ cell l c p W s T) (hxa : l a x = c a) (hu : u ∈ W) (hua : l a u = 1) :
    (∃ y ∈ cell l c p W s T, c a < l a y) ∧ ∃ y ∈ cell l c p W s T, l a y < c a := by
  have h := eventually_add_smul_mem_cell hx hu
  have hval (t : ℝ) : l a (x + t • u) = c a + t := by simp [hxa, hua]
  obtain ⟨t, ht, ht0⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
    eventually_mem_nhdsWithin).exists
  obtain ⟨t', ht', ht0'⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := Set.Iio 0))).and
    eventually_mem_nhdsWithin).exists
  exact ⟨⟨_, ht, by rw [hval]; linarith [Set.mem_Ioi.1 ht0]⟩,
    ⟨_, ht', by rw [hval]; linarith [Set.mem_Iio.1 ht0']⟩⟩

/-- A cell meeting both open sides of the hyperplane `l a = c a` meets the hyperplane. -/
private lemma exists_mem_cell_eq {p y z : V} {W : Submodule ℝ V} {s T : Finset ι} {a : ι}
    (hy : y ∈ cell l c p W s T) (hz : z ∈ cell l c p W s T) (hya : c a < l a y)
    (hza : l a z < c a) : ∃ x ∈ cell l c p W s T, l a x = c a := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (l a y - c a) / (l a y - l a z) := ⟨_, rfl⟩
  have hd : 0 < l a y - l a z := by linarith
  have hθ0 : 0 < θ := hθ ▸ div_pos (by linarith) hd
  have hθ1 : θ < 1 := hθ ▸ (div_lt_one hd).2 (by linarith)
  have hθd : θ * (l a y - l a z) = l a y - c a := by rw [hθ, div_mul_cancel₀ _ hd.ne']
  have hval (i : ι) : l i (y + θ • (z - y)) = (1 - θ) * l i y + θ * l i z := by
    simp only [map_add, map_smul, map_sub, smul_eq_mul]; ring
  refine ⟨y + θ • (z - y), ⟨?_, fun i hi ↦ ?_⟩, ?_⟩
  · have : y + θ • (z - y) - p = (y - p) + θ • ((z - p) - (y - p)) := by
      rw [sub_sub_sub_cancel_right]; abel
    rw [this]
    exact W.add_mem hy.1 (W.smul_mem _ (W.sub_mem hz.1 hy.1))
  · obtain ⟨hy1, hy2⟩ := hy.2 i hi
    obtain ⟨hz1, hz2⟩ := hz.2 i hi
    rw [hval]
    exact ⟨fun h ↦ by nlinarith [mul_lt_mul_of_pos_left (hy1 h) (sub_pos.2 hθ1),
        mul_lt_mul_of_pos_left (hz1 h) hθ0],
      fun h ↦ by nlinarith [mul_lt_mul_of_pos_left (hy2 h) (sub_pos.2 hθ1),
        mul_lt_mul_of_pos_left (hz2 h) hθ0]⟩
  · rw [hval]
    linear_combination (-1 : ℝ) * hθd

/-- Cutting a cell `C` by a transverse hyperplane `H`: `[C ∩ H⁺] + [C ∩ H⁻] = [C] + [C ∩ H]`. -/
private lemma ind_cell_gt_add_ind_cell_lt {p u : V} {W : Submodule ℝ V} {s T : Finset ι} {a : ι}
    (hu : u ∈ W) (hua : l a u = 1) :
    ind (cell l c p W s T ∩ {x | c a < l a x}).Nonempty +
        ind (cell l c p W s T ∩ {x | l a x < c a}).Nonempty =
      ind (cell l c p W s T).Nonempty + ind (cell l c p W s T ∩ {x | l a x = c a}).Nonempty := by
  by_cases hM : (cell l c p W s T ∩ {x | l a x = c a}).Nonempty
  · obtain ⟨x, hx, hxa⟩ := hM
    obtain ⟨⟨y, hy, hya⟩, ⟨z, hz, hza⟩⟩ := exists_mem_cell_lt_and_gt hx hxa hu hua
    rw [ind_pos ⟨y, hy, hya⟩, ind_pos ⟨z, hz, hza⟩, ind_pos ⟨x, hx⟩, ind_pos ⟨x, hx, hxa⟩]
  rw [ind_neg hM]
  by_cases hP : (cell l c p W s T ∩ {x | c a < l a x}).Nonempty
  · have hQ : ¬(cell l c p W s T ∩ {x | l a x < c a}).Nonempty := by
      rintro ⟨z, hz, hza⟩
      obtain ⟨y, hy, hya⟩ := hP
      obtain ⟨x, hx, hxa⟩ := exists_mem_cell_eq hy hz hya hza
      exact hM ⟨x, hx, hxa⟩
    rw [ind_pos hP, ind_neg hQ, ind_pos (hP.mono Set.inter_subset_left)]
  by_cases hQ : (cell l c p W s T ∩ {x | l a x < c a}).Nonempty
  · rw [ind_neg hP, ind_pos hQ, ind_pos (hQ.mono Set.inter_subset_left)]
    ring
  rw [ind_neg hP, ind_neg hQ, ind_neg]
  rintro ⟨x, hx⟩
  rcases lt_trichotomy (l a x) (c a) with h | h | h
  exacts [hQ ⟨x, hx, h⟩, hM ⟨x, hx, h⟩, hP ⟨x, hx, h⟩]

variable (l c) in
/-- The term of `B` in the alternating sum over the flats meeting `p + W`. -/
private noncomputable def term (p : V) (W : Submodule ℝ V) (B : Finset ι) : ℤ :=
  ind (fl l c p W B).Nonempty * ((-1) ^ #B * (-1) ^ finrank ℝ ↥(W ⊓ kerInf l B))

/-- The hyperplane `l a = c a` inside `p + W`, as an affine subspace through
`p + (c a - l a p) • u`, for a direction `u ∈ W` with `l a u = 1`. -/
private lemma sub_mem_inf_ker_iff {p u x : V} {W : Submodule ℝ V} {a : ι} (hu : u ∈ W)
    (hua : l a u = 1) :
    x - (p + (c a - l a p) • u) ∈ W ⊓ LinearMap.ker (l a) ↔ x - p ∈ W ∧ l a x = c a := by
  have hq : x - (p + (c a - l a p) • u) = (x - p) - (c a - l a p) • u := by abel
  rw [hq, Submodule.mem_inf, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hua, mul_one,
    map_sub]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by simpa using W.add_mem h1 (W.smul_mem (c a - l a p) hu), by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨W.sub_mem h1 (W.smul_mem _ hu), by linarith⟩

/-- The deletion step when `l a` is constant on `p + W`. -/
private lemma sum_step_const [DecidableEq ι] {s : Finset ι} {a : ι} (ha : a ∉ s)
    (ih : ∀ (p : V) (W : Submodule ℝ V), ∑ T ∈ s.powerset, ind (cell l c p W s T).Nonempty =
      (-1) ^ finrank ℝ W * ∑ B ∈ s.powerset, term l c p W B)
    {p : V} {W : Submodule ℝ V} (hW : ∀ w ∈ W, l a w = 0) :
    ∑ T ∈ s.powerset, ind (cell l c p W (insert a s) T).Nonempty +
        ∑ T ∈ s.powerset, ind (cell l c p W (insert a s) (insert a T)).Nonempty =
      (-1) ^ finrank ℝ W * (∑ B ∈ s.powerset, term l c p W B +
        ∑ B ∈ s.powerset, term l c p W (insert a B)) := by
  have hconst (x : V) (hx : x - p ∈ W) : l a x = l a p := by
    have := hW _ hx
    rwa [map_sub, sub_eq_zero] at this
  have hfl (B : Finset ι) (h : c a ≠ l a p) : ind (fl l c p W (insert a B)).Nonempty = 0 :=
    ind_neg fun ⟨x, hx⟩ ↦ h (by rw [← hconst x hx.1, hx.2 a (mem_insert_self _ _)])
  have hle : W ≤ LinearMap.ker (l a) := fun w hw ↦ LinearMap.mem_ker.2 (hW w hw)
  have hside (T : Finset ι) (P : ℝ → Prop) (hP : P (l a p)) :
      cell l c p W s T ∩ {x | P (l a x)} = cell l c p W s T :=
    Set.inter_eq_left.2 fun x hx ↦ by simpa [Set.mem_ofPred_eq, hconst x hx.1] using hP
  have hempty (T : Finset ι) (P : ℝ → Prop) (hP : ¬P (l a p)) :
      ind (cell l c p W s T ∩ {x | P (l a x)}).Nonempty = 0 :=
    ind_neg fun ⟨x, hx, hxa⟩ ↦ hP (by simpa [hconst x hx.1] using hxa)
  have hA (P : ℝ → Prop) (hP : P (l a p)) :
      ∑ T ∈ s.powerset, ind (cell l c p W s T ∩ {x | P (l a x)}).Nonempty =
        ∑ T ∈ s.powerset, ind (cell l c p W s T).Nonempty :=
    sum_congr rfl fun T _ ↦ by rw [hside T P hP]
  have hE (P : ℝ → Prop) (hP : ¬P (l a p)) :
      ∑ T ∈ s.powerset, ind (cell l c p W s T ∩ {x | P (l a x)}).Nonempty = 0 :=
    sum_eq_zero fun T _ ↦ hempty T P hP
  have hF (h : c a ≠ l a p) : ∑ B ∈ s.powerset, term l c p W (insert a B) = 0 :=
    sum_eq_zero fun B _ ↦ by rw [term, hfl B h, zero_mul]
  have h1 : ∑ T ∈ s.powerset, ind (cell l c p W (insert a s) T).Nonempty =
      ∑ T ∈ s.powerset, ind (cell l c p W s T ∩ {x | c a < l a x}).Nonempty :=
    sum_congr rfl fun T hT ↦ by rw [cell_insert ha (mem_powerset.1 hT)]
  have h2 : ∑ T ∈ s.powerset, ind (cell l c p W (insert a s) (insert a T)).Nonempty =
      ∑ T ∈ s.powerset, ind (cell l c p W s T ∩ {x | l a x < c a}).Nonempty :=
    sum_congr rfl fun T _ ↦ by rw [cell_insert_insert ha]
  rw [h1, h2]
  rcases lt_trichotomy (c a) (l a p) with h | h | h
  · rw [hA (c a < ·) h, hE (· < c a) (lt_asymm h), hF h.ne, ih p W, add_zero, add_zero]
  · have hterm (B : Finset ι) (hB : B ∈ s.powerset) :
        term l c p W (insert a B) = -term l c p W B := by
      have hflB : fl l c p W (insert a B) = fl l c p W B := by
        rw [fl_insert]
        exact Set.inter_eq_left.2 fun x hx ↦ by simp [hconst x hx.1, h]
      rw [term, term, hflB, card_insert_of_mem_powerset ha hB, kerInf_insert, ← inf_assoc,
        inf_eq_left.2 hle, pow_succ]
      ring
    rw [hE (c a < ·) (by simp [h]), hE (· < c a) (by simp [h]), sum_congr rfl hterm,
      sum_neg_distrib]
    ring
  · rw [hE (c a < ·) (lt_asymm h), hA (· < c a) h, hF h.ne', ih p W, add_zero, zero_add]

/-- The deletion step when `l a` is not constant on `p + W`. -/
private lemma sum_step_cut [FiniteDimensional ℝ V] [DecidableEq ι] {s : Finset ι} {a : ι}
    (ha : a ∉ s)
    (ih : ∀ (p : V) (W : Submodule ℝ V), ∑ T ∈ s.powerset, ind (cell l c p W s T).Nonempty =
      (-1) ^ finrank ℝ W * ∑ B ∈ s.powerset, term l c p W B)
    {p w : V} {W : Submodule ℝ V} (hw : w ∈ W) (hlw : l a w ≠ 0) :
    ∑ T ∈ s.powerset, ind (cell l c p W (insert a s) T).Nonempty +
        ∑ T ∈ s.powerset, ind (cell l c p W (insert a s) (insert a T)).Nonempty =
      (-1) ^ finrank ℝ W * (∑ B ∈ s.powerset, term l c p W B +
        ∑ B ∈ s.powerset, term l c p W (insert a B)) := by
  have hu : (l a w)⁻¹ • w ∈ W := W.smul_mem _ hw
  have hua : l a ((l a w)⁻¹ • w) = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hlw]
  generalize (l a w)⁻¹ • w = u at hu hua
  have hcell (T : Finset ι) : cell l c (p + (c a - l a p) • u) (W ⊓ LinearMap.ker (l a)) s T =
      cell l c p W s T ∩ {x | l a x = c a} := by
    ext x
    simp only [cell, Set.mem_inter_iff, Set.mem_ofPred_eq, sub_mem_inf_ker_iff hu hua]
    tauto
  have hterm (B : Finset ι) (hB : B ∈ s.powerset) : term l c p W (insert a B) =
      -term l c (p + (c a - l a p) • u) (W ⊓ LinearMap.ker (l a)) B := by
    have hflB : fl l c (p + (c a - l a p) • u) (W ⊓ LinearMap.ker (l a)) B =
        fl l c p W (insert a B) := by
      ext x
      simp only [fl, Set.mem_ofPred_eq, sub_mem_inf_ker_iff hu hua, Finset.forall_mem_insert]
      tauto
    rw [term, term, hflB, card_insert_of_mem_powerset ha hB, kerInf_insert, inf_assoc, pow_succ]
    ring
  conv_lhs =>
    rw [← sum_add_distrib]
  rw [sum_congr rfl fun T hT ↦ by rw [cell_insert ha (mem_powerset.1 hT), cell_insert_insert ha,
      ind_cell_gt_add_ind_cell_lt hu hua, ← hcell T],
    sum_add_distrib, ih p W, ih, sum_congr rfl hterm, sum_neg_distrib,
    ← finrank_inf_ker_add_one hw hlw, pow_succ]
  ring

/-- **The count of the cells** of finitely many affine functionals on an affine subspace `p + W`:
`∑_T [cell T ≠ ∅] = (-1) ^ dim W * ∑_{B, flat meets p + W} (-1) ^ |B| (-1) ^ dim (W ∩ ker B)`. -/
private theorem sum_ind_cell [FiniteDimensional ℝ V] (s : Finset ι) :
    ∀ (p : V) (W : Submodule ℝ V), ∑ T ∈ s.powerset, ind (cell l c p W s T).Nonempty =
      (-1) ^ finrank ℝ W * ∑ B ∈ s.powerset, term l c p W B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro p W
    have h1 : (cell l c p W ∅ ∅).Nonempty := ⟨p, by simp [cell]⟩
    have h2 : (fl l c p W ∅).Nonempty := ⟨p, by simp [fl]⟩
    rw [powerset_empty, sum_singleton, sum_singleton, term, ind_pos h1, ind_pos h2, kerInf_empty,
      inf_top_eq, card_empty, pow_zero, one_mul, one_mul, ← mul_pow]
    norm_num
  | @insert a s ha ih =>
    intro p W
    rw [sum_powerset_insert ha, sum_powerset_insert ha]
    by_cases hW : ∀ w ∈ W, l a w = 0
    · exact sum_step_const ha ih hW
    · push Not at hW
      obtain ⟨w, hw, hlw⟩ := hW
      exact sum_step_cut ha ih hw hlw


/-! ### The relatively bounded cells -/

/-- `y` is weakly on the side prescribed by `T` at the index `i`. -/
private def WSide (T : Finset ι) (i : ι) (y : ℝ) : Prop :=
  (i ∈ T → y ≤ 0) ∧ (i ∉ T → 0 ≤ y)

variable (l) in
/-- The recession cone of the cell of `T` inside `W` is contained in the common kernel of `s`. -/
private def Rec (W : Submodule ℝ V) (s T : Finset ι) : Prop :=
  ∀ v ∈ W, (∀ i ∈ s, WSide T i (l i v)) → ∀ i ∈ s, l i v = 0

variable (l c) in
/-- The term of `B` in the alternating sum `χ(1)` over the flats meeting `p + W`. -/
private noncomputable def termb (p : V) (W : Submodule ℝ V) (B : Finset ι) : ℤ :=
  ind (fl l c p W B).Nonempty * (-1) ^ #B

private lemma rec_insert_iff [DecidableEq ι] {W : Submodule ℝ V} {s T : Finset ι} {a : ι}
    (ha : a ∉ s) (hT : T ⊆ s) : Rec l W (insert a s) T ↔ ∀ v ∈ W,
      (∀ i ∈ s, WSide T i (l i v)) → 0 ≤ l a v → l a v = 0 ∧ ∀ i ∈ s, l i v = 0 := by
  have haT : a ∉ T := fun h ↦ ha (hT h)
  refine forall₂_congr fun v _ ↦ ?_
  simp only [Finset.forall_mem_insert, WSide, haT, false_imp_iff, not_false_eq_true,
    true_imp_iff, true_and]
  tauto

private lemma rec_insert_insert_iff [DecidableEq ι] {W : Submodule ℝ V} {s T : Finset ι} {a : ι}
    (ha : a ∉ s) : Rec l W (insert a s) (insert a T) ↔ ∀ v ∈ W,
      (∀ i ∈ s, WSide T i (l i v)) → l a v ≤ 0 → l a v = 0 ∧ ∀ i ∈ s, l i v = 0 := by
  refine forall₂_congr fun v _ ↦ ?_
  have h : (∀ i ∈ s, WSide (insert a T) i (l i v)) ↔ ∀ i ∈ s, WSide T i (l i v) :=
    forall₂_congr fun i hi ↦ by
      have : i ≠ a := by rintro rfl; exact ha hi
      simp [WSide, this]
  rw [Finset.forall_mem_insert, Finset.forall_mem_insert, h]
  simp only [WSide, Finset.mem_insert_self, true_imp_iff, not_true_eq_false, false_imp_iff,
    and_true]
  tauto

private lemma add_div_neg_mul (x : ℝ) {y : ℝ} (hy : y ≠ 0) : x + x / -y * y = 0 := by
  rw [div_mul_eq_mul_div, div_neg, mul_div_assoc, div_self hy, mul_one, add_neg_cancel]

private lemma ind_and_neg {P : Prop} (Q : Prop) (h : ¬P) : ind (P ∧ Q) = 0 :=
  ind_neg fun h' ↦ h h'.1

private lemma mem_kerInf {B : Finset ι} {v : V} : v ∈ kerInf l B ↔ ∀ i ∈ B, l i v = 0 := by
  simp [kerInf, Submodule.mem_iInf]

/-- A cell contains the rays from its points in the directions of its recession cone. -/
private lemma add_smul_mem_cell {p x v : V} {W : Submodule ℝ V} {s T : Finset ι}
    (hx : x ∈ cell l c p W s T) (hv : v ∈ W) (hK : ∀ i ∈ s, WSide T i (l i v)) {t : ℝ}
    (ht : 0 ≤ t) : x + t • v ∈ cell l c p W s T := by
  refine ⟨by rw [add_sub_right_comm]; exact W.add_mem hx.1 (W.smul_mem t hv), fun i hi ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hx.2 i hi
  obtain ⟨k1, k2⟩ := hK i hi
  simp only [map_add, map_smul, smul_eq_mul]
  exact ⟨fun h ↦ by nlinarith [mul_le_mul_of_nonneg_left (k1 h) ht, h1 h],
    fun h ↦ by nlinarith [mul_le_mul_of_nonneg_left (k2 h) ht, h2 h]⟩

/-- If a nonempty cell lies on the side `c a < l a` then `l a ≥ 0` on its recession cone. -/
private lemma nonneg_of_subset_gt {p x v : V} {W : Submodule ℝ V} {s T : Finset ι} {a : ι}
    (hx : x ∈ cell l c p W s T) (hC : ∀ y ∈ cell l c p W s T, c a < l a y) (hv : v ∈ W)
    (hK : ∀ i ∈ s, WSide T i (l i v)) : 0 ≤ l a v := by
  by_contra! h
  have ht : 0 ≤ (l a x - c a) / -l a v :=
    div_nonneg (sub_nonneg.2 (hC x hx).le) (neg_nonneg.2 h.le)
  have hx' := hC _ (add_smul_mem_cell hx hv hK ht)
  rw [map_add, map_smul, smul_eq_mul] at hx'
  linarith [add_div_neg_mul (l a x - c a) h.ne]

/-- If a nonempty cell lies on the side `l a < c a` then `l a ≤ 0` on its recession cone. -/
private lemma nonpos_of_subset_lt {p x v : V} {W : Submodule ℝ V} {s T : Finset ι} {a : ι}
    (hx : x ∈ cell l c p W s T) (hC : ∀ y ∈ cell l c p W s T, l a y < c a) (hv : v ∈ W)
    (hK : ∀ i ∈ s, WSide T i (l i v)) : l a v ≤ 0 := by
  by_contra! h
  have hx' := hC _ (add_smul_mem_cell hx hv hK (div_nonneg (sub_nonneg.2 (hC x hx).le) h.le :
    0 ≤ (c a - l a x) / l a v))
  rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h.ne'] at hx'
  linarith

/-- If the recession cone of a cell meets the hyperplane `l a = 0` only inside the common kernel
of `s`, then one of its two halves `l a ≥ 0`, `l a ≤ 0` lies in the common kernel. -/
private lemma rec_or_of_rec_inf {W : Submodule ℝ V} {s T : Finset ι} {a : ι}
    (hR' : Rec l (W ⊓ LinearMap.ker (l a)) s T) :
    (∀ v ∈ W, (∀ i ∈ s, WSide T i (l i v)) → 0 ≤ l a v → ∀ i ∈ s, l i v = 0) ∨
      ∀ v ∈ W, (∀ i ∈ s, WSide T i (l i v)) → l a v ≤ 0 → ∀ i ∈ s, l i v = 0 := by
  by_contra! h
  obtain ⟨⟨v₁, hv₁, hK₁, h₁, i, hi, hne⟩, ⟨v₂, hv₂, hK₂, h₂, j, hj, hne₂⟩⟩ := h
  have hpos : 0 < l a v₁ := h₁.lt_of_ne fun h ↦
    hne (hR' v₁ (Submodule.mem_inf.2 ⟨hv₁, LinearMap.mem_ker.2 h.symm⟩) hK₁ i hi)
  have hneg : l a v₂ < 0 := h₂.lt_of_ne fun h ↦
    hne₂ (hR' v₂ (Submodule.mem_inf.2 ⟨hv₂, LinearMap.mem_ker.2 h⟩) hK₂ j hj)
  have ht : 0 < l a v₁ / -l a v₂ := div_pos hpos (neg_pos.2 hneg)
  have hL := hR' (v₁ + (l a v₁ / -l a v₂) • v₂) (Submodule.mem_inf.2
    ⟨W.add_mem hv₁ (W.smul_mem _ hv₂), LinearMap.mem_ker.2 (by
      rw [map_add, map_smul, smul_eq_mul, add_div_neg_mul _ hneg.ne])⟩) (fun k hk ↦ by
      obtain ⟨a₁, a₂⟩ := hK₁ k hk
      obtain ⟨b₁, b₂⟩ := hK₂ k hk
      simp only [WSide, map_add, map_smul, smul_eq_mul]
      exact ⟨fun h ↦ by nlinarith [mul_le_mul_of_nonneg_left (b₁ h) ht.le, a₁ h],
        fun h ↦ by nlinarith [mul_le_mul_of_nonneg_left (b₂ h) ht.le, a₂ h]⟩) i hi
  rw [map_add, map_smul, smul_eq_mul] at hL
  obtain ⟨a₁, a₂⟩ := hK₁ i hi
  obtain ⟨b₁, b₂⟩ := hK₂ i hi
  by_cases hT : i ∈ T
  · exact hne (le_antisymm (a₁ hT) (by nlinarith [mul_le_mul_of_nonneg_left (b₁ hT) ht.le]))
  · exact hne (le_antisymm (by nlinarith [mul_le_mul_of_nonneg_left (b₂ hT) ht.le]) (a₂ hT))

/-- The step of the bounded count for one cell met by the hyperplane `l a = c a`. -/
private lemma ind_rec_of_meet [DecidableEq ι] {W : Submodule ℝ V} {s T : Finset ι} {a : ι}
    (ha : a ∉ s) (hT : T ⊆ s) (hle : W ⊓ kerInf l s ≤ LinearMap.ker (l a)) :
    ind (Rec l W (insert a s) T) + ind (Rec l W (insert a s) (insert a T)) =
      ind (Rec l W s T) + ind (Rec l (W ⊓ LinearMap.ker (l a)) s T) := by
  have hplus (P : ℝ → Prop) : (∀ v ∈ W, (∀ i ∈ s, WSide T i (l i v)) → P (l a v) →
      l a v = 0 ∧ ∀ i ∈ s, l i v = 0) ↔
      ∀ v ∈ W, (∀ i ∈ s, WSide T i (l i v)) → P (l a v) → ∀ i ∈ s, l i v = 0 :=
    forall₂_congr fun v hv ↦ ⟨fun h hK hP ↦ (h hK hP).2, fun h hK hP ↦
      ⟨LinearMap.mem_ker.1 (hle (Submodule.mem_inf.2 ⟨hv, mem_kerInf.2 (h hK hP)⟩)), h hK hP⟩⟩
  rw [rec_insert_iff ha hT, rec_insert_insert_iff ha, hplus (0 ≤ ·), hplus (· ≤ 0)]
  by_cases hR : Rec l W s T
  · rw [ind_pos fun v hv hK _ ↦ hR v hv hK, ind_pos fun v hv hK _ ↦ hR v hv hK, ind_pos hR,
      ind_pos (show Rec l (W ⊓ LinearMap.ker (l a)) s T from
        fun v hv hK ↦ hR v (Submodule.mem_inf.1 hv).1 hK)]
  rw [ind_neg hR]
  by_cases hR' : Rec l (W ⊓ LinearMap.ker (l a)) s T
  · rw [ind_pos hR']
    rcases rec_or_of_rec_inf hR' with h | h
    · rw [ind_pos h, ind_neg fun h' ↦ hR fun v hv hK ↦
        (le_total 0 (l a v)).elim (h v hv hK) (h' v hv hK)]
      ring
    · rw [ind_pos h, ind_neg fun h' ↦ hR fun v hv hK ↦
        (le_total 0 (l a v)).elim (h' v hv hK) (h v hv hK)]
  · rw [ind_neg hR']
    simp only [Rec, not_forall] at hR'
    obtain ⟨v, hv, hK, i, hi, hne⟩ := hR'
    have h0 : l a v = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 hv).2
    have hA : ¬∀ v ∈ W, (∀ i ∈ s, WSide T i (l i v)) → 0 ≤ l a v → ∀ i ∈ s, l i v = 0 :=
      fun h ↦ hne (h v (Submodule.mem_inf.1 hv).1 hK h0.ge i hi)
    have hB : ¬∀ v ∈ W, (∀ i ∈ s, WSide T i (l i v)) → l a v ≤ 0 → ∀ i ∈ s, l i v = 0 :=
      fun h ↦ hne (h v (Submodule.mem_inf.1 hv).1 hK h0.le i hi)
    rw [ind_neg hA, ind_neg hB]

/-- The step of the bounded count for one cell, when the hyperplane `l a = c a` is transverse to
`W` and contains the lineality space `W ∩ ker s`. -/
private lemma ind_cell_rec_step [DecidableEq ι] {p u : V} {W : Submodule ℝ V} {s T : Finset ι}
    {a : ι} (ha : a ∉ s) (hT : T ⊆ s) (hu : u ∈ W) (hua : l a u = 1)
    (hle : W ⊓ kerInf l s ≤ LinearMap.ker (l a)) :
    ind ((cell l c p W s T ∩ {x | c a < l a x}).Nonempty ∧ Rec l W (insert a s) T) +
        ind ((cell l c p W s T ∩ {x | l a x < c a}).Nonempty ∧
          Rec l W (insert a s) (insert a T)) =
      ind ((cell l c p W s T).Nonempty ∧ Rec l W s T) +
        ind ((cell l c p W s T ∩ {x | l a x = c a}).Nonempty ∧
          Rec l (W ⊓ LinearMap.ker (l a)) s T) := by
  by_cases hM : (cell l c p W s T ∩ {x | l a x = c a}).Nonempty
  · obtain ⟨x, hx, hxa⟩ := hM
    obtain ⟨⟨y, hy, hya⟩, ⟨z, hz, hza⟩⟩ := exists_mem_cell_lt_and_gt hx hxa hu hua
    have hP : (cell l c p W s T ∩ {x | c a < l a x}).Nonempty := ⟨y, hy, hya⟩
    have hQ : (cell l c p W s T ∩ {x | l a x < c a}).Nonempty := ⟨z, hz, hza⟩
    have hC : (cell l c p W s T).Nonempty := ⟨x, hx⟩
    have hM : (cell l c p W s T ∩ {x | l a x = c a}).Nonempty := ⟨x, hx, hxa⟩
    rw [and_iff_right hP, and_iff_right hQ, and_iff_right hC, and_iff_right hM]
    exact ind_rec_of_meet ha hT hle
  rw [ind_and_neg _ hM, add_zero]
  have hside (y : V) (hy : y ∈ cell l c p W s T) :
      (c a < l a y ∧ ¬(cell l c p W s T ∩ {x | l a x < c a}).Nonempty) ∨
        (l a y < c a ∧ ¬(cell l c p W s T ∩ {x | c a < l a x}).Nonempty) := by
    rcases lt_trichotomy (l a y) (c a) with h | h | h
    · refine Or.inr ⟨h, fun ⟨z, hz, hza⟩ ↦ ?_⟩
      obtain ⟨x, hx, hxa⟩ := exists_mem_cell_eq hz hy hza h
      exact hM ⟨x, hx, hxa⟩
    · exact (hM ⟨y, hy, h⟩).elim
    · refine Or.inl ⟨h, fun ⟨z, hz, hza⟩ ↦ ?_⟩
      obtain ⟨x, hx, hxa⟩ := exists_mem_cell_eq hy hz h hza
      exact hM ⟨x, hx, hxa⟩
  by_cases hC : (cell l c p W s T).Nonempty
  · obtain ⟨x, hx⟩ := hC
    have hCn : (cell l c p W s T).Nonempty := ⟨x, hx⟩
    have hker (v : V) (hv : v ∈ W) (h : ∀ i ∈ s, l i v = 0) : l a v = 0 :=
      LinearMap.mem_ker.1 (hle (Submodule.mem_inf.2 ⟨hv, mem_kerInf.2 h⟩))
    rcases hside x hx with ⟨hxa, hQ⟩ | ⟨hxa, hP⟩
    · have hC' (y : V) (hy : y ∈ cell l c p W s T) : c a < l a y :=
        ((hside y hy).resolve_right fun h ↦ h.2 ⟨x, hx, hxa⟩).1
      have hP : (cell l c p W s T ∩ {x | c a < l a x}).Nonempty := ⟨x, hx, hxa⟩
      rw [ind_and_neg _ hQ, add_zero, and_iff_right hP, and_iff_right hCn,
        rec_insert_iff ha hT]
      exact congrArg ind (propext ⟨fun h v hv hK ↦
        (h v hv hK (nonneg_of_subset_gt hx hC' hv hK)).2,
        fun h v hv hK _ ↦ ⟨hker v hv (h v hv hK), h v hv hK⟩⟩)
    · have hC' (y : V) (hy : y ∈ cell l c p W s T) : l a y < c a :=
        ((hside y hy).resolve_left fun h ↦ h.2 ⟨x, hx, hxa⟩).1
      have hQ : (cell l c p W s T ∩ {x | l a x < c a}).Nonempty := ⟨x, hx, hxa⟩
      rw [ind_and_neg _ hP, zero_add, and_iff_right hQ, and_iff_right hCn,
        rec_insert_insert_iff ha]
      exact congrArg ind (propext ⟨fun h v hv hK ↦
        (h v hv hK (nonpos_of_subset_lt hx hC' hv hK)).2,
        fun h v hv hK _ ↦ ⟨hker v hv (h v hv hK), h v hv hK⟩⟩)
  · have hP : ¬(cell l c p W s T ∩ {x | c a < l a x}).Nonempty :=
      fun h ↦ hC (h.mono Set.inter_subset_left)
    have hQ : ¬(cell l c p W s T ∩ {x | l a x < c a}).Nonempty :=
      fun h ↦ hC (h.mono Set.inter_subset_left)
    rw [ind_and_neg _ hP, ind_and_neg _ hQ, ind_and_neg _ hC, add_zero]

private lemma sum_rec_step_zero [DecidableEq ι] {s : Finset ι} {a : ι} (ha : a ∉ s) {p v : V}
    {W : Submodule ℝ V} (hv : v ∈ W ⊓ kerInf l s) (hav : l a v ≠ 0) :
    ∑ T ∈ s.powerset, ind ((cell l c p W (insert a s) T).Nonempty ∧ Rec l W (insert a s) T) +
        ∑ T ∈ s.powerset, ind ((cell l c p W (insert a s) (insert a T)).Nonempty ∧
          Rec l W (insert a s) (insert a T)) =
      (-1) ^ (finrank ℝ W + finrank ℝ ↥(W ⊓ kerInf l (insert a s))) *
        (∑ B ∈ s.powerset, termb l c p W B + ∑ B ∈ s.powerset, termb l c p W (insert a B)) := by
  obtain ⟨hvW, hvs⟩ := Submodule.mem_inf.1 hv
  rw [mem_kerInf] at hvs
  obtain ⟨w, hwW, hws, hw⟩ : ∃ w ∈ W, (∀ i ∈ s, l i w = 0) ∧ 0 < l a w := by
    rcases hav.lt_or_gt with h | h
    · exact ⟨-v, W.neg_mem hvW, fun i hi ↦ by rw [map_neg, hvs i hi, neg_zero],
        by rw [map_neg]; linarith⟩
    · exact ⟨v, hvW, hvs, h⟩
  have hK (T : Finset ι) (x : V) (hx : ∀ i ∈ s, l i x = 0) : ∀ i ∈ s, WSide T i (l i x) :=
    fun i hi ↦ by simp [WSide, hx i hi]
  have hwn : ∀ i ∈ s, l i (-w) = 0 := fun i hi ↦ by rw [map_neg, hws i hi, neg_zero]
  have h1 : ∑ T ∈ s.powerset,
      ind ((cell l c p W (insert a s) T).Nonempty ∧ Rec l W (insert a s) T) = 0 :=
    sum_eq_zero fun T hT ↦ ind_neg fun ⟨_, h⟩ ↦ hw.ne'
      ((rec_insert_iff ha (mem_powerset.1 hT)).1 h w hwW (hK T w hws) hw.le).1
  have h2 : ∑ T ∈ s.powerset, ind ((cell l c p W (insert a s) (insert a T)).Nonempty ∧
      Rec l W (insert a s) (insert a T)) = 0 :=
    sum_eq_zero fun T _ ↦ ind_neg fun ⟨_, h⟩ ↦ hw.ne' (neg_eq_zero.1 ((map_neg (l a) w).symm.trans
      ((rec_insert_insert_iff ha).1 h (-w) (W.neg_mem hwW) (hK T _ hwn)
        (by rw [map_neg]; linarith)).1))
  have hterm (B : Finset ι) (hB : B ∈ s.powerset) :
      termb l c p W (insert a B) = -termb l c p W B := by
    have hfl : (fl l c p W (insert a B)).Nonempty ↔ (fl l c p W B).Nonempty := by
      refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.1, fun i hi ↦ hx.2 i (mem_insert_of_mem hi)⟩,
        fun ⟨x, hx⟩ ↦ ⟨x + ((c a - l a x) / l a w) • w, ?_, ?_⟩⟩
      · rw [add_sub_right_comm]
        exact W.add_mem hx.1 (W.smul_mem _ hwW)
      · rw [Finset.forall_mem_insert, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw.ne']
        refine ⟨by ring, fun i hi ↦ ?_⟩
        rw [map_add, map_smul, hws i (mem_powerset.1 hB hi), smul_zero, add_zero, hx.2 i hi]
    rw [termb, termb, hfl, card_insert_of_mem_powerset ha hB, pow_succ]
    ring
  rw [h1, h2, sum_congr rfl hterm, sum_neg_distrib, add_neg_cancel, mul_zero, add_zero]

private lemma sum_rec_step_const [DecidableEq ι] {s : Finset ι} {a : ι} (ha : a ∉ s)
    (ih : ∀ (p : V) (W : Submodule ℝ V),
      ∑ T ∈ s.powerset, ind ((cell l c p W s T).Nonempty ∧ Rec l W s T) =
        (-1) ^ (finrank ℝ W + finrank ℝ ↥(W ⊓ kerInf l s)) * ∑ B ∈ s.powerset, termb l c p W B)
    {p : V} {W : Submodule ℝ V} (hW : ∀ w ∈ W, l a w = 0) :
    ∑ T ∈ s.powerset, ind ((cell l c p W (insert a s) T).Nonempty ∧ Rec l W (insert a s) T) +
        ∑ T ∈ s.powerset, ind ((cell l c p W (insert a s) (insert a T)).Nonempty ∧
          Rec l W (insert a s) (insert a T)) =
      (-1) ^ (finrank ℝ W + finrank ℝ ↥(W ⊓ kerInf l (insert a s))) *
        (∑ B ∈ s.powerset, termb l c p W B + ∑ B ∈ s.powerset, termb l c p W (insert a B)) := by
  have hconst (x : V) (hx : x - p ∈ W) : l a x = l a p := by
    have := hW _ hx
    rwa [map_sub, sub_eq_zero] at this
  have hle : W ≤ LinearMap.ker (l a) := fun w hw ↦ LinearMap.mem_ker.2 (hW w hw)
  have hrec (T : Finset ι) (hT : T ∈ s.powerset) : Rec l W (insert a s) T ↔ Rec l W s T := by
    rw [rec_insert_iff ha (mem_powerset.1 hT)]
    unfold Rec
    exact forall₂_congr fun v hv ↦ by simp [hW v hv]
  have hrec' (T : Finset ι) : Rec l W (insert a s) (insert a T) ↔ Rec l W s T := by
    rw [rec_insert_insert_iff ha]
    unfold Rec
    exact forall₂_congr fun v hv ↦ by simp [hW v hv]
  have hA (P : ℝ → Prop) (hP : P (l a p)) : ∑ T ∈ s.powerset,
      ind ((cell l c p W s T ∩ {x | P (l a x)}).Nonempty ∧ Rec l W s T) =
        ∑ T ∈ s.powerset, ind ((cell l c p W s T).Nonempty ∧ Rec l W s T) :=
    sum_congr rfl fun T _ ↦ by
      rw [Set.inter_eq_left.2 fun x hx ↦ by simpa [hconst x hx.1] using hP]
  have hE (P : ℝ → Prop) (hP : ¬P (l a p)) : ∑ T ∈ s.powerset,
      ind ((cell l c p W s T ∩ {x | P (l a x)}).Nonempty ∧ Rec l W s T) = 0 :=
    sum_eq_zero fun T _ ↦ ind_neg fun ⟨⟨x, hx, hxa⟩, _⟩ ↦ hP (by simpa [hconst x hx.1] using hxa)
  have hF (h : c a ≠ l a p) : ∑ B ∈ s.powerset, termb l c p W (insert a B) = 0 :=
    sum_eq_zero fun B _ ↦ by
      rw [termb, ind_neg fun ⟨x, hx⟩ ↦ h (by rw [← hconst x hx.1, hx.2 a (mem_insert_self _ _)]),
        zero_mul]
  have h1 : ∑ T ∈ s.powerset,
      ind ((cell l c p W (insert a s) T).Nonempty ∧ Rec l W (insert a s) T) = ∑ T ∈ s.powerset,
        ind ((cell l c p W s T ∩ {x | c a < l a x}).Nonempty ∧ Rec l W s T) :=
    sum_congr rfl fun T hT ↦ by rw [cell_insert ha (mem_powerset.1 hT), hrec T hT]
  have h2 : ∑ T ∈ s.powerset, ind ((cell l c p W (insert a s) (insert a T)).Nonempty ∧
      Rec l W (insert a s) (insert a T)) = ∑ T ∈ s.powerset,
        ind ((cell l c p W s T ∩ {x | l a x < c a}).Nonempty ∧ Rec l W s T) :=
    sum_congr rfl fun T _ ↦ by rw [cell_insert_insert ha, hrec' T]
  rw [h1, h2, kerInf_insert, ← inf_assoc, inf_eq_left.2 hle]
  rcases lt_trichotomy (c a) (l a p) with h | h | h
  · rw [hA (c a < ·) h, hE (· < c a) (lt_asymm h), hF h.ne, ih p W, add_zero, add_zero]
  · have hterm (B : Finset ι) (hB : B ∈ s.powerset) :
        termb l c p W (insert a B) = -termb l c p W B := by
      have hflB : fl l c p W (insert a B) = fl l c p W B := by
        rw [fl_insert]
        exact Set.inter_eq_left.2 fun x hx ↦ by simp [hconst x hx.1, h]
      rw [termb, termb, hflB, card_insert_of_mem_powerset ha hB, pow_succ]
      ring
    rw [hE (c a < ·) (by simp [h]), hE (· < c a) (by simp [h]), sum_congr rfl hterm,
      sum_neg_distrib, add_neg_cancel, mul_zero, add_zero]
  · rw [hE (c a < ·) (lt_asymm h), hA (· < c a) h, hF h.ne', ih p W, add_zero, zero_add]

private lemma sum_rec_step_cut [FiniteDimensional ℝ V] [DecidableEq ι] {s : Finset ι} {a : ι}
    (ha : a ∉ s) (ih : ∀ (p : V) (W : Submodule ℝ V),
      ∑ T ∈ s.powerset, ind ((cell l c p W s T).Nonempty ∧ Rec l W s T) =
        (-1) ^ (finrank ℝ W + finrank ℝ ↥(W ⊓ kerInf l s)) * ∑ B ∈ s.powerset, termb l c p W B)
    {p w : V} {W : Submodule ℝ V} (hw : w ∈ W) (hlw : l a w ≠ 0)
    (hle : W ⊓ kerInf l s ≤ LinearMap.ker (l a)) :
    ∑ T ∈ s.powerset, ind ((cell l c p W (insert a s) T).Nonempty ∧ Rec l W (insert a s) T) +
        ∑ T ∈ s.powerset, ind ((cell l c p W (insert a s) (insert a T)).Nonempty ∧
          Rec l W (insert a s) (insert a T)) =
      (-1) ^ (finrank ℝ W + finrank ℝ ↥(W ⊓ kerInf l (insert a s))) *
        (∑ B ∈ s.powerset, termb l c p W B + ∑ B ∈ s.powerset, termb l c p W (insert a B)) := by
  have hu : (l a w)⁻¹ • w ∈ W := W.smul_mem _ hw
  have hua : l a ((l a w)⁻¹ • w) = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hlw]
  generalize (l a w)⁻¹ • w = u at hu hua
  have hcell (T : Finset ι) : cell l c (p + (c a - l a p) • u) (W ⊓ LinearMap.ker (l a)) s T =
      cell l c p W s T ∩ {x | l a x = c a} := by
    ext x
    simp only [cell, Set.mem_inter_iff, Set.mem_ofPred_eq, sub_mem_inf_ker_iff hu hua]
    tauto
  have hterm (B : Finset ι) (hB : B ∈ s.powerset) : termb l c p W (insert a B) =
      -termb l c (p + (c a - l a p) • u) (W ⊓ LinearMap.ker (l a)) B := by
    have hflB : fl l c (p + (c a - l a p) • u) (W ⊓ LinearMap.ker (l a)) B =
        fl l c p W (insert a B) := by
      ext x
      simp only [fl, Set.mem_ofPred_eq, sub_mem_inf_ker_iff hu hua, Finset.forall_mem_insert]
      tauto
    rw [termb, termb, hflB, card_insert_of_mem_powerset ha hB, pow_succ]
    ring
  conv_lhs =>
    rw [← sum_add_distrib]
  rw [sum_congr rfl fun T hT ↦ by rw [cell_insert ha (mem_powerset.1 hT), cell_insert_insert ha,
      ind_cell_rec_step ha (mem_powerset.1 hT) hu hua hle, ← hcell T],
    sum_add_distrib, ih p W, ih, sum_congr rfl hterm, sum_neg_distrib, kerInf_insert,
    ← inf_assoc, inf_right_comm, inf_eq_left.2 hle, ← finrank_inf_ker_add_one hw hlw]
  ring

/-- **The count of the relatively bounded cells**: the cells whose recession cone lies in the
lineality space `W ∩ ker s` are counted by `(-1) ^ (dim W - dim (W ∩ ker s))` times the
alternating sum `∑_{B, flat meets p + W} (-1) ^ |B|`. -/
private theorem sum_ind_cell_rec [FiniteDimensional ℝ V] (s : Finset ι) :
    ∀ (p : V) (W : Submodule ℝ V),
      ∑ T ∈ s.powerset, ind ((cell l c p W s T).Nonempty ∧ Rec l W s T) =
        (-1) ^ (finrank ℝ W + finrank ℝ ↥(W ⊓ kerInf l s)) * ∑ B ∈ s.powerset, termb l c p W B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro p W
    have h1 : (cell l c p W ∅ ∅).Nonempty ∧ Rec l W ∅ ∅ := ⟨⟨p, by simp [cell]⟩, by simp [Rec]⟩
    have h2 : (fl l c p W ∅).Nonempty := ⟨p, by simp [fl]⟩
    rw [powerset_empty, sum_singleton, sum_singleton, termb, ind_pos h1, ind_pos h2, kerInf_empty,
      inf_top_eq, card_empty, pow_zero, mul_one, mul_one, ← two_mul, pow_mul]
    norm_num
  | @insert a s ha ih =>
    intro p W
    rw [sum_powerset_insert ha, sum_powerset_insert ha]
    by_cases hW : ∀ w ∈ W, l a w = 0
    · exact sum_rec_step_const ha ih hW
    by_cases hle : W ⊓ kerInf l s ≤ LinearMap.ker (l a)
    · push Not at hW
      obtain ⟨w, hw, hlw⟩ := hW
      exact sum_rec_step_cut ha ih hw hlw hle
    · obtain ⟨v, hv, hav⟩ := not_le_iff_exists_mem_notMem.1 hle
      exact sum_rec_step_zero ha hv fun h ↦ hav (LinearMap.mem_ker.2 h)

end Counting

section Regions

variable {ι d : Type*} [Fintype d] (A : Arrangement ℝ ι d)

/-- The functional `x ↦ normal i ⬝ᵥ x` of the `i`-th hyperplane. -/
private noncomputable def normalForm (i : ι) : Dual ℝ (d → ℝ) :=
  (dotProductCLM (A.normal i) : (d → ℝ) →ₗ[ℝ] ℝ)

private lemma normalForm_apply (i : ι) (x : d → ℝ) : A.normalForm i x = A.normal i ⬝ᵥ x := by
  simp [normalForm]

private lemma side_iff_sign [DecidableEq ι] {T : Finset ι} {i : ι} {y z : ℝ} :
    Side T i y z ↔ SignType.sign (y - z) = if i ∈ T then -1 else 1 := by
  by_cases hi : i ∈ T <;> simp [Side, hi, sign_eq_neg_one_iff, sign_eq_one_iff, sub_neg, sub_pos]

private lemma mem_cell_iff [Fintype ι] {T : Finset ι} {x : d → ℝ} :
    x ∈ cell A.normalForm A.offset 0 ⊤ univ T ↔
      ∀ i, Side T i (A.normal i ⬝ᵥ x) (A.offset i) := by
  simp [cell, normalForm_apply]

private lemma mem_complement_of_mem_cell [Fintype ι] {T : Finset ι} {x : d → ℝ}
    (hx : x ∈ cell A.normalForm A.offset 0 ⊤ univ T) : x ∈ A.complement := by
  rw [mem_cell_iff] at hx
  refine mem_complement.2 fun i h ↦ ?_
  obtain ⟨h1, h2⟩ := hx i
  by_cases hi : i ∈ T
  · exact (h1 hi).ne h
  · exact (h2 hi).ne' h

/-- A nonempty cell of the arrangement is the region of each of its points. -/
private lemma connectedComponentIn_eq_cell [Fintype ι] {T : Finset ι} {x : d → ℝ}
    (hx : x ∈ cell A.normalForm A.offset 0 ⊤ univ T) :
    connectedComponentIn A.complement x = cell A.normalForm A.offset 0 ⊤ univ T := by
  classical
  ext y
  rw [mem_connectedComponentIn_complement_iff (A.mem_complement_of_mem_cell hx), mem_cell_iff]
  rw [mem_cell_iff] at hx
  refine forall_congr' fun i ↦ ?_
  rw [side_iff_sign, (side_iff_sign.1 (hx i))]

open Classical in
private lemma regions_eq_image [Fintype ι] :
    A.regions = ↑(({T | (cell A.normalForm A.offset 0 ⊤ univ T).Nonempty} :
      Finset (Finset ι)).image (cell A.normalForm A.offset 0 ⊤ univ)) := by
  ext R
  rw [coe_image, Set.mem_image]
  constructor
  · intro hR
    obtain ⟨x, hx⟩ := nonempty_of_mem_regions hR
    have hxc := subset_complement_of_mem_regions hR hx
    have hxT : x ∈ cell A.normalForm A.offset 0 ⊤ univ {i | A.normal i ⬝ᵥ x < A.offset i} := by
      refine (mem_cell_iff A).2 fun i ↦ ⟨fun h ↦ by simpa using h, fun h ↦ ?_⟩
      simp only [mem_filter, mem_univ, true_and, not_lt] at h
      exact h.lt_of_ne' (mem_complement.1 hxc i)
    exact ⟨_, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _, x, hxT⟩),
      (A.connectedComponentIn_eq_cell hxT).symm.trans
      (eq_connectedComponentIn_of_mem_regions hR hx).symm⟩
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨x, hx⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hT)).2
    rw [← A.connectedComponentIn_eq_cell hx]
    exact connectedComponentIn_mem_regions (A.mem_complement_of_mem_cell hx)

private lemma injOn_cell [Fintype ι] :
    Set.InjOn (cell A.normalForm A.offset 0 ⊤ univ)
      {T | (cell A.normalForm A.offset 0 ⊤ univ T).Nonempty} := by
  rintro T ⟨x, hx⟩ T' - h
  have hx' := h ▸ hx
  rw [mem_cell_iff] at hx hx'
  ext i
  obtain ⟨h1, h2⟩ := hx i
  obtain ⟨h1', h2'⟩ := hx' i
  by_cases hi : i ∈ T <;> by_cases hi' : i ∈ T' <;> simp only [hi, hi']
  · exact (lt_asymm (h1 hi) (h2' hi')).elim
  · exact (lt_asymm (h1' hi') (h2 hi)).elim

private lemma ncard_regions_eq_sum [Fintype ι] :
    (A.regions.ncard : ℤ) =
      ∑ T ∈ (univ : Finset ι).powerset, ind (cell A.normalForm A.offset 0 ⊤ univ T).Nonempty := by
  classical
  rw [regions_eq_image, Set.ncard_coe_finset, card_image_of_injOn, card_filter, powerset_univ]
  · push_cast
    refine sum_congr rfl fun T _ ↦ ?_
    by_cases h : (cell A.normalForm A.offset 0 ⊤ univ T).Nonempty
    · rw [ind_pos h]; simp [h]
    · rw [ind_neg h]; simp [h]
  · intro T hT T' hT' h
    exact A.injOn_cell (by simpa using hT) (by simpa using hT') h

private lemma fl_zero_top (B : Finset ι) : fl A.normalForm A.offset 0 ⊤ B = A.flat B := by
  ext x
  simp [fl, normalForm_apply]

/-- The direction of a nonempty flat is the common kernel of its normals. -/
private lemma vectorSpan_flat {B : Finset ι} {x₀ : d → ℝ} (hx₀ : x₀ ∈ A.flat B) :
    vectorSpan ℝ (A.flat B) = kerInf A.normalForm B := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ hx₀]
  have : (· -ᵥ x₀) '' A.flat B = (kerInf A.normalForm B : Set (d → ℝ)) := by
    ext v
    simp only [Set.mem_image, vsub_eq_sub, SetLike.mem_coe, kerInf, Submodule.mem_iInf,
      LinearMap.mem_ker, normalForm_apply]
    rw [mem_flat] at hx₀
    constructor
    · rintro ⟨x, hx, rfl⟩ i hi
      rw [dotProduct_sub, mem_flat.1 hx i hi, hx₀ i hi, sub_self]
    · intro hv
      refine ⟨v + x₀, mem_flat.2 fun i hi ↦ ?_, add_sub_cancel_right _ _⟩
      rw [dotProduct_add, hv i hi, hx₀ i hi, zero_add]
  rw [this, Submodule.span_eq]

/-- A finite real arrangement has finitely many regions. -/
theorem finite_regions [Finite ι] : A.regions.Finite := by
  classical
  have := Fintype.ofFinite ι
  rw [regions_eq_image]
  exact Finset.finite_toSet _

/-- **Zaslavsky's theorem**: a finite real arrangement in `d → ℝ` has `(-1) ^ |d| χ_A(-1)`
regions. -/
theorem ncard_regions [Finite ι] :
    (A.regions.ncard : ℤ) = (-1) ^ Fintype.card d * A.charPoly.eval (-1) := by
  classical
  have := Fintype.ofFinite ι
  rw [ncard_regions_eq_sum, sum_ind_cell, charPoly_eq_sum, finrank_top,
    finrank_fintype_fun_eq_card, ← Polynomial.coe_evalRingHom, map_sum, sum_filter, powerset_univ]
  congr 1
  refine sum_congr rfl fun B _ ↦ ?_
  rw [term, fl_zero_top]
  by_cases h : (A.flat B).Nonempty
  · obtain ⟨x₀, hx₀⟩ := h
    have h' : (A.flat B).Nonempty := ⟨x₀, hx₀⟩
    rw [ind_pos h', top_inf_eq, ← A.vectorSpan_flat hx₀]
    simp [h']
  · rw [ind_neg h, zero_mul]; simp [h]

/-! ### The relatively bounded regions -/

private lemma mem_kerInf_univ [Fintype ι] {x : d → ℝ} :
    x ∈ kerInf A.normalForm univ ↔ ∀ i, A.normal i ⬝ᵥ x = 0 := by
  simp [mem_kerInf, normalForm_apply]

private lemma finrank_span_add_finrank_kerInf [Fintype ι] :
    finrank ℝ (Submodule.span ℝ (Set.range A.normal)) + finrank ℝ (kerInf A.normalForm univ) =
      Fintype.card d := by
  have h1 : (Matrix.of A.normal).rank = finrank ℝ (Submodule.span ℝ (Set.range A.normal)) := by
    rw [← Matrix.finrank_span_range_row]
    rfl -- the rows of `Matrix.of A.normal` are the normals `A.normal i`
  have h2 : LinearMap.ker (Matrix.of A.normal).mulVecLin = kerInf A.normalForm univ := by
    ext x
    simp [mem_kerInf_univ, funext_iff, Matrix.mulVec]
  have h3 : finrank ℝ (LinearMap.range (Matrix.of A.normal).mulVecLin) +
      finrank ℝ (LinearMap.ker (Matrix.of A.normal).mulVecLin) = Fintype.card d := by
    rw [LinearMap.finrank_range_add_finrank_ker, finrank_fintype_fun_eq_card]
  rw [← h1, ← h2, ← h3, Matrix.finrank_range_mulVecLin]

private lemma eq_zero_of_mem_span_of_mem_kerInf [Fintype ι] {x : d → ℝ}
    (hN : x ∈ Submodule.span ℝ (Set.range A.normal)) (hL : x ∈ kerInf A.normalForm univ) :
    x = 0 := by
  rw [mem_kerInf_univ] at hL
  have hle : Submodule.span ℝ (Set.range A.normal) ≤
      LinearMap.ker (dotProductCLM x : (d → ℝ) →ₗ[ℝ] ℝ) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ by
      suffices x ⬝ᵥ A.normal i = 0 by simpa using this
      rw [dotProduct_comm]
      exact hL i)
  exact dotProduct_self_eq_zero.1 (by simpa [dotProductCLM_apply] using hle hN)

private lemma exists_sub_mem_kerInf [Fintype ι] (v : d → ℝ) :
    ∃ w ∈ Submodule.span ℝ (Set.range A.normal), v - w ∈ kerInf A.normalForm univ := by
  have hbot : Submodule.span ℝ (Set.range A.normal) ⊓ kerInf A.normalForm univ = ⊥ :=
    eq_bot_iff.2 fun x hx ↦ (Submodule.mem_bot ℝ).2
      (A.eq_zero_of_mem_span_of_mem_kerInf (Submodule.mem_inf.1 hx).1 (Submodule.mem_inf.1 hx).2)
  have htop : Submodule.span ℝ (Set.range A.normal) ⊔ kerInf A.normalForm univ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ (Set.range A.normal))
      (kerInf A.normalForm univ)
    rw [hbot, finrank_bot, add_zero, A.finrank_span_add_finrank_kerInf] at this
    rw [this, finrank_fintype_fun_eq_card]
  obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top (x := v))
  exact ⟨w, hw, by rw [← hwz, add_sub_cancel_left]; exact hz⟩

private lemma eq_of_sub_mem_kerInf [Fintype ι] {u z : d → ℝ}
    (h : u - z ∈ kerInf A.normalForm univ) (i : ι) : A.normalForm i z = A.normalForm i u := by
  have := (mem_kerInf.1 h) i (mem_univ i)
  rw [map_sub, sub_eq_zero] at this
  exact this.symm

private lemma rec_of_isBounded [Fintype ι] {T : Finset ι}
    (hC : (cell A.normalForm A.offset 0 ⊤ univ T).Nonempty)
    (hB : Bornology.IsBounded (cell A.normalForm A.offset 0 ⊤ univ T ∩
      (Submodule.span ℝ (Set.range A.normal) : Set (d → ℝ)))) :
    Rec A.normalForm ⊤ univ T := by
  obtain ⟨x, hx⟩ := hC
  intro v _ hK
  obtain ⟨y, hy, hxy⟩ := A.exists_sub_mem_kerInf x
  obtain ⟨w, hw, hvw⟩ := A.exists_sub_mem_kerInf v
  have hyC : y ∈ cell A.normalForm A.offset 0 ⊤ univ T :=
    ⟨Submodule.mem_top, fun i hi ↦ by rw [A.eq_of_sub_mem_kerInf hxy i]; exact hx.2 i hi⟩
  have hwK : ∀ i ∈ univ, WSide T i (A.normalForm i w) :=
    fun i hi ↦ by rw [A.eq_of_sub_mem_kerInf hvw i]; exact hK i hi
  have hw0 : w = 0 := by
    by_contra hw0
    obtain ⟨K, hK'⟩ := isBounded_iff_forall_norm_le.1 hB
    have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have ht : 0 ≤ (|K| + ‖y‖ + 1) / ‖w‖ := by positivity
    have h1 := hK' _ ⟨add_smul_mem_cell hyC Submodule.mem_top hwK ht,
      Submodule.add_mem _ hy (Submodule.smul_mem _ _ hw)⟩
    have h2 := norm_sub_le (y + ((|K| + ‖y‖ + 1) / ‖w‖) • w) y
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht, div_mul_cancel₀ _ hpos.ne'] at h2
    linarith [le_abs_self K]
  intro i _
  rw [← A.eq_of_sub_mem_kerInf hvw i, hw0, map_zero]

variable [Fintype ι] in
open Classical in
/-- The total amount by which `v` violates the weak sign conditions of `T`. -/
private noncomputable def viol (T : Finset ι) (v : d → ℝ) : ℝ :=
  ∑ i, max 0 ((if i ∈ T then 1 else -1) * (A.normal i ⬝ᵥ v))

private lemma viol_smul [Fintype ι] (T : Finset ι) {t : ℝ} (ht : 0 ≤ t) (v : d → ℝ) :
    A.viol T (t • v) = t * A.viol T v := by
  rw [viol, viol, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul, mul_left_comm, mul_max_of_nonneg _ _ ht, mul_zero]

private lemma continuous_viol [Fintype ι] (T : Finset ι) : Continuous (A.viol T) := by
  unfold viol
  simp only [dotProduct]
  fun_prop

private lemma viol_le [Fintype ι] {T : Finset ι} {x : d → ℝ}
    (hx : x ∈ cell A.normalForm A.offset 0 ⊤ univ T) : A.viol T x ≤ ∑ i, |A.offset i| := by
  rw [mem_cell_iff] at hx
  refine sum_le_sum fun i _ ↦ max_le (abs_nonneg _) ?_
  obtain ⟨h1, h2⟩ := hx i
  by_cases hi : i ∈ T
  · simp only [hi, ↓reduceIte, one_mul]
    exact (h1 hi).le.trans (le_abs_self _)
  · simp only [hi, ↓reduceIte]
    linarith [h2 hi, neg_abs_le (A.offset i)]

open Classical in
private lemma viol_pos [Fintype ι] {T : Finset ι} (hR : Rec A.normalForm ⊤ univ T) {v : d → ℝ}
    (hv : v ∈ Submodule.span ℝ (Set.range A.normal)) (hv0 : v ≠ 0) : 0 < A.viol T v := by
  by_contra h
  push Not at h
  have hle (i : ι) : (if i ∈ T then 1 else -1) * (A.normal i ⬝ᵥ v) ≤ 0 :=
    max_eq_left_iff.1 ((sum_eq_zero_iff_of_nonneg fun i _ ↦ le_max_left _ _).1
      (le_antisymm h (sum_nonneg fun i _ ↦ le_max_left _ _)) i (mem_univ i))
  have hK : ∀ i ∈ univ, WSide T i (A.normalForm i v) := fun i _ ↦
    ⟨fun hi ↦ by simpa [hi, normalForm_apply] using hle i,
      fun hi ↦ by simpa [hi, normalForm_apply] using hle i⟩
  exact hv0 (A.eq_zero_of_mem_span_of_mem_kerInf hv (mem_kerInf.2 (hR v Submodule.mem_top hK)))

private lemma isBounded_of_rec [Fintype ι] {T : Finset ι} (hR : Rec A.normalForm ⊤ univ T) :
    Bornology.IsBounded (cell A.normalForm A.offset 0 ⊤ univ T ∩
      (Submodule.span ℝ (Set.range A.normal) : Set (d → ℝ))) := by
  set N := Submodule.span ℝ (Set.range A.normal)
  set S := Metric.sphere (0 : d → ℝ) 1 ∩ (N : Set (d → ℝ))
  have hS : IsCompact S := (isCompact_sphere 0 1).inter_right N.isClosed_of_finiteDimensional
  obtain ⟨δ, hδ, hδS⟩ : ∃ δ > 0, ∀ v ∈ S, δ ≤ A.viol T v := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨v, hv, hmin⟩ := hS.exists_isMinOn h (A.continuous_viol T).continuousOn
    refine ⟨A.viol T v, A.viol_pos hR hv.2 ?_, fun w hw ↦ hmin hw⟩
    rintro rfl
    exact absurd hv.1 (by simp)
  refine isBounded_iff_forall_norm_le.2 ⟨(∑ i, |A.offset i|) / δ, fun x hx ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [norm_zero]
    exact div_nonneg (sum_nonneg fun i _ ↦ abs_nonneg _) hδ.le
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hxS : ‖x‖⁻¹ • x ∈ S := ⟨by simp [norm_smul, hx0], N.smul_mem _ hx.2⟩
  have h1 := hδS _ hxS
  rw [A.viol_smul T (inv_nonneg.2 hpos.le)] at h1
  rw [le_div_iff₀ hδ]
  calc ‖x‖ * δ ≤ ‖x‖ * (‖x‖⁻¹ * A.viol T x) := mul_le_mul_of_nonneg_left h1 hpos.le
    _ = A.viol T x := by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    _ ≤ _ := A.viol_le hx.1

private lemma isBounded_inter_span_iff [Fintype ι] {T : Finset ι}
    (hC : (cell A.normalForm A.offset 0 ⊤ univ T).Nonempty) :
    Bornology.IsBounded (cell A.normalForm A.offset 0 ⊤ univ T ∩
      (Submodule.span ℝ (Set.range A.normal) : Set (d → ℝ))) ↔ Rec A.normalForm ⊤ univ T :=
  ⟨A.rec_of_isBounded hC, A.isBounded_of_rec⟩

/-- The regions of `A` whose intersection with the span of the normals is bounded. When the
normals span the whole space, these are exactly the bounded regions. -/
def relativelyBoundedRegions : Set (Set (d → ℝ)) :=
  {R ∈ A.regions | Bornology.IsBounded (R ∩ (Submodule.span ℝ (Set.range A.normal) : Set (d → ℝ)))}

@[simp]
theorem mem_relativelyBoundedRegions_iff {R : Set (d → ℝ)} :
    R ∈ A.relativelyBoundedRegions ↔ R ∈ A.regions ∧
      Bornology.IsBounded (R ∩ (Submodule.span ℝ (Set.range A.normal) : Set (d → ℝ))) :=
  Iff.rfl -- membership in a separation set `{R ∈ s | p R}` is `R ∈ s ∧ p R`

/-- When the normals span the whole space, the relatively bounded regions are the bounded
regions. -/
theorem relativelyBoundedRegions_eq_of_span_eq_top
    (h : Submodule.span ℝ (Set.range A.normal) = ⊤) :
    A.relativelyBoundedRegions = {R ∈ A.regions | Bornology.IsBounded R} := by
  simp only [relativelyBoundedRegions, h, Submodule.top_coe, Set.inter_univ]

open Classical in
private lemma relativelyBoundedRegions_eq_image [Fintype ι] :
    A.relativelyBoundedRegions = ↑(({T | (cell A.normalForm A.offset 0 ⊤ univ T).Nonempty ∧
      Rec A.normalForm ⊤ univ T} : Finset (Finset ι)).image
        (cell A.normalForm A.offset 0 ⊤ univ)) := by
  ext R
  rw [mem_relativelyBoundedRegions_iff, regions_eq_image, coe_image, coe_image, Set.mem_image,
    Set.mem_image]
  constructor
  · rintro ⟨⟨T, hT, rfl⟩, hB⟩
    have hT' := (Finset.mem_filter.1 (Finset.mem_coe.1 hT)).2
    exact ⟨T, Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨mem_univ _, hT', (A.isBounded_inter_span_iff hT').1 hB⟩), rfl⟩
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨-, hT', hR⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hT)
    exact ⟨⟨T, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _, hT'⟩), rfl⟩,
      (A.isBounded_inter_span_iff hT').2 hR⟩

private lemma ncard_relativelyBoundedRegions_eq_sum [Fintype ι] :
    (A.relativelyBoundedRegions.ncard : ℤ) = ∑ T ∈ (univ : Finset ι).powerset,
      ind ((cell A.normalForm A.offset 0 ⊤ univ T).Nonempty ∧ Rec A.normalForm ⊤ univ T) := by
  classical
  rw [relativelyBoundedRegions_eq_image, Set.ncard_coe_finset, card_image_of_injOn, card_filter,
    powerset_univ]
  · push_cast
    refine sum_congr rfl fun T _ ↦ ?_
    by_cases h : (cell A.normalForm A.offset 0 ⊤ univ T).Nonempty ∧ Rec A.normalForm ⊤ univ T
    · rw [ind_pos h]; simp [h]
    · rw [ind_neg h]; simp [h]
  · intro T hT T' hT' h
    exact A.injOn_cell (Finset.mem_filter.1 (Finset.mem_coe.1 hT)).2.1
      (Finset.mem_filter.1 (Finset.mem_coe.1 hT')).2.1 h

/-- **Zaslavsky's theorem, bounded part**: a finite real arrangement has
`(-1) ^ rank A * χ_A(1)` regions whose intersection with the span of the normals is bounded. -/
theorem ncard_relativelyBoundedRegions [Finite ι] :
    (A.relativelyBoundedRegions.ncard : ℤ) =
      (-1) ^ finrank ℝ (Submodule.span ℝ (Set.range A.normal)) * A.charPoly.eval 1 := by
  classical
  have := Fintype.ofFinite ι
  rw [ncard_relativelyBoundedRegions_eq_sum, sum_ind_cell_rec, charPoly_eq_sum, finrank_top,
    finrank_fintype_fun_eq_card, top_inf_eq, ← A.finrank_span_add_finrank_kerInf, add_assoc,
    ← two_mul, pow_add, pow_mul, neg_one_sq, one_pow, mul_one, ← Polynomial.coe_evalRingHom,
    map_sum, sum_filter, powerset_univ]
  congr 1
  refine sum_congr rfl fun B _ ↦ ?_
  rw [termb, fl_zero_top]
  by_cases h : (A.flat B).Nonempty
  · rw [ind_pos h]; simp [h]
  · rw [ind_neg h, zero_mul]; simp [h]

end Regions

end TauCeti.Arrangement
