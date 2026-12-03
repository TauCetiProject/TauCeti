/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import TauCeti.Algebra.Category.Ring.Projective.Space
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-!
# The line-product map `ℙ^ι × ℙ¹ → ℙ^(Option ι)` on projective space functors

Given a commutative ring `A` and a finite family of nodes `c : ι → A` whose pairwise differences
`c i - c j` (`i ≠ j`) are units in `A` (for instance `c i = (i : A)` for `ι = Fin (d + 1)` over a
characteristic-zero field), this file constructs the natural map
`TauCeti.projSpace.lineProduct c hc : (projSpace ι).obj A → (projSpace (Fin 2)).obj A →
  (projSpace (Option ι)).obj A`
sending `([v], [u 0 : u 1])` to the point with homogeneous coordinates
`u 0 * ∑ i, v i` at `none` and `(u 1 - c i * u 0) * v i` at `some i`.

Over a local ring `A`, the fiber over the distinguished point `affinePt none 0 = [1 : 0 : … : 0]`
consists precisely of the pairs `(affinePt j 0, affinePt 0 fun _ ↦ c j)` (`j : ι`), i.e., the
coordinate points `([e_j], [1 : c j])`.

## Main definitions and results

* `TauCeti.projSpace.lineProductCoords`, `TauCeti.projSpace.lineProductCoords_none`,
  `TauCeti.projSpace.lineProductCoords_some`: the homogeneous coordinate vector
  `none ↦ u 0 * ∑ i, v i`, `some i ↦ (u 1 - c i * u 0) * v i`.
* `TauCeti.projSpace.existsUnique_isUnit_coord_of_mul_eq_zero`: over a local ring, vanishing of all
  `(u 1 - c i * u 0) * v i` forces a unique index `j` with `IsUnit (v j)`, `IsUnit (u 0)`,
  `c j * u 0 = u 1`, and `v i = 0` for `i ≠ j`.
* `TauCeti.projSpace.span_range_lineProductCoords_eq_top`: unimodularity of `lineProductCoords`
  over any commutative ring.
* `TauCeti.projSpace.isUnit_mul_sum_of_mul_eq_zero`: over any commutative ring, vanishing of all
  `(u 1 - c i * u 0) * v i` forces `u 0 * ∑ i, v i` to be a unit.
* `TauCeti.projSpace.lineProduct`, `TauCeti.projSpace.lineProduct_mk`,
  `TauCeti.projSpace.map_lineProduct`: the induced map `ℙ^ι × ℙ¹ → ℙ^(Option ι)` and its
  naturality under ring homomorphisms.
* `TauCeti.projSpace.lineProduct_affinePt_zero`,
  `TauCeti.projSpace.lineProduct_eq_affinePt_none_zero_iff`: exact characterization of the fiber
  over `affinePt none 0` over any local ring.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/PointClass/ProjectiveSpace.lean`
(`New.Variety.projSpace.exists_isUnit_coord_of_mul_eq_zero`,
`New.Variety.projSpace.isUnit_mul_sum_of_mul_eq_zero`,
`New.Variety.projSpace.exists_eq_map_affinePoint_of_mul_eq_zero`,
`New.Variety.projSpace.span_range_cons_mul_eq_top`,
`New.Variety.projSpace.lineProductMap`), generalized from `Fin (d + 1)` over a characteristic-zero
field to an arbitrary finite index type `ι` with nodes `c : ι → A` having invertible pairwise
differences.
-/

public section

open CategoryTheory

universe u v

namespace TauCeti.projSpace

variable {ι : Type v}

/-- The homogeneous coordinates of the line-product map `ℙ^ι × ℙ¹ → ℙ^(Option ι)` at nodes
`c : ι → A`: `u 0 * ∑ i, v i` at `none` and `(u 1 - c i * u 0) * v i` at `some i`. -/
def lineProductCoords {A : Type u} [CommRing A] [Fintype ι] (c : ι → A) (v : ι → A)
    (u : Fin 2 → A) : Option ι → A
  | none => u 0 * ∑ i, v i
  | some i => (u 1 - c i * u 0) * v i

@[simp]
theorem lineProductCoords_none {A : Type u} [CommRing A] [Fintype ι] (c : ι → A) (v : ι → A)
    (u : Fin 2 → A) : lineProductCoords c v u none = u 0 * ∑ i, v i := by
  rfl

@[simp]
theorem lineProductCoords_some {A : Type u} [CommRing A] [Fintype ι] (c : ι → A) (v : ι → A)
    (u : Fin 2 → A) (i : ι) : lineProductCoords c v u (some i) = (u 1 - c i * u 0) * v i := by
  rfl

/-- Over a local ring `A`, if `v : ι → A` and `u : Fin 2 → A` are unimodular, `c : ι → A` has
invertible pairwise differences, and `(u 1 - c i * u 0) * v i = 0` for all `i`, then there is a
unique `j : ι` such that `v j` and `u 0` are units, `c j * u 0 = u 1`, and `v i = 0` for all
`i ≠ j`. -/
theorem existsUnique_isUnit_coord_of_mul_eq_zero {A : Type u} [CommRing A] [IsLocalRing A]
    {c : ι → A} (hc : ∀ ⦃i j : ι⦄, i ≠ j → IsUnit (c i - c j))
    {v : ι → A} (hv : Ideal.span (Set.range v) = ⊤)
    {u : Fin 2 → A} (hu : Ideal.span (Set.range u) = ⊤)
    (h_mul : ∀ i : ι, (u 1 - c i * u 0) * v i = 0) :
    ∃! j : ι, IsUnit (v j) ∧ IsUnit (u 0) ∧ c j * u 0 = u 1 ∧ ∀ i ≠ j, v i = 0 := by
  obtain ⟨j, hj⟩ :=
    exists_mem_affineChart_of_isLocalRing (A := CommRingCat.of A) (mk v hv)
  have hj_unit : IsUnit (v j) := mk_mem_affineChart_iff.mp hj
  have hu1 : c j * u 0 = u 1 := (sub_eq_zero.mp (hj_unit.mul_left_eq_zero.mp (h_mul j))).symm
  have hle : Ideal.span (Set.range u) ≤ Ideal.span {u 0} := by
    refine Ideal.span_le.mpr (Set.range_subset_iff.mpr fun k ↦ ?_)
    fin_cases k
    · exact Ideal.subset_span rfl
    · exact Ideal.mem_span_singleton.mpr ⟨c j, by dsimp; rw [← hu1, mul_comm]⟩
  have hu0 : IsUnit (u 0) := Ideal.span_singleton_eq_top.mp (eq_top_mono hle hu)
  have hzero : ∀ i ≠ j, v i = 0 := fun i hij ↦ by
    refine hu0.mul_right_eq_zero.mp ((hc hij.symm).mul_right_eq_zero.mp ?_)
    rw [← h_mul i, ← hu1]
    ring
  refine ⟨j, ⟨hj_unit, hu0, hu1, hzero⟩, fun j' hj' ↦ ?_⟩
  by_contra hne
  exact hj'.1.ne_zero (hzero j' hne)

/-- Over any commutative ring `A`, if `c : ι → A` has invertible pairwise differences and
`v : ι → A`, `u : Fin 2 → A` are unimodular, then `lineProductCoords c v u` is unimodular. -/
theorem span_range_lineProductCoords_eq_top {A : Type u} [CommRing A] [Fintype ι]
    {c : ι → A} (hc : ∀ ⦃i j : ι⦄, i ≠ j → IsUnit (c i - c j))
    {v : ι → A} (hv : Ideal.span (Set.range v) = ⊤)
    {u : Fin 2 → A} (hu : Ideal.span (Set.range u) = ⊤) :
    Ideal.span (Set.range (lineProductCoords c v u)) = ⊤ := by
  by_contra hne
  obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal _ hne
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  let ψ : A →+* A ⧸ m := Ideal.Quotient.mk m
  have hzero_coord (x : Option ι) : ψ (lineProductCoords c v u x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hm_le (Ideal.subset_span ⟨x, rfl⟩))
  have hc' : ∀ ⦃i j : ι⦄, i ≠ j → IsUnit (ψ (c i) - ψ (c j)) := fun i j hij ↦ by
    simpa only [← map_sub] using (hc hij).map ψ
  have h_mul : ∀ i : ι, (ψ (u 1) - ψ (c i) * ψ (u 0)) * ψ (v i) = 0 := fun i ↦ by
    simpa only [lineProductCoords_some, map_mul, map_sub] using hzero_coord (some i)
  obtain ⟨j, ⟨hj, hu0, -, hzero⟩, -⟩ := existsUnique_isUnit_coord_of_mul_eq_zero hc'
    (Ideal.span_range_comp_eq_top ψ hv) (Ideal.span_range_comp_eq_top ψ hu) h_mul
  have hunit : IsUnit (ψ (u 0) * ∑ i : ι, ψ (v i)) := by
    simpa only [Fintype.sum_eq_single j hzero] using hu0.mul hj
  have hfirst : ψ (u 0) * ∑ i : ι, ψ (v i) = 0 := by
    simpa only [lineProductCoords_none, map_mul, map_sum] using hzero_coord none
  exact hunit.ne_zero hfirst

/-- Over any commutative ring `A`, if `c : ι → A` has invertible pairwise differences, `v : ι → A`
and `u : Fin 2 → A` are unimodular, and `(u 1 - c i * u 0) * v i = 0` for all `i`, then
`u 0 * ∑ i, v i` is a unit. -/
theorem isUnit_mul_sum_of_mul_eq_zero {A : Type u} [CommRing A] [Fintype ι]
    {c : ι → A} (hc : ∀ ⦃i j : ι⦄, i ≠ j → IsUnit (c i - c j))
    {v : ι → A} (hv : Ideal.span (Set.range v) = ⊤)
    {u : Fin 2 → A} (hu : Ideal.span (Set.range u) = ⊤)
    (h_mul : ∀ i : ι, (u 1 - c i * u 0) * v i = 0) :
    IsUnit (u 0 * ∑ i : ι, v i) := by
  refine Ideal.span_singleton_eq_top.mp (eq_top_mono ?_
    (span_range_lineProductCoords_eq_top hc hv hu))
  refine Ideal.span_le.mpr (Set.range_subset_iff.mpr fun x ↦ ?_)
  cases x with
  | none => exact Ideal.subset_span rfl
  | some i => simp [lineProductCoords_some, h_mul i]

/-- The line-product map `ℙ^ι × ℙ¹ → ℙ^(Option ι)` associated to nodes `c : ι → A` with invertible
pairwise differences, sending `([v], [u 0 : u 1])` to the point with coordinates
`lineProductCoords c v u`. -/
def lineProduct [Fintype ι] {A : CommRingCat.{u}} (c : ι → A)
    (hc : ∀ ⦃i j : ι⦄, i ≠ j → IsUnit (c i - c j))
    (p : (projSpace ι).obj A) (q : (projSpace (Fin 2)).obj A) :
    (projSpace (Option ι)).obj A :=
  liftOn p
    (fun v hv ↦ liftOn q
      (fun u hu ↦ mk (lineProductCoords c v u) (span_range_lineProductCoords_eq_top hc hv hu))
      fun u u' hu hu' a ha ↦ mk_eq_mk_iff_exists_units.mpr ⟨a, funext fun x ↦ by
        cases x with
        | none =>
          simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, lineProductCoords_none,
            ← congrFun ha 0]
          ring
        | some i =>
          simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, lineProductCoords_some,
            ← congrFun ha 0, ← congrFun ha 1]
          ring⟩)
    fun v v' hv hv' a ha ↦ by
      induction q using inductionOn with | mk u hu =>
      rw [liftOn_mk, liftOn_mk, mk_eq_mk_iff_exists_units]
      refine ⟨a, funext fun x ↦ ?_⟩
      cases x with
      | none =>
        have hsum : ∑ i, v' i = a.val * ∑ i, v i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simpa [Units.smul_def] using (congrFun ha i).symm
        simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, lineProductCoords_none, hsum]
        ring
      | some i =>
        simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, lineProductCoords_some,
          ← congrFun ha i]
        ring

/-- Evaluation of `lineProduct` on represented points `mk v hv` and `mk u hu`. -/
@[simp]
theorem lineProduct_mk [Fintype ι] {A : CommRingCat.{u}} (c : ι → A)
    (hc : ∀ ⦃i j : ι⦄, i ≠ j → IsUnit (c i - c j))
    {v : ι → A} (hv : Ideal.span (Set.range v) = ⊤)
    {u : Fin 2 → A} (hu : Ideal.span (Set.range u) = ⊤) :
    lineProduct c hc (mk v hv) (mk u hu) =
      mk (lineProductCoords c v u) (span_range_lineProductCoords_eq_top hc hv hu) := by
  rw [lineProduct, liftOn_mk, liftOn_mk]

/-- Naturality of `lineProduct` with respect to ring homomorphisms `f : A ⟶ B`. -/
@[simp]
theorem map_lineProduct [Fintype ι] {A B : CommRingCat.{u}} (f : A ⟶ B) (c : ι → A)
    (hc : ∀ ⦃i j : ι⦄, i ≠ j → IsUnit (c i - c j))
    (p : (projSpace ι).obj A) (q : (projSpace (Fin 2)).obj A) :
    (projSpace (Option ι)).map f (lineProduct c hc p q) =
      lineProduct (f.hom ∘ c)
        (fun i j hij ↦ by simpa only [Function.comp_apply, ← map_sub] using (hc hij).map f.hom)
        ((projSpace ι).map f p) ((projSpace (Fin 2)).map f q) := by
  induction p using inductionOn with | mk v hv =>
  induction q using inductionOn with | mk u hu =>
  rw [lineProduct_mk, map_mk, map_mk, map_mk, lineProduct_mk]
  congr 1
  ext x
  cases x with
  | none => simp [lineProductCoords_none]
  | some i => simp [lineProductCoords_some]

/-- For each `j : ι`, `lineProduct` sends `(affinePt j 0, affinePt 0 (fun _ ↦ c j))` to
`affinePt none 0`. -/
@[simp]
theorem lineProduct_affinePt_zero [Fintype ι] {A : CommRingCat.{u}} (c : ι → A)
    (hc : ∀ ⦃i j : ι⦄, i ≠ j → IsUnit (c i - c j)) (j : ι) :
    lineProduct c hc (affinePt j 0) (affinePt 0 fun _ ↦ c j) = affinePt none 0 := by
  classical
  rw [affinePt_eq_mk, affinePt_eq_mk, affinePt_eq_mk, lineProduct_mk]
  congr 1
  ext x
  cases x with
  | none =>
    simp only [lineProductCoords_none, Function.subtypeNeLift_self, one_mul]
    rw [Fintype.sum_eq_single j (fun i hij ↦ by simp [Function.subtypeNeLift_of_neq j _ _ i hij])]
    exact Function.subtypeNeLift_self j _ _
  | some i =>
    by_cases hij : i = j
    · subst hij
      simp [lineProductCoords_some,
        Function.subtypeNeLift_of_neq (0 : Fin 2) _ _ 1 one_ne_zero,
        Function.subtypeNeLift_of_neq none _ _ (some i) (Option.some_ne_none i)]
    · simp [lineProductCoords_some, Function.subtypeNeLift_of_neq j _ _ i hij,
        Function.subtypeNeLift_of_neq none _ _ (some i) (Option.some_ne_none i)]

/-- Over a local ring `A`, a pair `(p, q)` maps to `affinePt none 0` under `lineProduct c hc` if
and only if `p = affinePt j 0` and `q = affinePt 0 (fun _ ↦ c j)` for some `j : ι`. -/
theorem lineProduct_eq_affinePt_none_zero_iff [Fintype ι] {A : CommRingCat.{u}} [IsLocalRing A]
    (c : ι → A) (hc : ∀ ⦃i j : ι⦄, i ≠ j → IsUnit (c i - c j))
    (p : (projSpace ι).obj A) (q : (projSpace (Fin 2)).obj A) :
    lineProduct c hc p q = affinePt none 0 ↔
      ∃ j : ι, p = affinePt j 0 ∧ q = affinePt 0 fun _ ↦ c j := by
  refine ⟨fun h ↦ ?_, fun ⟨j, hp, hq⟩ ↦ by rw [hp, hq, lineProduct_affinePt_zero]⟩
  classical
  induction p using inductionOn with | mk v hv =>
  induction q using inductionOn with | mk u hu =>
  rw [lineProduct_mk, affinePt_eq_mk, mk_eq_mk_iff_exists_units] at h
  obtain ⟨a, ha⟩ := h
  have h_mul : ∀ i : ι, (u 1 - c i * u 0) * v i = 0 := fun i ↦ by
    have hi := congrFun ha (some i)
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, lineProductCoords_some,
      Function.subtypeNeLift_of_neq none _ _ (some i) (Option.some_ne_none i),
      Pi.zero_apply] at hi
    exact a.isUnit.mul_right_eq_zero.mp hi
  obtain ⟨j, ⟨hj, hu0, hu1, hzero⟩, -⟩ := existsUnique_isUnit_coord_of_mul_eq_zero hc hv hu h_mul
  refine ⟨j, ?_, ?_⟩
  · rw [affinePt_eq_mk, mk_eq_mk_iff_exists_units]
    refine ⟨hj.unit⁻¹, funext fun i ↦ ?_⟩
    by_cases hij : i = j
    · subst hij; simp [Units.smul_def]
    · simp [hzero i hij, Function.subtypeNeLift_of_neq j _ _ i hij]
  · rw [affinePt_eq_mk, mk_eq_mk_iff_exists_units]
    refine ⟨hu0.unit⁻¹, funext fun k ↦ ?_⟩
    fin_cases k
    · simp [Units.smul_def]
    · simp [Units.smul_def, ← hu1, mul_left_comm,
        Function.subtypeNeLift_of_neq (0 : Fin 2) _ _ 1 one_ne_zero]

end TauCeti.projSpace
