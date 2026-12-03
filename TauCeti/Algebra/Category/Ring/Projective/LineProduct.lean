/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import TauCeti.Algebra.Category.Ring.Projective.Space
import Mathlib.Tactic.Ring
import TauCeti.Data.SubtypeNeLift
import TauCeti.LinearAlgebra.Unimodular.LineProduct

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
  `TauCeti.projSpace.lineProductCoords_some`, `TauCeti.projSpace.lineProductCoords_smul_left`,
  `TauCeti.projSpace.lineProductCoords_smul_right`: the homogeneous coordinate vector
  `none ↦ u 0 * ∑ i, v i`, `some i ↦ (u 1 - c i * u 0) * v i` and its bilinearity under scaling.
* `TauCeti.projSpace.span_range_lineProductCoords_eq_top`: unimodularity of `lineProductCoords`
  over any commutative ring, deduced from `TauCeti.LineProduct.span_insert_mul_sum_eq_top`.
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
(`New.Variety.projSpace.exists_eq_map_affinePoint_of_mul_eq_zero`,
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

/-- Scaling the first vector `v` by `a : A` scales `lineProductCoords c v u` by `a`. -/
@[simp]
theorem lineProductCoords_smul_left {A : Type u} [CommRing A] [Fintype ι] (c : ι → A)
    (a : A) (v : ι → A) (u : Fin 2 → A) :
    lineProductCoords c (a • v) u = a • lineProductCoords c v u := by
  ext x
  cases x with
  | none => simp only [lineProductCoords_none, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
  | some i => simp only [lineProductCoords_some, Pi.smul_apply, smul_eq_mul]; ring

/-- Scaling the second vector `u` by `a : A` scales `lineProductCoords c v u` by `a`. -/
@[simp]
theorem lineProductCoords_smul_right {A : Type u} [CommRing A] [Fintype ι] (c : ι → A)
    (v : ι → A) (a : A) (u : Fin 2 → A) :
    lineProductCoords c v (a • u) = a • lineProductCoords c v u := by
  ext x
  cases x with
  | none => simp only [lineProductCoords_none, Pi.smul_apply, smul_eq_mul]; ring
  | some i => simp only [lineProductCoords_some, Pi.smul_apply, smul_eq_mul]; ring

/-- Over any commutative ring `A`, if `c : ι → A` has invertible pairwise differences and
`v : ι → A`, `u : Fin 2 → A` are unimodular, then `lineProductCoords c v u` is unimodular. -/
theorem span_range_lineProductCoords_eq_top {A : Type u} [CommRing A] [Fintype ι]
    {c : ι → A} (hc : Pairwise fun i j ↦ IsUnit (c i - c j))
    {v : ι → A} (hv : Ideal.span (Set.range v) = ⊤)
    {u : Fin 2 → A} (hu : Ideal.span (Set.range u) = ⊤) :
    Ideal.span (Set.range (lineProductCoords c v u)) = ⊤ := by
  have hrange : Set.range (lineProductCoords c v u) =
      insert (u 0 * ∑ i, v i) (Set.range fun i ↦ (u 1 - c i * u 0) * v i) := by
    ext x
    simp [Option.exists, lineProductCoords_none, lineProductCoords_some, eq_comm]
  have hpair : ({u 0, u 1} : Set A) = Set.range u := by ext x; simp [Fin.exists_fin_two, eq_comm]
  rw [hrange]
  exact TauCeti.LineProduct.span_insert_mul_sum_eq_top hc hv (hpair.symm ▸ hu)

/-- The line-product map `ℙ^ι × ℙ¹ → ℙ^(Option ι)` associated to nodes `c : ι → A` with invertible
pairwise differences, sending `([v], [u 0 : u 1])` to the point with coordinates
`lineProductCoords c v u`. -/
def lineProduct [Fintype ι] {A : CommRingCat.{u}} (c : ι → A)
    (hc : Pairwise fun i j ↦ IsUnit (c i - c j))
    (p : (projSpace ι).obj A) (q : (projSpace (Fin 2)).obj A) :
    (projSpace (Option ι)).obj A :=
  liftOn p
    (fun v hv ↦ liftOn q
      (fun u hu ↦ mk (lineProductCoords c v u) (span_range_lineProductCoords_eq_top hc hv hu))
      fun u u' hu hu' a ha ↦ mk_eq_mk_iff_exists_units.mpr
        ⟨a, by rw [← ha, Units.smul_def, Units.smul_def, lineProductCoords_smul_right]⟩)
    fun v v' hv hv' a ha ↦ by
      induction q using inductionOn with | mk u hu =>
      rw [liftOn_mk, liftOn_mk, mk_eq_mk_iff_exists_units]
      exact ⟨a, by rw [← ha, Units.smul_def, Units.smul_def, lineProductCoords_smul_left]⟩

/-- Evaluation of `lineProduct` on represented points `mk v hv` and `mk u hu`. -/
@[simp]
theorem lineProduct_mk [Fintype ι] {A : CommRingCat.{u}} (c : ι → A)
    (hc : Pairwise fun i j ↦ IsUnit (c i - c j))
    {v : ι → A} (hv : Ideal.span (Set.range v) = ⊤)
    {u : Fin 2 → A} (hu : Ideal.span (Set.range u) = ⊤) :
    lineProduct c hc (mk v hv) (mk u hu) =
      mk (lineProductCoords c v u) (span_range_lineProductCoords_eq_top hc hv hu) := by
  rw [lineProduct, liftOn_mk, liftOn_mk]

/-- Naturality of `lineProduct` with respect to ring homomorphisms `f : A ⟶ B`. -/
@[simp]
theorem map_lineProduct [Fintype ι] {A B : CommRingCat.{u}} (f : A ⟶ B) (c : ι → A)
    (hc : Pairwise fun i j ↦ IsUnit (c i - c j))
    (p : (projSpace ι).obj A) (q : (projSpace (Fin 2)).obj A) :
    (projSpace (Option ι)).map f (lineProduct c hc p q) =
      lineProduct (f.hom ∘ c)
        (hc.mono fun _ _ h ↦ by simpa only [Function.comp_apply, ← map_sub] using h.map f.hom)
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
    (hc : Pairwise fun i j ↦ IsUnit (c i - c j)) (j : ι) :
    lineProduct c hc (affinePt j 0) (affinePt 0 fun _ ↦ c j) = affinePt none 0 := by
  classical
  rw [affinePt_eq_mk, affinePt_eq_mk, affinePt_eq_mk, lineProduct_mk]
  congr 1
  ext x
  cases x with
  | none => simp [lineProductCoords_none]
  | some i => simp +contextual [lineProductCoords_some, Function.subtypeNeLift, Pi.single_apply]

/-- Over a local ring `A`, a pair `(p, q)` maps to `affinePt none 0` under `lineProduct c hc` if
and only if `p = affinePt j 0` and `q = affinePt 0 (fun _ ↦ c j)` for some `j : ι`. -/
theorem lineProduct_eq_affinePt_none_zero_iff [Fintype ι] {A : CommRingCat.{u}} [IsLocalRing A]
    (c : ι → A) (hc : Pairwise fun i j ↦ IsUnit (c i - c j))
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
      Function.subtypeNeLift_zero, Pi.single_eq_of_ne (Option.some_ne_none i)] at hi
    exact a.isUnit.mul_right_eq_zero.mp hi
  have hpair : ({u 0, u 1} : Set A) = Set.range u := by ext x; simp [Fin.exists_fin_two, eq_comm]
  obtain ⟨j, hj, hu0, hu1, hzero⟩ :=
    TauCeti.LineProduct.exists_isUnit_of_mul_eq_zero_of_span_eq_top hc hv (hpair.symm ▸ hu) h_mul
  refine ⟨j, ?_, ?_⟩
  · rw [affinePt_eq_mk, mk_eq_mk_iff_exists_units]
    refine ⟨hj.unit⁻¹, funext fun i ↦ ?_⟩
    rcases eq_or_ne i j with rfl | hij
    · simp [Units.smul_def]
    · simp [hzero i hij, Pi.single_eq_of_ne hij]
  · rw [affinePt_eq_mk, mk_eq_mk_iff_exists_units]
    refine ⟨hu0.unit⁻¹, funext fun k ↦ ?_⟩
    fin_cases k
    · simp [Units.smul_def]
    · simp [Units.smul_def, ← hu1, mul_left_comm, Function.subtypeNeLift]

end TauCeti.projSpace
