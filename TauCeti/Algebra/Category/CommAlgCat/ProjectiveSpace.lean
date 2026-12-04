/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Unimodular

/-!
# Projective space as a functor on commutative algebras

For a commutative ring `R` and an index type `ι`, `CommAlgCat.projSpace R ι` sends a commutative
`R`-algebra `A` to unimodular tuples `v : ι → A` (those whose entries generate `⊤`) modulo `Aˣ`.
When `(j : R) - i` is a unit for distinct `i, j : Fin (d + 1)`, `projSpace.lineProductMap`
constructs the morphism `ℙ^d × ℙ¹ ⟶ ℙ^(d + 1)` sending `([v], [w₀ : w₁])` to
`[w₀ · ∑ i, vᵢ : (w₁ - 0 · w₀) v₀ : … : (w₁ - d · w₀) v_d]`.

## Main definitions and results

* `CommAlgCat.projSpace`, `CommAlgCat.projSpace.mk`, `CommAlgCat.projSpace.map_mk`,
  `CommAlgCat.projSpace.mk_eq_mk_iff_exists_units`,
  `CommAlgCat.projSpace.mk_eq_mk_iff_forall_mul_eq_mul`, `CommAlgCat.projSpace.affinePoint`.
* `CommAlgCat.projSpace.exists_isUnit_coord_of_mul_eq_zero`,
  `CommAlgCat.projSpace.isUnit_mul_sum_of_mul_eq_zero`,
  `CommAlgCat.projSpace.span_range_cons_mul_eq_top`.
* `CommAlgCat.projSpace.lineProductMap`, `CommAlgCat.projSpace.lineProductMap_app_mk`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), `src/Lib/Cohomology/PointClass/ProjectiveSpace.lean`
(`New.Variety.projSpace` and `.lineProductMap`), generalized from a characteristic-zero field in
universe `0` and `Fin (d + 1)` to arbitrary commutative rings, index types, and universes.
-/

public section

open CategoryTheory Ideal MonoidalCategory

universe w v u

namespace CommAlgCat

/-- Projective space indexed by `ι` over a commutative ring `R`: unimodular tuples `v : ι → A`
modulo rescaling by `Aˣ`. -/
def projSpace (R : Type u) [CommRing R] (ι : Type v) : CommAlgCat.{w} R ⥤ Type (max v w) where
  obj A := Quotient ((MulAction.orbitRel Aˣ (ι → A)).comap
    (Subtype.val : {v : ι → A // Ideal.span (Set.range v) = ⊤} → ι → A))
  map {A B} f := TypeCat.ofHom <| Quotient.map
    (fun v ↦ ⟨f.hom ∘ v.val, by rw [Set.range_comp, ← Ideal.map_span, v.property, Ideal.map_top]⟩)
    (by
      rintro ⟨v, hv⟩ ⟨w, hw⟩ ⟨u, h⟩
      refine ⟨Units.map f.hom.toMonoidHom u, funext fun i ↦ ?_⟩
      have hi : (u : A) * w i = v i := congrFun h i
      simp [Units.smul_def, ← map_mul, hi])
  map_id A := by ext x; induction x using Quotient.inductionOn with | _ v => rfl
  map_comp f g := by ext x; induction x using Quotient.inductionOn with | _ v => rfl

namespace projSpace

section Basic

variable {R : Type u} [CommRing R] {ι : Type v} {A B : CommAlgCat.{w} R} {v w : ι → A}

/-- The point `[v]` of `projSpace R ι` represented by a unimodular tuple `v : ι → A`. -/
def mk (v : ι → A) (hv : Ideal.span (Set.range v) = ⊤) : (projSpace.{w} R ι).obj A :=
  Quotient.mk _ ⟨v, hv⟩

/-- Functoriality of `projSpace` on a point `[v]`. -/
@[simp]
theorem map_mk (f : A ⟶ B) (v : ι → A) (hv : Ideal.span (Set.range v) = ⊤) :
    (projSpace.{w} R ι).map f (mk v hv) =
      mk (f.hom ∘ v) (by rw [Set.range_comp, ← Ideal.map_span, hv, Ideal.map_top]) := by
  rfl

/-- Two points `[v]` and `[w]` agree if and only if `u • v = w` for some unit `u : Aˣ`. -/
theorem mk_eq_mk_iff_exists_units {hv : Ideal.span (Set.range v) = ⊤}
    {hw : Ideal.span (Set.range w) = ⊤} :
    mk v hv = mk w hw ↔ ∃ u : Aˣ, u • v = w :=
  eq_comm.trans Quotient.eq

/-- Two points `[v]` and `[w]` agree if and only if all `2 × 2` minors vanish. -/
theorem mk_eq_mk_iff_forall_mul_eq_mul {hv : Ideal.span (Set.range v) = ⊤}
    {hw : Ideal.span (Set.range w) = ⊤} :
    mk v hv = mk w hw ↔ ∀ i j : ι, v i * w j = w i * v j := by
  rw [mk_eq_mk_iff_exists_units]
  constructor
  · rintro ⟨u, rfl⟩ i j; simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]; ring
  · intro h
    obtain ⟨u, hu⟩ := (TauCeti.forall_mul_eq_mul_iff_exists_units hv hw).mp fun i j ↦ by
      rw [mul_comm (w i), h j i]
    exact ⟨u, funext fun i ↦ (hu i).symm⟩

/-- The point of `projSpace R (Fin (d + 1))` with coordinate `1` at `i` and `v` elsewhere. -/
abbrev affinePoint {d : ℕ} (i : Fin (d + 1)) (v : Fin d → A) :
    (projSpace.{w} R (Fin (d + 1))).obj A :=
  mk (i.insertNth 1 v) (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, by simp⟩) isUnit_one)

end Basic

section LineProduct

/-- Over a local ring `A` where `(j : A) - i` is a unit for distinct `i, j : Fin (d + 1)`, if
unimodular `v, u` satisfy `(u 1 - i * u 0) * v i = 0`, then some `v j` and `u 0` are units,
`j * u 0 = u 1`, and `v i = 0` for `i ≠ j`. -/
theorem exists_isUnit_coord_of_mul_eq_zero {A : Type*} [CommRing A] [IsLocalRing A]
    {d : ℕ} {v : Fin (d + 1) → A} {u : Fin 2 → A}
    (hunit : ∀ i j : Fin (d + 1), i ≠ j → IsUnit ((j : A) - i))
    (hv : Ideal.span (Set.range v) = ⊤) (hu : Ideal.span (Set.range u) = ⊤)
    (h : ∀ i : Fin (d + 1), (u 1 - i * u 0) * v i = 0) :
    ∃ j : Fin (d + 1), IsUnit (v j) ∧ IsUnit (u 0) ∧ (j : A) * u 0 = u 1 ∧ ∀ i ≠ j, v i = 0 := by
  have ⟨j, hj⟩ : ∃ j : Fin (d + 1), IsUnit (v j) := by
    by_contra h_none; push Not at h_none
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
      (eq_top_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr h_none)) hv)
  have hu1 : (j : A) * u 0 = u 1 := (sub_eq_zero.mp (hj.mul_left_eq_zero.mp (h j))).symm
  have h_le : Ideal.span (Set.range u) ≤ Ideal.span {u 0} := by
    refine Ideal.span_le.mpr (Set.range_subset_iff.mpr fun k ↦ ?_)
    fin_cases k
    · exact Ideal.subset_span rfl
    · simp only [Fin.mk_one]; rw [← hu1]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hu0 : IsUnit (u 0) := Ideal.span_singleton_eq_top.mp (eq_top_mono h_le hu)
  refine ⟨j, hj, hu0, hu1, fun i hij ↦ hu0.mul_right_eq_zero.mp
    ((hunit i j hij).mul_right_eq_zero.mp ?_)⟩
  rw [← h i, ← hu1]; ring

/-- Under the hypotheses of `exists_isUnit_coord_of_mul_eq_zero`, `u 0 * ∑ i, v i` is a unit. -/
theorem isUnit_mul_sum_of_mul_eq_zero {A : Type*} [CommRing A] [IsLocalRing A]
    {d : ℕ} {v : Fin (d + 1) → A} {u : Fin 2 → A}
    (hunit : ∀ i j : Fin (d + 1), i ≠ j → IsUnit ((j : A) - i))
    (hv : Ideal.span (Set.range v) = ⊤) (hu : Ideal.span (Set.range u) = ⊤)
    (h : ∀ i : Fin (d + 1), (u 1 - i * u 0) * v i = 0) :
    IsUnit (u 0 * ∑ i : Fin (d + 1), v i) := by
  obtain ⟨j, hj, hu0, -, h_zero⟩ := exists_isUnit_coord_of_mul_eq_zero hunit hv hu h
  rw [Fintype.sum_eq_single j h_zero]; exact hu0.mul hj

/-- If `(j : A) - i` is a unit for distinct `i, j : Fin (d + 1)` and `v, u` are unimodular, then
the tuple `(u 0 * ∑ i, v i, (u 1 - i * u 0) * v i)` is unimodular. -/
theorem span_range_cons_mul_eq_top {A : Type*} [CommRing A]
    {d : ℕ} {v : Fin (d + 1) → A} {u : Fin 2 → A}
    (hunit : ∀ i j : Fin (d + 1), i ≠ j → IsUnit ((j : A) - i))
    (hv : Ideal.span (Set.range v) = ⊤) (hu : Ideal.span (Set.range u) = ⊤) :
    Ideal.span (Set.range
      (Fin.cons (u 0 * ∑ i : Fin (d + 1), v i) fun i : Fin (d + 1) ↦ (u 1 - i * u 0) * v i :
        Fin (d + 2) → A)) = ⊤ := by
  set g : Fin (d + 2) → A :=
    Fin.cons (u 0 * ∑ i : Fin (d + 1), v i) fun i : Fin (d + 1) ↦ (u 1 - i * u 0) * v i
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  let ψ : A →+* A ⧸ m := Ideal.Quotient.mk m
  have hmem (k : Fin (d + 2)) : ψ (g k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span ⟨k, rfl⟩))
  have h_first : ψ (u 0) * ∑ i : Fin (d + 1), ψ (v i) = 0 := by
    simpa only [g, Fin.cons_zero, map_mul, map_sum] using hmem 0
  have h_rest (i : Fin (d + 1)) : (ψ (u 1) - (i : A ⧸ m) * ψ (u 0)) * ψ (v i) = 0 := by
    simpa only [g, Fin.cons_succ, map_mul, map_sub, map_natCast] using hmem i.succ
  have hv' : Ideal.span (Set.range (ψ ∘ v)) = ⊤ := by
    rw [Set.range_comp, ← Ideal.map_span, hv, Ideal.map_top]
  have hu' : Ideal.span (Set.range (ψ ∘ u)) = ⊤ := by
    rw [Set.range_comp, ← Ideal.map_span, hu, Ideal.map_top]
  exact (isUnit_mul_sum_of_mul_eq_zero
    (fun i j hij ↦ by simpa only [map_sub, map_natCast] using (hunit i j hij).map ψ)
    hv' hu' h_rest).ne_zero h_first

/-- The morphism `ℙ^d × ℙ¹ ⟶ ℙ^(d + 1)` sending `([v], [w₀ : w₁])` to the point with coordinates
`w₀ * ∑ i, v i` and `(w₁ - i * w₀) * v i` for `i : Fin (d + 1)`. -/
def lineProductMap (R : Type u) [CommRing R] (d : ℕ)
    (hunit : ∀ i j : Fin (d + 1), i ≠ j → IsUnit ((j : R) - i)) :
    projSpace.{w} R (Fin (d + 1)) ⊗ projSpace.{w} R (Fin 2) ⟶
      projSpace.{w} R (Fin (d + 2)) where
  app A := TypeCat.ofHom fun x ↦
    Quotient.liftOn₂ x.fst x.snd
      (fun v w ↦ mk (Fin.cons (w.val 0 * ∑ i : Fin (d + 1), v.val i)
        fun i : Fin (d + 1) ↦ (w.val 1 - i * w.val 0) * v.val i)
        (span_range_cons_mul_eq_top
          (fun i j hij ↦ by
            simpa only [map_sub, map_natCast] using (hunit i j hij).map (algebraMap R A))
          v.property w.property))
      (by
        rintro ⟨v, hv⟩ ⟨w, hw⟩ ⟨v', hv'⟩ ⟨w', hw'⟩ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
        have hc₁' (i : Fin (d + 1)) : v i = (c₁ : A) * v' i := (congrFun hc₁ i).symm
        have hc₂' (k : Fin 2) : w k = (c₂ : A) * w' k := (congrFun hc₂ k).symm
        refine (mk_eq_mk_iff_exists_units.mpr ⟨c₁ * c₂, funext fun j ↦ ?_⟩).symm
        cases j using Fin.cases with
        | zero =>
          simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Fin.cons_zero, Units.val_mul,
            hc₁', hc₂', ← Finset.mul_sum]; ring
        | succ i =>
          simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Fin.cons_succ, Units.val_mul,
            hc₁', hc₂']; ring)
  naturality A B f := by
    ext ⟨x, y⟩
    induction x using Quotient.inductionOn with | _ v =>
    induction y using Quotient.inductionOn with | _ w =>
    refine mk_eq_mk_iff_exists_units.mpr ⟨1, funext fun j ↦ ?_⟩
    cases j using Fin.cases with
    | zero => simp only [one_smul, Function.comp_apply, Fin.cons_zero, map_mul, map_sum]
    | succ i =>
      simp only [one_smul, Function.comp_apply, Fin.cons_succ, map_mul, map_sub, map_natCast]

/-- Evaluation of `lineProductMap` on a pair of points `([v], [w])`. -/
@[simp]
theorem lineProductMap_app_mk {R : Type u} [CommRing R] {d : ℕ}
    (hunit : ∀ i j : Fin (d + 1), i ≠ j → IsUnit ((j : R) - i))
    {A : CommAlgCat.{w} R} {v : Fin (d + 1) → A} {w : Fin 2 → A}
    (hv : Ideal.span (Set.range v) = ⊤) (hw : Ideal.span (Set.range w) = ⊤) :
    (lineProductMap.{w} R d hunit).app A (mk v hv, mk w hw) =
      mk (Fin.cons (w 0 * ∑ i : Fin (d + 1), v i)
        fun i : Fin (d + 1) ↦ (w 1 - i * w 0) * v i)
        (span_range_cons_mul_eq_top
          (fun i j hij ↦ by
            simpa only [map_sub, map_natCast] using
              (hunit i j hij).map (algebraMap R A)) hv hw) := by
  rfl

end LineProduct

end projSpace

end CommAlgCat
