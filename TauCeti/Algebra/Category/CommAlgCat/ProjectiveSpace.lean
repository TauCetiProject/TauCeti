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
public import TauCeti.Algebra.Category.CommAlgCat.AffineSpace
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Unimodular
import TauCeti.RingTheory.Ideal.Maps

/-!
# Projective space as a functor on commutative algebras

For a commutative ring `R` and an index type `ι`, `TauCeti.CommAlgCat.projSpace R ι` sends a
commutative `R`-algebra `A` to unimodular tuples `v : ι → A` (those whose entries generate `⊤`)
modulo `Aˣ`. When `(j : R) - i` is a unit for distinct `i, j : Fin (d + 1)`,
`TauCeti.CommAlgCat.projSpace.lineProductMap` constructs the morphism `ℙ^d × ℙ¹ ⟶ ℙ^(d + 1)`
sending `([v], [w₀ : w₁])` to `[w₀ · ∑ i, vᵢ : (w₁ - 0 · w₀) v₀ : … : (w₁ - d · w₀) v_d]`.
This morphism provides the geometric step in the dimension induction for point-class nonvanishing,
reducing statements on `ℙ^(d + 1)` to `ℙ^d` and `ℙ¹`.

## Main definitions and results

* `TauCeti.CommAlgCat.projSpace`, `TauCeti.CommAlgCat.projSpace.mk`,
  `TauCeti.CommAlgCat.projSpace.inductionOn`, `TauCeti.CommAlgCat.projSpace.lift`,
  `TauCeti.CommAlgCat.projSpace.lift_mk`, `TauCeti.CommAlgCat.projSpace.map_mk`,
  `TauCeti.CommAlgCat.projSpace.mk_eq_mk_iff_exists_units`,
  `TauCeti.CommAlgCat.projSpace.mk_eq_mk_iff_forall_mul_eq_mul`,
  `TauCeti.CommAlgCat.projSpace.affinePoint`, `TauCeti.CommAlgCat.projSpace.map_affinePoint`,
  `TauCeti.CommAlgCat.projSpace.affinePoint_injective`,
  `TauCeti.CommAlgCat.projSpace.affinePoint_inj`, and
  `TauCeti.CommAlgCat.projSpace.exists_affinePoint_eq_mk_iff`: a point is an affine point at `i`
  exactly when its `i`-th coordinate is a unit.
* `TauCeti.CommAlgCat.projSpace.exists_isUnit_coord_of_mul_eq_zero`,
  `TauCeti.CommAlgCat.projSpace.span_range_cons_mul_eq_top`,
  `TauCeti.CommAlgCat.projSpace.isUnit_mul_sum_of_mul_eq_zero`.
* `TauCeti.CommAlgCat.projSpace.lineProductMap`,
  `TauCeti.CommAlgCat.projSpace.lineProductMap_app_mk`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), `src/Lib/Cohomology/PointClass/ProjectiveSpace.lean`
(`New.Variety.projSpace` and `.lineProductMap`), generalized from a characteristic-zero field in
universe `0` and `Fin (d + 1)` to arbitrary commutative rings, index types, and universes.
-/

public section

open CategoryTheory Ideal MonoidalCategory

universe w v u

namespace TauCeti.CommAlgCat

/-- Projective space indexed by `ι` over a commutative ring `R`: unimodular tuples `v : ι → A`
modulo rescaling by `Aˣ`. -/
def projSpace (R : Type u) [CommRing R] (ι : Type v) : CommAlgCat.{w} R ⥤ Type (max v w) where
  obj A := Quotient ((MulAction.orbitRel Aˣ (ι → A)).comap
    (fun v : (unimodular.{u, v, w} R ι).toFunctor.obj A ↦ (v.val : ι → A)))
  map {A B} f := TypeCat.ofHom <| Quotient.map
    ((unimodular.{u, v, w} R ι).toFunctor.map f)
    (by
      rintro ⟨v, hv⟩ ⟨w, hw⟩ ⟨u, h⟩
      -- Retype `v, w` via `opOp_comp_affineSpaceFunctor_obj` so `congrFun` and `simp` apply.
      simp only [opOp_comp_affineSpaceFunctor_obj] at v w
      refine ⟨Units.map f.hom.toMonoidHom u, funext fun i ↦ ?_⟩
      have hi : (u : A) * w i = v i := congrFun h i
      simp only [Subfunctor.toFunctor_map, TypeCat.ofHom_apply]
      rw [opOp_comp_affineSpaceFunctor_map_apply, opOp_comp_affineSpaceFunctor_map_apply]
      simp [Units.smul_def, ← map_mul, hi])
  map_id A := by ext x; induction x using Quotient.inductionOn with | _ v => rfl
  map_comp f g := by ext x; induction x using Quotient.inductionOn with | _ v => rfl

namespace projSpace

section Basic

variable {R : Type u} [CommRing R] {ι : Type v} {A : CommAlgCat.{w} R}

/-- The point `[v]` of `projSpace R ι` represented by a unimodular tuple `v : ι → A`. -/
def mk (v : ι → A) (hv : Ideal.span (Set.range v) = ⊤) : (projSpace.{w} R ι).obj A :=
  Quotient.mk _ ⟨v, (mem_unimodular_iff R).mpr hv⟩

/-- Induction principle for points of `projSpace R ι` via unimodular representatives. -/
@[elab_as_elim]
theorem inductionOn {motive : (projSpace.{w} R ι).obj A → Prop}
    (x : (projSpace.{w} R ι).obj A)
    (h : ∀ (v : ι → A) (hv : Ideal.span (Set.range v) = ⊤), motive (mk v hv)) : motive x :=
  Quotient.inductionOn x fun ⟨v, hv⟩ ↦ h v ((mem_unimodular_iff R).mp hv)

/-- Descend a map on unimodular tuples that is invariant under unit rescaling to `projSpace`. -/
def lift {α : Sort*} (f : ∀ (v : ι → A), Ideal.span (Set.range v) = ⊤ → α)
    (hf : ∀ (v : ι → A) (hv : Ideal.span (Set.range v) = ⊤) (u : Aˣ)
      (huv : Ideal.span (Set.range (u • v)) = ⊤), f (u • v) huv = f v hv)
    (x : (projSpace.{w} R ι).obj A) : α :=
  Quotient.liftOn x (fun v ↦ f v.val ((mem_unimodular_iff R).mp v.property)) (by
    rintro ⟨v, hv⟩ ⟨w, hw⟩ ⟨u, rfl⟩
    exact hf w ((mem_unimodular_iff R).mp hw) u ((mem_unimodular_iff R).mp hv))

/-- Evaluation of `projSpace.lift` on a point `mk v hv`. -/
@[simp]
theorem lift_mk {α : Sort*} (f : ∀ (v : ι → A), Ideal.span (Set.range v) = ⊤ → α)
    (hf : ∀ (v : ι → A) (hv : Ideal.span (Set.range v) = ⊤) (u : Aˣ)
      (huv : Ideal.span (Set.range (u • v)) = ⊤), f (u • v) huv = f v hv)
    (v : ι → A) (hv : Ideal.span (Set.range v) = ⊤) :
    lift f hf (mk v hv) = f v hv := by
  rfl

/-- Functoriality of `projSpace` on a point `[v]`. -/
@[simp]
theorem map_mk {B : CommAlgCat.{w} R} (f : A ⟶ B) (v : ι → A) (hv : Ideal.span (Set.range v) = ⊤) :
    (projSpace.{w} R ι).map f (mk v hv) =
      mk (f.hom ∘ v) (by
        rw [Set.range_comp, ← RingHom.coe_coe f.hom, ← Ideal.map_span, hv, Ideal.map_top]) := by
  rfl

/-- Two points `[v]` and `[w]` agree if and only if `u • v = w` for some unit `u : Aˣ`. -/
theorem mk_eq_mk_iff_exists_units {v w : ι → A} {hv : Ideal.span (Set.range v) = ⊤}
    {hw : Ideal.span (Set.range w) = ⊤} :
    mk v hv = mk w hw ↔ ∃ u : Aˣ, u • v = w :=
  eq_comm.trans Quotient.eq

/-- Two points `[v]` and `[w]` agree if and only if all `2 × 2` minors vanish. -/
theorem mk_eq_mk_iff_forall_mul_eq_mul {v w : ι → A} {hv : Ideal.span (Set.range v) = ⊤}
    {hw : Ideal.span (Set.range w) = ⊤} :
    mk v hv = mk w hw ↔ ∀ i j : ι, v i * w j = w i * v j := by
  rw [mk_eq_mk_iff_exists_units]
  constructor
  · rintro ⟨u, rfl⟩ i j; simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]; ring
  · intro h
    obtain ⟨u, hu⟩ :=
      ((TauCeti.Module.isUnimodular_pi_of_span_range_eq_top hv).forall_mul_eq_mul_iff_exists_units
        (TauCeti.Module.isUnimodular_pi_of_span_range_eq_top hw)).mp fun i j ↦ by
      rw [mul_comm (w i), h j i]
    exact ⟨u, funext fun i ↦ (hu i).symm⟩

/-- The point of `projSpace R (Fin (d + 1))` with coordinate `1` at `i` and `v` elsewhere. -/
abbrev affinePoint {d : ℕ} (i : Fin (d + 1)) (v : Fin d → A) :
    (projSpace.{w} R (Fin (d + 1))).obj A :=
  mk (i.insertNth 1 v) (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, by simp⟩) isUnit_one)

/-- A map of algebras sends the affine point `v` at `i` to the affine point `f ∘ v` at `i`.
Not `@[simp]`: `affinePoint` is an abbreviation, so `map_mk` already rewrites the left side. -/
theorem map_affinePoint {d : ℕ} {B : CommAlgCat.{w} R} (f : A ⟶ B) (i : Fin (d + 1))
    (v : Fin d → A) :
    (projSpace.{w} R (Fin (d + 1))).map f (affinePoint i v) = affinePoint i (f.hom ∘ v) := by
  rw [map_mk, mk_eq_mk_iff_exists_units]
  exact ⟨1, funext fun j ↦ by cases j using i.succAboveCases <;> simp⟩

/-- The affine points at `i` are determined by their coordinates. -/
theorem affinePoint_injective {d : ℕ} (i : Fin (d + 1)) :
    Function.Injective (affinePoint (R := R) (A := A) i) := fun v w h ↦ funext fun j ↦ by
  simpa using mk_eq_mk_iff_forall_mul_eq_mul.1 h (i.succAbove j) i

/-- Two affine points at `i` agree exactly when their coordinates do. -/
@[simp]
theorem affinePoint_inj {d : ℕ} (i : Fin (d + 1)) {v w : Fin d → A} :
    affinePoint (R := R) i v = affinePoint i w ↔ v = w :=
  (affinePoint_injective i).eq_iff

/-- A point `[v]` is an affine point at `i` exactly when its `i`-th coordinate is a unit. -/
theorem exists_affinePoint_eq_mk_iff {d : ℕ} (i : Fin (d + 1)) {v : Fin (d + 1) → A}
    (hv : Ideal.span (Set.range v) = ⊤) :
    (∃ a, affinePoint i a = mk v hv) ↔ IsUnit (v i) := by
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ⟨fun j ↦ ↑u⁻¹ * v (i.succAbove j), ?_⟩⟩
  · obtain ⟨u, hu⟩ := mk_eq_mk_iff_exists_units.1 ha
    rw [← hu]
    simp [Units.smul_def]
  · refine mk_eq_mk_iff_exists_units.2 ⟨u, funext fun j ↦ ?_⟩
    cases j using i.succAboveCases <;> simp [Units.smul_def, ← hu, ← mul_assoc]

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
  obtain ⟨j, hj⟩ := TauCeti.Module.isUnimodular_iff_exists_isUnit.mp
    (TauCeti.Module.isUnimodular_pi_iff_span_range_eq_top.mpr hv)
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
  obtain ⟨j, hj, hu0, -, h_zero⟩ := exists_isUnit_coord_of_mul_eq_zero
    (fun i j hij ↦ by simpa only [map_sub, map_natCast] using (hunit i j hij).map ψ)
    hv' hu' h_rest
  dsimp only [Function.comp_apply] at hj hu0 h_zero
  rw [Fintype.sum_eq_single j h_zero] at h_first
  exact (hu0.mul hj).ne_zero h_first

/-- Over any commutative ring `A` where `(j : A) - i` is a unit for distinct `i, j : Fin (d + 1)`,
if unimodular `v, u` satisfy `(u 1 - i * u 0) * v i = 0`, then `u 0 * ∑ i, v i` is a unit. -/
theorem isUnit_mul_sum_of_mul_eq_zero {A : Type*} [CommRing A]
    {d : ℕ} {v : Fin (d + 1) → A} {u : Fin 2 → A}
    (hunit : ∀ i j : Fin (d + 1), i ≠ j → IsUnit ((j : A) - i))
    (hv : Ideal.span (Set.range v) = ⊤) (hu : Ideal.span (Set.range u) = ⊤)
    (h : ∀ i : Fin (d + 1), (u 1 - i * u 0) * v i = 0) :
    IsUnit (u 0 * ∑ i : Fin (d + 1), v i) := by
  have hle : Ideal.span (Set.range
      (Fin.cons (u 0 * ∑ i : Fin (d + 1), v i)
        fun i : Fin (d + 1) ↦ (u 1 - i * u 0) * v i : Fin (d + 2) → A)) ≤
      Ideal.span {u 0 * ∑ i : Fin (d + 1), v i} := by
    refine Ideal.span_le.mpr (Set.range_subset_iff.mpr fun k ↦ ?_)
    cases k using Fin.cases with
    | zero => exact Ideal.subset_span rfl
    | succ i => simp only [Fin.cons_succ, h i, SetLike.mem_coe, Submodule.zero_mem]
  exact Ideal.span_singleton_eq_top.mp (eq_top_mono hle (span_range_cons_mul_eq_top hunit hv hu))

/-- The morphism `ℙ^d × ℙ¹ ⟶ ℙ^(d + 1)` sending `([v], [w₀ : w₁])` to the point with coordinates
`w₀ * ∑ i, v i` and `(w₁ - i * w₀) * v i` for `i : Fin (d + 1)`. -/
def lineProductMap (R : Type u) [CommRing R] (d : ℕ)
    (hunit : ∀ i j : Fin (d + 1), i ≠ j → IsUnit ((j : R) - i)) :
    projSpace.{w} R (Fin (d + 1)) ⊗ projSpace.{w} R (Fin 2) ⟶
      projSpace.{w} R (Fin (d + 2)) :=
  have hcons {C : CommAlgCat.{w} R} {a : Fin (d + 1) → C} {b : Fin 2 → C}
      (ha : Ideal.span (Set.range a) = ⊤) (hb : Ideal.span (Set.range b) = ⊤) :
      Ideal.span (Set.range (Fin.cons (b 0 * ∑ i : Fin (d + 1), a i)
        fun i : Fin (d + 1) ↦ (b 1 - i * b 0) * a i)) = ⊤ :=
    span_range_cons_mul_eq_top
      (fun i j hij ↦ by
        simpa only [map_sub, map_natCast] using (hunit i j hij).map (algebraMap R C))
      ha hb
  { app A := TypeCat.ofHom fun x ↦
      Quotient.liftOn₂ x.fst x.snd
        (fun v w ↦
          -- Retype `v.val` and `w.val` along the `rfl` equality `opOp_comp_affineSpaceFunctor_obj`.
          let v' : Fin (d + 1) → A := v.val
          let w' : Fin 2 → A := w.val
          mk (Fin.cons (w' 0 * ∑ i : Fin (d + 1), v' i)
            fun i : Fin (d + 1) ↦ (w' 1 - i * w' 0) * v' i)
            (hcons ((mem_unimodular_iff R (v := v')).mp v.property)
              ((mem_unimodular_iff R (v := w')).mp w.property)))
        (by
          rintro ⟨v, hv⟩ ⟨w, hw⟩ ⟨v', hv'⟩ ⟨w', hw'⟩ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
          -- Retype `v, w, v', w'` via `opOp_comp_affineSpaceFunctor_obj` so `congrFun` applies.
          simp only [opOp_comp_affineSpaceFunctor_obj] at v w v' w'
          have hc₁' (i : Fin (d + 1)) : v i = (c₁ : A) * v' i := (congrFun hc₁ i).symm
          have hc₂' (k : Fin 2) : w k = (c₂ : A) * w' k := (congrFun hc₂ k).symm
          refine (mk_eq_mk_iff_exists_units.mpr ⟨c₁ * c₂, funext fun j ↦ ?_⟩).symm
          cases j using Fin.cases with
          | zero =>
            simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Fin.cons_zero, Units.val_mul,
              hc₁', hc₂', ← Finset.mul_sum]
            ring
          | succ i =>
            simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Fin.cons_succ, Units.val_mul,
              hc₁', hc₂']
            ring)
    naturality A B f := by
      ext ⟨x, y⟩
      induction x using inductionOn with | _ v hv =>
      induction y using inductionOn with | _ w hw =>
      -- `⊗` on `CommAlgCat R ⥤ Type _` is pointwise `Prod`, with `⊗ₘ` acting componentwise.
      have h1 : (((projSpace.{w} R (Fin (d + 1))).map f ⊗ₘ (projSpace.{w} R (Fin 2)).map f)
          (mk v hv, mk w hw)).1 = (projSpace.{w} R (Fin (d + 1))).map f (mk v hv) := rfl
      have h2 : (((projSpace.{w} R (Fin (d + 1))).map f ⊗ₘ (projSpace.{w} R (Fin 2)).map f)
          (mk v hv, mk w hw)).2 = (projSpace.{w} R (Fin 2)).map f (mk w hw) := rfl
      simp only [Functor.Monoidal.tensorObj_obj, Functor.Monoidal.tensorObj_map,
        TypeCat.Fun.toFun_apply, ConcreteCategory.comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
        h1, h2, map_mk]
      refine (mk_eq_mk_iff_exists_units
        (hv := hcons (Ideal.span_range_comp_eq_top f.hom.toRingHom hv)
          (Ideal.span_range_comp_eq_top f.hom.toRingHom hw))
        (hw := Ideal.span_range_comp_eq_top f.hom.toRingHom (hcons hv hw))).mpr
        ⟨1, (one_smul _ _).trans (funext fun j ↦ ?_)⟩
      cases j using Fin.cases with
      | zero => simp only [Fin.cons_zero, map_mul, map_sum]
      | succ i => simp only [Fin.cons_succ, map_mul, map_sub, map_natCast] }

/-- Evaluation of `lineProductMap` on a pair of points `([v], [w])`. Not a simp lemma: `simp`
rewrites the domain type `(F ⊗ G).obj A` hidden in the coercion of its left-hand side. -/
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

end TauCeti.CommAlgCat
