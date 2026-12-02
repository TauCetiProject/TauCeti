/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.Data.SubtypeNeLift
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import TauCeti.LinearAlgebra.Unimodular

/-!
# The functor of unimodular rows modulo units and its standard affine charts

Defines `TauCeti.projSpace ι : CommRingCat.{u} ⥤ Type (max u v)`, the functor sending a
commutative ring `A` to unimodular rows `v : ι → A` (`Ideal.span (Set.range v) = ⊤`) modulo
scaling by `Aˣ`. For finite `ι`, this gives exactly the projective-space points whose quotient
line bundle is trivial, which includes every point over a local ring (so its standard charts
agree with the usual projective-space functor Zariski-locally).

Points are constructed with `TauCeti.projSpace.mk`, eliminated via `TauCeti.projSpace.inductionOn`,
and mapped out of via `TauCeti.projSpace.liftOn`. Equality of points is characterized by unit
rescaling (`TauCeti.projSpace.mk_eq_mk_iff_exists_units`) and vanishing of `2 × 2` minors
(`TauCeti.projSpace.mk_eq_mk_iff_cross_mul`), giving separatedness
(`TauCeti.projSpace.exists_ideal_map_eq_map_iff_le_ker`). Each standard chart
`TauCeti.projSpace.stdChart i` (invertible `i`-th coordinate) is principal-open
(`TauCeti.projSpace.exists_map_mem_stdChart_iff_isUnit`) and Zariski-open
(`TauCeti.projSpace.exists_ideal_map_mem_stdChart_iff_map_eq_top`), parametrized bijectively by
`TauCeti.projSpace.affinePoint i` (`TauCeti.projSpace.affinePoint_eq_mk`,
`TauCeti.projSpace.affinePoint_injective`,
`TauCeti.projSpace.mem_stdChart_iff_exists_affinePoint`), and the charts cover every local-ring
point (`TauCeti.projSpace.exists_mem_stdChart_of_isLocalRing`).

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC), `src/Lib/Cohomology/PointClass/ProjectiveSpace.lean` (`New.Variety.projSpace`,
`mk`, `mk_eq_mk_iff_exists_unit`, `mk_eq_mk_iff_cross_mul`, `affinePoint`, `mk_mem_stdChart_iff`,
`stdChart`, `hasAtlas`).
-/

public section

open CategoryTheory

universe u v

namespace TauCeti

/-- Applying a ring homomorphism preserves unimodularity of a family of elements. -/
theorem projSpace.span_range_comp_eq_top {ι : Type v} {R S : Type*}
    [Semiring R] [Semiring S] (f : R →+* S) {v : ι → R}
    (hv : Ideal.span (Set.range v) = ⊤) :
    Ideal.span (Set.range (f ∘ v)) = ⊤ := by
  rw [Set.range_comp, ← Ideal.map_span, hv, Ideal.map_top]

/-- The functor `CommRingCat.{u} ⥤ Type (max u v)` of unimodular rows indexed by `ι` modulo units,
sending `A` to vectors `v : ι → A` with `Ideal.span (Set.range v) = ⊤` modulo `Aˣ`. For finite `ι`,
this gives exactly the projective-space points whose quotient line bundle is trivial, which
includes every point over a local ring. -/
def projSpace (ι : Type v) : CommRingCat.{u} ⥤ Type (max u v) where
  obj A := Quotient <| (MulAction.orbitRel Aˣ (ι → A)).comap
    (Subtype.val : {v : ι → A // Ideal.span (Set.range v) = ⊤} → ι → A)
  map {A B} f := TypeCat.ofHom <| Quotient.map
    (fun v ↦ ⟨f.hom ∘ v.val, projSpace.span_range_comp_eq_top f.hom v.property⟩)
    fun v w ⟨u, hu⟩ ↦ ⟨Units.map f.hom.toMonoidHom u, funext fun i ↦ by
      simpa [Units.smul_def] using congrArg (fun g : ι → A ↦ f.hom (g i)) hu⟩
  map_id _ := by ext p; induction p using Quotient.inductionOn with | h _ => rfl
  map_comp _ _ := by ext p; induction p using Quotient.inductionOn with | h _ => rfl

namespace projSpace

variable {ι : Type v}

/-- The point `[v]` of `projSpace ι` over `A` represented by a unimodular vector `v : ι → A`. -/
def mk {A : CommRingCat.{u}} (v : ι → A) (hv : Ideal.span (Set.range v) = ⊤) :
    (projSpace ι).obj A := Quotient.mk _ ⟨v, hv⟩

/-- Induction principle for points of `projSpace ι`: every point is represented by a unimodular
vector `v : ι → A`. -/
@[elab_as_elim]
theorem inductionOn {A : CommRingCat.{u}} {motive : (projSpace ι).obj A → Prop}
    (p : (projSpace ι).obj A)
    (mk : ∀ (v : ι → A) (hv : Ideal.span (Set.range v) = ⊤), motive (mk v hv)) :
    motive p :=
  Quotient.inductionOn p fun v ↦ mk v.val v.property

/-- Descend a unit-invariant function on unimodular vectors to `(projSpace ι).obj A`. -/
def liftOn {A : CommRingCat.{u}} {β : Sort*} (p : (projSpace ι).obj A)
    (f : ∀ (v : ι → A), Ideal.span (Set.range v) = ⊤ → β)
    (hf : ∀ (v w : ι → A) (hv : Ideal.span (Set.range v) = ⊤)
      (hw : Ideal.span (Set.range w) = ⊤) (u : Aˣ), u • v = w → f v hv = f w hw) : β :=
  Quotient.liftOn p (fun v ↦ f v.val v.property) fun v w ⟨u, hu⟩ ↦
    (hf w.val v.val w.property v.property u hu).symm

/-- Evaluating `liftOn` on a represented point `mk v hv`. -/
@[simp]
theorem liftOn_mk {A : CommRingCat.{u}} {β : Sort*}
    (v : ι → A) (hv : Ideal.span (Set.range v) = ⊤)
    (f : ∀ (v : ι → A), Ideal.span (Set.range v) = ⊤ → β)
    (hf : ∀ (v w : ι → A) (hv : Ideal.span (Set.range v) = ⊤)
      (hw : Ideal.span (Set.range w) = ⊤) (u : Aˣ), u • v = w → f v hv = f w hw) :
    liftOn (mk v hv) f hf = f v hv := by rfl

/-- Base change along `f : A ⟶ B` applies `f.hom` to each coordinate of a representative. -/
@[simp]
theorem map_mk {A B : CommRingCat.{u}} (f : A ⟶ B) (v : ι → A) (hv : Ideal.span (Set.range v) = ⊤) :
    (projSpace ι).map f (mk v hv) =
      mk (f.hom ∘ v) (span_range_comp_eq_top f.hom hv) := by rfl

/-- Two unimodular vectors define the same point iff one is a unit multiple of the other. -/
theorem mk_eq_mk_iff_exists_units {A : CommRingCat.{u}} {v w : ι → A}
    {hv : Ideal.span (Set.range v) = ⊤} {hw : Ideal.span (Set.range w) = ⊤} :
    mk v hv = mk w hw ↔ ∃ u : Aˣ, u • v = w :=
  Quotient.eq.trans (MulAction.mem_orbit_symm.trans MulAction.mem_orbit_iff)

/-- Two unimodular vectors define the same point iff all `2 × 2` minors vanish. -/
theorem mk_eq_mk_iff_cross_mul {A : CommRingCat.{u}} {v w : ι → A}
    {hv : Ideal.span (Set.range v) = ⊤} {hw : Ideal.span (Set.range w) = ⊤} :
    mk v hv = mk w hw ↔ ∀ a b : ι, v a * w b = w a * v b := by
  rw [mk_eq_mk_iff_exists_units]
  refine ⟨fun ⟨u, hu⟩ a b ↦ ?_, fun h ↦ ?_⟩
  · have h' := (TauCeti.forall_mul_eq_mul_iff_exists_units hv hw).mpr
      ⟨u, fun i ↦ (congrFun hu i).symm⟩ a b
    exact (mul_comm (v a) (w b)).trans h'.symm
  · obtain ⟨u, hu⟩ := (TauCeti.forall_mul_eq_mul_iff_exists_units hv hw).mp fun a b ↦
      (h a b).symm.trans (mul_comm (v a) (w b))
    exact ⟨u, funext fun i ↦ (hu i).symm⟩

/-- Separatedness of `projSpace ι`: coincidences of `p, q` along `f : A ⟶ B` are cut out by an
ideal of `A`. -/
theorem exists_ideal_map_eq_map_iff_le_ker {A : CommRingCat.{u}} (p q : (projSpace ι).obj A) :
    ∃ J : Ideal A, ∀ {B : CommRingCat.{u}} (f : A ⟶ B),
      (projSpace ι).map f p = (projSpace ι).map f q ↔ J ≤ RingHom.ker f.hom := by
  induction p using inductionOn with | mk v hv =>
  induction q using inductionOn with | mk w hw =>
  refine ⟨⨆ (a : ι) (b : ι), Ideal.span {v a * w b - w a * v b}, fun f ↦ ?_⟩
  rw [map_mk, map_mk, mk_eq_mk_iff_cross_mul]
  simp [iSup_le_iff, Ideal.span_le, RingHom.mem_ker, sub_eq_zero]

/-- The `i`-th standard affine chart: points whose `i`-th homogeneous coordinate is a unit. -/
def stdChart (i : ι) : Subfunctor (projSpace ι) where
  obj A := {p | liftOn p (fun v _ ↦ IsUnit (v i)) fun v w _ _ u hu ↦ propext <| by
    have h : u.val * v i = w i := congrFun hu i
    rw [← h, u.isUnit_units_mul]}
  map {A B} f p hp := by
    induction p using inductionOn with | mk v hv =>
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_mk, liftOn_mk] at hp ⊢
    exact hp.map f.hom

/-- A represented point `mk v hv` lies in `stdChart i` iff its `i`-th coordinate is a unit. -/
@[simp]
theorem mk_mem_stdChart_iff {A : CommRingCat.{u}} {i : ι} {v : ι → A}
    {hv : Ideal.span (Set.range v) = ⊤} : mk v hv ∈ (stdChart i).obj A ↔ IsUnit (v i) := by
  rfl

/-- Principal-openness of `stdChart i`: membership of `(projSpace ι).map f p` in `stdChart i` is
equivalent to a single element `a : A` becoming a unit in `B`. -/
theorem exists_map_mem_stdChart_iff_isUnit {A : CommRingCat.{u}} (i : ι)
    (p : (projSpace ι).obj A) :
    ∃ a : A, ∀ {B : CommRingCat.{u}} (f : A ⟶ B),
      (projSpace ι).map f p ∈ (stdChart i).obj B ↔ IsUnit (f.hom a) := by
  induction p using inductionOn with | mk v hv =>
  exact ⟨v i, fun f ↦ by simp [map_mk, mk_mem_stdChart_iff, Function.comp_apply]⟩

/-- Zariski-openness of `stdChart i`: membership of `(projSpace ι).map f p` in `stdChart i` is
equivalent to an ideal `I` of `A` extending to `⊤` in `B`. -/
theorem exists_ideal_map_mem_stdChart_iff_map_eq_top {A : CommRingCat.{u}} (i : ι)
    (p : (projSpace ι).obj A) :
    ∃ I : Ideal A, ∀ {B : CommRingCat.{u}} (f : A ⟶ B),
      (projSpace ι).map f p ∈ (stdChart i).obj B ↔ I.map f.hom = ⊤ := by
  obtain ⟨a, ha⟩ := exists_map_mem_stdChart_iff_isUnit i p
  exact ⟨Ideal.span {a}, fun f ↦ by simp [ha, Ideal.map_span, Ideal.span_singleton_eq_top]⟩

/-- Over a local ring, every point of `projSpace ι` lies in some standard chart `stdChart i`. -/
theorem exists_mem_stdChart_of_isLocalRing {A : CommRingCat.{u}} [IsLocalRing A]
    (p : (projSpace ι).obj A) : ∃ i : ι, p ∈ (stdChart i).obj A := by
  induction p using inductionOn with | mk v hv =>
  by_contra h
  have hle : Ideal.span (Set.range v) ≤ IsLocalRing.maximalIdeal A :=
    Ideal.span_le.mpr <| Set.range_subset_iff.mpr fun i ↦
      (IsLocalRing.mem_maximalIdeal _).mpr <| mem_nonunits_iff.mpr fun hi ↦
        h ⟨i, mk_mem_stdChart_iff.mpr hi⟩
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (eq_top_mono hle hv)

/-- Extending a family by `1` at `i` produces a unimodular family. -/
theorem span_range_subtypeNeLift_one [DecidableEq ι] {R : Type*} [Semiring R] (i : ι)
    (x : {j : ι // j ≠ i} → R) :
    Ideal.span (Set.range (Function.subtypeNeLift i x (1 : R))) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, by simp⟩) isUnit_one

private theorem comp_subtypeNeLift [DecidableEq ι] {α β : Type*} (f : α → β) (i : ι)
    (x : {j : ι // j ≠ i} → α) (a : α) :
    f ∘ Function.subtypeNeLift i x a = Function.subtypeNeLift i (f ∘ x) (f a) := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.subtypeNeLift_of_neq _ _ _ _ h]

private theorem smul_subtypeNeLift [DecidableEq ι] {M α : Type*} [SMul M α] (c : M) (i : ι)
    (x : {j : ι // j ≠ i} → α) (a : α) :
    c • Function.subtypeNeLift i x a = Function.subtypeNeLift i (c • x) (c • a) :=
  comp_subtypeNeLift (c • ·) i x a

/-- The point of `projSpace ι` with coordinate `1` at `i` and `x j` at `j ≠ i`. -/
noncomputable def affinePoint {A : CommRingCat.{u}} (i : ι)
    (x : {j : ι // j ≠ i} → A) : (projSpace ι).obj A :=
  letI := Classical.decEq ι
  mk (Function.subtypeNeLift i x (1 : A)) (span_range_subtypeNeLift_one i x)

/-- Characterizing equation for `affinePoint i x` as the `mk` representative extending `x` by `1`
at `i`. -/
theorem affinePoint_eq_mk [DecidableEq ι] {A : CommRingCat.{u}} (i : ι)
    (x : {j : ι // j ≠ i} → A) :
    affinePoint i x =
      mk (Function.subtypeNeLift i x (1 : A)) (span_range_subtypeNeLift_one i x) := by
  unfold affinePoint
  congr
  exact Subsingleton.elim _ _

/-- Base change commutes with `affinePoint i` by applying the ring homomorphism coordinatewise. -/
@[simp]
theorem map_affinePoint {A B : CommRingCat.{u}} (f : A ⟶ B) (i : ι)
    (x : {j : ι // j ≠ i} → A) :
    (projSpace ι).map f (affinePoint i x) = affinePoint i (f.hom ∘ x) := by
  classical
  rw [affinePoint_eq_mk, affinePoint_eq_mk, map_mk]
  simp only [comp_subtypeNeLift, map_one]

/-- Every affine point `affinePoint i x` lies in the `i`-th standard chart `stdChart i`. -/
@[simp]
theorem affinePoint_mem_stdChart {A : CommRingCat.{u}} (i : ι)
    (x : {j : ι // j ≠ i} → A) : affinePoint i x ∈ (stdChart i).obj A := by
  classical
  rw [affinePoint_eq_mk, mk_mem_stdChart_iff, Function.subtypeNeLift_self]
  exact isUnit_one

/-- `affinePoint i` is injective on affine coordinates `{j : ι // j ≠ i} → A`. -/
theorem affinePoint_injective {A : CommRingCat.{u}} (i : ι) :
    Function.Injective (affinePoint (A := A) i) := fun x y h ↦ funext fun j ↦ by
  classical
  rw [affinePoint_eq_mk, affinePoint_eq_mk, mk_eq_mk_iff_cross_mul] at h
  simpa [Function.subtypeNeLift_self, Function.subtypeNeLift_of_neq _ _ _ _ j.property] using
    h j.val i

/-- A point lies in `stdChart i` iff it is of the form `affinePoint i x` for some affine coordinate
vector `x : {j : ι // j ≠ i} → A`. -/
theorem mem_stdChart_iff_exists_affinePoint {A : CommRingCat.{u}} (i : ι)
    (p : (projSpace ι).obj A) :
    p ∈ (stdChart i).obj A ↔ ∃ x : {j : ι // j ≠ i} → A, affinePoint i x = p := by
  induction p using inductionOn with | mk v hv =>
  refine ⟨fun hp ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ affinePoint_mem_stdChart i x⟩
  classical
  have hvi : IsUnit (v i) := mk_mem_stdChart_iff.mp hp
  refine ⟨fun j ↦ (hvi.unit⁻¹ : Aˣ).val * v j.val, ?_⟩
  rw [affinePoint_eq_mk, mk_eq_mk_iff_exists_units]
  refine ⟨hvi.unit, ?_⟩
  rw [smul_subtypeNeLift]
  have hx : hvi.unit • (fun j : {j : ι // j ≠ i} ↦ (hvi.unit⁻¹ : Aˣ).val * v j.val) =
      fun j : {j : ι // j ≠ i} ↦ v j.val := by
    ext j; simp [Units.smul_def, ← mul_assoc]
  have ha : hvi.unit • (1 : A) = v i := by simp [Units.smul_def]
  rw [hx, ha, Function.subtypeNeLift_restriction]

end projSpace
end TauCeti
