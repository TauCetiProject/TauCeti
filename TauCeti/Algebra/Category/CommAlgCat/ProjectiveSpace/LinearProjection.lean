/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.ProjectiveSpace
public import TauCeti.RingTheory.NoetherNormalization.Cone.Basic

import TauCeti.LinearAlgebra.Unimodular
import TauCeti.RingTheory.Ideal.Maps

/-!
# Linear projections of projective space

Let `k` be a commutative ring and `Λ : κ → ι → k` linear forms in the homogeneous coordinates of
projective space `projSpace k ι`, with `ι` finite.

## Main definitions and statements

* `TauCeti.CommAlgCat.projSpace.linearProjectionDomain Λ`: the subfunctor of the points `[v]` at
  which the values `TauCeti.evalForms Λ v` generate the unit ideal
  (`mk_mem_linearProjectionDomain_iff`).
* `TauCeti.CommAlgCat.projSpace.linearProjection Λ`: the linear projection `[v] ↦ [Λ v]` from it
  to `projSpace k κ` (`linearProjection_app_of_val_eq`); the class `[Λ v]` does not depend on the
  coordinates `v` (`mk_evalForms_eq_of_mk_eq`).
* `TauCeti.IsOverPoint Λ Qc v`: all `2 × 2` minors of `(Λ v, Qc)` vanish; for unimodular tuples
  this says `[Λ v] = [Qc]` (`TauCeti.isOverPoint_iff_mk_eq`), so `v` has a unit multiple at which
  the values of `Λ` are `Qc` (`TauCeti.exists_units_smul_of_isOverPoint`).

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC):
  * file `src/Lib/Cohomology/PointClass/LinearIndependence.lean`: the projection `x ↦ [Λ(v)]` in
    the graph `Γ` of `New.Variety.exists_map_separating_class` and
    `New.Variety.isChartCovered_graph_projection`, and the condition `Λ(v) = (1, q)` of
    `New.Variety.exists_fiber_mem_of_isOpenSubfunctor`, here `IsOverPoint` and its normalization;
  * file `src/Lib/Cohomology/PointClass/ProjectiveSpace.lean`:
    `New.Variety.projSpace.mk_eq_mk_iff_cross_mul` (equal points iff vanishing `2 × 2` minors),
    behind `isOverPoint_iff_mk_eq`, and the lemmas before
    `New.Variety.CutsOutLocus.IsNoetherNormalization.pullback_injective`, from which
    `linearProjection` and its restriction `TauCeti.CommAlgCat.projSpace.coneProjection` are
    adapted.
-/

public section

open CategoryTheory

universe u v w

namespace TauCeti

namespace CommAlgCat.projSpace

variable {k : Type u} [CommRing k] {ι κ : Type v} [Fintype ι]

/-- Two coordinate tuples of one point have the same class of values of the forms `Λ`. -/
theorem mk_evalForms_eq_of_mk_eq {Λ : κ → ι → k} {A : _root_.CommAlgCat.{w} k} {v v' : ι → A}
    {hv : Ideal.span (Set.range v) = ⊤} {hv' : Ideal.span (Set.range v') = ⊤}
    (h : mk (R := k) v hv = mk v' hv') (hΛ : Ideal.span (Set.range (evalForms Λ v)) = ⊤)
    (hΛ' : Ideal.span (Set.range (evalForms Λ v')) = ⊤) :
    mk (R := k) (evalForms Λ v) hΛ = mk (evalForms Λ v') hΛ' := by
  obtain ⟨u, rfl⟩ := mk_eq_mk_iff_exists_units.1 h
  refine mk_eq_mk_iff_exists_units.2 ⟨u, ?_⟩
  rw [Units.smul_def, Units.smul_def, evalForms_smul]

/-- The *domain of the linear projection* of the forms `Λ`: the points `[v]` of `projSpace k ι` at
which the values `Λ v` generate the unit ideal. -/
def linearProjectionDomain (Λ : κ → ι → k) : Subfunctor (projSpace.{w} k ι) where
  obj A := {x | ∃ (v : ι → A) (hv : Ideal.span (Set.range v) = ⊤), mk v hv = x ∧
    Ideal.span (Set.range (evalForms Λ v)) = ⊤}
  map {A B} f := by
    rintro _ ⟨v, hv, rfl, hs⟩
    refine ⟨f.hom ∘ v, Ideal.span_range_comp_eq_top f.hom hv, (map_mk f v hv).symm, ?_⟩
    rw [evalForms_comp]
    exact Ideal.span_range_comp_eq_top f.hom hs

/-- Membership in the domain of the linear projection of `Λ`. -/
theorem mem_linearProjectionDomain_iff {Λ : κ → ι → k} {A : _root_.CommAlgCat.{w} k}
    {x : (projSpace.{w} k ι).obj A} :
    x ∈ (linearProjectionDomain Λ).obj A ↔ ∃ (v : ι → A) (hv : Ideal.span (Set.range v) = ⊤),
      mk v hv = x ∧ Ideal.span (Set.range (evalForms Λ v)) = ⊤ :=
  Iff.rfl

/-- A point `[v]` lies in the domain of the linear projection of `Λ` exactly when the values `Λ v`
generate the unit ideal. -/
@[simp]
theorem mk_mem_linearProjectionDomain_iff {Λ : κ → ι → k} {A : _root_.CommAlgCat.{w} k} {v : ι → A}
    (hv : Ideal.span (Set.range v) = ⊤) :
    mk v hv ∈ (linearProjectionDomain Λ).obj A ↔ Ideal.span (Set.range (evalForms Λ v)) = ⊤ := by
  refine ⟨fun ⟨w, hw, h, hs⟩ ↦ ?_, fun hs ↦ ⟨v, hv, rfl, hs⟩⟩
  obtain ⟨u, rfl⟩ := mk_eq_mk_iff_exists_units.mp h
  rw [Units.smul_def, evalForms_smul, Pi.smul_def, Set.range_smul, Ideal.span,
    Submodule.span_smul_eq_of_isUnit _ _ u.isUnit]
  exact hs

/-- The point `[Λ v]` of `projSpace k κ` for a point `[v]` of the domain; the component of
`linearProjection`. -/
private noncomputable def linearProjectionApp (Λ : κ → ι → k) (A : _root_.CommAlgCat.{w} k)
    (x : (linearProjectionDomain Λ).toFunctor.obj A) : (projSpace.{w} k κ).obj A :=
  mk (evalForms Λ x.property.choose) x.property.choose_spec.choose_spec.2

private theorem linearProjectionApp_of_val_eq {Λ : κ → ι → k} {A : _root_.CommAlgCat.{w} k}
    (x : (linearProjectionDomain Λ).toFunctor.obj A) {v : ι → A} {hv : Ideal.span (Set.range v) = ⊤}
    (hx : x.val = mk v hv) (hs : Ideal.span (Set.range (evalForms Λ v)) = ⊤) :
    linearProjectionApp Λ A x = mk (evalForms Λ v) hs :=
  mk_evalForms_eq_of_mk_eq (x.property.choose_spec.choose_spec.1.trans hx) _ _

/-- The *linear projection* `[v] ↦ [Λ v]` from its domain to `projSpace k κ`. -/
noncomputable def linearProjection (Λ : κ → ι → k) :
    (linearProjectionDomain Λ).toFunctor ⟶ projSpace.{w} k κ where
  app A := TypeCat.ofHom (linearProjectionApp Λ A)
  naturality A B f := by
    ext ⟨x, hx⟩
    obtain ⟨v, hv, rfl, hs⟩ := id hx
    have hs' : Ideal.span (Set.range (evalForms Λ (f.hom ∘ v))) = ⊤ := by
      rw [evalForms_comp]
      exact Ideal.span_range_comp_eq_top f.hom hs
    have h₁ : linearProjectionApp Λ B ((linearProjectionDomain Λ).toFunctor.map f ⟨_, hx⟩) =
        mk (evalForms Λ (f.hom ∘ v)) hs' :=
      linearProjectionApp_of_val_eq _ (map_mk f v hv) hs'
    have h₂ : linearProjectionApp Λ A ⟨_, hx⟩ = mk (evalForms Λ v) hs :=
      linearProjectionApp_of_val_eq _ rfl hs
    refine h₁.trans (Eq.trans ?_ (congrArg ((projSpace.{w} k κ).map f) h₂).symm)
    rw [map_mk]
    exact mk_eq_mk_iff_exists_units.mpr ⟨1, by rw [one_smul, evalForms_comp]⟩

/-- The linear projection sends a point `x = [v]` to `[Λ v]`. -/
theorem linearProjection_app_of_val_eq {Λ : κ → ι → k} {A : _root_.CommAlgCat.{w} k}
    (x : (linearProjectionDomain Λ).toFunctor.obj A) {v : ι → A} {hv : Ideal.span (Set.range v) = ⊤}
    (hx : x.val = mk v hv) (hs : Ideal.span (Set.range (evalForms Λ v)) = ⊤) :
    (linearProjection Λ).app A x = mk (evalForms Λ v) hs :=
  linearProjectionApp_of_val_eq x hx hs

end CommAlgCat.projSpace

section OverPoint

variable {k : Type u} [CommRing k] {ι κ : Type*} [Fintype ι]

/-- The tuples `v` over `K` at which all `2 × 2` minors of `(Λ v, Qc)` vanish. When `Λ v` and
`Qc` are both unimodular this says `[Λ v] = [Qc]` (`isOverPoint_iff_mk_eq`). -/
def IsOverPoint {K : Type*} [CommRing K] [Algebra k K] (Λ : κ → ι → k) (Qc : κ → k)
    (v : ι → K) : Prop :=
  ∀ a b, evalForms Λ v a * algebraMap k K (Qc b) = algebraMap k K (Qc a) * evalForms Λ v b

/-- Unfolds `IsOverPoint`. -/
theorem isOverPoint_iff {K : Type*} [CommRing K] [Algebra k K] {Λ : κ → ι → k} {Qc : κ → k}
    {v : ι → K} :
    IsOverPoint Λ Qc v ↔
      ∀ a b, evalForms Λ v a * algebraMap k K (Qc b) = algebraMap k K (Qc a) * evalForms Λ v b :=
  Iff.rfl

/-- Being over a point does not depend on scaling by a unit. -/
@[simp]
theorem isOverPoint_units_smul_iff {K : Type*} [CommRing K] [Algebra k K] {Λ : κ → ι → k}
    {Qc : κ → k} (u : Kˣ) (v : ι → K) : IsOverPoint Λ Qc (u • v) ↔ IsOverPoint Λ Qc v := by
  refine forall₂_congr fun a b ↦ ?_
  rw [Units.smul_def, evalForms_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_assoc, mul_left_comm (algebraMap k K (Qc a))]
  exact ⟨fun h ↦ u.isUnit.mul_left_cancel h, fun h ↦ by rw [h]⟩

/-- For unimodular `Λ v` and `Qc`, the tuple `v` is over `Qc` exactly when `[Λ v] = [Qc]`. -/
theorem isOverPoint_iff_mk_eq {Λ : κ → ι → k} {Qc : κ → k} {A : _root_.CommAlgCat.{w} k}
    {v : ι → A} (hΛv : Ideal.span (Set.range (evalForms Λ v)) = ⊤)
    (hQ : Ideal.span (Set.range (algebraMap k A ∘ Qc)) = ⊤) :
    IsOverPoint Λ Qc v ↔
      CommAlgCat.projSpace.mk (R := k) (evalForms Λ v) hΛv =
        CommAlgCat.projSpace.mk (algebraMap k A ∘ Qc) hQ :=
  isOverPoint_iff.trans CommAlgCat.projSpace.mk_eq_mk_iff_forall_mul_eq_mul.symm

/-- Being over `Qc` is preserved by maps of algebras. -/
theorem IsOverPoint.map {Λ : κ → ι → k} {Qc : κ → k} {A B : Type*} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] {v : ι → A} (h : IsOverPoint Λ Qc v) (f : A →ₐ[k] B) :
    IsOverPoint Λ Qc (f ∘ v) := by
  refine isOverPoint_iff.2 fun a b ↦ ?_
  rw [evalForms_comp]
  simpa only [Function.comp_apply, map_mul, AlgHom.commutes] using
    congrArg f (isOverPoint_iff.1 h a b)

/-- If `Qc a₀ = 1` and `Λ_{a₀}(v) = 1`, then the values of `Λ` at a tuple `v` over `Qc` are `Qc`. -/
theorem evalForms_eq_of_isOverPoint {Λ : κ → ι → k} {Qc : κ → k} {A : Type*} [CommRing A]
    [Algebra k A] {v : ι → A} (h : IsOverPoint Λ Qc v) {a₀ : κ} (hQ : Qc a₀ = 1)
    (h0 : evalForms Λ v a₀ = 1) : evalForms Λ v = algebraMap k A ∘ Qc := by
  funext a
  simpa [hQ, h0] using isOverPoint_iff.1 h a a₀

/-- A tuple `v` over `Qc`, with `Λ v` and `Qc` unimodular, has a unit multiple at which the values
of `Λ` are `Qc`. -/
theorem exists_units_smul_of_isOverPoint {Λ : κ → ι → k} {Qc : κ → k} {K : Type*} [CommRing K]
    [Algebra k K] {v : ι → K} (hΛv : Ideal.span (Set.range (evalForms Λ v)) = ⊤)
    (hQ : Ideal.span (Set.range (algebraMap k K ∘ Qc)) = ⊤) (h : IsOverPoint Λ Qc v) :
    ∃ u : Kˣ, evalForms Λ (u • v) = algebraMap k K ∘ Qc := by
  obtain ⟨c, hc⟩ :=
    ((TauCeti.Module.isUnimodular_pi_of_span_range_eq_top hΛv).forall_mul_eq_mul_iff_exists_units
      (TauCeti.Module.isUnimodular_pi_of_span_range_eq_top hQ)).1 fun a b ↦
    (mul_comm _ _).trans (isOverPoint_iff.1 h b a)
  refine ⟨c, funext fun a ↦ ?_⟩
  rw [Units.smul_def, evalForms_smul, Pi.smul_apply, smul_eq_mul, hc a]

end OverPoint

end TauCeti
