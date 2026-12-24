/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.ProjectiveSpace
public import TauCeti.RingTheory.NoetherNormalization.Cone.Basic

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
  this says `[Λ v] = [Qc]` (`TauCeti.isOverPoint_iff_mk_eq`).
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

/-- Over `(1, q)`, with `Λ_0(v) = 1`, the other values of `Λ` at `v` are `q`. -/
theorem evalForms_succ_of_isOverPoint {n : ℕ} {Λ : Fin (n + 1) → ι → k} {A : Type*} [CommRing A]
    [Algebra k A] {q : Fin n → k} {v : ι → A} (h : IsOverPoint Λ (Fin.cons 1 q) v)
    (h0 : evalForms Λ v 0 = 1) (l : Fin n) : evalForms Λ v l.succ = algebraMap k A (q l) := by
  have := isOverPoint_iff.1 h l.succ 0
  simpa [h0] using this

/-- A tuple `v` over `(1, q)` with unimodular values of `Λ` has a unit multiple with `Λ_0 = 1` and
`Λ_{l+1} = q_l`. -/
theorem exists_units_smul_of_isOverPoint {n : ℕ} {Λ : Fin (n + 1) → ι → k} {K : Type*}
    [CommRing K] [Algebra k K] {q : Fin n → k} {v : ι → K}
    (hΛv : Ideal.span (Set.range (evalForms Λ v)) = ⊤) (hov : IsOverPoint Λ (Fin.cons 1 q) v) :
    ∃ u : Kˣ, evalForms Λ (u • v) 0 = 1 ∧
      ∀ l, evalForms Λ (u • v) l.succ = algebraMap k K (q l) := by
  have hL (a : Fin (n + 1)) : evalForms Λ v a =
      algebraMap k K ((Fin.cons 1 q : Fin (n + 1) → k) a) * evalForms Λ v 0 := by
    simpa using isOverPoint_iff.1 hov a 0
  have h0 : IsUnit (evalForms Λ v 0) := by
    rw [← Ideal.span_singleton_eq_top, eq_top_iff, ← hΛv, Ideal.span_le]
    rintro _ ⟨a, rfl⟩
    rw [hL a]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  let u : Kˣ := h0.unit⁻¹
  have hu0 : evalForms Λ (u • v) 0 = 1 := by
    rw [Units.smul_def, evalForms_smul, Pi.smul_apply, smul_eq_mul]
    exact h0.val_inv_mul
  exact ⟨u, hu0, evalForms_succ_of_isOverPoint ((isOverPoint_units_smul_iff u v).2 hov) hu0⟩

end OverPoint

end TauCeti
