/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Ideal.Basic
public import TauCeti.Algebra.Vertex.Quotient

/-!
# Quotients of formal vertex algebras by ideals

The quotient of a formal vertex algebra by an ideal `p` is a formal vertex algebra on the canonical
linear quotient `V ⧸ p`, with modes `[a]₍ₙ₎ [b] = [a₍ₙ₎ b]`. The projection is a morphism, and a
morphism vanishing on `p` factors uniquely through it. Conversely, if `V ⧸ p` carries a formal
vertex algebra structure for which the projection is a morphism, then `p` is an ideal.

The fields are those of `VertexOperator.quotient`, and the interface follows the quotients of weak
modules in `TauCeti.Algebra.Vertex.Module.Quotient`.

## Main definitions

* `TauCeti.FormalVertexAxioms.quotient`: the quotient of a formal vertex algebra by an ideal.
* `TauCeti.FormalVertexAxioms.quotientProjection`: the projection morphism.
* `TauCeti.FormalVertexAxioms.Hom.quotientLift`: the factorization of a morphism vanishing on the
  ideal.
* `TauCeti.FormalVertexAxioms.Hom.quotientMap`: the morphism of quotients induced by a morphism
  mapping one ideal into another.

## Main results

* `TauCeti.FormalVertexAxioms.Hom.le_ker_iff_existsUnique_comp_quotientProjection_eq`: the
  universal property of the quotient.
* `TauCeti.FormalVertexAxioms.isIdeal_iff_exists_hom_toLinearMap_eq_mkQ`: ideals are exactly the
  submodules by which the vertex algebra structure descends to the quotient.

## References

* V. Kac, *Vertex Algebras for Beginners*, 2nd ed.
* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §1.3.
-/

public section

noncomputable section

open scoped VertexOperator
open VertexOperator

namespace TauCeti.FormalVertexAxioms

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {B : FormalVertexAxioms R W}

section Quotient

variable (A : FormalVertexAxioms R V) (p : Submodule R V) (hp : A.IsIdeal p)

/-- The state–field map of the quotient by an ideal: `Y([a], z)` has modes `[b] ↦ [a₍ₙ₎ b]`. -/
private def quotientField : (V ⧸ p) →ₗ[R] VertexOperator R (V ⧸ p) :=
  p.liftQ
    { toFun a := (A.field a).quotient (p := p) fun n _ ↦ hp.ncoeff_mem_left a n
      map_add' a b := ext_ncoeff fun n ↦ p.quot_hom_ext _ _ fun x ↦ by simp
      map_smul' c a := ext_ncoeff fun n ↦ p.quot_hom_ext _ _ fun x ↦ by simp }
    fun a ha ↦ LinearMap.mem_ker.2 <| ext_ncoeff fun n ↦ p.quot_hom_ext _ _ fun x ↦ by
      simpa using hp.ncoeff_mem_right ha n x

private theorem quotientField_mk (a : V) : quotientField A p hp (Submodule.Quotient.mk a) =
    (A.field a).quotient (p := p) fun n _ ↦ hp.ncoeff_mem_left a n := rfl

/-- Locality descends to the fields of the quotient. -/
private theorem exists_isLocalOfOrder_quotientField (a b : V) :
    ∃ N : ℕ, (quotientField A p hp (Submodule.Quotient.mk a)).IsLocalOfOrder
      (quotientField A p hp (Submodule.Quotient.mk b)) N := by
  obtain ⟨N, hN⟩ := A.exists_isLocalOfOrder a b
  refine ⟨N, isLocalOfOrder_iff.2 fun m n ↦ p.quot_hom_ext _ _ fun x ↦ ?_⟩
  have h := congrArg p.mkQ (LinearMap.congr_fun (isLocalOfOrder_iff.1 hN m n) x)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.zero_apply, map_sum, map_nsmul, map_zsmul, map_sub, map_zero] at h
  simpa only [quotientField_mk, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.zero_apply, Submodule.mkQ_apply,
    ncoeff_quotient_mk_apply] using h

/-- The quotient of a formal vertex algebra by an ideal, with modes `[a]₍ₙ₎ [b] = [a₍ₙ₎ b]`. -/
def quotient : FormalVertexAxioms R (V ⧸ p) where
  field := quotientField A p hp
  vacuum := Submodule.Quotient.mk A.vacuum
  translation := p.mapQ p A.translation fun _ ↦ hp.translation_mem
  translation_vacuum := by simp
  ncoeff_field_vacuum n := p.quot_hom_ext _ _ fun x ↦ by
    by_cases hn : n = -1 <;> simp [quotientField_mk, hn]
  ncoeff_field_apply_vacuum_of_nonneg a n hn := by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective p a
    simp [quotientField_mk, hn]
  ncoeff_neg_one_field_apply_vacuum a := by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective p a
    simp [quotientField_mk]
  field_translation a := by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective p a
    refine ext_ncoeff fun n ↦ p.quot_hom_ext _ _ fun x ↦ ?_
    simp [quotientField_mk, ncoeff_derivative]
  lie_translation_ncoeff a n := by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective p a
    refine p.quot_hom_ext _ _ fun x ↦ ?_
    have h := congrArg p.mkQ (LinearMap.congr_fun (A.lie_translation_ncoeff a n) x)
    simpa [quotientField_mk, Ring.lie_def, ncoeff_derivative] using h
  exists_isLocalOfOrder a b := by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective p a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective p b
    exact exists_isLocalOfOrder_quotientField A p hp a b

/-- The field of a projected state is the field with descended modes. Together with
`VertexOperator.ncoeff_quotient_mk_apply` this gives `[a]₍ₙ₎ [b] = [a₍ₙ₎ b]`. -/
@[simp]
theorem quotient_field_mk (a : V) : (A.quotient p hp).field (Submodule.Quotient.mk a) =
    (A.field a).quotient (p := p) fun n _ ↦ hp.ncoeff_mem_left a n := (rfl)

/-- The vacuum of the quotient is the class of the vacuum. -/
@[simp]
theorem quotient_vacuum : (A.quotient p hp).vacuum = Submodule.Quotient.mk A.vacuum := (rfl)

/-- The translation operator of the quotient is induced by the translation operator. -/
@[simp]
theorem quotient_translation : (A.quotient p hp).translation =
    p.mapQ p A.translation fun _ ↦ hp.translation_mem := (rfl)

/-- The projection onto the quotient by an ideal, as a morphism of formal vertex algebras. -/
def quotientProjection : A.Hom (A.quotient p hp) where
  toLinearMap := p.mkQ
  map_vacuum' := by simp
  map_ncoeff_field_apply' a b n := by simp

/-- The projection has the canonical underlying linear quotient map. -/
@[simp]
theorem toLinearMap_quotientProjection : (A.quotientProjection p hp).toLinearMap = p.mkQ := (rfl)

/-- The projection is the canonical quotient function. -/
@[simp]
theorem coe_quotientProjection : ⇑(A.quotientProjection p hp) = p.mkQ := (rfl)

/-- The projection evaluates as the canonical linear quotient map. -/
theorem quotientProjection_apply (x : V) : A.quotientProjection p hp x = p.mkQ x := (rfl)

/-- The projection onto the quotient is surjective. -/
theorem quotientProjection_surjective : Function.Surjective (A.quotientProjection p hp) :=
  p.mkQ_surjective

end Quotient

variable {A : FormalVertexAxioms R V}

/-- A submodule is an ideal exactly when its linear quotient carries a formal vertex algebra
structure for which the projection is a morphism. -/
theorem isIdeal_iff_exists_hom_toLinearMap_eq_mkQ {p : Submodule R V} :
    A.IsIdeal p ↔ ∃ (C : FormalVertexAxioms R (V ⧸ p)) (f : A.Hom C), f.toLinearMap = p.mkQ := by
  refine ⟨fun hp ↦ ⟨_, A.quotientProjection p hp, A.toLinearMap_quotientProjection p hp⟩, ?_⟩
  rintro ⟨C, f, hf⟩
  simpa only [hf, p.ker_mkQ] using f.isIdeal_ker

/-- Morphisms from a quotient agree if their compositions with the projection agree. -/
@[ext high]
theorem _root_.Submodule.formalVertexHom_qext (p : Submodule R V) (hp : A.IsIdeal p)
    {g h : (A.quotient p hp).Hom B}
    (H : g.comp (A.quotientProjection p hp) = h.comp (A.quotientProjection p hp)) : g = h := by
  apply Hom.toLinearMap_injective
  apply p.linearMap_qext
  simpa only [Hom.toLinearMap_comp, toLinearMap_quotientProjection] using
    congrArg Hom.toLinearMap H

namespace Hom

section Lift

variable (f : A.Hom B) (p : Submodule R V) (hp : A.IsIdeal p)
  (hf : p ≤ LinearMap.ker f.toLinearMap)

/-- A morphism vanishing on an ideal descends to the quotient. -/
def quotientLift : (A.quotient p hp).Hom B where
  toLinearMap := p.liftQ f.toLinearMap hf
  map_vacuum' := by simp
  map_ncoeff_field_apply' a b n := by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective p a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective p b
    simp

/-- The descended morphism has the canonical underlying linear quotient lift. -/
@[simp]
theorem toLinearMap_quotientLift :
    (f.quotientLift p hp hf).toLinearMap = p.liftQ f.toLinearMap hf := (rfl)

/-- The descended morphism acts by the canonical quotient lift. -/
@[simp]
theorem coe_quotientLift : ⇑(f.quotientLift p hp hf) = p.liftQ f.toLinearMap hf := (rfl)

/-- The descended morphism evaluates as the original morphism on projected states. -/
theorem quotientLift_mkQ (x : V) : f.quotientLift p hp hf (p.mkQ x) = f x := by simp

/-- Descending and then composing with the projection recovers the original morphism. -/
@[simp]
theorem quotientLift_comp_quotientProjection :
    (f.quotientLift p hp hf).comp (A.quotientProjection p hp) = f := by
  ext x
  simp

end Lift

/-- A morphism vanishes on an ideal exactly when it factors uniquely through the quotient. -/
theorem le_ker_iff_existsUnique_comp_quotientProjection_eq (f : A.Hom B) (p : Submodule R V)
    (hp : A.IsIdeal p) : p ≤ LinearMap.ker f.toLinearMap ↔
      ∃! g : (A.quotient p hp).Hom B, g.comp (A.quotientProjection p hp) = f := by
  refine ⟨fun hf ↦ ⟨f.quotientLift p hp hf, f.quotientLift_comp_quotientProjection p hp hf,
    fun g hg ↦ p.formalVertexHom_qext hp ?_⟩, ?_⟩
  · rw [hg, quotientLift_comp_quotientProjection]
  · rintro ⟨g, rfl, -⟩
    rw [toLinearMap_comp, toLinearMap_quotientProjection]
    exact p.ker_mkQ.ge.trans (LinearMap.ker_le_ker_comp _ _)

section Map

variable (f : A.Hom B) (p : Submodule R V) (hp : A.IsIdeal p) (q : Submodule R W)
  (hq : B.IsIdeal q) (hf : p ≤ q.comap f.toLinearMap)

/-- A morphism mapping the ideal `p` into the ideal `q` induces a morphism of quotients. -/
def quotientMap : (A.quotient p hp).Hom (B.quotient q hq) :=
  ((B.quotientProjection q hq).comp f).quotientLift p hp <| by
    simpa [LinearMap.ker_comp] using hf

/-- The induced morphism has the canonical underlying linear map of quotients. -/
@[simp]
theorem toLinearMap_quotientMap :
    (f.quotientMap p hp q hq hf).toLinearMap = p.mapQ q f.toLinearMap hf := by
  apply p.linearMap_qext
  ext x
  simp [quotientMap]

/-- The induced morphism acts by the canonical map of linear quotients. -/
@[simp]
theorem coe_quotientMap :
    ⇑(f.quotientMap p hp q hq hf) = p.mapQ q f.toLinearMap hf := by
  rw [← coe_toLinearMap, toLinearMap_quotientMap]

/-- The induced morphism commutes with the projections. -/
@[simp]
theorem quotientMap_comp_quotientProjection :
    (f.quotientMap p hp q hq hf).comp (A.quotientProjection p hp) =
      (B.quotientProjection q hq).comp f :=
  quotientLift_comp_quotientProjection _ _ _ _

end Map

end Hom

end TauCeti.FormalVertexAxioms
