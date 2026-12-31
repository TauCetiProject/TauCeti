/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Ideal.Quotient
public import TauCeti.Algebra.Vertex.VertexOperatorAlgebra

/-!
# Ideals of vertex operator algebras

In a vertex operator algebra the translation operator is the mode `L(-1) = ω₍₀₎` of the conformal
vector. A submodule stable under every mode of every state is therefore stable under translation,
so it is an ideal: the ideals are exactly the mode-stable submodules.

The quotient `V / I` of a vertex operator algebra by an ideal `I` is again a vertex operator
algebra, with weight spaces the images of the weight spaces of `V`, the class of the conformal
vector, and the same central charge unless `I = V` (the central charge of the zero space is
normalized to zero). The images of the weight spaces are independent because they lie in distinct
eigenspaces of the induced `L(0)`; no homogeneity hypothesis on `I` is needed. A CFT-type vertex
operator algebra has CFT-type quotients.

## Main definitions

* `TauCeti.VertexOperatorAlgebraAxioms.quotient`: the quotient vertex operator algebra `V / I`.
* `TauCeti.VertexOperatorAlgebraAxioms.quotientProjection`: the projection `V → V / I`.
* `TauCeti.VertexOperatorAlgebraAxioms.quotientLift`: the factorization through the quotient.
* `TauCeti.CFTTypeVertexOperatorAlgebraAxioms.quotient`: the CFT-type quotient.

## Main results

* `TauCeti.VertexOperatorAlgebraAxioms.isIdeal_iff_ncoeff_mem`: a submodule is an ideal if and only
  if it is stable under every mode of every state.
* `TauCeti.VertexOperatorAlgebraAxioms.quotientProjection_apply_mem_grading`: the projection
  `V → V / I` preserves the gradings.
* `TauCeti.VertexOperatorAlgebraAxioms.quotient_L_mk`: the Virasoro modes on classes.
* `TauCeti.VertexOperatorAlgebraAxioms.le_ker_iff_existsUnique_comp_quotientProjection_eq`: the
  universal property of the quotient VOA.
* `TauCeti.VertexOperatorAlgebraAxioms.quotient_centralCharge`: the quotient by a proper ideal has
  the same central charge.
-/

public section

noncomputable section

open scoped VertexOperator

namespace TauCeti.VertexOperatorAlgebraAxioms

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- The ideals of a vertex operator algebra are the submodules stable under every mode of every
state. -/
theorem isIdeal_iff_ncoeff_mem (A : VertexOperatorAlgebraAxioms K V) {p : Submodule K V} :
    A.IsIdeal p ↔ ∀ (a : V) (n : ℤ), ∀ x ∈ p, ((A.field a)[[n]]) x ∈ p := by
  rw [FormalVertexAxioms.isIdeal_iff_ncoeff_mem_left_and_translation_mem, and_iff_left_iff_imp]
  intro h x hx
  rw [← A.L_neg_one_eq_translation, A.L_def]
  exact h _ _ x hx

/-! ### Quotients -/

section Quotient

variable (A : VertexOperatorAlgebraAxioms K V) (p : Submodule K V) (hp : A.IsIdeal p)

open Classical in
/-- **The quotient of a vertex operator algebra by an ideal**, with weight spaces the images of
those of `V`, conformal vector the class of `ω` and the central charge of `V`, normalized to zero
when the quotient is zero. -/
def quotient : VertexOperatorAlgebraAxioms K (V ⧸ p) where
  toFormalVertexAxioms := A.toFormalVertexAxioms.quotient p hp
  grading d := (A.grading d).map p.mkQ
  isInternal_grading := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · -- the image of `V_d` lies in the `d`-eigenspace of the induced `L(0)`
      refine ((Module.End.eigenspaces_iSupIndep (((A.toFormalVertexAxioms.quotient p hp).field
        (Submodule.Quotient.mk A.conformalVector))[[1]])).comp Int.cast_injective).mono
        fun d ↦ ?_
      rintro _ ⟨v, hv, rfl⟩
      refine Module.End.mem_eigenspace_iff.2 ?_
      rw [Submodule.mkQ_apply, FormalVertexAxioms.quotient_ncoeff_mk,
        A.ncoeff_one_field_conformalVector_apply hv,
        Submodule.Quotient.mk_smul]
    · rw [← Submodule.map_iSup, A.isInternal_grading.submodule_iSup_eq_top, Submodule.map_top,
        Submodule.range_mkQ]
  finiteDimensional_grading d := by
    let := A.finiteDimensional_grading d
    infer_instance
  vacuum_mem_grading_zero := by
    simpa using Submodule.mem_map_of_mem (f := p.mkQ) A.vacuum_mem_grading_zero
  hasWeight_field := by
    rintro d _ ⟨v, hv, rfl⟩
    rw [VertexOperator.hasWeight_def]
    rintro q n _ ⟨w, hw, rfl⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, FormalVertexAxioms.quotient_ncoeff_mk]
    exact Submodule.mem_map_of_mem ((A.hasWeight_field hv).map_mem n hw)
  conformalVector := Submodule.Quotient.mk A.conformalVector
  conformalVector_mem_grading_two := Submodule.mem_map_of_mem A.conformalVector_mem_grading_two
  centralCharge := if Subsingleton (V ⧸ p) then 0 else A.centralCharge
  centralCharge_eq_zero_of_subsingleton h := by simp [h]
  virasoro m n := by
    by_cases hs : Subsingleton (V ⧸ p)
    · exact Subsingleton.elim _ _
    · refine p.quot_hom_ext _ _ fun x ↦ ?_
      have h := congrArg p.mkQ (LinearMap.congr_fun (A.virasoro m n) x)
      by_cases hmn : m + n = 0 <;> simpa [hs, hmn, Ring.lie_def,
        FormalVertexAxioms.quotient_ncoeff_mk] using h
  ncoeff_one_field_conformalVector_apply := by
    rintro d _ ⟨v, hv, rfl⟩
    rw [Submodule.mkQ_apply, FormalVertexAxioms.quotient_ncoeff_mk,
      A.ncoeff_one_field_conformalVector_apply hv, Submodule.Quotient.mk_smul]
  field_ncoeff_zero_field_conformalVector_apply v := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective p v
    refine VertexOperator.ext_ncoeff fun n ↦ p.quot_hom_ext _ _ fun x ↦ ?_
    simp [VertexOperator.ncoeff_quotient_mk_apply, VertexOperator.ncoeff_derivative,
      A.field_ncoeff_zero_field_conformalVector_apply]
  grading_bounded_below := by
    obtain ⟨N, hN⟩ := A.grading_bounded_below
    exact ⟨N, fun d hd ↦ by rw [hN d hd, Submodule.map_bot]⟩

/-- The quotient vertex operator algebra has the quotient formal vertex algebra. -/
@[simp]
theorem quotient_toFormalVertexAxioms :
    (A.quotient p hp).toFormalVertexAxioms = A.toFormalVertexAxioms.quotient p hp := (rfl)

/-- The weight spaces of the quotient are the images of the weight spaces. -/
@[simp]
theorem quotient_grading (d : ℤ) : (A.quotient p hp).grading d = (A.grading d).map p.mkQ :=
  (rfl)

/-- The conformal vector of the quotient is the class of the conformal vector. -/
@[simp]
theorem quotient_conformalVector :
    (A.quotient p hp).conformalVector = Submodule.Quotient.mk A.conformalVector := (rfl)

/-- The Virasoro modes on classes are induced by the Virasoro modes of `V`. -/
@[simp]
theorem quotient_L_mk (n : ℤ) (v : V) :
    (A.quotient p hp).L n (Submodule.Quotient.mk v) = Submodule.Quotient.mk (A.L n v) := by
  rw [VertexOperatorAlgebraAxioms.L_def, quotient_conformalVector]
  change (((A.quotient p hp).toFormalVertexAxioms.field
    (Submodule.Quotient.mk A.conformalVector))[[n + 1]]) (Submodule.Quotient.mk v) = _
  rw [quotient_toFormalVertexAxioms, FormalVertexAxioms.quotient_ncoeff_mk, ← A.L_def]

/-- The quotient by a proper ideal has the central charge of `V`. -/
theorem quotient_centralCharge (hp' : p ≠ ⊤) :
    (A.quotient p hp).centralCharge = A.centralCharge := by
  have hs : ¬Subsingleton (V ⧸ p) := by rwa [Submodule.Quotient.subsingleton_iff]
  simp [quotient, hs]

/-- The projection `V → V / I`, as a morphism into the quotient vertex operator algebra. -/
def quotientProjection : A.Hom (A.quotient p hp).toFormalVertexAxioms :=
  A.toFormalVertexAxioms.quotientProjection p hp

/-- The projection has the canonical underlying linear quotient map. -/
@[simp]
theorem toLinearMap_quotientProjection : (A.quotientProjection p hp).toLinearMap = p.mkQ :=
  A.toFormalVertexAxioms.toLinearMap_quotientProjection p hp

/-- The projection is the canonical quotient map. -/
@[simp]
theorem coe_quotientProjection : ⇑(A.quotientProjection p hp) = p.mkQ :=
  A.toFormalVertexAxioms.coe_quotientProjection p hp

/-- The projection onto the quotient is surjective. -/
theorem quotientProjection_surjective : Function.Surjective (A.quotientProjection p hp) :=
  A.toFormalVertexAxioms.quotientProjection_surjective p hp

/-- The projection `V → V / I` preserves the gradings. -/
theorem quotientProjection_apply_mem_grading {d : ℤ} {v : V} (hv : v ∈ A.grading d) :
    A.quotientProjection p hp v ∈ (A.quotient p hp).grading d := by
  rw [coe_quotientProjection]
  exact Submodule.mem_map_of_mem hv

variable {W : Type*} [AddCommGroup W] [Module K W] {B : FormalVertexAxioms K W}

/-- Morphisms from the quotient vertex operator algebra agree if their compositions with the
projection agree. -/
theorem quotient_hom_ext {g h : (A.quotient p hp).Hom B}
    (H : g.comp (A.quotientProjection p hp) = h.comp (A.quotientProjection p hp)) : g = h :=
  p.formalVertexHom_qext hp H

/-- A morphism vanishing on an ideal descends to the quotient vertex operator algebra. -/
def quotientLift (f : A.Hom B) (hf : p ≤ LinearMap.ker f.toLinearMap) :
    (A.quotient p hp).Hom B := f.quotientLift p hp hf

/-- The descended morphism has the canonical underlying linear quotient lift. -/
@[simp]
theorem toLinearMap_quotientLift (f : A.Hom B) (hf : p ≤ LinearMap.ker f.toLinearMap) :
    (A.quotientLift p hp f hf).toLinearMap = p.liftQ f.toLinearMap hf :=
  f.toLinearMap_quotientLift p hp hf

/-- The descended morphism acts by the canonical quotient lift. -/
@[simp]
theorem coe_quotientLift (f : A.Hom B) (hf : p ≤ LinearMap.ker f.toLinearMap) :
    ⇑(A.quotientLift p hp f hf) = p.liftQ f.toLinearMap hf :=
  f.coe_quotientLift p hp hf

/-- Descending and composing with the projection recovers the original morphism. -/
@[simp]
theorem quotientLift_comp_quotientProjection (f : A.Hom B)
    (hf : p ≤ LinearMap.ker f.toLinearMap) :
    (A.quotientLift p hp f hf).comp (A.quotientProjection p hp) = f :=
  f.quotientLift_comp_quotientProjection p hp hf

/-- A morphism vanishes on an ideal exactly when it factors uniquely through the quotient VOA. -/
theorem le_ker_iff_existsUnique_comp_quotientProjection_eq (f : A.Hom B) :
    p ≤ LinearMap.ker f.toLinearMap ↔
      ∃! g : (A.quotient p hp).Hom B, g.comp (A.quotientProjection p hp) = f :=
  f.le_ker_iff_existsUnique_comp_quotientProjection_eq p hp

end Quotient

end TauCeti.VertexOperatorAlgebraAxioms

namespace TauCeti.CFTTypeVertexOperatorAlgebraAxioms

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (A : CFTTypeVertexOperatorAlgebraAxioms K V) (p : Submodule K V) (hp : A.IsIdeal p)

/-- The quotient of a CFT-type vertex operator algebra by an ideal is of CFT type. -/
def quotient : CFTTypeVertexOperatorAlgebraAxioms K (V ⧸ p) where
  toVertexOperatorAlgebraAxioms := A.toVertexOperatorAlgebraAxioms.quotient p hp
  grading_zero := by
    rw [VertexOperatorAlgebraAxioms.quotient_grading, A.grading_zero, Submodule.map_span,
      Set.image_singleton]
    simp
  grading_eq_bot_of_neg d hd := by
    rw [VertexOperatorAlgebraAxioms.quotient_grading, A.grading_eq_bot_of_neg d hd,
      Submodule.map_bot]

/-- The CFT-type quotient has the quotient vertex operator algebra. -/
@[simp]
theorem quotient_toVertexOperatorAlgebraAxioms :
    (A.quotient p hp).toVertexOperatorAlgebraAxioms =
      A.toVertexOperatorAlgebraAxioms.quotient p hp := (rfl)

end TauCeti.CFTTypeVertexOperatorAlgebraAxioms
