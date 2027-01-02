/-
Copyright (c) 2026 Fedor K. Popov and Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Vertex.CTwo.Grading
public import TauCeti.Algebra.Vertex.Zhu.Algebra
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# C₂-cofiniteness and Zhu's algebra

A homogeneous family spanning modulo C₂ also spans modulo the actual circle
span O(V), for the native bounded-below grading. Isolating the −2 mode in the
finite circle product leaves corrections of strictly lower weight, so strong
induction from the existing lower bound proves the spanning statement.
The zero-weight space need not be the vacuum line, subject to the native VOA axioms.
Choosing a basis of V/C₂ from homogeneous classes gives the sharp bound
`Module.finrank K A.ZhuAlgebra ≤ Module.finrank K (V ⧸ A.toFormalVertexAxioms.cTwoSpan)`.
No nonnegativity, rationality, semisimplicity, or finite generation of a weak module
is assumed.

The proof is adapted from Fedor Popov and Leonardo Rastelli's Lean companion,
with Claude, at revision 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1.
Leonardo Rastelli supplied the informal mathematics. Native integration aided by
Muse Spark and Codex. The actual C₂ subspace and Zhu quotient are unchanged.

## References

* Gaberdiel–Neitzke, hep-th/0009235v2, printed pp.5–6, Lemma 3 and equations (14)–(16).
* Abe–Buhl–Dong, math/0204021v1, printed p.2 and the standing hypotheses on p.3.
-/

public section

noncomputable section

open scoped VertexOperator DirectSum

namespace TauCeti.VertexOperatorAlgebraAxioms

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (A : VertexOperatorAlgebraAxioms K V)

local notation "C₂" => A.toFormalVertexAxioms.cTwoSpan

/-- A homogeneous family spanning modulo C₂ also spans modulo the actual circle span.
The native grading's lower bound supplies the induction start; positivity is unnecessary. -/
theorem span_sup_zhuCircleSpan_eq_top_of_span_sup_cTwo (S : Set V)
    (homogeneous : ∀ x ∈ S, ∃ d, x ∈ A.grading d)
    (spans : Submodule.span K S ⊔ C₂ = ⊤) :
    Submodule.span K S ⊔ A.zhuCircleSpan = ⊤ := by
  obtain ⟨N, hN⟩ := A.grading_bounded_below
  let P := Submodule.span K S ⊔ A.zhuCircleSpan
  rw [eq_top_iff, ← A.isInternal_grading.submodule_iSup_eq_top]
  refine iSup_le fun d ↦ ?_
  induction d using Int.strongRec (m := N) with
  | lt d hd => rw [hN d hd]; exact bot_le
  | ge d _ lower =>
    refine (A.toFormalVertexAxioms.grading_le_span_sup_cTwoSpan_inf A.grading
      A.isInternal_grading A.hasWeight_field S homogeneous spans d).trans (sup_le le_sup_left ?_)
    rw [A.toFormalVertexAxioms.cTwoSpan_inf_grading_eq_span A.grading
      A.isInternal_grading A.hasWeight_field]
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨p, q, a, b, ha, hb, hn, rfl⟩ :=
      (A.toFormalVertexAxioms.mem_cTwoHomogeneousModes_iff A.grading).mp hx
    exact A.ncoeff_neg_two_field_apply_mem_of_grading_le ha hb P le_sup_right
      (fun e he ↦ lower e (by simpa only [hn] using he))

private theorem span_mk_eq_top_of_span_sup (S : Set V)
    (hS : Submodule.span K S ⊔ A.zhuCircleSpan = ⊤) :
    Submodule.span K (ZhuAlgebra.mk A '' S) = ⊤ := by
  rw [← Submodule.map_span, LinearMap.map_eq_top_iff
    (LinearMap.range_eq_top.mpr (ZhuAlgebra.mk_surjective (A := A))), ZhuAlgebra.ker_mk]
  exact hS

/-- A homogeneous basis of the C₂ quotient also spans the actual Zhu quotient and
bounds its dimension by the C₂ quotient dimension. The basis witness is retained. -/
theorem exists_cTwo_basis_zhuAlgebra_finrank_le [Module.Finite K (V ⧸ C₂)] :
    (∃ S : Finset V, (∀ x ∈ S, ∃ d, x ∈ A.grading d) ∧
      LinearIndependent K (fun s : S ↦ (C₂).mkQ (s : V)) ∧
      Submodule.span K ((C₂).mkQ '' (S : Set V)) = ⊤ ∧
      Submodule.span K (S : Set V) ⊔ A.zhuCircleSpan = ⊤) ∧
    Module.finrank K A.ZhuAlgebra ≤ Module.finrank K (V ⧸ C₂) := by
  classical
  obtain ⟨S, hom, li, hqS⟩ := A.toFormalVertexAxioms.exists_finset_homogeneous_basis_cTwo
    A.grading A.isInternal_grading
  have hvS : Submodule.span K (S : Set V) ⊔ C₂ = ⊤ := by
    simpa only [sup_comm] using Submodule.span_image_mkQ_eq_top_iff.mp hqS
  have hZ := A.span_sup_zhuCircleSpan_eq_top_of_span_sup_cTwo _ hom hvS
  have hspan := A.span_mk_eq_top_of_span_sup (S : Set V) hZ
  rw [Set.image_eq_range] at hspan
  exact ⟨⟨S, hom, li, hqS, hZ⟩,
    (finrank_le_of_span_eq_top hspan).trans li.fintype_card_le_finrank⟩

/-- C₂-cofiniteness makes the actual Zhu algebra A₀ finite-dimensional. -/
theorem zhuAlgebra_finite_of_cTwoCofinite [Module.Finite K (V ⧸ C₂)] :
    Module.Finite K A.ZhuAlgebra := by
  obtain ⟨⟨S, _, _, _, hS⟩, _⟩ := A.exists_cTwo_basis_zhuAlgebra_finrank_le
  have hspan := A.span_mk_eq_top_of_span_sup (S : Set V) hS
  apply Module.finite_def.mpr
  rw [← hspan]
  exact Submodule.fg_span (S.finite_toSet.image _)

end TauCeti.VertexOperatorAlgebraAxioms
