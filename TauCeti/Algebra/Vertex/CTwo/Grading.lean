/-
Copyright (c) 2026 Fedor K. Popov and Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Vertex.CTwo.Basic
public import TauCeti.Algebra.Vertex.FieldDegree
public import TauCeti.Algebra.Module.GradedModule.Quotient
public import TauCeti.Algebra.DirectSum.Component
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Homogeneous generators of the C₂ subspace

The native C₂ subspace is homogeneous and its intersection with a weight space
is spanned by −2 modes of homogeneous states of the corresponding total weight.
These grading statements require no positivity or finite-dimensionality. When the
C₂ quotient is finite-dimensional, a finite set of homogeneous states represents
a basis of the actual quotient.

The proof is adapted from Fedor Popov and Leonardo Rastelli's Lean companion,
with Claude, at revision 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1.
Leonardo Rastelli supplied the informal mathematics. Native integration aided by
Muse Spark and Codex. The actual C₂ subspace and Zhu quotient are unchanged.
-/

public section

noncomputable section

open scoped VertexOperator DirectSum

namespace TauCeti.FormalVertexAxioms

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (A : FormalVertexAxioms R V) (G : ℤ → Submodule R V)

local notation "C₂" => A.cTwoSpan

/-- Homogeneous −2-mode generators of the actual C₂ subspace at degree `d`. -/
def cTwoHomogeneousModes (d : ℤ) : Set V :=
  {x | ∃ (p q : ℤ) (a b : V), a ∈ G p ∧ b ∈ G q ∧
    p + q + 1 = d ∧ ((A.field a)[[-2]]) b = x}

/-- Membership in the homogeneous generator set is given by homogeneous factors
whose −2-mode product has the prescribed total weight. -/
theorem mem_cTwoHomogeneousModes_iff {d : ℤ} {x : V} :
    x ∈ A.cTwoHomogeneousModes G d ↔
      ∃ (p q : ℤ) (a b : V), a ∈ G p ∧ b ∈ G q ∧
        p + q + 1 = d ∧ ((A.field a)[[-2]]) b = x := Iff.rfl

variable (hG : DirectSum.IsInternal G)
    (hweight : ∀ {p : ℤ} {a : V}, a ∈ G p → VertexOperator.HasWeight G p (A.field a))

include hweight in
/-- A homogeneous C₂ generator has its prescribed weight. -/
theorem cTwoHomogeneousModes_mem_grading {d : ℤ} {x : V}
    (hx : x ∈ cTwoHomogeneousModes A G d) : x ∈ G d := by
  obtain ⟨p, q, a, b, ha, hb, rfl, rfl⟩ := (A.mem_cTwoHomogeneousModes_iff G).mp hx
  have h := (hweight ha).map_mem (-2) hb
  rwa [show q + p - -2 - 1 = p + q + 1 by omega] at h

include hG in
/-- The actual C₂ subspace is spanned by homogeneous −2-mode generators. -/
theorem cTwoSpan_eq_span_iUnion : C₂ = Submodule.span R (⋃ d, cTwoHomogeneousModes A G d) := by
  let P := Submodule.span R (⋃ d, cTwoHomogeneousModes A G d)
  refine le_antisymm ((A.cTwoSpan_le_iff).2 ?_) (Submodule.span_le.2 ?_)
  · intro a b
    let f := LinearMap.applyₗ b ∘ₗ LinearMap.proj (-2) ∘ₗ VertexOperator.ncoeff ∘ₗ A.field
    have hf : (⨆ p, G p) ≤ P.comap f := by
      refine iSup_le fun p x hx ↦ ?_
      let g := (A.field x)[[-2]]
      have hg : (⨆ q, G q) ≤ P.comap g := iSup_le fun q y hy ↦
        Submodule.subset_span (Set.mem_iUnion.mpr ⟨p + q + 1,
          (A.mem_cTwoHomogeneousModes_iff G).mpr ⟨p, q, x, y, hx, hy, rfl, rfl⟩⟩)
      rw [hG.submodule_iSup_eq_top] at hg
      simpa only [f, g, Submodule.mem_comap, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.applyₗ_apply_apply] using hg (Submodule.mem_top : b ∈ (⊤ : Submodule R V))
    rw [hG.submodule_iSup_eq_top] at hf
    exact hf Submodule.mem_top
  · intro x hx
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hx
    obtain ⟨p, q, a, b, _, _, _, rfl⟩ := (A.mem_cTwoHomogeneousModes_iff G).mp hd
    exact A.ncoeff_neg_two_field_apply_mem_cTwoSpan a b

include hweight in
private theorem component_mem_span_cTwoHomogeneousModes {d : ℤ} {x : V} (hx : x ∈ C₂) :
    let _inst : DirectSum.Decomposition G := hG.chooseDecomposition
    TauCeti.homogeneousComponent G d x ∈ Submodule.span R (A.cTwoHomogeneousModes G d) := by
  let _inst : DirectSum.Decomposition G := hG.chooseDecomposition
  have hy : x ∈ ⨆ e, Submodule.span R (A.cTwoHomogeneousModes G e) := by
    rw [← Submodule.span_iUnion, ← A.cTwoSpan_eq_span_iUnion G hG]
    exact hx
  exact TauCeti.homogeneousComponent_mem_of_mem_iSup G (fun e : ℤ ↦ e)
    (fun e ↦ Submodule.span_le.2 (fun _ he ↦ A.cTwoHomogeneousModes_mem_grading G hweight he))
    (fun e he ↦ by subst e; exact le_rfl) hy

include hG hweight in
/-- The weight-d part of C₂ is spanned by its generators with homogeneous factors
of total product degree d. -/
theorem cTwoSpan_inf_grading_eq_span (d : ℤ) :
    C₂ ⊓ G d = Submodule.span R (cTwoHomogeneousModes A G d) := by
  let _inst : DirectSum.Decomposition G := hG.chooseDecomposition
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.2 fun x hx ↦ ?_)
  · have h := A.component_mem_span_cTwoHomogeneousModes G hG hweight (d := d) hx.1
    dsimp only at h
    rwa [TauCeti.homogeneousComponent_apply_of_mem G hx.2] at h
  · refine ⟨?_, A.cTwoHomogeneousModes_mem_grading G hweight hx⟩
    obtain ⟨p, q, a, b, _, _, _, rfl⟩ := (A.mem_cTwoHomogeneousModes_iff G).mp hx
    exact A.ncoeff_neg_two_field_apply_mem_cTwoSpan a b

include hweight in
/-- The actual C₂ subspace is homogeneous for the native grading. -/
theorem cTwoSpan_isHomogeneous :
    let _inst : DirectSum.Decomposition G := hG.chooseDecomposition
    DirectSum.SetLike.IsHomogeneous G C₂ := by
  let _inst : DirectSum.Decomposition G := hG.chooseDecomposition
  rw [A.cTwoSpan_eq_span_iUnion G hG]
  exact InternalGrading.isHomogeneous_span ⟨G, hG⟩ _ fun x hx ↦ by
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hx
    exact ⟨d, A.cTwoHomogeneousModes_mem_grading G hweight hd⟩

include hG hweight in
/-- Homogeneous C₂ representatives split grading degree by grading degree. -/
theorem grading_le_span_sup_cTwoSpan_inf (S : Set V)
    (homogeneous : ∀ x ∈ S, ∃ d, x ∈ G d)
    (spans : Submodule.span R S ⊔ C₂ = ⊤) (d : ℤ) :
    G d ≤ Submodule.span R S ⊔ (C₂ ⊓ G d) := by
  let _inst : DirectSum.Decomposition G := hG.chooseDecomposition
  let π := TauCeti.homogeneousComponent G d
  let P := Submodule.span R S
  have hP {x : V} (hx : x ∈ P) : π x ∈ P := by
    dsimp only [P] at hx ⊢
    simpa only [π, TauCeti.homogeneousComponent_apply] using
      InternalGrading.isHomogeneous_span ⟨G, hG⟩ S homogeneous d hx
  intro x hx
  have htop : x ∈ P ⊔ C₂ := by
    dsimp only [P]
    rw [spans]
    exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp htop
  refine Submodule.mem_sup.mpr ⟨π a, hP ha, π b,
    ⟨?_, TauCeti.homogeneousComponent_mem G d b⟩, ?_⟩
  · rw [show π b = (DirectSum.decompose G b d : V) from
      TauCeti.homogeneousComponent_apply G d b]
    exact A.cTwoSpan_isHomogeneous G hG hweight d hb
  · rw [← map_add, hab, show π x = x from
      TauCeti.homogeneousComponent_apply_of_mem G hx]

end TauCeti.FormalVertexAxioms

namespace TauCeti.FormalVertexAxioms

variable {R V : Type*} [Field R] [AddCommGroup V] [Module R V]
    (A : FormalVertexAxioms R V) (G : ℤ → Submodule R V) (hG : DirectSum.IsInternal G)

local notation "C₂" => A.cTwoSpan

include hG in
/-- Finite-dimensionality of the actual C₂ quotient supplies a basis represented by
homogeneous states. The finite set itself indexes the linearly independent quotient images. -/
theorem exists_finset_homogeneous_basis_cTwo [Module.Finite R (V ⧸ C₂)] :
    ∃ S : Finset V, (∀ x ∈ S, ∃ d, x ∈ G d) ∧
      LinearIndependent R (fun s : S ↦ (C₂).mkQ (s : V)) ∧
      Submodule.span R ((C₂).mkQ '' (S : Set V)) = ⊤ := by
  classical
  let H : Set V := {x | ∃ d, x ∈ G d}
  have hspan : Submodule.span R H = ⊤ := by
    rw [eq_top_iff, ← hG.submodule_iSup_eq_top]
    exact iSup_le fun d x hx ↦ Submodule.subset_span ⟨d, hx⟩
  have hq : Submodule.span R ((C₂).mkQ '' H) = ⊤ :=
    Submodule.span_image_mkQ_eq_top_iff.mpr (by rw [hspan, sup_top_eq])
  obtain ⟨B, hBH, _, hBspan, hBli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty R (C₂).mkQ) (Set.empty_subset H)
  have htop : Submodule.span R ((C₂).mkQ '' B) = ⊤ := by
    rw [eq_top_iff, ← hq]
    exact Submodule.span_le.2 hBspan
  let _inst := hBli.finite
  have hBfin : B.Finite := Set.toFinite B
  refine ⟨hBfin.toFinset, ?_, ?_, ?_⟩
  · intro x hx
    exact hBH (hBfin.mem_toFinset.mp hx)
  · exact hBli.mono (fun _ hx ↦ hBfin.mem_toFinset.mp hx)
  · simpa only [hBfin.coe_toFinset] using htop

end TauCeti.FormalVertexAxioms
