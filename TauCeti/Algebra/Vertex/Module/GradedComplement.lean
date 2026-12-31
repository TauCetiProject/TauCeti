/-
Copyright (c) 2026 Leonardo Rastelli and Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Vertex.Module.Projection
public import TauCeti.Algebra.Vertex.Module.Quotient
public import TauCeti.Algebra.Vertex.FieldDegree
public import TauCeti.Algebra.Module.GradedModule.Diagonal
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Level-graded complements of native weak modules

Take the block-diagonal part of the projection onto a graded stable
submodule along a genuine all-mode stable complement. The sum uses the finitely
many levels supporting each input vector. Homogeneous integer modes
translate the level indices injectively, so this diagonal remains all-mode
equivariant. It preserves every level, lands in the original submodule and fixes
that submodule. Its actual kernel is the required graded all-mode complement.

The argument follows Popov and Rastelli, `AdmissibleGradedComplement.lean` at
jcguu95/Lean_VOA revision 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1,
with their Apache-2.0 and source Claude disclosure retained. Tau Ceti integration
by Jin-Cheng Guu, aided by Muse Spark and Codex. The combined source contribution
was aided by Muse Spark, Codex, and Claude; Claude is credited for the source.

Dong–Li–Mason, q-alg/9509005v1, Definition 3.3, printed p. 9 supplies the
admissible grading and signed mode shift. Their q-alg/9612010v1, Theorems
4.10–4.11, printed pp. 20–21 concern the independent higher Zhu comparison.
No ordinary weight decomposition, positivity or higher Zhu premise is used here.
-/

public section

noncomputable section

open scoped DirectSum VertexOperator

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup M] [Module R M] {A : FormalVertexAxioms R V}

section GradedWeakModule

variable (B : A.WeakModule M) (states : ℤ → Submodule R V)
  (hstates : ⨆ w, states w = ⊤) (levels : ℤ → Submodule R M)
  [DirectSum.Decomposition levels]

/-- The degree-zero homogeneous part of an endomorphism is a weak-module morphism
when the state pieces span and their modes have the prescribed signed weights. -/
def Hom.levelDiagonal
    (shift : ∀ w a, a ∈ states w → VertexOperator.HasWeight levels w (B.field a))
    (f : Hom B B) : Hom B B where
  toLinearMap := (InternalGrading.ofDecomposition levels).homogeneousPart
    (InternalGrading.ofDecomposition levels) f.toLinearMap 0
  map_ncoeff_field_apply' a n x := by
    let G := InternalGrading.ofDecomposition levels
    let d := G.homogeneousPart G f.toLinearMap 0
    -- The mode `a ↦ (B.field a)[[n]] y` at `y`, as a linear map in the state `a`.
    let e (y : M) : V →ₗ[R] M :=
      LinearMap.applyₗ y ∘ₗ LinearMap.proj n ∘ₗ VertexOperator.ncoeff ∘ₗ B.field
    have key : d ∘ₗ e x = e (d x) := by
      refine Submodule.hom_ext_of_iSup_eq_top hstates fun w a ha ↦ ?_
      have hmode : LinearMap.IsHomogeneous ((B.field a)[[n]]) G.piece G.piece
          (w - n - 1) := by
        simpa only [G, InternalGrading.ofDecomposition_piece] using
          (shift w a ha).isHomogeneous n
      simpa only [d, e, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, LinearMap.proj_apply,
        VertexOperator.ncoeff_apply, Module.End.smul_def] using
        G.homogeneousPart_apply_smul G f.toLinearMap 0 (w - n - 1) ((B.field a)[[n]])
          (fun y ↦ f.map_ncoeff_field_apply a n y)
          (fun _ _ hy ↦ by simpa only [Module.End.smul_def] using hmode.map_mem hy)
          (fun _ _ hy ↦ by simpa only [Module.End.smul_def] using hmode.map_mem hy) x
    simpa only [d, e, LinearMap.toFun_eq_coe, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
      LinearMap.proj_apply, VertexOperator.ncoeff_apply] using LinearMap.congr_fun key a

/-- The bundled diagonal uses the canonical degree-zero homogeneous part. -/
@[simp]
theorem Hom.toLinearMap_levelDiagonal
    (shift : ∀ w a, a ∈ states w → VertexOperator.HasWeight levels w (B.field a))
    (f : Hom B B) :
    (Hom.levelDiagonal B states hstates levels shift f).toLinearMap =
      (InternalGrading.ofDecomposition levels).homogeneousPart
        (InternalGrading.ofDecomposition levels) f.toLinearMap 0 := (rfl)

/-- The function underlying the all-mode diagonal morphism. -/
@[simp]
theorem Hom.coe_levelDiagonal
    (shift : ∀ w a, a ∈ states w → VertexOperator.HasWeight levels w (B.field a))
    (f : Hom B B) :
    ⇑(Hom.levelDiagonal B states hstates levels shift f) =
      (InternalGrading.ofDecomposition levels).homogeneousPart
        (InternalGrading.ofDecomposition levels) f.toLinearMap 0 := by
  rw [← Hom.coe_toLinearMap, Hom.toLinearMap_levelDiagonal]

/-- A graded stable submodule with an all-mode stable complement has an all-mode
stable, homogeneous complementary kernel on the same carrier and decomposition. -/
theorem ker_levelDiagonal_projection
    (shift : ∀ w a, a ∈ states w → VertexOperator.HasWeight levels w (B.field a))
    {P Q : Submodule R M} (hP : B.IsStable P) (hQ : B.IsStable Q) (hPQ : IsCompl P Q)
    (hgraded : DirectSum.SetLike.IsHomogeneous levels P) :
    B.IsStable (LinearMap.ker (Hom.levelDiagonal B states hstates levels shift
      (Hom.projection B hP hQ hPQ)).toLinearMap) ∧
    DirectSum.SetLike.IsHomogeneous levels (LinearMap.ker (Hom.levelDiagonal B states hstates
      levels shift (Hom.projection B hP hQ hPQ)).toLinearMap) ∧
    IsCompl P (LinearMap.ker (Hom.levelDiagonal B states hstates levels shift
      (Hom.projection B hP hQ hPQ)).toLinearMap) := by
  let G := InternalGrading.ofDecomposition levels
  let F := Hom.projection B hP hQ hPQ
  let d := Hom.levelDiagonal B states hstates levels shift F
  have hgradedG : DirectSum.SetLike.IsHomogeneous G.piece P :=
    (InternalGrading.isHomogeneous_ofDecomposition_piece_iff levels P).mpr hgraded
  have hd : LinearMap.IsHomogeneous d.toLinearMap G.piece G.piece 0 :=
    G.isHomogeneous_homogeneousPart G F.toLinearMap 0
  have dmem (x : M) : d x ∈ P := by
    rw [Hom.coe_levelDiagonal, G.homogeneousPart_zero_eq_diagonal]
    apply G.diagonal_mem F.toLinearMap _ hgradedG x
    intro y
    rw [Hom.toLinearMap_projection]
    exact Submodule.projection_apply_mem hPQ y
  have dleft (x : M) (hx : x ∈ P) : d x = x := by
    rw [Hom.coe_levelDiagonal, G.homogeneousPart_zero_eq_diagonal]
    apply G.diagonal_eq_self_of_mem F.toLinearMap _ hgradedG hx
    intro y hy
    rw [Hom.toLinearMap_projection]
    exact Submodule.projection_apply_of_mem_left hPQ hy
  refine ⟨d.isStable_ker,
    (InternalGrading.isHomogeneous_ofDecomposition_piece_iff levels _).mp hd.isHomogeneous_ker, ?_⟩
  exact (show LinearMap.IsProj P d.toLinearMap from ⟨dmem, dleft⟩).isCompl

include hstates in
/-- The weak-complement predicate implies the graded-complement predicate for
each actual grading whose signed mode shifts are homogeneous. -/
theorem levelGraded_complemented_of_complemented
    (shift : ∀ w a, a ∈ states w → VertexOperator.HasWeight levels w (B.field a))
    (h : ∀ P : Submodule R M, B.IsStable P →
      ∃ Q : Submodule R M, B.IsStable Q ∧ IsCompl P Q)
    (P : Submodule R M) (hP : B.IsStable P) (hgrade : DirectSum.SetLike.IsHomogeneous levels P) :
    ∃ T : Submodule R M, B.IsStable T ∧ DirectSum.SetLike.IsHomogeneous levels T ∧ IsCompl P T := by
  obtain ⟨Q, hQ, hPQ⟩ := h P hP
  exact ⟨_, ker_levelDiagonal_projection B states hstates levels shift hP hQ hPQ hgrade⟩

end GradedWeakModule

end TauCeti.FormalVertexAxioms.WeakModule
