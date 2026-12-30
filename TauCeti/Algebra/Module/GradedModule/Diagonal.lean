/-
Copyright (c) 2026 Leonardo Rastelli and Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Module.GradedModule.HomogeneousPart
public import TauCeti.Algebra.DirectSum.Internal

/-!
# Diagonal extraction for arbitrary internal decompositions

The diagonal retains the output component with the same index as each input
component. Each input has finite support; the operator need not have finitely
many nonzero blocks. The indices need only decidable equality. For additive
degrees this is the existing degree-zero homogeneous part.
-/

public section

noncomputable section

open scoped DirectSum

namespace TauCeti.InternalGrading

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [DecidableEq ι]
  (G : InternalGrading R M ι)

/-- The block-diagonal part of a linear endomorphism, summed over the finitely
many components supporting each input. No additive structure on the indices is needed. -/
def diagonal (f : M →ₗ[R] M) : M →ₗ[R] M :=
  DirectSum.toModule R ι M (fun k ↦
    (G.piece k).subtype ∘ₗ DirectSum.component R ι (fun i ↦ G.piece i) k ∘ₗ
      (DirectSum.decomposeLinearEquiv G.piece).toLinearMap ∘ₗ f ∘ₗ (G.piece k).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv G.piece).toLinearMap

/-- On a homogeneous input the diagonal selects the matching output component. -/
theorem diagonal_apply_of_mem (f : M →ₗ[R] M) {k : ι} {x : M} (hx : x ∈ G.piece k) :
    G.diagonal f x = (DirectSum.decompose G.piece (f x) k : M) := by
  simp only [diagonal, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply]
  rw [DirectSum.decompose_of_mem G.piece hx, ← DirectSum.lof_eq_of (R := R), DirectSum.toModule_lof]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply,
    LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
    ← DirectSum.apply_eq_component]

/-- Evaluation on a homogeneous subtype is the diagonal's simplifier normal form. -/
@[simp]
theorem diagonal_apply (f : M →ₗ[R] M) {k : ι} (x : G.piece k) :
    G.diagonal f x = (DirectSum.decompose G.piece (f x) k : M) :=
  G.diagonal_apply_of_mem f x.property

/-- Diagonal extraction commutes with every component projection. -/
theorem diagonal_map_decompose (f : M →ₗ[R] M) (k : ι) (x : M) :
    G.diagonal f (DirectSum.decompose G.piece x k) =
      (DirectSum.decompose G.piece (G.diagonal f x) k : M) := by
  apply DirectSum.map_decompose_shift G.piece G.piece (G.diagonal f).toAddMonoidHom
    id Function.injective_id
  intro j y hy
  simp only [LinearMap.toAddMonoidHom_coe, id_eq]
  rw [G.diagonal_apply_of_mem f hy]
  exact (DirectSum.decompose G.piece (f y) j).property

/-- A map into a homogeneous submodule has its diagonal in that submodule. -/
theorem diagonal_mem (f : M →ₗ[R] M) {P : Submodule R M}
    (hf : ∀ x, f x ∈ P) (hP : DirectSum.SetLike.IsHomogeneous G.piece P) (x : M) :
    G.diagonal f x ∈ P := by
  induction x using DirectSum.Decomposition.inductionOn G.piece with
  | zero => simp
  | @homogeneous k x => rw [G.diagonal_apply]; exact hP k (hf x)
  | add x y hx hy => rw [map_add]; exact P.add_mem hx hy

/-- The diagonal of a map fixing a homogeneous submodule fixes that entire submodule. -/
theorem diagonal_eq_self_of_mem (f : M →ₗ[R] M) {P : Submodule R M}
    (hf : ∀ x ∈ P, f x = x) (hP : DirectSum.SetLike.IsHomogeneous G.piece P)
    {x : M} (hx : x ∈ P) : G.diagonal f x = x := by
  apply (DirectSum.decompose G.piece).injective
  ext k
  rw [← G.diagonal_map_decompose, G.diagonal_apply,
    hf _ (hP k hx), DirectSum.decompose_of_mem_same G.piece
      (DirectSum.decompose G.piece x k).property]

/-- For additive degrees, the arbitrary-index diagonal is the canonical degree-zero part. -/
theorem homogeneousPart_zero_eq_diagonal [AddCancelCommMonoid ι] (f : M →ₗ[R] M) :
    G.homogeneousPart G f 0 = G.diagonal f := by
  refine G.linearMap_ext fun k x hx ↦ ?_
  rw [G.homogeneousPart_apply_of_mem G f 0 hx, G.diagonal_apply_of_mem f hx, add_zero]

end TauCeti.InternalGrading
