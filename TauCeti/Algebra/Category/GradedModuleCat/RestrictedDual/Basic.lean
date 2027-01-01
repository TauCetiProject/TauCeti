/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Basic
public import TauCeti.Algebra.Module.GradedModule.Dual.Basic
import TauCeti.LinearAlgebra.Dual.RightAction

/-!
# The restricted graded dual over an opposite coefficient algebra

Only finite sums of homogeneous linear functionals are used. The module being dualized
may have infinitely many nonzero pieces.

The degree-`i` piece pairs with degree `-i` of the original module. A graded map
from the second algebra to the opposite of the first gives the action by precomposition.
As in `TauCeti.GradedModuleCat.TwistedDual`, the ambient action comes from
`TauCeti.linearMapOpAction`. Here we restrict it to the homogeneous direct sum.

Adapted from the unpublished `RestrictedDual.lean` by The Tau Ceti contributors
(Git tree `573d8309e28d3a0ca0d0391df45a313c71f59df3`).
-/

public noncomputable section

namespace TauCeti.GradedModuleCat

open MulOpposite
universe u v
variable {k : Type u} {A B : Type*} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [DirectSum.Decomposition ℬ]
    (e : B →ₐ[k] Aᵐᵒᵖ) (he : ∀ i (b : B), b ∈ ℬ i → (e b).unop ∈ 𝒜 i)
    (M : GradedModuleCat.{v} 𝒜)

/-- The finite sums of homogeneous ground-linear functionals on a graded module. -/
abbrev restrictedDualCarrier := LinearMap.range (DirectSum.coeLinearMap (M.grading.homPiece k))

variable {M} in
/-- A single homogeneous functional belongs to the restricted dual. -/
theorem mem_restrictedDualCarrier_of_homogeneous {p : ℤ} {f : Module.Dual k M}
    (h : f ∈ M.grading.homPiece k p) : f ∈ restrictedDualCarrier M :=
  (DirectSum.range_coeLinearMap (A := M.grading.homPiece k) ▸ le_iSup _ p) h

private def dualAction (f : Module.Dual k M) : B →ₗ[k] Module.Dual k M where
  toFun b := {
    toFun m := f ((e b).unop • m)
    map_add' _ _ := by simp [smul_add]
    map_smul' c m := by rw [smul_comm, map_smul]; rfl }
  map_add' a b := by ext; simp [add_smul]
  map_smul' c b := by ext; simp [smul_assoc]

include he in
omit [DirectSum.Decomposition ℬ] in
private theorem dualAction_piece {j i : ℤ} {b : B} (hb : b ∈ ℬ j) {f : Module.Dual k M}
    (hf : f ∈ M.grading.homPiece k i) : dualAction e M f b ∈ M.grading.homPiece k (j + i) := by
  rw [InternalGrading.mem_homPiece_iff] at hf ⊢
  intro l m hm hl
  exact hf (j + l) _ (SetLike.GradedSMul.smul_mem (he j b hb) hm) (by omega)

include he in
private theorem dualAction_mem (b : B) {f : Module.Dual k M} (hf : f ∈ restrictedDualCarrier M) :
    dualAction e M f b ∈ restrictedDualCarrier M := by
  classical
  obtain ⟨x, rfl⟩ := hf
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero]; exact (restrictedDualCarrier M).zero_mem
  | add x y hx hy =>
    rw [map_add]
    exact (restrictedDualCarrier M).add_mem hx hy
  | of i f =>
    rw [DirectSum.coeLinearMap_of, ← DirectSum.sum_support_decompose ℬ b, map_sum]
    apply (restrictedDualCarrier M).sum_mem
    intro j _
    exact mem_restrictedDualCarrier_of_homogeneous
      (dualAction_piece e he M (DirectSum.decompose ℬ b j).prop f.prop)

@[instance_reducible] private def dualModule : Module B (restrictedDualCarrier M) := by
  letI : Module B (Module.Dual k M) :=
    Module.compHom _ ((linearMapOpAction k M k).comp e.toRingHom)
  letI : SMul B (restrictedDualCarrier M) :=
    ⟨fun b f => ⟨dualAction e M f.val b, dualAction_mem e he M b f.prop⟩⟩
  exact Function.Injective.module B (restrictedDualCarrier M).subtype.toAddMonoidHom
    Subtype.val_injective fun b f => LinearMap.ext fun m =>
      (linearMapOpAction_apply_apply k M k (e b) f.val m).symm

private def dualGrading : InternalGrading k (restrictedDualCarrier M) ℤ :=
  InternalGrading.ofRangeCoe _ (M.grading.coeLinearMap_homPiece_injective k)

/-- The algebra acts on restricted duals by precomposing with its opposite action. -/
def restrictedDual : GradedModuleCat.{max u v} ℬ := by
  letI := dualModule e he M
  letI : IsScalarTower k B (restrictedDualCarrier M) := IsScalarTower.of_algebraMap_smul fun c f =>
    Subtype.ext <| LinearMap.ext fun m => by
      -- Expose the action induced by the algebra map in the tower law.
      change f.val ((e (algebraMap k B c)).unop • m) = c • f.val m
      rw [e.commutes]
      change f.val (algebraMap k A c • m) = _
      rw [IsScalarTower.algebraMap_smul, map_smul]
  exact {
    carrier := restrictedDualCarrier M
    grading := dualGrading M
    gradedSMul := ⟨fun {j i} b f hb hf => by
      rw [dualGrading, InternalGrading.mem_ofRangeCoe_piece_iff] at hf ⊢
      exact dualAction_piece e he M hb hf⟩ }

/-- Realize the underlying module as the submodule of finite sums of homogeneous forms. -/
def restrictedDualRealize : restrictedDual e he M ≃ₗ[k] restrictedDualCarrier M :=
  LinearEquiv.refl _ _

/-- Evaluation forgets the finite degree support of the functional. -/
def restrictedDualEval : restrictedDual e he M →ₗ[k] Module.Dual k M :=
  (restrictedDualCarrier M).subtype

@[simp] theorem restrictedDualRealize_apply (f : restrictedDual e he M) :
    (restrictedDualRealize e he M f).val = restrictedDualEval e he M f := by
  rfl

/-- Evaluation lands in the space of finitely supported homogeneous forms. -/
theorem restrictedDualEval_mem (f : restrictedDual e he M) :
    restrictedDualEval e he M f ∈ restrictedDualCarrier M := by
  rw [← restrictedDualRealize_apply]
  exact (restrictedDualRealize e he M f).prop

/-- Two restricted forms agree if their underlying linear maps agree. -/
theorem restrictedDualEval_injective : Function.Injective (restrictedDualEval e he M) :=
  Subtype.val_injective

/-- Coefficients act on the argument through the anti-homomorphism. -/
@[simp] theorem restrictedDualEval_smul (b : B) (f : restrictedDual e he M) (m : M) :
    restrictedDualEval e he M (b • f) m = restrictedDualEval e he M f ((e b).unop • m) := by
  rfl

/-- A homogeneous restricted form in degree i vanishes away from original degree -i. -/
theorem mem_restrictedDual_piece_iff (i : ℤ) (f : restrictedDual e he M) :
    f ∈ (restrictedDual e he M).grading.piece i ↔
      ∀ j (m : M), m ∈ M.grading.piece j → j ≠ -i → restrictedDualEval e he M f m = 0 :=
  (InternalGrading.mem_ofRangeCoe_piece_iff _ _ _ _).trans (M.grading.mem_homPiece_iff k i _)

variable {M e he} in
/-- Restricted forms are determined by evaluation on all elements. -/
@[ext] theorem restrictedDual_ext {f g : restrictedDual e he M}
    (h : ∀ x, restrictedDualEval e he M f x = restrictedDualEval e he M g x) : f = g :=
  restrictedDualEval_injective e he M (LinearMap.ext h)

variable {M}

/-- Realize a finite sum of homogeneous scalar forms as a dual vector. -/
def restrictedDualLift (f : Module.Dual k M) (hf : f ∈ restrictedDualCarrier M) :
    restrictedDual e he M := (restrictedDualRealize e he M).symm ⟨f, hf⟩

@[simp] theorem restrictedDualEval_lift (f : Module.Dual k M) (hf : f ∈ restrictedDualCarrier M) :
    restrictedDualEval e he M (restrictedDualLift e he f hf) = f := by
  rw [← restrictedDualRealize_apply, restrictedDualLift, LinearEquiv.apply_symm_apply]

end TauCeti.GradedModuleCat
