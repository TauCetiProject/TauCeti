/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Basic
public import TauCeti.Algebra.Module.GradedModule.Dual.Basic
import TauCeti.Algebra.DirectSum.Action
import TauCeti.LinearAlgebra.Dual.RightAction

/-!
# The restricted graded dual over an opposite coefficient algebra

Only finite sums of homogeneous linear functionals are used. The module being dualized
may have infinitely many nonzero pieces. The coefficient pieces only need to span their
algebra and can overlap.

The degree-`i` piece pairs with degree `-i` of the original module. A graded map
from the second algebra to the opposite of the first gives the action by precomposition.
As in `TauCeti.GradedModuleCat.TwistedDual`, the ambient action comes from
`TauCeti.linearMapOpAction`. We restrict it to the homogeneous direct sum.
The finite-support carrier, grading and scalar-stability argument follow
`TauCeti.Algebra.Category.GradedModuleCat.Coinduced` and its source, Wentao Li's
`TauCeti.Algebra.Module.GradedModule.Product`.

Adapted from the unpublished `RestrictedDual.lean` by The Tau Ceti contributors
(Git tree `573d8309e28d3a0ca0d0391df45a313c71f59df3`).
-/

public noncomputable section

open TauCeti TauCeti.GradedModuleCat MulOpposite
universe u v
variable {k : Type u} {A B : Type*} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
    (e : B →ₐ[k] Aᵐᵒᵖ) (he : ∀ i (b : B), b ∈ ℬ i → (e b).unop ∈ 𝒜 i)
    (hℬ : ⨆ i, ℬ i = ⊤)
    (M : GradedModuleCat.{v} 𝒜)

namespace TauCeti.GradedModuleCat

/-- The finite sums of homogeneous ground-linear functionals on a graded module. -/
abbrev restrictedDualCarrier := LinearMap.range (DirectSum.coeLinearMap (M.grading.homPiece k))

variable {M} in
/-- A single homogeneous functional belongs to the restricted dual. -/
theorem mem_restrictedDualCarrier_of_homogeneous {p : ℤ} {f : Module.Dual k M}
    (h : f ∈ M.grading.homPiece k p) : f ∈ restrictedDualCarrier M :=
  (DirectSum.range_coeLinearMap (A := M.grading.homPiece k) ▸ le_iSup _ p) h

private def dualGrading : InternalGrading k (restrictedDualCarrier M) ℤ :=
  InternalGrading.ofRangeCoe _ (M.grading.coeLinearMap_homPiece_injective k)

end TauCeti.GradedModuleCat

namespace AlgHom

include he in
private theorem linearMapOpAction_mem_homPiece {j i : ℤ} {b : B} (hb : b ∈ ℬ j)
    {f : Module.Dual k M} (hf : f ∈ M.grading.homPiece k i) :
    linearMapOpAction k M k (e b) f ∈ M.grading.homPiece k (j + i) := by
  let T := DistribSMul.toLinearMap k M (e b).unop
  have hT : T.IsHomogeneous M.grading.piece M.grading.piece j := by
    refine LinearMap.isHomogeneous_def.mpr fun l m hm ↦ ?_
    simpa only [T, DistribSMul.toLinearMap_apply, vadd_eq_add, add_comm j] using
      SetLike.GradedSMul.smul_mem (he j b hb) hm
  have heq : linearMapOpAction k M k (e b) f = f.comp T :=
    LinearMap.ext fun m ↦ by simp [T]
  rw [heq]
  exact hT.comp_mem_homPiece hf

@[instance_reducible] private def dualModule : Module B (restrictedDualCarrier M) := by
  let ρ := (linearMapOpAction k M k).comp e.toRingHom
  letI : Module B (Module.Dual k M) := Module.compHom _ ρ
  let D : Submodule B (Module.Dual k M) :=
    { toAddSubmonoid := (restrictedDualCarrier M).toAddSubmonoid
      smul_mem' b f hf := ρ.toAddMonoidHom.apply_mem_range_coeLinearMap
        (ℬ := ℬ) (P := M.grading.homPiece k)
        (fun hb hf ↦ linearMapOpAction_mem_homPiece e he M hb hf)
        (by rw [DirectSum.range_coeLinearMap, hℬ]; exact Submodule.mem_top) hf }
  exact D.module

/-- The algebra acts on restricted duals by precomposing with its opposite action. -/
def restrictedDual : GradedModuleCat.{max u v} ℬ := by
  letI := dualModule e he hℬ M
  letI : IsScalarTower k B (restrictedDualCarrier M) := IsScalarTower.of_algebraMap_smul fun c f =>
    Subtype.ext <| LinearMap.ext fun m => by
      refine (linearMapOpAction_apply_apply k M k (e (algebraMap k B c)) f.val m).trans ?_
      simp [IsScalarTower.algebraMap_smul, Submodule.coe_smul]
  exact {
    carrier := restrictedDualCarrier M
    grading := dualGrading M
    gradedSMul := ⟨fun {j i} b f hb hf => by
      rw [dualGrading, InternalGrading.mem_ofRangeCoe_piece_iff] at hf ⊢
      exact linearMapOpAction_mem_homPiece e he M hb hf⟩ }

/-- Realize the underlying module as the submodule of finite sums of homogeneous forms. -/
def restrictedDualRealize : restrictedDual e he hℬ M ≃ₗ[k] restrictedDualCarrier M :=
  LinearEquiv.refl _ _

/-- Evaluation forgets the finite degree support of the functional. -/
def restrictedDualEval : restrictedDual e he hℬ M →ₗ[k] Module.Dual k M :=
  (restrictedDualCarrier M).subtype

@[simp] theorem restrictedDualRealize_apply (f : restrictedDual e he hℬ M) :
    (restrictedDualRealize e he hℬ M f).val = restrictedDualEval e he hℬ M f := by
  rfl

/-- Realizing a finite sum as a restricted form preserves its evaluations. -/
@[simp] theorem restrictedDualEval_realize_symm (f : restrictedDualCarrier M) :
    restrictedDualEval e he hℬ M ((restrictedDualRealize e he hℬ M).symm f) = f.val := by
  rw [← restrictedDualRealize_apply, LinearEquiv.apply_symm_apply]

/-- Evaluation lands in the space of finitely supported homogeneous forms. -/
theorem restrictedDualEval_mem (f : restrictedDual e he hℬ M) :
    restrictedDualEval e he hℬ M f ∈ restrictedDualCarrier M := by
  rw [← restrictedDualRealize_apply]
  exact (restrictedDualRealize e he hℬ M f).prop

/-- Two restricted forms agree if their underlying linear maps agree. -/
theorem restrictedDualEval_injective : Function.Injective (restrictedDualEval e he hℬ M) :=
  Subtype.val_injective

/-- Coefficients act on the argument through the anti-homomorphism. -/
@[simp] theorem restrictedDualEval_smul (b : B) (f : restrictedDual e he hℬ M) (m : M) :
    restrictedDualEval e he hℬ M (b • f) m = restrictedDualEval e he hℬ M f ((e b).unop • m) :=
  linearMapOpAction_apply_apply k M k (e b) (restrictedDualEval e he hℬ M f) m

/-- A homogeneous restricted form in degree i vanishes away from original degree -i. -/
@[simp] theorem mem_restrictedDual_piece_iff (i : ℤ) (f : restrictedDual e he hℬ M) :
    f ∈ (restrictedDual e he hℬ M).grading.piece i ↔
      ∀ j (m : M), m ∈ M.grading.piece j → j ≠ -i → restrictedDualEval e he hℬ M f m = 0 :=
  (InternalGrading.mem_ofRangeCoe_piece_iff _ _ _ _).trans (M.grading.mem_homPiece_iff k i _)

variable {M e he hℬ} in
/-- Restricted forms are determined by evaluation on all elements. -/
@[ext] theorem restrictedDual_ext {f g : restrictedDual e he hℬ M}
    (h : ∀ x, restrictedDualEval e he hℬ M f x = restrictedDualEval e he hℬ M g x) : f = g :=
  restrictedDualEval_injective e he hℬ M (LinearMap.ext h)

end AlgHom
