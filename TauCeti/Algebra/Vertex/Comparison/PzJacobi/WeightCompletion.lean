/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Module.Ordinary.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.DirectSum.Module

/-! The algebraic weight completion of HLZ I, Definition 2.18.
The actual weight spaces are the maximal generalized eigenspaces of the native zero mode. -/

public section

noncomputable section

open scoped DirectSum
open TauCeti.FormalVertexAxioms.WeakModule

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}

variable (B : A.WeakModule M)

/-- The actual generalized eigenspace of the native conformal zero mode. -/
abbrev Weight (c : ℂ) := (B.L 0).maxGenEigenspace c

/-- Algebraic completion is the full product of the genuine weights. -/
abbrev Completion := ∀ c : ℂ, Weight B c

/-- Projection to the indicated generalized eigenspace. -/
abbrev projection (c : ℂ) : Completion B →ₗ[ℂ] Weight B c := LinearMap.proj c

variable {B} {C : A.WeakModule N} {D : A.WeakModule P}

/-- Restrict an all-mode linear map to the indicated actual maximal generalized eigenspace. -/
def weightMap (f : Hom B C) (c : ℂ) : Weight B c →ₗ[ℂ] Weight C c :=
  f.toLinearMap.restrict (f.mapsTo_genEigenspace_L_zero c ⊤)

@[simp] theorem weightMap_coe (f : Hom B C) (c : ℂ) (x : Weight B c) :
    ((weightMap f c x : Weight C c) : N) = f (x : M) := by
  unfold weightMap
  rfl

/-- The induced map on the actual algebraic completion. -/
def completionMap (f : Hom B C) : Completion B →ₗ[ℂ] Completion C :=
  LinearMap.pi fun c ↦ (weightMap f c).comp (projection B c)

@[simp] theorem completionMap_apply (f : Hom B C) (q : Completion B) (c : ℂ) :
    completionMap f q c = weightMap f c (q c) := by
  unfold completionMap
  rfl

/-- The weight projection commutes with the completion map. -/
theorem projection_completionMap (f : Hom B C) (c : ℂ) :
    (projection C c).comp (completionMap f) = (weightMap f c).comp (projection B c) :=
  LinearMap.ext fun q ↦ completionMap_apply f q c

/-- Identity acts pointwise as identity. -/
theorem completionMap_id : completionMap (Hom.id B) = LinearMap.id := by
  ext q c
  simp

/-- Composition acts pointwise on the same actual weights. -/
theorem completionMap_comp (g : Hom C D) (f : Hom B C) :
    completionMap (g.comp f) = (completionMap g).comp (completionMap f) := by
  ext q c
  simp [Hom.comp_apply]

section Sum

variable [DecidableEq ℂ]

/-- Recombine the finite internal weight decomposition of the module. -/
def weightSumEquiv (hB : DirectSum.IsInternal (Weight B)) :
    (⨁ c : ℂ, Weight B c) ≃ₗ[ℂ] M :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap (Weight B)) hB

/-- Embed the actual module into its completion through its finite decomposition. -/
def toCompletion (hB : DirectSum.IsInternal (Weight B)) : M →ₗ[ℂ] Completion B :=
  (LinearMap.pi fun c ↦ DirectSum.component ℂ ℂ (fun c ↦ Weight B c) c).comp
    (weightSumEquiv hB).symm.toLinearMap

theorem toCompletion_apply (hB : DirectSum.IsInternal (Weight B)) (x : M) (c : ℂ) :
    toCompletion hB x c = (weightSumEquiv hB).symm x c := by
  unfold toCompletion
  rfl

/-- The original module embeds injectively into the product. -/
theorem toCompletion_injective (hB : DirectSum.IsInternal (Weight B)) :
    Function.Injective (toCompletion hB) := by
  intro x y h
  apply (weightSumEquiv hB).symm.injective
  ext c
  exact congrArg Subtype.val (congrFun h c)

/-- An actual homogeneous vector decomposes as its single summand. -/
theorem weightSumEquiv_symm_weight (hB : DirectSum.IsInternal (Weight B))
    (c : ℂ) (x : Weight B c) : (weightSumEquiv hB).symm (x : M) = DFinsupp.single c x := by
  apply (weightSumEquiv hB).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (DirectSum.coeLinearMap_lof (Weight B) c x).symm

/-- On a homogeneous vector, the original module embedding is a single product coordinate. -/
theorem toCompletion_weight (hB : DirectSum.IsInternal (Weight B)) (c : ℂ) (x : Weight B c) :
    toCompletion hB (x : M) = Pi.single c x := by
  funext b
  rw [toCompletion_apply, weightSumEquiv_symm_weight]
  rfl

/-- Completion sends the canonical embedded module map to the original all-mode map. -/
theorem completionMap_toCompletion (f : Hom B C)
    (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C)) (x : M) :
    completionMap f (toCompletion hB x) = toCompletion hC (f x) := by
  have hx : x ∈ ⨆ c, Weight B c := by rw [hB.submodule_iSup_eq_top]; trivial
  induction hx using Submodule.iSup_induction' with
  | mem c x hx =>
    let u : Weight B c := ⟨x, hx⟩
    change completionMap f (toCompletion hB (u : M)) =
      toCompletion hC (weightMap f c u : N)
    rw [toCompletion_weight hB c u, toCompletion_weight hC c (weightMap f c u)]
    funext b
    by_cases h : b = c
    · subst b
      simp
    · simp [Pi.single_eq_of_ne h]
  | zero => simp
  | add x y _ _ ihx ihy => simp [ihx, ihy]

end Sum

end TauCeti.VertexOperator.WeightCompletion
