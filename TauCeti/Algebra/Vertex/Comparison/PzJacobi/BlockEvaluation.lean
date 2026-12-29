/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Comparison.PzJacobi.WeightCompletion
public import Mathlib.Analysis.Complex.Exponential
import TauCeti.LinearAlgebra.Submodule.EqOn

/-! Finite completed evaluation at a specified logarithm, following HLZ III (4.15)
and the maintained Popov–Rastelli Lean_VOA LogTensorPzPointEvaluation (Apache-2.0). -/

public section

noncomputable section

open scoped DirectSum
open TauCeti.FormalVertexAxioms.WeakModule

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P X : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P] [AddCommGroup X] [Module ℂ X]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}

variable [DecidableEq ℂ]

/-- Extend bilinear blocks along the genuine finite internal decompositions of both inputs. -/
def fromWeightBlocks (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
    (F : ∀ a b : ℂ, Weight B a →ₗ[ℂ] Weight C b →ₗ[ℂ] X) : M →ₗ[ℂ] N →ₗ[ℂ] X :=
  ((DFinsupp.lsum ℂ fun a ↦
    (DFinsupp.lsum ℂ (M := fun b ↦ Weight C b) (N := X)).toLinearMap ∘ₗ
      LinearMap.pi (F a)) ∘ₗ (weightSumEquiv hB).symm.toLinearMap).compl₂
    (weightSumEquiv hC).symm.toLinearMap

/-- A pure input weight inserts exactly its own block, with no choice of weights. -/
theorem fromWeightBlocks_weight (hB : DirectSum.IsInternal (Weight B))
    (hC : DirectSum.IsInternal (Weight C))
    (F : ∀ a b : ℂ, Weight B a →ₗ[ℂ] Weight C b →ₗ[ℂ] X)
    (a b : ℂ) (x : Weight B a) (y : Weight C b) :
    fromWeightBlocks hB hC F (x : M) (y : N) = F a b x y := by
  simp only [fromWeightBlocks, LinearMap.compl₂_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, weightSumEquiv_symm_weight, DFinsupp.lsum_single, LinearMap.pi_apply]

/-- Finite log polynomials on each input and output generalized-weight triple. -/
abbrev Blocks (B : A.WeakModule M) (C : A.WeakModule N) (D : A.WeakModule P) :=
  ∀ a b c : ℂ, ℕ →₀ (Weight B a →ₗ[ℂ] Weight C b →ₗ[ℂ] Weight D c)

/-- The specified logarithm evaluates a block, including the complex-power factor. -/
def evaluateWeightBlock (F : Blocks B C D) (ℓ a b c : ℂ) :
    Weight B a →ₗ[ℂ] Weight C b →ₗ[ℂ] Weight D c :=
  Complex.exp (ℓ * (c - a - b)) • (F a b c).sum fun k u ↦ ℓ ^ k • u

omit [DecidableEq ℂ] in
/-- A cutoff containing the actual polynomial support gives the exact evaluation. -/
theorem evaluateWeightBlock_eq_sum (F : Blocks B C D) (ℓ a b c : ℂ)
    (K : ℕ) (hK : ∀ k, K ≤ k → F a b c k = 0) :
    evaluateWeightBlock F ℓ a b c =
      Complex.exp (ℓ * (c - a - b)) • ∑ k ∈ Finset.range K, ℓ ^ k • F a b c k := by
  rw [evaluateWeightBlock, Finsupp.sum_of_support_subset _ (s := Finset.range K) ?_ _ (by simp)]
  intro k hk
  exact Finset.mem_range.mpr (lt_of_not_ge fun h ↦ Finsupp.mem_support_iff.mp hk (hK k h))

omit [DecidableEq ℂ] in
/-- At the zero logarithm, evaluation is exactly the zeroth log coefficient. -/
theorem evaluateWeightBlock_zero (F : Blocks B C D) (a b c : ℂ) :
    evaluateWeightBlock F 0 a b c = F a b c 0 := by
  classical
  let K := (F a b c).support.sup id + 1
  have hK (k : ℕ) (hk : K ≤ k) : F a b c k = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro h
    have h' : k ≤ (F a b c).support.sup id := Finset.le_sup (f := id) h
    omega
  rw [evaluateWeightBlock_eq_sum F 0 a b c K hK]
  simp only [zero_mul, Complex.exp_zero, one_smul]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · intro h
    exact (h (Finset.mem_range.mpr (by dsimp [K]; omega))).elim

/-- Chosen-log evaluation naturally takes values in the full weight product. -/
def evaluateCompleted (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
    (F : Blocks B C D) (ℓ : ℂ) : M →ₗ[ℂ] N →ₗ[ℂ] Completion D :=
  fromWeightBlocks hB hC fun a b ↦ LinearMap.mk₂ ℂ
    (fun x y c ↦ evaluateWeightBlock F ℓ a b c x y)
    (fun x x' y ↦ by funext c; simp)
    (fun s x y ↦ by funext c; simp)
    (fun x y y' ↦ by funext c; simp)
    (fun s x y ↦ by funext c; simp)

/-- On homogeneous inputs, the projection is precisely the actual finite branch evaluation. -/
theorem evaluateCompleted_weight (hB : DirectSum.IsInternal (Weight B))
    (hC : DirectSum.IsInternal (Weight C)) (F : Blocks B C D) (ℓ a b c : ℂ)
    (x : Weight B a) (y : Weight C b) :
    evaluateCompleted hB hC F ℓ (x : M) (y : N) c = evaluateWeightBlock F ℓ a b c x y := by
  rw [evaluateCompleted, fromWeightBlocks_weight]
  rfl

/-- A supplied completed bilinear family has the prescribed logarithmic coefficient blocks when
each projection on homogeneous inputs is their finite branch evaluation. -/
def IsPointEvaluation (I : M →ₗ[ℂ] N →ₗ[ℂ] Completion D) (F : Blocks B C D) (ℓ : ℂ) : Prop :=
  ∀ a b c (x : Weight B a) (y : Weight C b),
    I (x : M) (y : N) c = evaluateWeightBlock F ℓ a b c x y

/-- The projection formula uniquely determines the supplied completed bilinear family. -/
theorem eq_evaluateCompleted_of_isPointEvaluation
    (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
    (I : M →ₗ[ℂ] N →ₗ[ℂ] Completion D) (F : Blocks B C D) (ℓ : ℂ)
    (hI : IsPointEvaluation I F ℓ) : I = evaluateCompleted hB hC F ℓ := by
  apply Submodule.hom_ext_of_iSup_eq_top hB.submodule_iSup_eq_top
  intro a x hx
  apply Submodule.hom_ext_of_iSup_eq_top hC.submodule_iSup_eq_top
  intro b y hy
  let x' : Weight B a := ⟨x, hx⟩
  let y' : Weight C b := ⟨y, hy⟩
  funext c
  exact (hI a b c x' y').trans (evaluateCompleted_weight hB hC F ℓ a b c x' y').symm

/-- The canonical finite block evaluation satisfies its own projection formula. -/
theorem isPointEvaluation_evaluateCompleted
    (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
    (F : Blocks B C D) (ℓ : ℂ) : IsPointEvaluation (evaluateCompleted hB hC F ℓ) F ℓ :=
  evaluateCompleted_weight hB hC F ℓ

section Natural

variable {M' N' P' : Type*} [AddCommGroup M'] [Module ℂ M']
  [AddCommGroup N'] [Module ℂ N'] [AddCommGroup P'] [Module ℂ P']
  {B' : A.WeakModule M'} {C' : A.WeakModule N'} {D' : A.WeakModule P'}

omit [DecidableEq ℂ] in
/-- Genuine all-mode maps commute with the finite block evaluations whenever they commute with
the original log coefficients. The same branch is used on each side. -/
theorem evaluateWeightBlock_natural (F : Blocks B C D) (G : Blocks B' C' D')
    (f : Hom B' B) (g : Hom C' C) (h : Hom D D')
    (a b c ℓ : ℂ) (x : Weight B' a) (y : Weight C' b)
    (hn : ∀ k, G a b c k x y = weightMap h c (F a b c k (weightMap f a x) (weightMap g b y))) :
    evaluateWeightBlock G ℓ a b c x y =
      weightMap h c (evaluateWeightBlock F ℓ a b c (weightMap f a x) (weightMap g b y)) := by
  classical
  let K := ((F a b c).support ∪ (G a b c).support).sup id + 1
  have hK (k : ℕ) (hk : K ≤ k) : k ∉ (F a b c).support ∪ (G a b c).support := by
    intro hm
    have h' : k ≤ ((F a b c).support ∪ (G a b c).support).sup id := Finset.le_sup (f := id) hm
    omega
  rw [evaluateWeightBlock_eq_sum F ℓ a b c K (fun k hk ↦
        Finsupp.notMem_support_iff.mp fun hm ↦ hK k hk (Finset.mem_union_left _ hm)),
      evaluateWeightBlock_eq_sum G ℓ a b c K (fun k hk ↦
        Finsupp.notMem_support_iff.mp fun hm ↦ hK k hk (Finset.mem_union_right _ hm))]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, hn]

/-- The completed bilinear evaluation is natural for native all-mode maps in all three slots. -/
theorem evaluateCompleted_natural
    (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
    (hB' : DirectSum.IsInternal (Weight B')) (hC' : DirectSum.IsInternal (Weight C'))
    (F : Blocks B C D) (G : Blocks B' C' D') (f : Hom B' B) (g : Hom C' C) (h : Hom D D')
    (hn : ∀ a b c k (x : Weight B' a) (y : Weight C' b),
      G a b c k x y = weightMap h c (F a b c k (weightMap f a x) (weightMap g b y)))
    (ℓ : ℂ) (x : M') (y : N') :
    evaluateCompleted hB' hC' G ℓ x y =
      completionMap h (evaluateCompleted hB hC F ℓ (f x) (g y)) := by
  have hx : x ∈ ⨆ a, Weight B' a := by rw [hB'.submodule_iSup_eq_top]; trivial
  have hy : y ∈ ⨆ b, Weight C' b := by rw [hC'.submodule_iSup_eq_top]; trivial
  induction hx using Submodule.iSup_induction' with
  | mem a x hx =>
    induction hy using Submodule.iSup_induction' with
    | mem b y hy =>
      let x' : Weight B' a := ⟨x, hx⟩
      let y' : Weight C' b := ⟨y, hy⟩
      funext c
      have hf : f x = (weightMap f a x' : M) := by simp [x']
      have hg : g y = (weightMap g b y' : N) := by simp [y']
      rw [hf, hg]
      change evaluateCompleted hB' hC' G ℓ (x' : M') (y' : N') c =
        completionMap h (evaluateCompleted hB hC F ℓ
          (weightMap f a x' : M) (weightMap g b y' : N)) c
      rw [evaluateCompleted_weight, completionMap_apply, evaluateCompleted_weight]
      exact evaluateWeightBlock_natural F G f g h a b c ℓ x' y' (fun k ↦ hn a b c k x' y')
    | zero => simp
    | add y z _ _ ihy ihz => simp [map_add, ihy, ihz]
  | zero => simp
  | add x z _ _ ihx ihz => simp [map_add, ihx, ihz]

end Natural

end TauCeti.VertexOperator.WeightCompletion
