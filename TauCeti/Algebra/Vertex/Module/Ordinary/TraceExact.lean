/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Fedor K. Popov, Jin-Cheng Guu
-/
module
/- AI assistance: aided by Muse Spark, Codex, and Claude. -/

public import TauCeti.Algebra.Vertex.Module.Ordinary.WeightShift
import TauCeti.Algebra.DirectSum.HomogeneousExtend
import TauCeti.LinearAlgebra.Trace.Exact
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Zero-mode traces along ordinary weightwise exact sequences

The degree-zero mode of a state of integer degree `d` has index `d - 1`,
including negative degrees. Extending the restricted modes along the finite state
decomposition gives a state-linear endomorphism of each actual `L(0)`-weight space.
All-mode morphisms intertwine it. The trace theorem needs only a finite middle
weight block and the actual injective, surjective and exact restricted maps.
The landed ordinary-module results supply these maps from a short exact sequence.

The formal one-point coefficients use the shared central-charge shift. Analytic
evaluation requires actual summability; finite-dimensional blocks alone do not
provide it. An injective indexing of the occupied weights preserves the complete
evaluation, in particular for finitely many disjoint integer weight cosets.

Conventions follow M. Miyamoto, arXiv:math/0209101v1, printed p. 2 and pp. 5–6, §2.
The zero-mode and character construction is adapted from Fedor K. Popov and
Leonardo Rastelli's Lean_VOA project, maintained commit
`72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1`, `Character.lean` lines 97–175,
with the `OnePointFunctions.lean` and `TraceGrowthReduction.lean` consumers.
The original Apache-2.0 copyright notice is retained above.
-/

public section
noncomputable section
open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {V M N Q : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup Q] [Module ℂ Q] {A : VertexOperatorAlgebraAxioms ℂ V}
  (B : A.WeakModule M) {C : A.WeakModule N} {D : A.WeakModule Q}

/-- The degree-`d` zero mode restricted to an actual weight space. -/
private def homogeneousZeroMode (α : ℂ) (d : ℤ) :
    A.grading d →ₗ[ℂ] Module.End ℂ (B.weightSpace α) where
  toFun v := ((B.field (v : V))[[d - 1]]).restrict fun x hx ↦ by
    have h := B.ncoeff_field_apply_mem_weightSpace v.property (d - 1) hx
    simpa using h
  map_add' v w := by ext x; simp
  map_smul' c v := by ext x; simp

/-- The state-linear zero mode on an actual weight space. -/
def ordinaryWeightZeroMode (α : ℂ) : V →ₗ[ℂ] Module.End ℂ (B.weightSpace α) :=
  letI := A.isInternal_grading.chooseDecomposition
  DirectSum.homogeneousExtend A.grading (B.homogeneousZeroMode α)

/-- On a homogeneous state, the zero mode has index `d - 1` for every integer degree. -/
theorem ordinaryWeightZeroMode_apply_of_mem (α : ℂ) {d : ℤ} {v : V}
    (hv : v ∈ A.grading d) (x : B.weightSpace α) :
    (B.ordinaryWeightZeroMode α v x : M) = ((B.field v)[[d - 1]]) x := by
  let := A.isInternal_grading.chooseDecomposition
  rw [ordinaryWeightZeroMode, DirectSum.homogeneousExtend_of_mem A.grading _ hv]
  rfl

variable {B} in
/-- All-mode maps intertwine the zero modes on the actual weight spaces. -/
theorem Hom.weightSpaceMap_comp_ordinaryWeightZeroMode (f : Hom B C) (α : ℂ) (v : V) :
    f.weightSpaceMap α ∘ₗ B.ordinaryWeightZeroMode α v =
      C.ordinaryWeightZeroMode α v ∘ₗ f.weightSpaceMap α := by
  let h := A.isInternal_grading
  have all : ∀ x ∈ (⨆ d : ℤ, A.grading d), ∀ w : B.weightSpace α,
      f.weightSpaceMap α (B.ordinaryWeightZeroMode α x w) =
        C.ordinaryWeightZeroMode α x (f.weightSpaceMap α w) := by
    intro x hx
    refine Submodule.iSup_induction A.grading
      (motive := fun u ↦ ∀ w : B.weightSpace α,
        f.weightSpaceMap α (B.ordinaryWeightZeroMode α u w) =
          C.ordinaryWeightZeroMode α u (f.weightSpaceMap α w)) hx ?_ ?_ ?_
    · intro d u hu w
      apply Subtype.ext
      simpa only [Hom.coe_weightSpaceMap_apply, ordinaryWeightZeroMode_apply_of_mem _ α hu]
        using f.map_ncoeff_field_apply u (d - 1) w
    · intro w
      simp
    · intro u v hu hv w
      simp [hu w, hv w]
  exact LinearMap.ext (all v (by rw [h.submodule_iSup_eq_top]; trivial))

/-- The trace on an actual weight block, linear in the inserted state. -/
def ordinaryTraceCoefficient (α : ℂ) : V →ₗ[ℂ] ℂ :=
  (LinearMap.trace ℂ (B.weightSpace α)).comp (B.ordinaryWeightZeroMode α)

variable {B} in
/-- Arbitrary-insertion traces add along the actual weightwise short exact sequence. -/
theorem ordinaryTraceCoefficient_exact (f : Hom B C) (g : Hom C D) (α : ℂ)
    [FiniteDimensional ℂ (C.weightSpace α)]
    (hf : Function.Injective (f.weightSpaceMap α))
    (hg : Function.Surjective (g.weightSpaceMap α))
    (hfg : Function.Exact (f.weightSpaceMap α) (g.weightSpaceMap α)) (v : V) :
    C.ordinaryTraceCoefficient α v =
      B.ordinaryTraceCoefficient α v + D.ordinaryTraceCoefficient α v := by
  exact LinearMap.trace_eq_add_of_exact hf hg hfg
    (f.weightSpaceMap_comp_ordinaryWeightZeroMode α v).symm
    (g.weightSpaceMap_comp_ordinaryWeightZeroMode α v)

/-- The vacuum zero mode is the identity on the actual weight block. -/
theorem ordinaryWeightZeroMode_vacuum (α : ℂ) :
    B.ordinaryWeightZeroMode α A.vacuum = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [B.ordinaryWeightZeroMode_apply_of_mem α A.vacuum_mem_grading_zero]
  simp [B.ncoeff_field_vacuum]

/-- The vacuum's algebraic trace is the finrank of the actual weight block. -/
theorem ordinaryTraceCoefficient_vacuum (α : ℂ) :
    B.ordinaryTraceCoefficient α A.vacuum = Module.finrank ℂ (B.weightSpace α) := by
  classical
  simp only [ordinaryTraceCoefficient, LinearMap.comp_apply]
  rw [ordinaryWeightZeroMode_vacuum]
  by_cases h : FiniteDimensional ℂ (B.weightSpace α)
  · let := h
    exact LinearMap.trace_id ℂ (B.weightSpace α)
  · have hn : ¬∃ s : Finset (B.weightSpace α), Nonempty (Module.Basis s ℂ (B.weightSpace α)) := by
      rintro ⟨s, ⟨b⟩⟩
      exact h (Module.Finite.of_basis b)
    simp only [LinearMap.trace, hn, dite_false, LinearMap.zero_apply,
      Module.finrank_of_not_finite h, Nat.cast_zero]

/-- The state-linear coefficient at shifted exponent `e`, with actual weight `e + c/24`. -/
def ordinaryOnePointCoefficient (e : ℂ) : V →ₗ[ℂ] ℂ :=
  B.ordinaryTraceCoefficient (e + A.centralCharge / 24)

variable {B} in
/-- The complete formal one-point coefficient families add with the same shift. -/
theorem ordinaryOnePointCoefficient_exact (f : Hom B C) (g : Hom C D)
    [∀ α : ℂ, FiniteDimensional ℂ (C.weightSpace α)]
    (hf : ∀ α, Function.Injective (f.weightSpaceMap α))
    (hg : ∀ α, Function.Surjective (g.weightSpaceMap α))
    (hfg : ∀ α, Function.Exact (f.weightSpaceMap α) (g.weightSpaceMap α)) (v : V) :
    (fun e ↦ C.ordinaryOnePointCoefficient e v) =
      fun e ↦ B.ordinaryOnePointCoefficient e v + D.ordinaryOnePointCoefficient e v := by
  funext e
  exact ordinaryTraceCoefficient_exact f g _ (hf _) (hg _) (hfg _) v

/-- At the vacuum, the complete shifted coefficient function is the graded character. -/
theorem ordinaryOnePointCoefficient_vacuum :
    (fun e ↦ B.ordinaryOnePointCoefficient e A.vacuum) =
      fun e ↦ (Module.finrank ℂ (B.weightSpace (e + A.centralCharge / 24)) : ℂ) := by
  funext e
  exact B.ordinaryTraceCoefficient_vacuum _

variable {B} in
/-- A weight is absent from the middle block exactly when it is absent from both end blocks.
This uses exactness and not finite dimension or traces. -/
theorem weightSpace_eq_bot_iff_of_weightwise_exact (f : Hom B C) (g : Hom C D) (α : ℂ)
    (hf : Function.Injective (f.weightSpaceMap α))
    (hg : Function.Surjective (g.weightSpaceMap α))
    (hfg : Function.Exact (f.weightSpaceMap α) (g.weightSpaceMap α)) :
    C.weightSpace α = ⊥ ↔ B.weightSpace α = ⊥ ∧ D.weightSpace α = ⊥ := by
  constructor
  · intro hC
    have hCzero (y : C.weightSpace α) : y = 0 := by
      apply Subtype.ext
      simpa only [hC, Submodule.mem_bot, Submodule.coe_zero] using y.property
    constructor
    · apply eq_bot_iff.mpr
      intro x hx
      rw [Submodule.mem_bot]
      have hx0 : (⟨x, hx⟩ : B.weightSpace α) = 0 :=
        hf ((hCzero ((f.weightSpaceMap α) ⟨x, hx⟩)).trans (map_zero (f.weightSpaceMap α)).symm)
      exact congrArg Subtype.val hx0
    · apply eq_bot_iff.mpr
      intro z hz
      rw [Submodule.mem_bot]
      obtain ⟨y, hy⟩ := hg ⟨z, hz⟩
      exact congrArg Subtype.val
        (hy.symm.trans ((congrArg (g.weightSpaceMap α) (hCzero y)).trans (map_zero (g.weightSpaceMap α))))
  · rintro ⟨hB, hD⟩
    have hBzero (x : B.weightSpace α) : x = 0 := by
      apply Subtype.ext
      simpa only [hB, Submodule.mem_bot, Submodule.coe_zero] using x.property
    have hDzero (z : D.weightSpace α) : z = 0 := by
      apply Subtype.ext
      simpa only [hD, Submodule.mem_bot, Submodule.coe_zero] using z.property
    apply eq_bot_iff.mpr
    intro y hy
    rw [Submodule.mem_bot]
    obtain ⟨x, hx⟩ := (hfg ⟨y, hy⟩).mp (hDzero _)
    exact congrArg Subtype.val
      (hx.symm.trans ((congrArg (f.weightSpaceMap α) (hBzero x)).trans (map_zero (f.weightSpaceMap α))))

variable {B} in
/-- The middle occupied weight support is the union of the two end supports. -/
theorem occupiedWeightSupport_eq_union (f : Hom B C) (g : Hom C D)
    (hf : ∀ α, Function.Injective (f.weightSpaceMap α))
    (hg : ∀ α, Function.Surjective (g.weightSpaceMap α))
    (hfg : ∀ α, Function.Exact (f.weightSpaceMap α) (g.weightSpaceMap α)) :
    {α | C.weightSpace α ≠ ⊥} = {α | B.weightSpace α ≠ ⊥} ∪ {α | D.weightSpace α ≠ ⊥} := by
  classical
  ext α
  change C.weightSpace α ≠ ⊥ ↔ B.weightSpace α ≠ ⊥ ∨ D.weightSpace α ≠ ⊥
  exact (not_congr (weightSpace_eq_bot_iff_of_weightwise_exact f g α
    (hf α) (hg α) (hfg α))).trans not_and_or

/-- The normalized analytic summand at the actual weight, with the original exponential. -/
def ordinaryOnePointTerm (v : V) (τ α : ℂ) : ℂ :=
  B.ordinaryTraceCoefficient α v *
    Complex.exp (2 * Real.pi * Complex.I * τ * (α - A.centralCharge / 24))

/-- Unoccupied weights contribute zero for every inserted state. -/
theorem ordinaryOnePointTerm_eq_zero_of_weightSpace_eq_bot (v : V) (τ α : ℂ)
    (hα : B.weightSpace α = ⊥) : B.ordinaryOnePointTerm v τ α = 0 := by
  have : Subsingleton (B.weightSpace α) := by rw [hα]; infer_instance
  have hz : B.ordinaryWeightZeroMode α v = 0 := Subsingleton.elim _ _
  simp [ordinaryOnePointTerm, ordinaryTraceCoefficient, hz]

variable {B} in
/-- Genuine sums of normalized one-point terms add on any shared weight indexing. -/
theorem ordinaryOnePoint_hasSum_exact {ι : Type*} (f : Hom B C) (g : Hom C D)
    (weight : ι → ℂ) [∀ i, FiniteDimensional ℂ (C.weightSpace (weight i))]
    (hf : ∀ i, Function.Injective (f.weightSpaceMap (weight i)))
    (hg : ∀ i, Function.Surjective (g.weightSpaceMap (weight i)))
    (hfg : ∀ i, Function.Exact (f.weightSpaceMap (weight i)) (g.weightSpaceMap (weight i)))
    (v : V) (τ : ℂ) {sB sD : ℂ}
    (hsB : HasSum (fun i ↦ B.ordinaryOnePointTerm v τ (weight i)) sB)
    (hsD : HasSum (fun i ↦ D.ordinaryOnePointTerm v τ (weight i)) sD) :
    HasSum (fun i ↦ C.ordinaryOnePointTerm v τ (weight i)) (sB + sD) := by
  have hpoint i : C.ordinaryOnePointTerm v τ (weight i) =
      B.ordinaryOnePointTerm v τ (weight i) + D.ordinaryOnePointTerm v τ (weight i) := by
    simp only [ordinaryOnePointTerm,
      ordinaryTraceCoefficient_exact f g (weight i) (hf i) (hg i) (hfg i) v, add_mul]
  simpa only [hpoint] using hsB.add hsD

/-- An injective indexing covering the occupied weights preserves the complete evaluation.
The range may contain unoccupied weights, and the index type may be empty. -/
theorem ordinaryOnePoint_hasSum_of_weight_injective {ι : Type*}
    (weight : ι → ℂ) (hw : Function.Injective weight)
    (hcover : ∀ α, B.weightSpace α ≠ ⊥ → α ∈ Set.range weight)
    (v : V) (τ : ℂ) {s : ℂ}
    (hs : HasSum (fun i ↦ B.ordinaryOnePointTerm v τ (weight i)) s) :
    HasSum (B.ordinaryOnePointTerm v τ) s := by
  apply (hw.hasSum_iff (f := B.ordinaryOnePointTerm v τ) ?_).mp
    (show HasSum (B.ordinaryOnePointTerm v τ ∘ weight) s from hs)
  intro α hα
  apply B.ordinaryOnePointTerm_eq_zero_of_weightSpace_eq_bot v τ α
  by_contra hne
  exact hα (hcover α hne)

end TauCeti.FormalVertexAxioms.WeakModule
