/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import TauCeti.Analysis.CStarAlgebra.FiniteDimensional.Classification
public import TauCeti.Analysis.CStarAlgebra.Matrix.Trace.Basic
public import TauCeti.Analysis.CStarAlgebra.State.Tracial
import Mathlib.Analysis.Convex.Combination
import TauCeti.Algebra.Star.Pi
import TauCeti.Analysis.CStarAlgebra.State.AmenableTrace.Basic
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Pi

/-!
# Tracial states of finite-dimensional C⋆-algebras

Let `A` be a C⋆-algebra with an isomorphism `e` to a direct sum `⨁ i, M_{m i}(ℂ)` of matrix
algebras with nonempty blocks. By
`TauCeti.CStarAlgebra.exists_nonempty_starAlgEquiv_pi_cstarMatrix` every finite-dimensional
C⋆-algebra has one. The tracial states of `A` are exactly the convex combinations of the normalized
traces of the blocks.

## Main declarations

* `TauCeti.CStarAlgebra.map_eq_sum_normalizedTrace_smul`: a linear map `φ` on `A` with
  `φ (a * b) = φ (b * a)` satisfies `φ a = ∑ i, tr (e a i) • φ (z i)`, with `z i` the unit of the
  block `i`.
* `TauCeti.CStarAlgebra.isTracialState_iff_exists_weights`: a positive functional is a
  tracial state if and only if it is `a ↦ ∑ i, w i * tr (e a i)` for nonnegative weights `w` with
  sum `1`. The weights are unique, `TauCeti.CStarAlgebra.existsUnique_weights`.
* `TauCeti.CStarAlgebra.blockTrace e i`: the normalized trace of the block `i`, a tracial state of
  `A`.
* `TauCeti.CStarAlgebra.tracialStates_eq_convexHull_range_blockTrace`: the tracial state space of
  `A` is the convex hull of the normalized traces of the blocks.
* `CStarMatrix.map_eq_normalizedTrace_smul` and `CStarMatrix.tracialStates_eq_singleton`: the case
  of one block, where the normalized trace is the only tracial state.
-/

public section

open CStarMatrix Module
open scoped ComplexOrder

namespace TauCeti.CStarAlgebra

variable {A : Type*} {ι : Type*} [Fintype ι] {m : ι → Type*} [∀ i, Fintype (m i)]

section Algebraic

variable [NonUnitalNonAssocSemiring A] [Star A] [Module ℂ A]
  (e : A ≃⋆ₐ[ℂ] ∀ i, CStarMatrix (m i) (m i) ℂ)

/-- A linear map `φ` on a direct sum of matrix algebras with `φ (a * b) = φ (b * a)` is determined
by its values at the units of the blocks: `φ a` is the sum over the blocks of these values,
multiplied by the normalized traces of the blocks of `a`. -/
theorem map_eq_sum_normalizedTrace_smul [DecidableEq ι] [∀ i, DecidableEq (m i)] {E : Type*}
    [AddCommGroup E] [Module ℂ E] (φ : A →ₗ[ℂ] E) (hφ : ∀ a b, φ (a * b) = φ (b * a)) (a : A) :
    φ a = ∑ i, normalizedTrace (e a i) • φ (e.symm (Pi.single i 1)) := by
  -- Linear functionals separate the points of `E`, so it is enough to treat `f ∘ φ`.
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro f
  -- In the linearity proofs, `congr` compares entries: `ofMatrix` does not change them.
  let ψ : (∀ i, Matrix (m i) (m i) ℂ) →ₗ[ℂ] ℂ :=
    { toFun x := f (φ (e.symm fun i ↦ ofMatrix (x i)))
      map_add' x y := by
        rw [← map_add f, ← map_add φ, ← map_add e.symm]
        congr
      map_smul' r x := by
        rw [RingHom.id_apply, ← map_smul f, ← map_smul φ, ← map_smul e.symm]
        congr }
  obtain ⟨c, -, hc⟩ := ψ.exists_apply_eq_sum_mul_trace_of_map_mul_comm fun x y ↦ by
    have hm (x y : ∀ i, Matrix (m i) (m i) ℂ) : (fun i ↦ ofMatrix ((x * y) i)) =
        (fun i ↦ ofMatrix (x i)) * fun i ↦ ofMatrix (y i) := by
      ext i : 1
      simp [ofMatrix_eq_ofMatrixStarAlgEquiv]
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, hm, map_mul e.symm, hφ]
  have h (x : ∀ i, CStarMatrix (m i) (m i) ℂ) :
      f (φ (e.symm x)) = ∑ i, c i * (ofMatrix.symm (x i)).trace := by
    simpa [ψ] using hc fun i ↦ ofMatrix.symm (x i)
  -- The coefficient of the block `i` is given by the value at the unit of this block.
  have h1 (i : ι) : f (φ (e.symm (Pi.single i 1))) = c i * Fintype.card (m i) := by
    rw [h, Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp
  have ha := h (e a)
  rw [e.symm_apply_apply] at ha
  simp only [map_sub, map_sum, map_smul, smul_eq_mul, ha, h1, normalizedTrace_apply, sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain _ | _ := isEmpty_or_nonempty (m i)
  · simp [Matrix.trace]
  · field_simp

end Algebraic

variable [NonUnitalCStarAlgebra A] (e : A ≃⋆ₐ[ℂ] ∀ i, CStarMatrix (m i) (m i) ℂ)
  [PartialOrder A] [∀ i, Nonempty (m i)]

/-- The norm of a nonnegative combination of the normalized traces of the blocks is the sum of its
weights. -/
private theorem norm_eq_sum_of_forall_eq {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {τ : A →P[ℂ] ℂ}
    (hτ : ∀ a, τ a = ∑ i, (w i : ℂ) * normalizedTrace (e a i)) :
    ‖(τ : A →L[ℂ] ℂ)‖ = ∑ i, w i := by
  classical
  have hsum : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ ↦ hw i
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hsum fun a ↦ ?_) ?_
  · calc ‖τ a‖ ≤ ∑ i, ‖(w i : ℂ) * normalizedTrace (e a i)‖ := by
          rw [hτ]
          exact norm_sum_le _ _
      _ ≤ ∑ i, w i * ‖a‖ := by
          gcongr with i
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i)]
          gcongr
          · exact hw i
          calc ‖normalizedTrace (e a i)‖ ≤ 1 * ‖e a i‖ :=
                ContinuousLinearMap.le_of_opNorm_le _ (opNorm_normalizedTrace_le (m i)) _
            _ ≤ ‖e a‖ := by simpa using norm_le_pi_norm (e a) i
            _ = ‖a‖ := NonUnitalStarAlgHom.norm_map e (EquivLike.injective e) a
      _ = (∑ i, w i) * ‖a‖ := (Finset.sum_mul ..).symm
  · have hu : ‖e.symm 1‖ ≤ 1 := by
      rw [NonUnitalStarAlgHom.norm_map e.symm (EquivLike.injective e.symm),
        pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun i ↦ CStarRing.norm_one.le
    have hτu : τ (e.symm 1) = ((∑ i, w i : ℝ) : ℂ) := by
      rw [hτ, e.apply_symm_apply]
      simp
    calc ∑ i, w i = ‖(τ : A →L[ℂ] ℂ) (e.symm 1)‖ := by
          rw [PositiveContinuousLinearMap.coe_toContinuousLinearMap, hτu, Complex.norm_real,
            Real.norm_of_nonneg hsum]
      _ ≤ _ := (τ : A →L[ℂ] ℂ).unit_le_opNorm _ hu

variable [StarOrderedRing A]

/-- **Tracial states of a direct sum of matrix algebras.** A positive functional is a tracial state
if and only if it is a convex combination of the normalized traces of the blocks. -/
theorem isTracialState_iff_exists_weights {τ : A →P[ℂ] ℂ} :
    τ.IsTracialState ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        ∀ a, τ a = ∑ i, (w i : ℂ) * normalizedTrace (e a i) := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨w, hw, hsum, hτ⟩ ↦ PositiveContinuousLinearMap.isTracialState_iff.2
    ⟨(norm_eq_sum_of_forall_eq e hw hτ).trans hsum, fun a b ↦ ?_⟩⟩
  · have hz (i : ι) : 0 ≤ τ (e.symm (Pi.single i 1)) := by
      refine map_nonneg τ ?_
      have : e.symm (Pi.single i 1) = star (e.symm (Pi.single i 1)) * e.symm (Pi.single i 1) := by
        rw [← map_star e.symm, ← map_mul e.symm, ← Pi.single_star, ← Pi.single_mul, star_one,
          one_mul]
      rw [this]
      exact star_mul_self_nonneg _
    have hτ (a : A) : τ a =
        ∑ i, ((τ (e.symm (Pi.single i 1))).re : ℂ) * normalizedTrace (e a i) := by
      refine (map_eq_sum_normalizedTrace_smul e (τ : A →L[ℂ] ℂ).toLinearMap
        h.map_mul_comm a).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [smul_eq_mul, mul_comm]
      exact congrArg (· * _) (Complex.eq_re_of_ofReal_le (hz i))
    have hw (i : ι) : 0 ≤ (τ (e.symm (Pi.single i 1))).re := (Complex.nonneg_iff.1 (hz i)).1
    exact ⟨_, hw, (norm_eq_sum_of_forall_eq e hw hτ).symm.trans h.norm_eq_one, hτ⟩
  · simp [hτ, normalizedTrace_mul_comm]

/-- The combination of the normalized traces of the blocks with coefficients `w` takes the value
`w i` at the unit of the block `i`. -/
private theorem sum_mul_normalizedTrace_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] [∀ i, Nonempty (m i)]
    (w : ι → ℂ) (i : ι) :
    ∑ j, w j * normalizedTrace ((Pi.single i 1 : ∀ j, CStarMatrix (m j) (m j) ℂ) j) = w i := by
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp

/-- The weights of a tracial state on a direct sum of matrix algebras are unique. -/
theorem existsUnique_weights {τ : A →P[ℂ] ℂ} (h : τ.IsTracialState) :
    ∃! w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ a, τ a = ∑ i, (w i : ℂ) * normalizedTrace (e a i) := by
  classical
  obtain ⟨w, hw, hsum, hτ⟩ := (isTracialState_iff_exists_weights e).1 h
  refine ⟨w, ⟨hw, hsum, hτ⟩, fun w' ⟨_, _, hτ'⟩ ↦ funext fun i ↦ ?_⟩
  have := (hτ' _).symm.trans (hτ (e.symm (Pi.single i 1)))
  rw [e.apply_symm_apply, sum_mul_normalizedTrace_single (fun j ↦ (w' j : ℂ)),
    sum_mul_normalizedTrace_single (fun j ↦ (w j : ℂ))] at this
  exact_mod_cast this

include e in
omit [Fintype ι] [∀ i, Nonempty (m i)] [PartialOrder A] [StarOrderedRing A] in
private theorem surjective_eval (i : ι) :
    Function.Surjective ((Pi.evalNonUnitalStarAlgHom ℂ (fun i ↦ CStarMatrix (m i) (m i) ℂ) i).comp
      (.ofClass e)) :=
  (Function.surjective_eval i).comp (EquivLike.surjective e)

/-- The normalized trace of the block `i` of a direct sum of matrix algebras, as a positive
functional. -/
noncomputable def blockTrace (i : ι) : A →P[ℂ] ℂ :=
  normalizedTrace.comp (.ofClass
    ((Pi.evalNonUnitalStarAlgHom ℂ (fun i ↦ CStarMatrix (m i) (m i) ℂ) i).comp
      (.ofClass e)))

omit [Fintype ι] [∀ i, Nonempty (m i)] in
/-- The value of `TauCeti.CStarAlgebra.blockTrace e i` is the normalized trace of the block `i`. -/
@[simp]
theorem blockTrace_apply (i : ι) (a : A) : blockTrace e i a = normalizedTrace (e a i) := by
  simp [blockTrace]

omit [Fintype ι] in
/-- The normalized trace of a block is a tracial state. -/
theorem isTracialState_blockTrace (i : ι) : (blockTrace e i).IsTracialState :=
  isTracialState_normalizedTrace.comp_of_surjective _ (surjective_eval e i)

omit [Fintype ι] in
/-- **The tracial state space of a direct sum of matrix algebras** is the convex hull of the
normalized traces of the blocks. -/
theorem tracialStates_eq_convexHull_range_blockTrace [Finite ι] :
    tracialStates A = convexHull ℝ (Set.range fun i ↦
      StrongDual.toWeakDual (blockTrace e i : A →L[ℂ] ℂ)) := by
  have := Fintype.ofFinite ι
  refine subset_antisymm (fun φ hφ ↦ ?_) (convexHull_min ?_ convex_tracialStates)
  · obtain ⟨τ, hτ, rfl⟩ := mem_tracialStates_iff_exists_isTracialState.1 hφ
    obtain ⟨w, hw, hsum, h⟩ := (isTracialState_iff_exists_weights e).1 hτ
    have : StrongDual.toWeakDual (τ : A →L[ℂ] ℂ) =
        ∑ i, w i • StrongDual.toWeakDual (blockTrace e i : A →L[ℂ] ℂ) := by
      have hτ' : (τ : A →L[ℂ] ℂ) = ∑ i, (w i : ℂ) • (blockTrace e i : A →L[ℂ] ℂ) := by
        ext a
        simp [h a]
      simp only [hτ', map_sum, map_smul, WeakDual.real_smul_eq_coe_smul]
      simp
    rw [this]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw i) hsum
      fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact toWeakDual_mem_tracialStates_iff.2 (isTracialState_blockTrace e i)

end TauCeti.CStarAlgebra

namespace CStarMatrix

variable {n : Type*} [Fintype n]

/-- **Uniqueness of the trace.** A linear map `φ` on a matrix algebra with `φ (a * b) = φ (b * a)`
is the normalized trace, multiplied by `φ 1`. -/
theorem map_eq_normalizedTrace_smul [DecidableEq n] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] E) (hφ : ∀ a b, φ (a * b) = φ (b * a)) (a : CStarMatrix n n ℂ) :
    φ a = normalizedTrace a • φ 1 := by
  have h := TauCeti.CStarAlgebra.map_eq_sum_normalizedTrace_smul
    (StarAlgEquiv.funUnique ℂ Unit (CStarMatrix n n ℂ)).symm φ hφ a
  simpa using h

/-- The normalized trace is the only tracial state of a matrix algebra. -/
theorem tracialStates_eq_singleton [Nonempty n] :
    TauCeti.tracialStates (CStarMatrix n n ℂ) =
      {StrongDual.toWeakDual
        ((normalizedTrace : CStarMatrix n n ℂ →P[ℂ] ℂ) : CStarMatrix n n ℂ →L[ℂ] ℂ)} := by
  classical
  refine Set.eq_singleton_iff_unique_mem.2
    ⟨TauCeti.toWeakDual_mem_tracialStates_iff.2 isTracialState_normalizedTrace, fun φ hφ ↦ ?_⟩
  obtain ⟨τ, hτ, rfl⟩ := TauCeti.mem_tracialStates_iff_exists_isTracialState.1 hφ
  refine DFunLike.ext _ _ fun a ↦ ?_
  refine (map_eq_normalizedTrace_smul (τ : CStarMatrix n n ℂ →L[ℂ] ℂ).toLinearMap
    hτ.map_mul_comm a).trans ?_
  have h1 : τ 1 = 1 := (PositiveContinuousLinearMap.isTracialState_iff_map_one.1 hτ).1
  simp [h1]

end CStarMatrix
