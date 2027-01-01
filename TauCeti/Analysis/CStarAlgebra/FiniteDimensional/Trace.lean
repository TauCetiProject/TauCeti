/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import TauCeti.Analysis.CStarAlgebra.Matrix.Trace.Basic
public import TauCeti.Analysis.CStarAlgebra.State.Tracial
import Mathlib.Algebra.Order.Star.Pi
import Mathlib.Analysis.Convex.Combination
import TauCeti.Analysis.CStarAlgebra.Matrix.Trace.Unique
import TauCeti.Analysis.CStarAlgebra.State.AmenableTrace.Basic
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Tracial states of finite-dimensional C⋆-algebras

Let `A` be a C⋆-algebra with an isomorphism `e` to a direct sum `⨁ i, M_{m i}(ℂ)` of matrix
algebras with nonempty blocks. By
`TauCeti.CStarAlgebra.exists_nonempty_starAlgEquiv_pi_cstarMatrix` every finite-dimensional
C⋆-algebra has one. The tracial states of `A` are exactly the convex combinations of the normalized
traces of the blocks.

## Main declarations

* `StarAlgEquiv.isTracialState_iff_exists_eq_sum_mul_normalizedTrace`: a positive functional is a
  tracial state if and only if it is `a ↦ ∑ i, w i * tr (e a i)` for nonnegative weights `w` with
  sum `1`. The weights are unique,
  `StarAlgEquiv.existsUnique_eq_sum_mul_normalizedTrace_of_isTracialState`.
* `StarAlgEquiv.normalizedBlockTrace e i`: the normalized trace of the block `i`, a tracial state
  of `A`.
* `StarAlgEquiv.tracialStates_eq_convexHull_range_normalizedBlockTrace`: the tracial state space of
  `A` is the convex hull of the normalized traces of the blocks.
* `CStarMatrix.tracialStates_eq_singleton`: the case of one block, where the normalized trace is the
  only tracial state.

The formula for `τ` holds for every linear map `φ` with `φ (a * b) = φ (b * a)`; see
`StarAlgEquiv.map_eq_sum_normalizedTrace_smul` in
`TauCeti.Analysis.CStarAlgebra.Matrix.Trace.Unique`.
-/

public section

open CStarMatrix Module TauCeti
open scoped ComplexOrder

namespace StarAlgEquiv

variable {A : Type*} {ι : Type*} [Fintype ι] {m : ι → Type*} [∀ i, Fintype (m i)]

variable [NonUnitalCStarAlgebra A] (e : A ≃⋆ₐ[ℂ] ∀ i, CStarMatrix (m i) (m i) ℂ)
  [PartialOrder A] [StarOrderedRing A] [∀ i, Nonempty (m i)]

/-- **Tracial states of a direct sum of matrix algebras.** A positive functional is a tracial state
if and only if it is a convex combination of the normalized traces of the blocks. -/
theorem isTracialState_iff_exists_eq_sum_mul_normalizedTrace {τ : A →P[ℂ] ℂ} :
    τ.IsTracialState ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        ∀ a, τ a = ∑ i, (w i : ℂ) * normalizedTrace (e a i) := by
  classical
  -- On the unital algebra of blocks, the norm condition is `τ (e.symm 1) = 1`.
  rw [← PositiveContinuousLinearMap.isTracialState_comp_iff_of_surjective e.symm
    (EquivLike.surjective e.symm), PositiveContinuousLinearMap.isTracialState_iff_map_one]
  simp only [PositiveContinuousLinearMap.comp_apply]
  have h1 {w : ι → ℝ} (hτ : ∀ a, τ a = ∑ i, (w i : ℂ) * normalizedTrace (e a i)) :
      τ (e.symm 1) = 1 ↔ ∑ i, w i = 1 := by
    rw [hτ, e.apply_symm_apply]
    simp only [Pi.one_apply, normalizedTrace_one, mul_one]
    exact_mod_cast Iff.rfl
  refine ⟨fun ⟨hone, hcomm⟩ ↦ ?_, fun ⟨w, _, hsum, hτ⟩ ↦ ⟨(h1 hτ).2 hsum, fun x y ↦ ?_⟩⟩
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
        (fun a b ↦ by simpa using hcomm (e a) (e b)) a).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [smul_eq_mul, mul_comm]
      exact congrArg (· * _) (Complex.eq_re_of_ofReal_le (hz i))
    exact ⟨_, fun i ↦ (Complex.nonneg_iff.1 (hz i)).1, (h1 hτ).1 hone, hτ⟩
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
theorem existsUnique_eq_sum_mul_normalizedTrace_of_isTracialState {τ : A →P[ℂ] ℂ}
    (h : τ.IsTracialState) :
    ∃! w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ a, τ a = ∑ i, (w i : ℂ) * normalizedTrace (e a i) := by
  classical
  obtain ⟨w, hw, hsum, hτ⟩ := e.isTracialState_iff_exists_eq_sum_mul_normalizedTrace.1 h
  refine ⟨w, ⟨hw, hsum, hτ⟩, fun w' ⟨_, _, hτ'⟩ ↦ funext fun i ↦ ?_⟩
  have := (hτ' _).symm.trans (hτ (e.symm (Pi.single i 1)))
  rw [e.apply_symm_apply, sum_mul_normalizedTrace_single (fun j ↦ (w' j : ℂ)),
    sum_mul_normalizedTrace_single (fun j ↦ (w j : ℂ))] at this
  exact_mod_cast this

include e in
omit [Fintype ι] [∀ i, Nonempty (m i)] [PartialOrder A] [StarOrderedRing A] in
private theorem surjective_eval (i : ι) :
    Function.Surjective ((Pi.evalNonUnitalStarAlgHom ℂ (fun i ↦ CStarMatrix (m i) (m i) ℂ) i).comp
      (.ofClass e)) := by
  classical
  exact fun b ↦ ⟨e.symm (Pi.single i b), by simp⟩

/-- The normalized trace of the block `i` of a direct sum of matrix algebras, as a positive
functional. -/
noncomputable def normalizedBlockTrace (i : ι) : A →P[ℂ] ℂ :=
  normalizedTrace.comp (.ofClass
    ((Pi.evalNonUnitalStarAlgHom ℂ (fun i ↦ CStarMatrix (m i) (m i) ℂ) i).comp
      (.ofClass e)))

omit [Fintype ι] [∀ i, Nonempty (m i)] in
/-- The value of `StarAlgEquiv.normalizedBlockTrace e i` is the normalized trace of the
block `i`. -/
@[simp]
theorem normalizedBlockTrace_apply (i : ι) (a : A) :
    normalizedBlockTrace e i a = normalizedTrace (e a i) := by
  simp [normalizedBlockTrace]

omit [Fintype ι] [∀ i, Nonempty (m i)] in
/-- The normalized trace of a nonempty block is a tracial state. The other blocks may be empty. -/
theorem isTracialState_normalizedBlockTrace (i : ι) [Nonempty (m i)] :
    (normalizedBlockTrace e i).IsTracialState :=
  isTracialState_normalizedTrace.comp_of_surjective _ (surjective_eval e i)

omit [Fintype ι] in
/-- **The tracial state space of a direct sum of matrix algebras** is the convex hull of the
normalized traces of the blocks. -/
theorem tracialStates_eq_convexHull_range_normalizedBlockTrace [Finite ι] :
    tracialStates A = convexHull ℝ (Set.range fun i ↦
      StrongDual.toWeakDual (normalizedBlockTrace e i : A →L[ℂ] ℂ)) := by
  have := Fintype.ofFinite ι
  refine subset_antisymm (fun φ hφ ↦ ?_) (convexHull_min ?_ convex_tracialStates)
  · obtain ⟨τ, hτ, rfl⟩ := mem_tracialStates_iff_exists_isTracialState.1 hφ
    obtain ⟨w, hw, hsum, h⟩ := e.isTracialState_iff_exists_eq_sum_mul_normalizedTrace.1 hτ
    have : StrongDual.toWeakDual (τ : A →L[ℂ] ℂ) =
        ∑ i, w i • StrongDual.toWeakDual (normalizedBlockTrace e i : A →L[ℂ] ℂ) := by
      have hτ' : (τ : A →L[ℂ] ℂ) = ∑ i, (w i : ℂ) • (normalizedBlockTrace e i : A →L[ℂ] ℂ) := by
        ext a
        simp [h a]
      simp only [hτ', map_sum, map_smul, WeakDual.real_smul_eq_coe_smul]
      simp
    rw [this]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw i) hsum
      fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact toWeakDual_mem_tracialStates_iff.2 (isTracialState_normalizedBlockTrace e i)

end StarAlgEquiv

namespace CStarMatrix

variable {n : Type*} [Fintype n]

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
  have h := map_eq_normalizedTrace_smul (τ : CStarMatrix n n ℂ →L[ℂ] ℂ).toLinearMap
    hτ.map_mul_comm a
  simpa [hτ.map_one] using h

end CStarMatrix
