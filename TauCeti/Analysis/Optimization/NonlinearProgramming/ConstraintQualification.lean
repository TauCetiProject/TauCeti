/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Affine
public import TauCeti.Analysis.Optimization.NonlinearProgramming.LinearizedCone
import TauCeti.Geometry.Convex.Cone.Alternative
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Constraint qualifications of a nonlinear program

At a point `x` of the feasible set of the inequality constraints `g i ≤ 0` and the equality
constraints `h j = 0`, the tangent cone of the feasible set always lies in the linearized cone
(`TauCeti.NonlinearProgramming.posTangentConeAt_feasibleSet_subset_linearizedCone`). A
*constraint qualification* is a condition on the constraints under which the two cones, or their
polars, agree; it is what turns the first-order condition at a local minimizer, which is phrased
with the tangent cone, into the existence of Karush–Kuhn–Tucker multipliers, which are phrased
with the derivatives of the constraints. This file defines the four classical ones and proves the
implications between them that need no implicit function theorem.

* *LICQ*: the derivatives of the active inequality constraints and of all the equality
  constraints are linearly independent.
* *MFCQ* (Mangasarian–Fromovitz): the derivatives of the equality constraints are linearly
  independent, and some direction decreases every active inequality constraint to first order
  while keeping every equality constraint stationary to first order.
* *Abadie's condition*: the tangent cone equals the linearized cone.
* *Guignard's condition*: every continuous linear functional that is nonpositive on the tangent
  cone is nonpositive on the linearized cone, so that at a feasible point the two cones have the
  same polar.

As for the linearized cone, the definitions use `fderiv`, which is `0` at a point where a
constraint is not differentiable.

## Main definitions

* `TauCeti.NonlinearProgramming.LICQ g h x`: the linear independence constraint qualification.
* `TauCeti.NonlinearProgramming.MFCQ g h x`: the Mangasarian–Fromovitz constraint qualification.
* `TauCeti.NonlinearProgramming.AbadieCQ g h x`: Abadie's constraint qualification.
* `TauCeti.NonlinearProgramming.GuignardCQ g h x`: Guignard's constraint qualification.

## Main statements

* `TauCeti.NonlinearProgramming.LICQ.mfcq`: with finitely many constraints, LICQ implies MFCQ.
* `TauCeti.NonlinearProgramming.LICQ.subtype_sumElim`: LICQ survives turning active inequality
  constraints into equality constraints.
* `TauCeti.NonlinearProgramming.mfcq_iff_forall_eq_zero_of_sum_smul_fderiv_eq_zero`: the dual form
  of MFCQ. MFCQ holds exactly when the only nonnegative multipliers `μ` of
  the inequality constraints vanishing on the inactive ones, and multipliers `ν` of the equality
  constraints, with `∑ i, μ i • fderiv ℝ (g i) x + ∑ j, ν j • fderiv ℝ (h j) x = 0`, are `0`.
* `TauCeti.NonlinearProgramming.abadieCQ_of_continuousAffineMap`: finitely many affine inequality
  constraints, together with any affine equality constraints, satisfy Abadie's condition at every
  feasible point.
* `TauCeti.NonlinearProgramming.AbadieCQ.guignardCQ`: Abadie's condition implies Guignard's.

## References

* N. Andréasson, A. Evgrafov and M. Patriksson, *An Introduction to Optimization: Foundations
  and Fundamental Algorithms*, Chalmers University of Technology, 2005, chapter 5: Definitions
  5.23 (Abadie), 5.35 (MFCQ) and 5.41 (LICQ), Proposition 5.42 (LICQ implies MFCQ) and
  Proposition 5.44 (affine constraints).
* D. P. Bertsekas and A. E. Ozdaglar, *Pseudonormality and a Lagrange multiplier theory for
  constrained optimization*, J. Optim. Theory Appl. 114 (2002), 287–343, pp. 292–293 (Guignard's
  condition).
* F. Pacaud, *Sensitivity analysis for parametric nonlinear programming: a tutorial*,
  arXiv:2504.15851, Proposition 2.7 (the dual form of MFCQ).
-/

public section

open Set Filter Topology

namespace TauCeti.NonlinearProgramming

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The *linear independence constraint qualification* at `x`: the derivatives
`fderiv ℝ (g i) x` of the inequality constraints active at `x` (that is, `g i x = 0`) together
with the derivatives `fderiv ℝ (h j) x` of all the equality constraints form a linearly
independent family, indexed by the sum of the type of active indices and `κ`. -/
def LICQ (g : ι → E → ℝ) (h : κ → E → ℝ) (x : E) : Prop :=
  LinearIndependent ℝ
    (Sum.elim (fun i : {i // g i x = 0} ↦ fderiv ℝ (g i) x) fun j ↦ fderiv ℝ (h j) x)

/-- The *Mangasarian–Fromovitz constraint qualification* at `x`: the derivatives of the equality
constraints are linearly independent, and some direction `d` has `fderiv ℝ (g i) x d < 0` for
every inequality constraint active at `x` and `fderiv ℝ (h j) x d = 0` for every equality
constraint. -/
structure MFCQ (g : ι → E → ℝ) (h : κ → E → ℝ) (x : E) : Prop where
  /-- The derivatives of the equality constraints are linearly independent. -/
  linearIndependent : LinearIndependent ℝ fun j ↦ fderiv ℝ (h j) x
  /-- Some direction strictly decreases every active inequality constraint to first order and
  keeps every equality constraint stationary to first order. -/
  exists_forall_fderiv_lt :
    ∃ d, (∀ i, g i x = 0 → fderiv ℝ (g i) x d < 0) ∧ ∀ j, fderiv ℝ (h j) x d = 0

/-- *Abadie's constraint qualification* at `x`: the tangent cone of the feasible set at `x`
equals the linearized cone. -/
def AbadieCQ (g : ι → E → ℝ) (h : κ → E → ℝ) (x : E) : Prop :=
  posTangentConeAt (feasibleSet g h) x = (linearizedCone g h x : Set E)

/-- *Guignard's constraint qualification* at `x`: every continuous linear functional that is
nonpositive on the tangent cone of the feasible set at `x` is nonpositive on the linearized cone.
Since the tangent cone always lies in the linearized cone, this says that the two cones have the
same polar. -/
def GuignardCQ (g : ι → E → ℝ) (h : κ → E → ℝ) (x : E) : Prop :=
  ∀ φ : StrongDual ℝ E, (∀ d ∈ posTangentConeAt (feasibleSet g h) x, φ d ≤ 0) →
    ∀ d ∈ linearizedCone g h x, φ d ≤ 0

variable {g : ι → E → ℝ} {h : κ → E → ℝ} {x : E}

theorem licq_iff : LICQ g h x ↔ LinearIndependent ℝ
    (Sum.elim (fun i : {i // g i x = 0} ↦ fderiv ℝ (g i) x) fun j ↦ fderiv ℝ (h j) x) :=
  Iff.rfl

theorem mfcq_iff : MFCQ g h x ↔ (LinearIndependent ℝ fun j ↦ fderiv ℝ (h j) x) ∧
    ∃ d, (∀ i, g i x = 0 → fderiv ℝ (g i) x d < 0) ∧ ∀ j, fderiv ℝ (h j) x d = 0 :=
  ⟨fun hm ↦ ⟨hm.linearIndependent, hm.exists_forall_fderiv_lt⟩, fun hm ↦ ⟨hm.1, hm.2⟩⟩

theorem abadieCQ_iff :
    AbadieCQ g h x ↔ posTangentConeAt (feasibleSet g h) x = (linearizedCone g h x : Set E) :=
  Iff.rfl

theorem guignardCQ_iff : GuignardCQ g h x ↔ ∀ φ : StrongDual ℝ E,
    (∀ d ∈ posTangentConeAt (feasibleSet g h) x, φ d ≤ 0) → ∀ d ∈ linearizedCone g h x, φ d ≤ 0 :=
  Iff.rfl

/-- Abadie's condition holds exactly when the linearized cone lies in the tangent cone, since the
reverse inclusion always holds. -/
theorem abadieCQ_iff_linearizedCone_subset :
    AbadieCQ g h x ↔ (linearizedCone g h x : Set E) ⊆ posTangentConeAt (feasibleSet g h) x :=
  ⟨fun hA ↦ hA.ge, fun hA ↦
    (posTangentConeAt_feasibleSet_subset_linearizedCone g h x).antisymm hA⟩

/-- **Abadie's condition implies Guignard's.** -/
theorem AbadieCQ.guignardCQ (hA : AbadieCQ g h x) : GuignardCQ g h x :=
  fun _ hφ d hd ↦ hφ d (hA ▸ hd)

/-- The derivatives of the equality constraints, which form a subfamily of the family of LICQ,
are linearly independent under LICQ. -/
theorem LICQ.linearIndependent_fderiv (hl : LICQ g h x) :
    LinearIndependent ℝ fun j ↦ fderiv ℝ (h j) x :=
  hl.comp Sum.inr Sum.inr_injective

/-- **LICQ implies MFCQ** for finitely many constraints. -/
theorem LICQ.mfcq [Finite ι] [Finite κ] (hl : LICQ g h x) : MFCQ g h x := by
  -- Linearly independent functionals take any prescribed values at a single vector, so some
  -- direction `d` has `fderiv ℝ (g i) x d = -1` for every active `i` and
  -- `fderiv ℝ (h j) x d = 0` for every `j`. The family of LICQ, as linear functionals, is still
  -- linearly independent.
  have hl' : LinearIndependent ℝ fun k ↦
      ((Sum.elim (fun i : {i // g i x = 0} ↦ fderiv ℝ (g i) x) fun j ↦ fderiv ℝ (h j) x) k :
        Module.Dual ℝ E) :=
    LinearIndependent.map' hl (ContinuousLinearMap.coeLM ℝ)
      (LinearMap.ker_eq_bot.2 ContinuousLinearMap.coe_injective)
  obtain ⟨d, hd⟩ := hl'.pi_surjective (Sum.elim (fun _ ↦ -1) fun _ ↦ 0)
  refine ⟨hl.linearIndependent_fderiv, d, fun i hi ↦ ?_, fun j ↦ ?_⟩
  · have := congrFun hd (Sum.inl ⟨i, hi⟩)
    simp only [LinearMap.pi_apply, Sum.elim_inl, ContinuousLinearMap.coe_coe] at this
    rw [this]
    norm_num
  · simpa using congrFun hd (Sum.inr j)

/-- LICQ survives turning active inequality constraints into equality constraints. If every
inequality constraint `g i` with `¬ p i` is active at `x`, then LICQ for `g` and `h` gives LICQ
for the program with inequality constraints `g i` for `p i` and equality constraints `g i` for
`¬ p i` together with `h`: the family of LICQ of the new program is a reindexing of the original
one. -/
theorem LICQ.subtype_sumElim (p : ι → Prop) (hp : ∀ i, ¬ p i → g i x = 0) (hl : LICQ g h x) :
    LICQ (fun i : {i // p i} ↦ g i) (Sum.elim (fun i : {i // ¬ p i} ↦ g i) h) x := by
  let e : {i : {i // p i} // g i x = 0} ⊕ ({i // ¬ p i} ⊕ κ) → {i // g i x = 0} ⊕ κ :=
    Sum.elim (fun i ↦ .inl ⟨i.val.val, i.property⟩)
      (Sum.elim (fun i ↦ .inl ⟨i.val, hp i.val i.property⟩) .inr)
  have he : e.Injective := by
    rintro (⟨⟨i, hi⟩, _⟩ | ⟨i, hi⟩ | j) (⟨⟨i', hi'⟩, _⟩ | ⟨i', hi'⟩ | j') hee <;>
      simp [e] at hee <;> grind
  rw [licq_iff]
  convert (licq_iff.1 hl).comp e he using 1
  ext (⟨⟨i, _⟩, _⟩ | ⟨i, _⟩ | j) <;> simp [e]

section DualForm

variable [Fintype ι] [Fintype κ]

/-- Under MFCQ, the only nonnegative multipliers `μ` of the inequality constraints vanishing on
the inactive ones, and multipliers `ν` of the equality constraints, with
`∑ i, μ i • fderiv ℝ (g i) x + ∑ j, ν j • fderiv ℝ (h j) x = 0`, are `μ = 0` and `ν = 0`. This
is the forward implication of the dual form of MFCQ,
`mfcq_iff_forall_eq_zero_of_sum_smul_fderiv_eq_zero`. -/
theorem MFCQ.eq_zero_of_sum_smul_fderiv_eq_zero (hm : MFCQ g h x) {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : 0 ≤ μ) (hμg : ∀ i, g i x ≠ 0 → μ i = 0)
    (hsum : ∑ i, μ i • fderiv ℝ (g i) x + ∑ j, ν j • fderiv ℝ (h j) x = 0) :
    μ = 0 ∧ ν = 0 := by
  obtain ⟨hlin, d, hdg, hdh⟩ := hm
  -- Evaluating the relation at `d` leaves a sum of nonpositive terms `μ i * fderiv ℝ (g i) x d`.
  have hd : ∑ i, μ i * fderiv ℝ (g i) x d = 0 := by
    simpa [hdh] using congrArg (fun φ : StrongDual ℝ E ↦ φ d) hsum
  have hnonpos (i : ι) : μ i * fderiv ℝ (g i) x d ≤ 0 := by
    by_cases hi : g i x = 0
    · exact mul_nonpos_of_nonneg_of_nonpos (hμ i) (hdg i hi).le
    · simp [hμg i hi]
  have hμ0 : μ = 0 := by
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ hnonpos i).1 hd i (Finset.mem_univ i)
    by_cases hgi : g i x = 0
    · exact (mul_eq_zero.1 hi).resolve_right (hdg i hgi).ne
    · exact hμg i hgi
  refine ⟨hμ0, ?_⟩
  ext j
  exact Fintype.linearIndependent_iff.1 hlin ν (by simpa [hμ0] using hsum) j

/-- **The dual form of MFCQ.** MFCQ holds at `x` exactly when the only nonnegative multipliers
`μ` of the inequality constraints vanishing on the inactive ones, and multipliers `ν` of the
equality constraints, with `∑ i, μ i • fderiv ℝ (g i) x + ∑ j, ν j • fderiv ℝ (h j) x = 0`, are
`μ = 0` and `ν = 0`. -/
theorem mfcq_iff_forall_eq_zero_of_sum_smul_fderiv_eq_zero :
    MFCQ g h x ↔ ∀ (μ : ι → ℝ) (ν : κ → ℝ), 0 ≤ μ → (∀ i, g i x ≠ 0 → μ i = 0) →
      ∑ i, μ i • fderiv ℝ (g i) x + ∑ j, ν j • fderiv ℝ (h j) x = 0 → μ = 0 ∧ ν = 0 := by
  classical
  refine ⟨fun hm _ _ hμ hμg hsum ↦ hm.eq_zero_of_sum_smul_fderiv_eq_zero hμ hμg hsum,
    fun H ↦ ⟨?_, ?_⟩⟩
  · -- A relation among the derivatives of the equality constraints is one with `μ = 0`.
    refine Fintype.linearIndependent_iff.2 fun ν hν j ↦ ?_
    exact congrFun (H 0 ν le_rfl (fun _ _ ↦ rfl) (by simpa using hν)).2 j
  · -- Apply Tucker's theorem to the functionals `-fderiv ℝ (g i) x` (`i` active, and `0` for
    -- `i` inactive), `fderiv ℝ (h j) x` and `-fderiv ℝ (h j) x`.
    let a : ι ⊕ κ ⊕ κ → Module.Dual ℝ E :=
      Sum.elim (fun i ↦ if g i x = 0 then -(fderiv ℝ (g i) x : E →ₗ[ℝ] ℝ) else 0)
        (Sum.elim (fun j ↦ (fderiv ℝ (h j) x : E →ₗ[ℝ] ℝ))
          fun j ↦ -(fderiv ℝ (h j) x : E →ₗ[ℝ] ℝ))
    obtain ⟨c, d, hc, hsum, hd, hpos⟩ :=
      exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_apply_pos (K := ℝ) a
    -- The relation given by Tucker's theorem is a relation of the dual form, hence trivial.
    have hrel : ∑ i, (if g i x = 0 then c (Sum.inl i) else 0) • fderiv ℝ (g i) x +
        ∑ j, (c (Sum.inr (Sum.inr j)) - c (Sum.inr (Sum.inl j))) • fderiv ℝ (h j) x = 0 := by
      refine ContinuousLinearMap.coe_injective ?_
      have hneg : -∑ k, c k • a k = 0 := by rw [hsum, neg_zero]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hneg
      rw [ContinuousLinearMap.toLinearMap_zero, ← hneg]
      simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_sum,
        ContinuousLinearMap.toLinearMap_smul, a, Sum.elim_inl, Sum.elim_inr]
      simp only [neg_add, ← Finset.sum_neg_distrib, sub_smul, Finset.sum_sub_distrib, smul_neg]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp
      · simp only [Finset.sum_neg_distrib, neg_neg]
        abel
    obtain ⟨hμ0, -⟩ := H _ _ (fun i ↦ by dsimp only; split_ifs; exacts [hc _, le_rfl])
      (fun i hi ↦ by simp [hi]) hrel
    refine ⟨d, fun i hi ↦ ?_, fun j ↦ ?_⟩
    · have hci : c (Sum.inl i) = 0 := by simpa [hi] using congrFun hμ0 i
      simpa [a, hi, hci] using hpos (Sum.inl i)
    · have h₁ := hd (Sum.inr (Sum.inl j))
      have h₂ := hd (Sum.inr (Sum.inr j))
      simp only [a, Sum.elim_inr, Sum.elim_inl, LinearMap.neg_apply,
        ContinuousLinearMap.coe_coe, neg_nonneg] at h₁ h₂
      exact le_antisymm h₂ h₁

end DualForm

/-- **Affine constraints satisfy Abadie's condition.** Finitely many affine inequality
constraints, together with any affine equality constraints, satisfy Abadie's condition at every
feasible point. -/
theorem abadieCQ_of_continuousAffineMap [Finite ι] (g : ι → E →ᴬ[ℝ] ℝ) (h : κ → E →ᴬ[ℝ] ℝ)
    (hx : x ∈ feasibleSet (fun i ↦ g i) fun j ↦ h j) :
    AbadieCQ (fun i ↦ g i) (fun j ↦ h j) x := by
  rw [mem_feasibleSet] at hx
  -- For `d` in the linearized cone, the points `x + t • d` are feasible for small `t > 0`: the
  -- active and the equality constraints change by `t` times their derivative at `d`, and the
  -- inactive constraints stay negative by continuity.
  refine abadieCQ_iff_linearizedCone_subset.2 fun d hd ↦ ?_
  simp only [SetLike.mem_coe, mem_linearizedCone, ContinuousAffineMap.fderiv] at hd
  have hadd (f : E →ᴬ[ℝ] ℝ) (t : ℝ) : f (x + t • d) = f x + t * f.contLinear d := by
    rw [add_comm x, ← vadd_eq_add, f.map_vadd, vadd_eq_add, map_smul, smul_eq_mul, add_comm]
  refine mem_posTangentConeAt_of_frequently_mem (Eventually.frequently ?_)
  have hg : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), g i (x + t • d) ≤ 0 := by
    intro i
    simp only [hadd]
    rcases (hx.1 i).eq_or_lt with hi | hi
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hi, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) (hd.1 i hi)
    · -- An inactive constraint is negative at `x`, so near `x` by continuity.
      have hcont : Tendsto (fun t : ℝ ↦ g i x + t * (g i).contLinear d) (𝓝[>] 0) (𝓝 (g i x)) := by
        have : Continuous fun t : ℝ ↦ g i x + t * (g i).contLinear d := by fun_prop
        simpa using this.tendsto' 0 _ (by simp) |>.mono_left nhdsWithin_le_nhds
      exact hcont.eventually (eventually_lt_nhds hi) |>.mono fun _ ht ↦ ht.le
  filter_upwards [eventually_all.2 hg] with t ht
  exact mem_feasibleSet.2 ⟨ht, fun j ↦ by simp [hadd, hx.2 j, hd.2 j]⟩

end TauCeti.NonlinearProgramming
