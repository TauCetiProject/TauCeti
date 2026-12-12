/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Fin.Tuple.Take
import TauCeti.Analysis.Normed.Operator.FiniteDimensional

/-!
# Orthogonal correction sweeps

A successive correction sweep applies the complementary operators in increasing index order.
For orthogonal projections its loss of squared norm equals the sum of squared norms of
the individual corrections, and spanning families give strict contraction in finite dimension.

## References

* J. Xu and L. Zikatanov, *Algebraic multigrid methods*, Acta Numerica 26 (2017),
  591–721, equation (4.18).
* Prior formalization: B. Braams, lean-NASC, projection sweep and its prefix and energy-loss
  identities (commit 609a366).
-/

public section

open ContinuousLinearMap

namespace TauCeti

section Sweep

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- The error operator of a successive correction sweep, the product
`(I - Pₙ₋₁) ⋯ (I - P₀)` with corrections applied in increasing index order. -/
def sweep {n : ℕ} (P : Fin n → V →L[𝕜] V) : V →L[𝕜] V :=
  (Fin.partialProd (fun i => MulOpposite.op (1 - P i)) (Fin.last n)).unop

/-- An empty sweep is the identity. -/
@[simp] theorem sweep_zero (P : Fin 0 → V →L[𝕜] V) : sweep P = 1 := by simp [sweep, Fin.last_zero]

/-- A nonempty sweep first applies the correction of index zero, then the remaining sweep. -/
theorem sweep_succ {n : ℕ} (P : Fin (n + 1) → V →L[𝕜] V) :
    sweep P = sweep (fun i : Fin n => P i.succ) * (1 - P 0) := by
  unfold sweep
  rw [← Fin.succ_last n, Fin.partialProd_succ', MulOpposite.unop_mul]
  simp only [Fin.tail_def, MulOpposite.unop_op]

/-- The sweep is the ordered right fold of the complementary operators. -/
theorem sweep_eq_foldr {n : ℕ} (P : Fin n → V →L[𝕜] V) :
    sweep P = Fin.foldr n (fun i E => E * (1 - P i)) 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sweep_succ, ih, Fin.foldr_succ]

/-- Express the partial product using the corresponding prefix tuple. -/
private theorem partialProd_eq_prod_take {M : Type*} [Monoid M] {n : ℕ}
    (f : Fin n → M) (i : Fin (n + 1)) :
    Fin.partialProd f i = (List.ofFn (Fin.take i.val (Nat.le_of_lt_succ i.isLt) f)).prod := by
  rw [Fin.partialProd, Fin.ofFn_take_eq_take_ofFn]

/-- Sweeping the concatenation of two families applies the first sweep and then the second. -/
theorem sweep_append {m n : ℕ} (P : Fin m → V →L[𝕜] V) (Q : Fin n → V →L[𝕜] V) :
    sweep (Fin.append P Q) = sweep Q * sweep P := by
  have h : (fun i => MulOpposite.op (1 - Fin.append P Q i)) =
      Fin.append (fun i => MulOpposite.op (1 - P i)) (fun i => MulOpposite.op (1 - Q i)) := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intros <;> simp
  simp only [sweep, partialProd_eq_prod_take, Fin.val_last, Fin.take_eq_self, h,
    List.ofFn_fin_append, List.prod_append, MulOpposite.unop_mul]

/-- The value of a nonempty sweep on an initial error. -/
@[simp] theorem sweep_succ_apply {n : ℕ} (P : Fin (n + 1) → V →L[𝕜] V) (x : V) :
    sweep P x = sweep (fun i : Fin n => P i.succ) (x - P 0 x) := by
  simp [sweep_succ, ContinuousLinearMap.mul_def]

end Sweep

section Orthogonal

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- The individual orthogonal corrections in a sweep, each evaluated on the error remaining
after all preceding corrections. -/
noncomputable def sweepCorrection : {n : ℕ} → (W : Fin n → Submodule 𝕜 V) →
    [∀ i, (W i).HasOrthogonalProjection] → (i : Fin n) → V →L[𝕜] W i
  | _, W, _, i => (W i).orthogonalProjectionOnto ∘L
      (Fin.partialProd (fun j => MulOpposite.op (1 - (W j).starProjection)) i.castSucc).unop

/-- The first correction is the orthogonal projection onto the first subspace. -/
@[simp] theorem sweepCorrection_zero {n : ℕ} (W : Fin (n + 1) → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] :
    sweepCorrection W 0 = (W 0).orthogonalProjectionOnto := by
  ext x
  simp [sweepCorrection]

/-- Subsequent corrections act on the residual after the first correction. -/
@[simp] theorem sweepCorrection_succ {n : ℕ} (W : Fin (n + 1) → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (i : Fin n) :
    sweepCorrection W i.succ = sweepCorrection (fun j : Fin n => W j.succ) i ∘L
      (1 - (W 0).starProjection) := by
  simp only [sweepCorrection, Fin.castSucc_succ]
  rw [Fin.partialProd_succ', MulOpposite.unop_mul,
    ContinuousLinearMap.mul_def, comp_assoc]
  simp only [Fin.tail_def, MulOpposite.unop_op]

/-- Each correction projects the error left by the sweep of all preceding subspaces. -/
theorem sweepCorrection_apply {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (i : Fin n) (x : V) :
    sweepCorrection W i x =
      (W i).orthogonalProjectionOnto
        (sweep (fun j : Fin (i : ℕ) => (W (Fin.castLE i.isLt.le j)).starProjection) x) := by
  simp only [sweepCorrection, comp_apply, sweep, partialProd_eq_prod_take,
    Fin.val_castSucc, Fin.val_last, Fin.take_eq_self]
  -- Fin.take selects precisely the indices given by Fin.castLE.
  congr 4

/-- The individual corrections sum to the change in the initial error. -/
theorem sub_sweep_apply_eq_sum_sweepCorrection {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (x : V) :
    x - sweep (fun i => (W i).starProjection) x = ∑ i, (sweepCorrection W i x : V) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [sweep_succ_apply, Fin.sum_univ_succ]
    simp only [sweepCorrection_zero, sweepCorrection_succ, comp_apply, sub_apply,
      one_apply_eq_self, Submodule.coe_orthogonalProjectionOnto_apply]
    rw [← ih]
    abel

/-- The total energy loss in a sweep of orthogonal corrections is the sum of the squared
norms of its individual corrections. -/
theorem norm_sweep_apply_sq_add_sum_norm_sweepCorrection_apply_sq {n : ℕ}
    (W : Fin n → Submodule 𝕜 V) [∀ i, (W i).HasOrthogonalProjection] (x : V) :
    ‖sweep (fun i => (W i).starProjection) x‖ ^ 2 +
      ∑ i, ‖sweepCorrection W i x‖ ^ 2 = ‖x‖ ^ 2 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [sweep_succ_apply, Fin.sum_univ_succ]
    simp only [sweepCorrection_zero, sweepCorrection_succ, comp_apply, sub_apply, one_apply_eq_self]
    have h := ih (fun i => W i.succ) (x - (W 0).starProjection x)
    have hp := (W 0).norm_sq_eq_add_norm_sq_starProjection x
    rw [Submodule.starProjection_orthogonal_val] at hp
    -- Both projection norms are ambient norms; the subtype carries the induced norm.
    simp only [← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply] at h ⊢
    linarith

/-- Every orthogonal correction sweep is nonexpansive pointwise, including the empty sweep. -/
theorem norm_sweep_apply_le {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (x : V) :
    ‖sweep (fun i => (W i).starProjection) x‖ ≤ ‖x‖ := by
  have h := norm_sweep_apply_sq_add_sum_norm_sweepCorrection_apply_sq W x
  have hs : 0 ≤ ∑ i, ‖sweepCorrection W i x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [norm_nonneg (sweep (fun i => (W i).starProjection) x), norm_nonneg x]

/-- Every orthogonal correction sweep has operator norm at most one. -/
theorem norm_sweep_le_one {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] :
    ‖sweep (fun i => (W i).starProjection)‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x => by simpa only [one_mul] using norm_sweep_apply_le W x

/-- If the norm is unchanged by a sweep, the initial error is orthogonal to each
of its correction subspaces. -/
private theorem mem_orthogonal_of_norm_sweep_apply_eq {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection]
    {x : V} (hx : ‖sweep (fun i => (W i).starProjection) x‖ = ‖x‖) :
    ∀ i, x ∈ (W i)ᗮ := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    have he := norm_sweep_apply_sq_add_sum_norm_sweepCorrection_apply_sq W x
    rw [hx, add_eq_left] at he
    have hz' := (Finset.sum_sq_eq_zero_iff _ _).mp he 0 (Finset.mem_univ _)
    rw [sweepCorrection_zero] at hz'
    have hm := (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := W 0)).mp
      (norm_eq_zero.mp hz')
    have hz := (Submodule.starProjection_apply_eq_zero_iff (K := W 0)).mpr hm
    rw [sweep_succ_apply] at hx
    rw [hz, sub_zero] at hx
    intro i
    refine Fin.cases ?_ (fun j => ih (fun k => W k.succ) hx j) i
    exact hm

/-- A vector orthogonal to every correction subspace is fixed by the sweep. -/
theorem sweep_apply_eq_self_of_forall_mem_orthogonal {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (x : V) (hx : ∀ i, x ∈ (W i)ᗮ) :
    sweep (fun i => (W i).starProjection) x = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sweep_succ_apply, (Submodule.starProjection_apply_eq_zero_iff (K := W 0)).2 (hx 0),
      sub_zero]
    exact ih (fun i => W i.succ) (fun i => hx i.succ)

/-- A sweep preserves the norm of a vector precisely when the vector is orthogonal to every
correction subspace. -/
theorem norm_sweep_apply_eq_iff {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (x : V) :
    ‖sweep (fun i => (W i).starProjection) x‖ = ‖x‖ ↔ ∀ i, x ∈ (W i)ᗮ :=
  ⟨mem_orthogonal_of_norm_sweep_apply_eq W, fun h => by
    rw [sweep_apply_eq_self_of_forall_mem_orthogonal W x h]⟩

/-- For a spanning family of subspaces in a finite-dimensional inner product space, a sweep
of their orthogonal corrections is a strict contraction in operator norm. -/
theorem norm_sweep_lt_one_of_iSup_eq_top [FiniteDimensional 𝕜 V] {n : ℕ}
    (W : Fin n → Submodule 𝕜 V) (hW : ⨆ i, W i = ⊤) :
    ‖sweep (fun i => (W i).starProjection)‖ < 1 := by
  apply (ContinuousLinearMap.opNorm_lt_iff _ zero_lt_one).mpr
  intro x hx
  rw [one_mul]
  refine lt_of_le_of_ne (norm_sweep_apply_le W x) fun heq => ?_
  have hmem := (norm_sweep_apply_eq_iff W x).mp heq
  apply hx
  have h : x ∈ (⨆ i, W i)ᗮ := by
    rw [← Submodule.iInf_orthogonal]
    simpa using hmem
  simpa [hW] using h

/-- Strict contraction of an orthogonal correction sweep is equivalent to spanning
in finite dimension. -/
theorem norm_sweep_lt_one_iff [FiniteDimensional 𝕜 V] {n : ℕ}
    (W : Fin n → Submodule 𝕜 V) :
    ‖sweep (fun i => (W i).starProjection)‖ < 1 ↔ (⨆ i, W i) = ⊤ := by
  refine ⟨fun h => ?_, norm_sweep_lt_one_of_iSup_eq_top W⟩
  apply Submodule.orthogonal_eq_bot_iff.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [← Submodule.iInf_orthogonal] at hx
  by_contra hn
  have he := (norm_sweep_apply_eq_iff W x).mpr (by simpa using hx)
  have hl := (ContinuousLinearMap.opNorm_lt_iff _ zero_lt_one).mp h x hn
  rw [one_mul, he] at hl
  exact (lt_irrefl _ hl)

/-- One minus the squared sweep norm is positive for a spanning family in finite dimension. -/
theorem one_sub_norm_sweep_sq_pos [FiniteDimensional 𝕜 V] {n : ℕ}
    (W : Fin n → Submodule 𝕜 V)
    (hW : ⨆ i, W i = ⊤) :
    0 < 1 - ‖sweep (fun i => (W i).starProjection)‖ ^ 2 := by
  have h := norm_sweep_lt_one_of_iSup_eq_top W hW
  nlinarith [norm_nonneg (sweep fun i => (W i).starProjection)]

end Orthogonal

end TauCeti
