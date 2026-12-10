/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SubspaceCorrection.AbstractSchwarz
import TauCeti.Analysis.Normed.Operator.FiniteDimensional

/-!
# Successive subspace correction

A sweep of corrections applies the complementary operators in increasing index order.
For orthogonal projections the loss of squared norm is the sum of squared norms of the
individual corrections. In finite dimension a spanning family of subspaces gives a strictly
contractive sweep. The Xu–Zikatanov identity gives the exact contraction factor in
terms of the optimal projected-tail energy of a decomposition.

## References

* J. Xu and L. Zikatanov, *Algebraic multigrid methods*, Acta Numerica 26 (2017),
  591–721, §4.2, equations (4.18), (4.22) and (4.26).
* A. Toselli and O. Widlund, *Domain Decomposition Methods — Algorithms and Theory*,
  Springer (2005), proof of Theorem 2.9.
* Prior formalization: B. Braams, lean-NASC, `NASC.norm_projectionSweep_sq_eq_xuZikatanov`
  (commit 609a366).
-/

public section

open scoped InnerProductSpace
open ContinuousLinearMap

namespace TauCeti

section Sweep

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- The error operator of a successive correction sweep, the product
`(I - Pₙ₋₁) ⋯ (I - P₀)` with corrections applied in increasing index order. -/
def sweep {n : ℕ} (P : Fin n → V →L[𝕜] V) : V →L[𝕜] V :=
  Fin.foldr n (fun i E => E * (1 - P i)) 1

/-- An empty sweep is the identity. -/
@[simp] theorem sweep_zero (P : Fin 0 → V →L[𝕜] V) : sweep P = 1 := by simp [sweep]

/-- A nonempty sweep first applies the correction of index zero, then the remaining sweep. -/
theorem sweep_succ {n : ℕ} (P : Fin (n + 1) → V →L[𝕜] V) :
    sweep P = sweep (fun i : Fin n => P i.succ) * (1 - P 0) := by
  simp only [sweep, Fin.foldr_succ]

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
  | 0, _, _, i => Fin.elim0 i
  | n + 1, W, _, i => Fin.cases (W 0).orthogonalProjectionOnto
      (fun j : Fin n => sweepCorrection (fun k : Fin n => W k.succ) j ∘L
        (1 - (W 0).starProjection)) i

/-- The first correction is the orthogonal projection onto the first subspace. -/
@[simp] theorem sweepCorrection_zero {n : ℕ} (W : Fin (n + 1) → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] :
    sweepCorrection W 0 = (W 0).orthogonalProjectionOnto := by
  simp [sweepCorrection]

/-- Subsequent corrections act on the residual after the first correction. -/
@[simp] theorem sweepCorrection_succ {n : ℕ} (W : Fin (n + 1) → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (i : Fin n) :
    sweepCorrection W i.succ = sweepCorrection (fun j : Fin n => W j.succ) i ∘L
      (1 - (W 0).starProjection) := by
  simp [sweepCorrection]

/-- Each correction projects the error left by the sweep of all preceding subspaces. -/
theorem sweepCorrection_apply {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (i : Fin n) (x : V) :
    sweepCorrection W i x =
      (W i).orthogonalProjectionOnto
        (sweep (fun j : Fin (i : ℕ) => (W (Fin.castLE i.isLt.le j)).starProjection) x) := by
  induction n generalizing x with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [ih]

/-- The total energy loss in a sweep of orthogonal corrections is the sum of the squared
norms of its individual corrections. -/
theorem norm_sq_sweep_add_sum_norm_sq_sweepCorrection {n : ℕ}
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
  have h := norm_sq_sweep_add_sum_norm_sq_sweepCorrection W x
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
    have he := norm_sq_sweep_add_sum_norm_sq_sweepCorrection W x
    rw [hx, Fin.sum_univ_succ, sweepCorrection_zero] at he
    have hs : 0 ≤ ∑ i : Fin n, ‖sweepCorrection W i.succ x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hz : (W 0).starProjection x = 0 := by
      apply norm_eq_zero.mp
      rw [Submodule.starProjection_apply, Submodule.norm_coe]
      nlinarith [norm_nonneg ((W 0).orthogonalProjectionOnto x)]
    rw [sweep_succ_apply] at hx
    rw [hz, sub_zero] at hx
    intro i
    refine Fin.cases ?_ (fun j => ih (fun k => W k.succ) hx j) i
    simpa [hz] using (W 0).sub_starProjection_mem_orthogonal x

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

/-- One minus the squared sweep norm is positive for a spanning family in finite dimension. -/
theorem one_sub_norm_sweep_sq_pos [FiniteDimensional 𝕜 V] {n : ℕ}
    (W : Fin n → Submodule 𝕜 V)
    (hW : ⨆ i, W i = ⊤) :
    0 < 1 - ‖sweep (fun i => (W i).starProjection)‖ ^ 2 := by
  have h := norm_sweep_lt_one_of_iSup_eq_top W hW
  nlinarith [norm_nonneg (sweep fun i => (W i).starProjection)]

/-- The triangular transformation of a subspace decomposition: its component at index
`i` is the projection onto `W i` of the sum of components at indices at least `i`. -/
noncomputable def xzTail {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (w : ∀ i, W i) (i : Fin n) :
    W i :=
  w i + (W i).orthogonalProjectionOnto (∑ j ∈ Finset.univ.filter (i < ·), (w j : V))

/-- The component of the triangular transformation at index `i`. -/
theorem xzTail_apply {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (w : ∀ i, W i) (i : Fin n) :
    xzTail W w i =
      w i + (W i).orthogonalProjectionOnto (∑ j ∈ Finset.univ.filter (i < ·), (w j : V)) := (rfl)

/-- The first component of the triangular transformation. -/
@[simp] theorem xzTail_zero {n : ℕ} (W : Fin (n + 1) → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (w : ∀ i, W i) :
    xzTail W w 0 = w 0 + (W 0).orthogonalProjectionOnto (∑ j : Fin n, (w j.succ : V)) := by
  simp [xzTail_apply, Finset.sum_filter, Fin.sum_univ_succ]

/-- The remaining components are the triangular transformation on the tail family. -/
@[simp] theorem xzTail_succ {n : ℕ} (W : Fin (n + 1) → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (w : ∀ i, W i)
    (i : Fin n) :
    xzTail W w i.succ = xzTail (fun j : Fin n => W j.succ) (fun j => w j.succ) i := by
  simp [xzTail_apply, Finset.sum_filter, Fin.sum_univ_succ]

/-- The triangular transformation is bijective on the space of decomposition tuples;
its strictly upper triangular part couples each component only to later components. -/
theorem xzTail_bijective {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] :
    Function.Bijective (xzTail W) := by
  induction n with
  | zero =>
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun w => ⟨w, Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    obtain ⟨hinj, hsurj⟩ := ih (fun i => W i.succ)
    constructor
    · intro a b hab
      have ht : (fun i : Fin n => a i.succ) = fun i : Fin n => b i.succ := by
        apply hinj
        funext i
        simpa only [xzTail_succ] using congrFun hab i.succ
      funext i
      refine Fin.cases ?_ (fun j => congrFun ht j) i
      have hz := congrFun hab 0
      simp only [xzTail_zero] at hz
      have hs : (∑ j : Fin n, (a j.succ : V)) = ∑ j : Fin n, (b j.succ : V) :=
        Finset.sum_congr rfl fun j _ => congrArg Subtype.val (congrFun ht j)
      rw [hs] at hz
      exact add_right_cancel hz
    · intro g
      obtain ⟨w, hw⟩ := hsurj (fun i => g i.succ)
      refine ⟨Fin.cons (g 0 - (W 0).orthogonalProjectionOnto (∑ j, (w j : V))) w, ?_⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa only [xzTail_succ, Fin.cons_succ] using congrFun hw j

/-- Pairing the projected tails of a decomposition with the individual sweep corrections
recovers the inner product of its sum with the initial error. -/
theorem sum_inner_sweepCorrection_xzTail {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection]
    (w : ∀ i, W i) (x : V) :
    ∑ i, ⟪sweepCorrection W i x, xzTail W w i⟫_𝕜 = ⟪x, ∑ i, (w i : V)⟫_𝕜 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [sweepCorrection_zero, sweepCorrection_succ, comp_apply, sub_apply, one_apply_eq_self,
      xzTail_zero, xzTail_succ]
    rw [ih]
    simp only [inner_add_right, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, inner_sub_left]
    simp only [Submodule.coe_orthogonalProjectionOnto_apply]
    abel

/-- The sum of the squared norms of the projected strictly later components of a
subspace decomposition. -/
noncomputable def xzEnergy {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (w : ∀ i, W i) : ℝ :=
  ∑ i, ‖(W i).starProjection (∑ j ∈ Finset.univ.filter (i < ·), (w j : V))‖ ^ 2

/-- The formula for projected-tail energy. -/
theorem xzEnergy_def {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (w : ∀ i, W i) :
    xzEnergy W w =
      ∑ i, ‖(W i).starProjection (∑ j ∈ Finset.univ.filter (i < ·), (w j : V))‖ ^ 2 := (rfl)

/-- Projected-tail energy splits into the contribution of the first subspace and
the energy for the remaining family. -/
theorem xzEnergy_succ {n : ℕ} (W : Fin (n + 1) → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (w : ∀ i, W i) :
    xzEnergy W w =
      ‖(W 0).starProjection (∑ j : Fin n, (w j.succ : V))‖ ^ 2 +
        xzEnergy (fun j : Fin n => W j.succ) (fun j => w j.succ) := by
  simp [xzEnergy_def, Finset.sum_filter, Fin.sum_univ_succ]

/-- The squared energy of the transformed tuple is the energy of its sum plus the
sum of the squared norms of the projections of its strictly later components. -/
theorem sum_norm_sq_xzTail {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (w : ∀ i, W i) :
    ∑ i, ‖xzTail W w i‖ ^ 2 = ‖∑ i, (w i : V)‖ ^ 2 + xzEnergy W w := by
  induction n with
  | zero => simp [xzEnergy_def]
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, xzEnergy_succ]
    simp only [xzTail_zero, xzTail_succ]
    rw [ih, ← Submodule.norm_coe, Submodule.coe_add,
      Submodule.coe_orthogonalProjectionOnto_apply]
    rw [norm_add_sq (𝕜 := 𝕜), norm_add_sq (𝕜 := 𝕜)]
    have hinner := (W 0).inner_orthogonalProjectionOnto_eq_of_mem_left (w 0)
      (∑ j : Fin n, (w j.succ : V))
    simp only [Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply] at hinner
    rw [hinner]
    ring

/-- The infimum of projected-tail energies over all decompositions of a vector. -/
noncomputable def xzMinEnergy {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (v : V) : ℝ :=
  sInf {s : ℝ | ∃ w : ∀ i, W i, v = ∑ i, (w i : V) ∧ s = xzEnergy W w}

/-- The defining formula of the minimum-energy function. -/
theorem xzMinEnergy_def {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (v : V) :
    xzMinEnergy W v =
      sInf {s : ℝ | ∃ w : ∀ i, W i, v = ∑ i, (w i : V) ∧ s = xzEnergy W w} := (rfl)

/-- The projected-tail energy of every decomposition is nonnegative. -/
theorem xzEnergy_nonneg {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (w : ∀ i, W i) : 0 ≤ xzEnergy W w := by
  rw [xzEnergy_def]
  positivity

/-- The infimum of projected-tail energies is nonnegative, including when there are
no decompositions (when the real infimum is zero). -/
theorem xzMinEnergy_nonneg {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (v : V) : 0 ≤ xzMinEnergy W v := by
  rw [xzMinEnergy_def]
  exact Real.sInf_nonneg (by rintro t ⟨w, -, rfl⟩; exact xzEnergy_nonneg W w)

/-- The minimum projected-tail energy is bounded by the energy of any decomposition. -/
theorem xzMinEnergy_le_xzEnergy {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (w : ∀ i, W i) {v : V}
    (hv : v = ∑ i, (w i : V)) : xzMinEnergy W v ≤ xzEnergy W w := by
  rw [xzMinEnergy_def]
  refine csInf_le ?_ ?_
  · exact ⟨0, by rintro t ⟨z, -, rfl⟩; exact xzEnergy_nonneg W z⟩
  · exact ⟨w, hv, rfl⟩

/-- The Xu–Zikatanov constant: the supremum over unit vectors of the infimum of
the projected-tail energy over all subspace decompositions of that vector. -/
noncomputable def xzConstant {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] : ℝ :=
  sSup (xzMinEnergy W '' {v : V | ‖v‖ = 1})

/-- The formula for the Xu–Zikatanov constant in terms of the minimum-energy function. -/
theorem xzConstant_def {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] :
    xzConstant W = sSup (xzMinEnergy W '' {v : V | ‖v‖ = 1}) := (rfl)

/-- The Xu–Zikatanov constant is nonnegative. -/
theorem xzConstant_nonneg {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] : 0 ≤ xzConstant W := by
  rw [xzConstant_def]
  exact Real.sSup_nonneg (by rintro t ⟨v, -, rfl⟩; exact xzMinEnergy_nonneg W v)

/-- The sum of the adjoints of the individual corrections, acting on the projected tails
of a decomposition, recovers the sum of that decomposition. -/
theorem sum_adjoint_sweepCorrection_xzTail [CompleteSpace V] {n : ℕ}
    (W : Fin n → Submodule 𝕜 V) [∀ i, CompleteSpace (W i)] (w : ∀ i, W i) :
    ∑ i, adjoint (sweepCorrection W i) (xzTail W w i) = ∑ i, (w i : V) := by
  apply ext_inner_left 𝕜
  intro x
  simp only [inner_sum, adjoint_inner_right]
  simpa only [inner_sum] using sum_inner_sweepCorrection_xzTail W w x

end Orthogonal

section Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

/-- The quadratic form of the sum of the individual correction Gram operators is the
energy lost in the sweep. -/
theorem inner_sum_schwarzOp_sweepCorrection [CompleteSpace V] (W : Fin n → Submodule ℝ V)
    [∀ i, CompleteSpace (W i)] (x : V) :
    ⟪(∑ i, schwarzOp (fun j => adjoint (sweepCorrection W j)) i) x, x⟫_ℝ =
      ‖x‖ ^ 2 - ‖sweep (fun i => (W i).starProjection) x‖ ^ 2 := by
  rw [inner_sum_schwarzOp_apply_self]
  simp only [adjoint_adjoint]
  linarith [norm_sq_sweep_add_sum_norm_sq_sweepCorrection W x]

/-- The squared norm of a vector times one minus the squared sweep norm is a lower
bound for the energy lost in the sweep. -/
theorem mul_norm_sq_le_re_inner_sum_schwarzOp_sweepCorrection [CompleteSpace V]
    (W : Fin n → Submodule ℝ V) [∀ i, CompleteSpace (W i)] (x : V) :
    (1 - ‖sweep (fun i => (W i).starProjection)‖ ^ 2) * ‖x‖ ^ 2 ≤
      RCLike.re ⟪(∑ i, schwarzOp (fun j => adjoint (sweepCorrection W j)) i) x, x⟫_ℝ := by
  rw [RCLike.re_to_real, inner_sum_schwarzOp_sweepCorrection]
  have h := pow_le_pow_left₀ (norm_nonneg _) ((sweep fun i => (W i).starProjection).le_opNorm x) 2
  rw [mul_pow] at h
  linarith

variable [FiniteDimensional ℝ V]

/-- The least projected-tail energy is the quadratic form of the inverse correction Gram
operator, minus the squared norm of the vector, for a spanning family. -/
theorem isLeast_xzEnergy (W : Fin n → Submodule ℝ V) (hW : ⨆ i, W i = ⊤) (v : V) :
    IsLeast {s : ℝ | ∃ w : ∀ i, W i, v = ∑ i, (w i : V) ∧ s = xzEnergy W w}
      (⟪Ring.inverse (∑ i, schwarzOp (fun j => adjoint (sweepCorrection W j)) i) v, v⟫_ℝ -
        ‖v‖ ^ 2) := by
  let Rt := fun j => adjoint (sweepCorrection W j)
  have hd := one_sub_norm_sweep_sq_pos W hW
  have hu : IsUnit (∑ i, schwarzOp Rt i) :=
    isUnit_of_coercive _ hd (mul_norm_sq_le_re_inner_sum_schwarzOp_sweepCorrection W)
  have hmin := isLeast_inner_ringInverse_sum_schwarzOp hu v
  obtain ⟨⟨g, hg, he⟩, hle⟩ := hmin
  obtain ⟨w, hw⟩ := (xzTail_bijective W).2 g
  have hv : v = ∑ i, (w i : V) := by
    rw [hg, ← hw, sum_adjoint_sweepCorrection_xzTail W w]
  refine ⟨⟨w, hv, ?_⟩, ?_⟩
  · rw [← hw, sum_norm_sq_xzTail, ← hv] at he
    linarith
  · rintro t ⟨z, hz, rfl⟩
    have hb := hle (a := ∑ i, ‖xzTail W z i‖ ^ 2)
      ⟨xzTail W z, hz.trans (sum_adjoint_sweepCorrection_xzTail W z).symm, rfl⟩
    rw [sum_norm_sq_xzTail, ← hz] at hb
    linarith

/-- For a spanning family, the minimum energy is the quadratic form of the inverse
correction Gram operator minus the squared norm. -/
theorem xzMinEnergy_eq (W : Fin n → Submodule ℝ V) (hW : ⨆ i, W i = ⊤) (v : V) :
    xzMinEnergy W v =
      ⟪Ring.inverse (∑ i, schwarzOp (fun j => adjoint (sweepCorrection W j)) i) v, v⟫_ℝ -
        ‖v‖ ^ 2 :=
  (isLeast_xzEnergy W hW v).csInf_eq

/-- For a spanning family, some decomposition achieves the infimum of projected-tail energies. -/
theorem exists_xzEnergy_eq_xzMinEnergy (W : Fin n → Submodule ℝ V)
    (hW : ⨆ i, W i = ⊤) (v : V) :
    ∃ w : ∀ i, W i, v = ∑ i, (w i : V) ∧ xzEnergy W w = xzMinEnergy W v := by
  obtain ⟨w, hw, he⟩ := (isLeast_xzEnergy W hW v).1
  exact ⟨w, hw, he.symm.trans (xzMinEnergy_eq W hW v).symm⟩

/-- For a spanning family, the least projected-tail energy is bounded by the squared
norm of the vector times the reciprocal loss constant minus one. -/
theorem xzMinEnergy_le (W : Fin n → Submodule ℝ V) (hW : ⨆ i, W i = ⊤) (v : V) :
    xzMinEnergy W v ≤
      (1 / (1 - ‖sweep (fun i => (W i).starProjection)‖ ^ 2) - 1) * ‖v‖ ^ 2 := by
  let S := ∑ i, schwarzOp (fun j => adjoint (sweepCorrection W j)) i
  have hd := one_sub_norm_sweep_sq_pos W hW
  rw [xzMinEnergy_eq W hW v]
  have hb := S.norm_ringInverse_apply_le_of_coercive hd
    (mul_norm_sq_le_re_inner_sum_schwarzOp_sweepCorrection W) v
  have hi := (real_inner_le_norm (Ring.inverse S v) v).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg v))
  calc
    _ ≤ ‖v‖ / (1 - ‖sweep (fun i => (W i).starProjection)‖ ^ 2) * ‖v‖ - ‖v‖ ^ 2 :=
      sub_le_sub_right hi _
    _ = _ := by ring

/-- The minimum projected-tail energy on the unit sphere is bounded above for a spanning
family, with the reciprocal of the loss constant minus one as an upper bound. -/
theorem mem_upperBounds_xzMinEnergy_image (W : Fin n → Submodule ℝ V) (hW : ⨆ i, W i = ⊤) :
    1 / (1 - ‖sweep (fun i => (W i).starProjection)‖ ^ 2) - 1 ∈
      upperBounds (xzMinEnergy W '' {v : V | ‖v‖ = 1}) := by
  rintro _ ⟨v, hv, rfl⟩
  rw [Set.mem_ofPred_eq] at hv
  simpa only [hv, one_pow, mul_one] using xzMinEnergy_le W hW v

/-- The Xu–Zikatanov constant of a spanning family is at most the reciprocal of the
loss constant minus one. -/
theorem xzConstant_le (W : Fin n → Submodule ℝ V) (hW : ⨆ i, W i = ⊤) :
    xzConstant W ≤ 1 / (1 - ‖sweep (fun i => (W i).starProjection)‖ ^ 2) - 1 := by
  rw [xzConstant_def]
  refine Real.sSup_le (mem_upperBounds_xzMinEnergy_image W hW) ?_
  rw [sub_nonneg, le_div_iff₀ (one_sub_norm_sweep_sq_pos W hW)]
  nlinarith

/-- For any unit vector, the minimum projected-tail energy is at most the
Xu–Zikatanov constant of a spanning family. -/
theorem xzMinEnergy_le_xzConstant (W : Fin n → Submodule ℝ V) (hW : ⨆ i, W i = ⊤)
    (v : V) (hv : ‖v‖ = 1) : xzMinEnergy W v ≤ xzConstant W := by
  rw [xzConstant_def]
  exact le_csSup ⟨_, mem_upperBounds_xzMinEnergy_image W hW⟩ ⟨v, hv, rfl⟩

/-- The energy loss on each unit vector is at least the reciprocal of one plus
the Xu–Zikatanov constant. -/
theorem one_div_one_add_xzConstant_le_one_sub_norm_sweep_apply_sq
    (W : Fin n → Submodule ℝ V) (hW : ⨆ i, W i = ⊤) (x : V) (hx : ‖x‖ = 1) :
    1 / (1 + xzConstant W) ≤ 1 - ‖sweep (fun i => (W i).starProjection) x‖ ^ 2 := by
  obtain ⟨w, hw, he⟩ := exists_xzEnergy_eq_xzMinEnergy W hW x
  have hle := xzMinEnergy_le_xzConstant W hW x hx
  rw [← he] at hle
  have hcs := inner_sum_apply_sq_le (fun j => adjoint (sweepCorrection W j)) x (xzTail W w)
  rw [sum_adjoint_sweepCorrection_xzTail, sum_norm_sq_xzTail, ← hw] at hcs
  simp only [real_inner_self_eq_norm_sq, inner_sum_schwarzOp_sweepCorrection] at hcs
  have hloss : 0 ≤ ‖x‖ ^ 2 - ‖sweep (fun i => (W i).starProjection) x‖ ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (norm_sweep_apply_le W x) 2)
  have hcpos : 0 < 1 + xzConstant W := by linarith [xzConstant_nonneg W]
  apply (div_le_iff₀ hcpos).2
  calc
    1 ≤ (1 + xzEnergy W w) * (1 - ‖sweep (fun i => (W i).starProjection) x‖ ^ 2) := by
      simpa only [hx, one_pow] using hcs
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add_right hle 1)
      (by simpa only [hx, one_pow] using hloss)
    _ = _ := mul_comm _ _

/-- The exact successive subspace correction identity of Xu and Zikatanov for a spanning
family of subspaces in a finite-dimensional real inner product space. The squared operator
norm of the sweep is one minus the reciprocal of one plus the Xu–Zikatanov constant, and
the sweep is a strict contraction. -/
theorem norm_sweep_sq_eq_xuZikatanov (W : Fin n → Submodule ℝ V) (hW : ⨆ i, W i = ⊤) :
    ‖sweep (fun i => (W i).starProjection)‖ ^ 2 = 1 - 1 / (1 + xzConstant W) ∧
      ‖sweep (fun i => (W i).starProjection)‖ < 1 := by
  let E := sweep (fun i => (W i).starProjection)
  have hE : ‖E‖ < 1 := norm_sweep_lt_one_of_iSup_eq_top W hW
  have hd : 0 < 1 - ‖E‖ ^ 2 := one_sub_norm_sweep_sq_pos W hW
  have hc0 := xzConstant_nonneg W
  have hc := xzConstant_le W hW
  have hcpos : 0 < 1 + xzConstant W := by linarith
  refine ⟨le_antisymm ?_ ?_, hE⟩
  · have hb : 0 ≤ 1 - 1 / (1 + xzConstant W) := by
      rw [sub_nonneg, div_le_iff₀ hcpos]
      linarith
    have hn : ‖E‖ ≤ Real.sqrt (1 - 1 / (1 + xzConstant W)) := by
      refine E.opNorm_le_of_unit_norm (Real.sqrt_nonneg _) fun x hx => ?_
      apply Real.le_sqrt_of_sq_le
      linarith [one_div_one_add_xzConstant_le_one_sub_norm_sweep_apply_sq W hW x hx]
    simpa only [Real.sq_sqrt hb] using pow_le_pow_left₀ (norm_nonneg E) hn 2
  · have hc' : 1 + xzConstant W ≤ 1 / (1 - ‖E‖ ^ 2) := by linarith
    have hrec := (le_div_iff₀ hd).mp hc'
    have h : 1 - ‖E‖ ^ 2 ≤ 1 / (1 + xzConstant W) :=
      (le_div_iff₀ hcpos).2 (by nlinarith)
    linarith

end Real

end TauCeti
