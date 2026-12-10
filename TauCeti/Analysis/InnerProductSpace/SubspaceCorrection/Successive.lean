/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SubspaceCorrection.AbstractSchwarz
public import TauCeti.Analysis.InnerProductSpace.SubspaceCorrection.Sweep

/-!
# Successive subspace correction

A sweep of corrections applies the complementary operators in increasing index order.
For orthogonal projections the loss of squared norm is the sum of squared norms of the
individual corrections. In finite dimension a spanning family of subspaces gives a strictly
contractive sweep. For spanning families in finite-dimensional real inner product spaces,
the Xu–Zikatanov identity expresses the squared sweep norm in terms of the supremum over
unit vectors of their minimum projected-tail energies.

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

section Orthogonal

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- The projection onto a correction subspace of the sum of strictly later components. -/
noncomputable def xzProjectedTail {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (w : ∀ i, W i) (i : Fin n) : W i :=
  (W i).orthogonalProjectionOnto (∑ j ∈ Finset.Ioi i, (w j : V))

/-- The formula for the strictly later projected tail. -/
theorem xzProjectedTail_apply {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (w : ∀ i, W i) (i : Fin n) :
    xzProjectedTail W w i = (W i).orthogonalProjectionOnto (∑ j ∈ Finset.Ioi i, (w j : V)) :=
  (rfl)

/-- The triangular transformation of a subspace decomposition: its component at index
`i` is the projection onto `W i` of the sum of components at indices at least `i`. -/
noncomputable def xzTail {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (w : ∀ i, W i) (i : Fin n) :
    W i :=
  w i + xzProjectedTail W w i

/-- The component of the triangular transformation at index `i`. -/
theorem xzTail_apply {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (w : ∀ i, W i) (i : Fin n) :
    xzTail W w i =
      w i + (W i).orthogonalProjectionOnto (∑ j ∈ Finset.Ioi i, (w j : V)) := (rfl)

/-- The first component of the triangular transformation. -/
@[simp] theorem xzTail_zero {n : ℕ} (W : Fin (n + 1) → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (w : ∀ i, W i) :
    xzTail W w 0 = w 0 + (W 0).orthogonalProjectionOnto (∑ j : Fin n, (w j.succ : V)) := by
  simp [xzTail_apply]

/-- The remaining components are the triangular transformation on the tail family. -/
@[simp] theorem xzTail_succ {n : ℕ} (W : Fin (n + 1) → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (w : ∀ i, W i)
    (i : Fin n) :
    xzTail W w i.succ = xzTail (fun j : Fin n => W j.succ) (fun j => w j.succ) i := by
  simp [xzTail_apply, Fin.sum_Ioi_succ]

/-- The triangular transformation is bijective on the space of decomposition tuples;
its strictly upper triangular part couples each component only to later components. -/
theorem xzTail_bijective {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] :
    Function.Bijective (xzTail W) := by
  induction n with
  | zero =>
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun w => ⟨w, Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    let e := (Fin.consEquiv (fun i => W i)).symm.trans
      ((Equiv.prodCongrLeft fun w : ∀ i : Fin n, W i.succ =>
        Equiv.addRight ((W 0).orthogonalProjectionOnto (∑ j, (w j : V)))).trans
        ((Equiv.prodCongr (Equiv.refl (W 0))
          (Equiv.ofBijective _ (ih (fun i => W i.succ)))).trans (Fin.consEquiv (fun i => W i))))
    have he : (e : (∀ i, W i) → ∀ i, W i) = xzTail W := by
      funext w i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [e, Fin.tail]
      · simp [e, Fin.tail_def, Equiv.coe_ofBijective]
    rw [← he]
    exact e.bijective

/-- Pairing the individual sweep corrections with the transformed components `xzTail W w i`
recovers the inner product of the initial error with the sum of the original components. -/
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

/-- For each index, project the sum of all strictly later components onto that
subspace, take the squared norm, and sum these squared norms over the indices. -/
noncomputable def xzEnergy {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (w : ∀ i, W i) : ℝ :=
  ∑ i, ‖xzProjectedTail W w i‖ ^ 2

/-- The formula for projected-tail energy. -/
theorem xzEnergy_def {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (w : ∀ i, W i) :
    xzEnergy W w =
      ∑ i, ‖(W i).starProjection (∑ j ∈ Finset.Ioi i, (w j : V))‖ ^ 2 := by
  simp only [xzEnergy, xzProjectedTail_apply, ← Submodule.norm_coe,
    Submodule.coe_orthogonalProjectionOnto_apply]

/-- An empty decomposition has zero projected-tail energy. -/
@[simp] theorem xzEnergy_zero (W : Fin 0 → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (w : ∀ i, W i) : xzEnergy W w = 0 := by
  simp [xzEnergy_def]

/-- Projected-tail energy splits into the contribution of the first subspace and
the energy for the remaining family. -/
@[simp] theorem xzEnergy_succ {n : ℕ} (W : Fin (n + 1) → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (w : ∀ i, W i) :
    xzEnergy W w =
      ‖(W 0).starProjection (∑ j : Fin n, (w j.succ : V))‖ ^ 2 +
        xzEnergy (fun j : Fin n => W j.succ) (fun j => w j.succ) := by
  simp [xzEnergy_def, Fin.sum_univ_succ, Fin.sum_Ioi_succ]

/-- The sum of squared norms of the transformed components equals the squared norm
of the sum of the original components plus their projected-tail energy. -/
theorem sum_norm_sq_xzTail {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (w : ∀ i, W i) :
    ∑ i, ‖xzTail W w i‖ ^ 2 = ‖∑ i, (w i : V)‖ ^ 2 + xzEnergy W w := by
  induction n with
  | zero => simp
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

/-- The infimum of projected-tail energies over all decompositions of a vector,
or zero if there is no decomposition. -/
noncomputable def xzInfEnergy {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (v : V) : ℝ :=
  sInf {s : ℝ | ∃ w : ∀ i, W i, v = ∑ i, (w i : V) ∧ s = xzEnergy W w}

/-- The defining formula of the infimal-energy function. -/
theorem xzInfEnergy_def {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (v : V) :
    xzInfEnergy W v =
      sInf {s : ℝ | ∃ w : ∀ i, W i, v = ∑ i, (w i : V) ∧ s = xzEnergy W w} := (rfl)

/-- The projected-tail energy of every decomposition is nonnegative. -/
theorem xzEnergy_nonneg {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (w : ∀ i, W i) : 0 ≤ xzEnergy W w := by
  rw [xzEnergy_def]
  positivity

/-- The infimum of projected-tail energies is nonnegative, including when there are
no decompositions (when the real infimum is zero). -/
theorem xzInfEnergy_nonneg {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (v : V) : 0 ≤ xzInfEnergy W v := by
  rw [xzInfEnergy_def]
  exact Real.sInf_nonneg (by rintro t ⟨w, -, rfl⟩; exact xzEnergy_nonneg W w)

/-- The infimal projected-tail energy is bounded by the energy of any decomposition. -/
theorem xzInfEnergy_le_xzEnergy {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (w : ∀ i, W i) {v : V}
    (hv : v = ∑ i, (w i : V)) : xzInfEnergy W v ≤ xzEnergy W w := by
  rw [xzInfEnergy_def]
  refine csInf_le ?_ ?_
  · exact ⟨0, by rintro t ⟨z, -, rfl⟩; exact xzEnergy_nonneg W z⟩
  · exact ⟨w, hv, rfl⟩

/-- A lower bound on the infimal energy is exactly a bound for every decomposition,
provided at least one decomposition exists. -/
theorem le_xzInfEnergy_iff {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] {v : V} {c : ℝ}
    (hv : ∃ w : ∀ i, W i, v = ∑ i, (w i : V)) :
    c ≤ xzInfEnergy W v ↔ ∀ w : ∀ i, W i, v = ∑ i, (w i : V) → c ≤ xzEnergy W w := by
  rw [xzInfEnergy_def, le_csInf_iff]
  · constructor
    · intro h w hw
      exact h _ ⟨w, hw, rfl⟩
    · rintro h t ⟨w, hw, rfl⟩
      exact h w hw
  · exact ⟨0, by rintro t ⟨w, -, rfl⟩; exact xzEnergy_nonneg W w⟩
  · obtain ⟨w, hw⟩ := hv
    exact ⟨xzEnergy W w, w, hw, rfl⟩

/-- The Xu–Zikatanov constant: the supremum over unit vectors of the infimum of
the projected-tail energy over all subspace decompositions of that vector.
The definition is restricted to finite-dimensional spaces; the real supremum of an
empty or unbounded set of energies is zero. -/
noncomputable def xzConstant [FiniteDimensional 𝕜 V] {n : ℕ} (W : Fin n → Submodule 𝕜 V) : ℝ :=
  sSup (xzInfEnergy W '' {v : V | ‖v‖ = 1})

/-- The formula for the Xu–Zikatanov constant in terms of the infimal-energy function. -/
theorem xzConstant_def [FiniteDimensional 𝕜 V] {n : ℕ} (W : Fin n → Submodule 𝕜 V) :
    xzConstant W = sSup (xzInfEnergy W '' {v : V | ‖v‖ = 1}) := (rfl)

/-- The Xu–Zikatanov constant is nonnegative. -/
theorem xzConstant_nonneg [FiniteDimensional 𝕜 V] {n : ℕ} (W : Fin n → Submodule 𝕜 V) :
    0 ≤ xzConstant W := by
  rw [xzConstant_def]
  exact Real.sSup_nonneg (by rintro t ⟨v, -, rfl⟩; exact xzInfEnergy_nonneg W v)

/-- The sum of the adjoints of the individual corrections, acting on the transformed components
`xzTail W w i` (including the current component), recovers the sum of the original decomposition. -/
theorem sum_adjoint_sweepCorrection_xzTail [CompleteSpace V] {n : ℕ}
    (W : Fin n → Submodule 𝕜 V) [∀ i, CompleteSpace (W i)] (w : ∀ i, W i) :
    ∑ i, adjoint (sweepCorrection W i) (xzTail W w i) = ∑ i, (w i : V) := by
  apply ext_inner_left 𝕜
  intro x
  simp only [inner_sum, adjoint_inner_right]
  simpa only [inner_sum] using sum_inner_sweepCorrection_xzTail W w x

/-- For any unit vector, the minimum projected-tail energy is at most the
Xu–Zikatanov constant when the unit-vector energies are bounded above. -/
theorem xzInfEnergy_le_xzConstant [FiniteDimensional 𝕜 V] {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    (hW : BddAbove (xzInfEnergy W '' {v : V | ‖v‖ = 1}))
    (v : V) (hv : ‖v‖ = 1) : xzInfEnergy W v ≤ xzConstant W := by
  rw [xzConstant_def]
  exact le_csSup hW ⟨v, hv, rfl⟩

/-- A nonnegative bound on the Xu–Zikatanov constant is exactly a uniform bound
on the infimal energy of unit vectors. -/
theorem xzConstant_le_iff [FiniteDimensional 𝕜 V] {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    (hW : BddAbove (xzInfEnergy W '' {v : V | ‖v‖ = 1}))
    {c : ℝ} (hc : 0 ≤ c) :
    xzConstant W ≤ c ↔ ∀ v : V, ‖v‖ = 1 → xzInfEnergy W v ≤ c := by
  constructor
  · intro h v hv
    exact (xzInfEnergy_le_xzConstant W hW v hv).trans h
  · intro h
    rw [xzConstant_def]
    exact Real.sSup_le (by rintro t ⟨v, hv, rfl⟩; exact h v hv) hc

end Orthogonal

section Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

/-- The quadratic form of the sum of the individual correction Gram operators is the
energy lost in the sweep. -/
theorem inner_sum_schwarzOp_adjoint_sweepCorrection_apply_self [CompleteSpace V]
    (W : Fin n → Submodule ℝ V)
    [∀ i, CompleteSpace (W i)] (x : V) :
    ⟪(∑ i, schwarzOp (fun j => adjoint (sweepCorrection W j)) i) x, x⟫_ℝ =
      ‖x‖ ^ 2 - ‖sweep (fun i => (W i).starProjection) x‖ ^ 2 := by
  rw [inner_sum_schwarzOp_apply_self]
  simp only [adjoint_adjoint]
  linarith [norm_sweep_apply_sq_add_sum_norm_sweepCorrection_apply_sq W x]

/-- The sum of the correction Gram operators is the identity minus the sweep Gram operator. -/
theorem sum_schwarzOp_adjoint_sweepCorrection [CompleteSpace V]
    (W : Fin n → Submodule ℝ V) [∀ i, CompleteSpace (W i)] :
    ∑ i, schwarzOp (fun j => adjoint (sweepCorrection W j)) i =
      1 - adjoint (sweep (fun i => (W i).starProjection)) *
        sweep (fun i => (W i).starProjection) := by
  let S := ∑ i, schwarzOp (fun j => adjoint (sweepCorrection W j)) i
  let E := sweep (fun i => (W i).starProjection)
  let T := 1 - adjoint E * E
  have hS (x y : V) : ⟪S x, y⟫_ℝ = ⟪S y, x⟫_ℝ := by
    simp only [S, sum_apply, sum_inner, inner_schwarzOp_apply]
    exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  have hT (x y : V) : ⟪T x, y⟫_ℝ = ⟪T y, x⟫_ℝ := by
    simp only [T, sub_apply, one_apply_eq_self, inner_sub_left, mul_def, comp_apply,
      adjoint_inner_left]
    rw [real_inner_comm x y, real_inner_comm (E x) (E y)]
  have h (x : V) : ⟪S x, x⟫_ℝ = ⟪T x, x⟫_ℝ := by
    rw [inner_sum_schwarzOp_adjoint_sweepCorrection_apply_self]
    simp only [T, sub_apply, one_apply_eq_self, inner_sub_left, mul_def, comp_apply,
      adjoint_inner_left, real_inner_self_eq_norm_sq, E]
  change S = T
  ext x
  apply ext_inner_right ℝ
  intro y
  have hxy := h (x + y)
  simp only [map_add, inner_add_left, inner_add_right] at hxy
  linarith [h x, h y, hS x y, hT x y]

/-- The squared norm of a vector times one minus the squared sweep norm is a lower
bound for the energy lost in the sweep. -/
theorem mul_norm_sq_le_re_inner_sum_schwarzOp_adjoint_sweepCorrection_apply_self [CompleteSpace V]
    (W : Fin n → Submodule ℝ V) [∀ i, CompleteSpace (W i)] (x : V) :
    (1 - ‖sweep (fun i => (W i).starProjection)‖ ^ 2) * ‖x‖ ^ 2 ≤
      RCLike.re ⟪(∑ i, schwarzOp (fun j => adjoint (sweepCorrection W j)) i) x, x⟫_ℝ := by
  rw [RCLike.re_to_real, inner_sum_schwarzOp_adjoint_sweepCorrection_apply_self]
  have h := pow_le_pow_left₀ (norm_nonneg _) ((sweep fun i => (W i).starProjection).le_opNorm x) 2
  rw [mul_pow] at h
  linarith

/-- Feasible projected-tail energies are the shifted squared energies of the transformed
decompositions for the adjoint correction operators. -/
private theorem xzEnergy_set_eq [CompleteSpace V]
    (W : Fin n → Submodule ℝ V)
    [∀ i, CompleteSpace (W i)] (v : V) :
    (fun t : ℝ => t - ‖v‖ ^ 2) ''
      {t : ℝ | ∃ g : ∀ i, W i, v = ∑ i, adjoint (sweepCorrection W i) (g i) ∧
        t = ∑ i, ‖g i‖ ^ 2} =
      {t : ℝ | ∃ w : ∀ i, W i, v = ∑ i, (w i : V) ∧ t = xzEnergy W w} := by
  have shift (w : ∀ i, W i) (hw : v = ∑ i, (w i : V)) :
      (∑ i, ‖xzTail W w i‖ ^ 2) - ‖v‖ ^ 2 = xzEnergy W w := by
    rw [sum_norm_sq_xzTail, ← hw]
    ring
  ext t
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    obtain ⟨w, rfl⟩ := (xzTail_bijective W).2 g
    have hv := hg.trans (sum_adjoint_sweepCorrection_xzTail W w)
    exact ⟨w, hv, shift w hv⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨xzTail W w, hw.trans (sum_adjoint_sweepCorrection_xzTail W w).symm, rfl⟩,
      shift w hw⟩

section Complete

variable [CompleteSpace V]

/-- The least projected-tail energy is the quadratic form of the inverse correction Gram
operator, minus the squared norm of the vector, for a strictly contractive sweep. -/
theorem isLeast_xzEnergy (W : Fin n → Submodule ℝ V) [∀ i, CompleteSpace (W i)]
    (hd : 0 < 1 - ‖sweep (fun i => (W i).starProjection)‖ ^ 2) (v : V) :
    IsLeast {s : ℝ | ∃ w : ∀ i, W i, v = ∑ i, (w i : V) ∧ s = xzEnergy W w}
      (⟪Ring.inverse (∑ i, schwarzOp (fun j => adjoint (sweepCorrection W j)) i) v, v⟫_ℝ -
        ‖v‖ ^ 2) := by
  let Rt := fun j => adjoint (sweepCorrection W j)
  have hu : IsUnit (∑ i, schwarzOp Rt i) :=
    isUnit_of_coercive _ hd
      (mul_norm_sq_le_re_inner_sum_schwarzOp_adjoint_sweepCorrection_apply_self W)
  have hmin := isLeast_inner_ringInverse_sum_schwarzOp hu v
  have hm : Monotone (fun t : ℝ => t - ‖v‖ ^ 2) := fun _ _ h => sub_le_sub_right h _
  have h := hm.map_isLeast hmin
  rwa [xzEnergy_set_eq W v] at h

/-- For a strictly contractive sweep, the minimum energy is the quadratic form of the inverse
correction Gram operator minus the squared norm. -/
theorem xzInfEnergy_eq (W : Fin n → Submodule ℝ V) [∀ i, CompleteSpace (W i)]
    (hd : 0 < 1 - ‖sweep (fun i => (W i).starProjection)‖ ^ 2) (v : V) :
    xzInfEnergy W v =
      ⟪Ring.inverse (∑ i, schwarzOp (fun j => adjoint (sweepCorrection W j)) i) v, v⟫_ℝ -
        ‖v‖ ^ 2 := by
  rw [xzInfEnergy_def]
  exact (isLeast_xzEnergy W hd v).csInf_eq

/-- For a strictly contractive sweep, some decomposition achieves the infimum of
projected-tail energies. -/
theorem exists_xzEnergy_eq_xzInfEnergy (W : Fin n → Submodule ℝ V) [∀ i, CompleteSpace (W i)]
    (hd : 0 < 1 - ‖sweep (fun i => (W i).starProjection)‖ ^ 2) (v : V) :
    ∃ w : ∀ i, W i, v = ∑ i, (w i : V) ∧ xzEnergy W w = xzInfEnergy W v := by
  obtain ⟨w, hw, he⟩ := (isLeast_xzEnergy W hd v).1
  exact ⟨w, hw, he.symm.trans (xzInfEnergy_eq W hd v).symm⟩

/-- For a strictly contractive sweep, the least projected-tail energy is bounded by the squared
norm of the vector times the reciprocal loss constant minus one. -/
theorem xzInfEnergy_le (W : Fin n → Submodule ℝ V) [∀ i, CompleteSpace (W i)]
    (hd : 0 < 1 - ‖sweep (fun i => (W i).starProjection)‖ ^ 2) (v : V) :
    xzInfEnergy W v ≤
      (1 / (1 - ‖sweep (fun i => (W i).starProjection)‖ ^ 2) - 1) * ‖v‖ ^ 2 := by
  let S := ∑ i, schwarzOp (fun j => adjoint (sweepCorrection W j)) i
  rw [xzInfEnergy_eq W hd v]
  have hb := S.norm_ringInverse_apply_le_of_coercive hd
    (mul_norm_sq_le_re_inner_sum_schwarzOp_adjoint_sweepCorrection_apply_self W) v
  have hi := (real_inner_le_norm (Ring.inverse S v) v).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg v))
  calc
    _ ≤ ‖v‖ / (1 - ‖sweep (fun i => (W i).starProjection)‖ ^ 2) * ‖v‖ - ‖v‖ ^ 2 :=
      sub_le_sub_right hi _
    _ = _ := by ring

/-- The minimum projected-tail energy on the unit sphere is bounded above for a strictly contractive
sweep, with the reciprocal of the loss constant minus one as an upper bound. -/
theorem mem_upperBounds_xzInfEnergy_image (W : Fin n → Submodule ℝ V) [∀ i, CompleteSpace (W i)]
    (hd : 0 < 1 - ‖sweep (fun i => (W i).starProjection)‖ ^ 2) :
    1 / (1 - ‖sweep (fun i => (W i).starProjection)‖ ^ 2) - 1 ∈
      upperBounds (xzInfEnergy W '' {v : V | ‖v‖ = 1}) := by
  rintro _ ⟨v, hv, rfl⟩
  rw [Set.mem_ofPred_eq] at hv
  simpa only [hv, one_pow, mul_one] using xzInfEnergy_le W hd v

end Complete

variable [FiniteDimensional ℝ V]

/-- The Xu–Zikatanov constant of a spanning family is at most the reciprocal of the
loss constant minus one. -/
theorem xzConstant_le (W : Fin n → Submodule ℝ V) (hW : ⨆ i, W i = ⊤) :
    xzConstant W ≤ 1 / (1 - ‖sweep (fun i => (W i).starProjection)‖ ^ 2) - 1 := by
  rw [xzConstant_def]
  refine Real.sSup_le (mem_upperBounds_xzInfEnergy_image W (one_sub_norm_sweep_sq_pos W hW)) ?_
  rw [sub_nonneg, le_div_iff₀ (one_sub_norm_sweep_sq_pos W hW)]
  nlinarith

/-- For a spanning family, the Xu–Zikatanov constant bounds the infimal energy
of arbitrary vectors after multiplying by their squared norms. -/
theorem xzConstant_le_iff_forall (W : Fin n → Submodule ℝ V) (hW : ⨆ i, W i = ⊤)
    {c : ℝ} (hc : 0 ≤ c) :
    xzConstant W ≤ c ↔ ∀ v : V, xzInfEnergy W v ≤ c * ‖v‖ ^ 2 := by
  have hd := one_sub_norm_sweep_sq_pos W hW
  have hbd : BddAbove (xzInfEnergy W '' {v : V | ‖v‖ = 1}) :=
    ⟨_, mem_upperBounds_xzInfEnergy_image W hd⟩
  rw [xzConstant_le_iff W hbd hc]
  constructor
  · intro h v
    by_cases hv : v = 0
    · simp [hv, xzInfEnergy_eq W hd]
    · let u := ‖v‖⁻¹ • v
      have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hu : ‖u‖ = 1 := by
        simp [u, norm_smul, hn]
      have he : ‖v‖ • u = v := by simp [u, smul_smul, hn]
      have hs : xzInfEnergy W v = xzInfEnergy W u * ‖v‖ ^ 2 := by
        rw [xzInfEnergy_eq W hd, xzInfEnergy_eq W hd]
        conv_lhs => rw [← he]
        simp only [map_smul, real_inner_smul_left, real_inner_smul_right, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v), hu, one_pow, mul_one]
        ring
      rw [hs]
      exact mul_le_mul_of_nonneg_right (h u hu) (sq_nonneg _)
  · intro h v hv
    simpa only [hv, one_pow, mul_one] using h v

/-- For a spanning family, the energy loss on each unit vector is at least the reciprocal of
one plus the Xu–Zikatanov constant. -/
theorem one_div_one_add_xzConstant_le_one_sub_norm_sweep_apply_sq
    (W : Fin n → Submodule ℝ V) (hW : ⨆ i, W i = ⊤) (x : V) (hx : ‖x‖ = 1) :
    1 / (1 + xzConstant W) ≤ 1 - ‖sweep (fun i => (W i).starProjection) x‖ ^ 2 := by
  obtain ⟨w, hw, he⟩ := exists_xzEnergy_eq_xzInfEnergy W (one_sub_norm_sweep_sq_pos W hW) x
  have hle := xzInfEnergy_le_xzConstant W ⟨_, mem_upperBounds_xzInfEnergy_image W
    (one_sub_norm_sweep_sq_pos W hW)⟩ x hx
  rw [← he] at hle
  have hcs := inner_sum_apply_sq_le (fun j => adjoint (sweepCorrection W j)) x (xzTail W w)
  rw [sum_adjoint_sweepCorrection_xzTail, sum_norm_sq_xzTail, ← hw] at hcs
  simp only [real_inner_self_eq_norm_sq,
    inner_sum_schwarzOp_adjoint_sweepCorrection_apply_self] at hcs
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
