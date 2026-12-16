/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SubspaceCorrection.Symmetrized
import TauCeti.Algebra.BigOperators.Finset.Pairs

/-!
# Successive subspace correction and the Xu–Zikatanov identity

Successive subspace correction with corrections `P 0, …, P (n - 1)` applied in increasing
index order has the error operator `sweep P = (1 - P (n - 1)) * ⋯ * (1 - P 0)`. Its first `k`
steps form `partialSweep P k`. In any ring the defect `1 - partialSweep P i` telescopes into
the corrections `P j * partialSweep P j`, `j < i`, and when every `P i` is a star projection
the defect `1 - star (sweep P) * sweep P` is the sum of the positive terms
`star (partialSweep P i) * P i * partialSweep P i`.

For orthogonal projections onto subspaces `W 0, …, W (n - 1)` that span a finite-dimensional
inner product space, the Xu–Zikatanov identity computes the norm of the sweep exactly:
`‖sweep P‖ ^ 2 = 1 - 1 / (1 + c₀)`, where `c₀ = xzConstant W` is the supremum over unit vectors
`v` of the least value of `∑ i, ‖P i (∑ j > i, w j)‖ ^ 2` over decompositions
`v = ∑ i, w i` with `w i ∈ W i` (computed in `ℝ`, so it can differ from the mathematical
value when the `W i` do not span or the supremum is infinite; see `TauCeti.xzConstant`). This
is the exact convergence rate of the method of alternating projections and of exact successive
subspace correction, and the sweep is the error operator of multiplicative Schwarz methods.

## Main definitions

* `TauCeti.partialSweep`, `TauCeti.sweep`: the error operator of successive corrections.
* `TauCeti.xzEnergies`: the energies `∑ i, ‖P i (∑ j > i, w j)‖ ^ 2` of the decompositions of a
  vector.
* `TauCeti.xzConstant`: the Xu–Zikatanov constant `c₀`.

## Main results

* `TauCeti.one_sub_partialSweep`, `TauCeti.one_sub_star_sweep_mul_sweep`: the telescoping
  identities of the sweep.
* `TauCeti.isLeast_xzEnergies`: the least energy of the decompositions of `v` is
  `re ⟪v, u⟫ - ‖v‖ ^ 2` whenever `(1 - sweep P).symmetrized u = v`.
* `TauCeti.norm_sweep_sq_eq_xuZikatanov`: the Xu–Zikatanov identity.

## Implementation notes

The identity is proved through the symmetrized operator `T = (1 - E).symmetrized = 1 - E† E`
of the sweep `E`, whose quadratic form is `∑ i, ‖P i (E_i x)‖ ^ 2` with `E_i` the partial
sweeps. For a decomposition `v = ∑ i, w i`, testing `v` against `x` through the sweep gives
`⟪v, x⟫ = ∑ i, ⟪w i + P i (∑ j > i, w j), P i (E_i x)⟫`, and the Cauchy–Schwarz inequality
bounds `re ⟪v, x⟫ ^ 2` by `(‖v‖ ^ 2 + energy) * re ⟪T x, x⟫`. Equality is attained by the
decomposition whose terms `w i + P i (∑ j > i, w j)` equal `P i (E_i u)` for `T u = v`, which
exists because the map from decompositions to these terms is unipotent upper triangular. The
least energy is therefore the quadratic form of `T⁻¹` minus `‖v‖ ^ 2`, and the norm of `E`
follows from `‖E x‖ ^ 2 = ‖x‖ ^ 2 - re ⟪T x, x⟫`.

## References

* J. Xu, L. Zikatanov, *The method of alternating projections and the method of subspace
  corrections in Hilbert space*, J. Amer. Math. Soc. 15 (2002), 573–597.
* J. Xu, L. Zikatanov, *Algebraic multigrid methods*, Acta Numerica 26 (2017), 591–721,
  equation (4.18) and Theorem 4.5 with (4.22) and (4.26), pp. 613–614.
* B. Braams, [lean-NASC](https://github.com/bjbraams/lean-NASC), commit 609a366,
  `NASC/Multilevel.lean`, `NASC.norm_projectionSweep_sq_eq_xuZikatanov` (prior formalization of
  this identity over `ℝ`). The proof here takes the same minimum-energy route as that
  formalization and Xu–Zikatanov (2017), restated for `RCLike` scalars, with the sweep defined
  over any ring and the defect expressed through `ContinuousLinearMap.symmetrized`.
-/

public section

open Finset

namespace TauCeti

section Ring

variable {R : Type*} [Ring R] {n : ℕ}

/-- The first `k` steps `(1 - P (k - 1)) * ⋯ * (1 - P 0)` of the successive corrections
`P 0, …, P (n - 1)`; a step with index at least `n` is the identity. -/
def partialSweep (P : Fin n → R) : ℕ → R
  | 0 => 1
  | k + 1 => (if h : k < n then 1 - P ⟨k, h⟩ else 1) * partialSweep P k

/-- The error operator `(1 - P (n - 1)) * ⋯ * (1 - P 0)` of the successive corrections
`P 0, …, P (n - 1)`, applied in increasing index order. -/
def sweep (P : Fin n → R) : R :=
  partialSweep P n

variable (P : Fin n → R)

@[simp]
theorem partialSweep_zero : partialSweep P 0 = 1 :=
  (rfl)

@[simp]
theorem partialSweep_succ (i : Fin n) :
    partialSweep P (i + 1) = (1 - P i) * partialSweep P i := by
  simp [partialSweep]

theorem partialSweep_succ_of_le {k : ℕ} (hk : n ≤ k) :
    partialSweep P (k + 1) = partialSweep P k := by
  simp [partialSweep, Nat.not_lt.mpr hk]

theorem sweep_def : sweep P = partialSweep P n :=
  (rfl)

/-- With no corrections, the error operator is the identity. -/
@[simp]
theorem sweep_zero (P : Fin 0 → R) : sweep P = 1 :=
  (rfl)

/-- The last correction is applied after the sweep through the others. -/
theorem sweep_succ (P : Fin (n + 1) → R) :
    sweep P = (1 - P (Fin.last n)) * sweep fun i => P i.castSucc := by
  have h : ∀ k ≤ n, partialSweep P k = partialSweep (fun i => P i.castSucc) k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [partialSweep_succ P ⟨k, by omega⟩, partialSweep_succ _ ⟨k, by omega⟩,
        ih (by omega), Fin.castSucc_mk]
  rw [sweep_def, sweep_def, ← h n le_rfl]
  simpa using partialSweep_succ P (Fin.last n)

/-- The defect of the first `i` steps telescopes into the corrections made so far. -/
theorem one_sub_partialSweep (i : Fin n) :
    1 - partialSweep P i = ∑ j ∈ Iio i, P j * partialSweep P j := by
  have h := sum_map (Iio i) Fin.valEmbedding
    (fun j : ℕ => partialSweep P j - partialSweep P (j + 1))
  rw [Fin.map_valEmbedding_Iio, Nat.Iio_eq_range, sum_range_sub', partialSweep_zero] at h
  rw [h]
  refine sum_congr rfl fun j _ => ?_
  simp only [Fin.valEmbedding_apply, partialSweep_succ]
  noncomm_ring

/-- For star projections `P i`, the defect `1 - star (sweep P) * sweep P` is the sum of the
positive terms `star (partialSweep P i) * P i * partialSweep P i`. -/
theorem one_sub_star_sweep_mul_sweep [StarRing R] (hP : ∀ i, IsStarProjection (P i)) :
    1 - star (sweep P) * sweep P =
      ∑ i : Fin n, star (partialSweep P i) * P i * partialSweep P i := by
  have h := Fin.sum_univ_eq_sum_range
    (fun j : ℕ => star (partialSweep P j) * partialSweep P j -
      star (partialSweep P (j + 1)) * partialSweep P (j + 1)) n
  rw [sum_range_sub', partialSweep_zero, star_one, one_mul] at h
  rw [sweep_def, ← h]
  refine sum_congr rfl fun i _ => ?_
  rw [partialSweep_succ, star_mul, (hP i).one_sub.isSelfAdjoint.star_eq,
    mul_assoc (star (partialSweep P i)), ← mul_assoc (1 - P i),
    (hP i).one_sub.isIdempotentElem.eq]
  noncomm_ring

end Ring

section InnerProduct

open scoped InnerProductSpace
open RCLike ContinuousLinearMap

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {n : ℕ}

/-- The Xu–Zikatanov energies of `v` for the subspaces `W 0, …, W (n - 1)`: the values of
`∑ i, ‖P i (∑ j > i, w j)‖ ^ 2`, with `P i` the orthogonal projection onto `W i`, over all
decompositions `v = ∑ i, w i` with `w i ∈ W i`. -/
def xzEnergies (W : Fin n → Submodule 𝕜 V) [∀ i, (W i).HasOrthogonalProjection] (v : V) :
    Set ℝ :=
  {s | ∃ w : ∀ i, W i, v = ∑ i, (w i : V) ∧
    s = ∑ i, ‖(W i).starProjection (∑ j ∈ Ioi i, (w j : V))‖ ^ 2}

@[simp]
theorem mem_xzEnergies_iff (W : Fin n → Submodule 𝕜 V) [∀ i, (W i).HasOrthogonalProjection]
    {v : V} {s : ℝ} :
    s ∈ xzEnergies W v ↔ ∃ w : ∀ i, W i, v = ∑ i, (w i : V) ∧
      s = ∑ i, ‖(W i).starProjection (∑ j ∈ Ioi i, (w j : V))‖ ^ 2 :=
  Iff.rfl

/-- The Xu–Zikatanov constant `c₀` of the subspaces `W 0, …, W (n - 1)`: the supremum over unit
vectors `v` of the least Xu–Zikatanov energy of `v`.

The supremum and infima are taken in `ℝ`, so they can differ from the mathematical `c₀`. A unit
vector with no decomposition (`xzEnergies W v = ∅`, possible when the `W i` do not span)
contributes `sInf ∅ = 0` rather than `+∞`, and `xzConstant W` is `0` when the least energies are
unbounded. For spanning subspaces of a finite-dimensional space, as in
`TauCeti.norm_sweep_sq_eq_xuZikatanov`, every unit vector has a decomposition, the supremum is
finite and `xzConstant W` is the mathematical `c₀`. -/
noncomputable def xzConstant (W : Fin n → Submodule 𝕜 V) [∀ i, (W i).HasOrthogonalProjection] :
    ℝ :=
  sSup ((fun v : V => sInf (xzEnergies W v)) '' {v : V | ‖v‖ = 1})

theorem xzConstant_def (W : Fin n → Submodule 𝕜 V) [∀ i, (W i).HasOrthogonalProjection] :
    xzConstant W = sSup ((fun v : V => sInf (xzEnergies W v)) '' {v : V | ‖v‖ = 1}) :=
  (rfl)

/-- The Xu–Zikatanov constant is nonnegative. -/
theorem xzConstant_nonneg (W : Fin n → Submodule 𝕜 V) [∀ i, (W i).HasOrthogonalProjection] :
    0 ≤ xzConstant W :=
  Real.sSup_nonneg fun _ ⟨_, _, hv⟩ => hv ▸ Real.sInf_nonneg fun _ ⟨_, _, hs⟩ =>
    hs ▸ sum_nonneg fun _ _ => sq_nonneg _

section Helpers

/-- Applied to a vector, the defect of the first `i` steps is the sum of the corrections made. -/
private theorem one_sub_partialSweep_apply (P : Fin n → V →L[𝕜] V) (i : Fin n) (x : V) :
    x - partialSweep P i x = ∑ j ∈ Iio i, P j (partialSweep P j x) := by
  simpa only [sub_apply, one_apply_eq_self, sum_apply, mul_apply_eq_comp] using
    congrArg (fun T : V →L[𝕜] V => T x) (one_sub_partialSweep P i)

/-- Testing against a vector of `K`, the orthogonal projection onto `K` may be dropped. -/
private theorem inner_starProjection_right_of_mem {K : Submodule 𝕜 V} [K.HasOrthogonalProjection]
    {a : V} (ha : a ∈ K) (y : V) : ⟪a, K.starProjection y⟫_𝕜 = ⟪a, y⟫_𝕜 := by
  rw [← K.inner_starProjection_left_eq_right, K.starProjection_eq_self_iff.mpr ha]

/-- Tested against a vector of `K`, the orthogonal projection onto `K` may be dropped. -/
private theorem inner_starProjection_left_of_mem {K : Submodule 𝕜 V} [K.HasOrthogonalProjection]
    {a : V} (ha : a ∈ K) (y : V) : ⟪K.starProjection y, a⟫_𝕜 = ⟪y, a⟫_𝕜 := by
  rw [K.inner_starProjection_left_eq_right, K.starProjection_eq_self_iff.mpr ha]

variable (W : Fin n → Submodule 𝕜 V) [∀ i, (W i).HasOrthogonalProjection]

/-- Testing a decomposition `v = ∑ i, w i` against `x` through the partial sweeps. -/
private theorem inner_sum_eq_sum_inner (w : ∀ i, W i) (x : V) :
    ⟪∑ i, (w i : V), x⟫_𝕜 = ∑ i, ⟪(w i : V) + (W i).starProjection (∑ j ∈ Ioi i, (w j : V)),
      (W i).starProjection (partialSweep (fun j => (W j).starProjection) i x)⟫_𝕜 := by
  set E := partialSweep (fun j => (W j).starProjection)
  have hx (i : Fin n) : x = E i x + ∑ j ∈ Iio i, (W j).starProjection (E j x) :=
    eq_add_of_sub_eq' (one_sub_partialSweep_apply _ i x)
  have h1 (i : Fin n) : ⟪(w i : V), x⟫_𝕜 = ⟪(w i : V), (W i).starProjection (E i x)⟫_𝕜 +
      ∑ j ∈ Iio i, ⟪(w i : V), (W j).starProjection (E j x)⟫_𝕜 := by
    conv_lhs => rw [hx i]
    rw [inner_add_right, inner_sum, inner_starProjection_right_of_mem (w i).property]
  have h2 : ∑ i, ∑ j ∈ Iio i, ⟪(w i : V), (W j).starProjection (E j x)⟫_𝕜 =
      ∑ j, ⟪(W j).starProjection (∑ i ∈ Ioi j, (w i : V)), (W j).starProjection (E j x)⟫_𝕜 := by
    rw [sum_sum_Iio_eq_sum_sum_Ioi]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_inner, inner_starProjection_left_of_mem ((W j).starProjection_apply_mem _)]
  rw [sum_inner, sum_congr rfl fun i _ => h1 i, sum_add_distrib, h2, ← sum_add_distrib]
  simp only [inner_add_left]

/-- The squared terms of a decomposition tested through the sweep are its Xu–Zikatanov energy
plus the squared norm of the decomposed vector. -/
private theorem sum_norm_add_starProjection_sq (w : ∀ i, W i) :
    ∑ i, ‖(w i : V) + (W i).starProjection (∑ j ∈ Ioi i, (w j : V))‖ ^ 2 =
      ‖∑ i, (w i : V)‖ ^ 2 + ∑ i, ‖(W i).starProjection (∑ j ∈ Ioi i, (w j : V))‖ ^ 2 := by
  have hsplit (i : Fin n) : ∑ j, (w j : V) =
      ∑ j ∈ Iio i, (w j : V) + ((w i : V) + ∑ j ∈ Ioi i, (w j : V)) := by
    have e1 : univ.filter (· < i) = Iio i := by ext; simp
    have e2 : univ.filter (fun j => ¬ j < i) = Ici i := by ext; simp
    rw [← sum_filter_add_sum_filter_not univ (· < i), e1, e2, ← add_sum_Ioi_eq_sum_Ici]
  have hswap : ∑ i, re ⟪(w i : V), ∑ j ∈ Iio i, (w j : V)⟫_𝕜 =
      ∑ j, re ⟪(w j : V), ∑ i ∈ Ioi j, (w i : V)⟫_𝕜 := by
    simp only [inner_sum, map_sum]
    rw [sum_sum_Iio_eq_sum_sum_Ioi]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => inner_re_symm _ _
  have hnorm : ‖∑ i, (w i : V)‖ ^ 2 = ∑ i, ‖(w i : V)‖ ^ 2 +
      2 * ∑ i, re ⟪(w i : V), ∑ j ∈ Ioi i, (w j : V)⟫_𝕜 := by
    calc ‖∑ i, (w i : V)‖ ^ 2 = ∑ i, re ⟪(w i : V), ∑ j, (w j : V)⟫_𝕜 := by
          rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), sum_inner, map_sum]
      _ = ∑ i, (re ⟪(w i : V), ∑ j ∈ Iio i, (w j : V)⟫_𝕜 + ‖(w i : V)‖ ^ 2 +
            re ⟪(w i : V), ∑ j ∈ Ioi i, (w j : V)⟫_𝕜) := by
          refine sum_congr rfl fun i _ => ?_
          rw [hsplit i, inner_add_right, inner_add_right, map_add, map_add,
            inner_self_eq_norm_sq, add_assoc]
      _ = _ := by
          rw [sum_add_distrib, sum_add_distrib, hswap]
          ring
  have hterm (i : Fin n) : ‖(w i : V) + (W i).starProjection (∑ j ∈ Ioi i, (w j : V))‖ ^ 2 =
      ‖(w i : V)‖ ^ 2 + 2 * re ⟪(w i : V), ∑ j ∈ Ioi i, (w j : V)⟫_𝕜 +
        ‖(W i).starProjection (∑ j ∈ Ioi i, (w j : V))‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := 𝕜), inner_starProjection_right_of_mem (w i).property]
  rw [sum_congr rfl fun i _ => hterm i, sum_add_distrib, sum_add_distrib, hnorm, ← mul_sum]

/-- Every family of targets `z i ∈ W i` is attained as `w i + P i (∑ j > i, w j)` by some
decomposition `w`, since this map of decompositions is unipotent upper triangular. -/
private theorem exists_add_starProjection_eq : ∀ {n : ℕ} (W : Fin n → Submodule 𝕜 V)
    [∀ i, (W i).HasOrthogonalProjection] (z : ∀ i, W i),
    ∃ w : ∀ i, W i, ∀ i, (w i : V) + (W i).starProjection (∑ j ∈ Ioi i, (w j : V)) = z i
  | 0, _, _, _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, W, _, z => by
    -- Solve for the last `n` terms first, then choose the first term.
    obtain ⟨w, hw⟩ := exists_add_starProjection_eq (fun i => W i.succ) fun i => z i.succ
    refine ⟨Fin.cons ⟨(z 0 : V) - (W 0).starProjection (∑ j, (w j : V)),
      sub_mem (z 0).property ((W 0).starProjection_apply_mem _)⟩ w, fun i => ?_⟩
    induction i using Fin.cases with
    | zero => simp
    | succ k => simpa [Fin.sum_Ioi_succ] using hw k

section CompleteSpace

variable [CompleteSpace V]

/-- The symmetrized operator `1 - E† E` of the sweep, as a sesquilinear form, is the sum over
the steps of the corrections made. -/
private theorem inner_symmetrized_one_sub_sweep (x y : V) :
    ⟪(1 - sweep fun i => (W i).starProjection).symmetrized x, y⟫_𝕜 =
      ∑ i, ⟪(W i).starProjection (partialSweep (fun j => (W j).starProjection) i x),
        (W i).starProjection (partialSweep (fun j => (W j).starProjection) i y)⟫_𝕜 := by
  have h := (1 - sweep fun i => (W i).starProjection).one_sub_symmetrized
  rw [sub_sub_cancel, ← star_eq_adjoint] at h
  rw [← sub_sub_cancel (1 : V →L[𝕜] V) (1 - sweep fun i => (W i).starProjection).symmetrized, h,
    one_sub_star_sweep_mul_sweep _ fun i => isStarProjection_starProjection, sum_apply,
    sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_left,
    inner_starProjection_right_of_mem ((W i).starProjection_apply_mem _)]

/-- The quadratic form of the symmetrized sweep is a sum of squares. -/
private theorem re_inner_symmetrized_one_sub_sweep (x : V) :
    re ⟪(1 - sweep fun i => (W i).starProjection).symmetrized x, x⟫_𝕜 =
      ∑ i, ‖(W i).starProjection (partialSweep (fun j => (W j).starProjection) i x)‖ ^ 2 := by
  rw [inner_symmetrized_one_sub_sweep, map_sum]
  simp only [inner_self_eq_norm_sq]

/-- The Cauchy–Schwarz estimate behind the Xu–Zikatanov identity. -/
private theorem sq_re_inner_le (w : ∀ i, W i) (x : V) :
    re ⟪∑ i, (w i : V), x⟫_𝕜 ^ 2 ≤
      (‖∑ i, (w i : V)‖ ^ 2 + ∑ i, ‖(W i).starProjection (∑ j ∈ Ioi i, (w j : V))‖ ^ 2) *
        re ⟪(1 - sweep fun i => (W i).starProjection).symmetrized x, x⟫_𝕜 := by
  set z : Fin n → V := fun i => (w i : V) + (W i).starProjection (∑ j ∈ Ioi i, (w j : V))
  set y : Fin n → V := fun i =>
    (W i).starProjection (partialSweep (fun j => (W j).starProjection) i x)
  rw [inner_sum_eq_sum_inner, ← sum_norm_add_starProjection_sq,
    re_inner_symmetrized_one_sub_sweep]
  have h1 : |re (∑ i, ⟪z i, y i⟫_𝕜)| ≤ ∑ i, ‖z i‖ * ‖y i‖ :=
    (abs_re_le_norm _).trans ((norm_sum_le _ _).trans
      (sum_le_sum fun i _ => norm_inner_le_norm _ _))
  calc re (∑ i, ⟪z i, y i⟫_𝕜) ^ 2 = |re (∑ i, ⟪z i, y i⟫_𝕜)| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ i, ‖z i‖ * ‖y i‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ (∑ i, ‖z i‖ ^ 2) * ∑ i, ‖y i‖ ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _

/-- For spanning subspaces, the symmetrized sweep is injective. -/
private theorem injective_symmetrized_one_sub_sweep (hW : ⨆ i, W i = ⊤) :
    Function.Injective (1 - sweep fun i => (W i).starProjection).symmetrized := by
  refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
  have h0 := re_inner_symmetrized_one_sub_sweep W u
  rw [hu, inner_zero_left, map_zero, eq_comm,
    sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _] at h0
  have h0' (i : Fin n) :
      (W i).starProjection (partialSweep (fun j => (W j).starProjection) i u) = 0 :=
    norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (h0 i (mem_univ i)))
  -- No correction changes `u`, so every partial sweep fixes `u` and `u ⟂ W i` for all `i`.
  have hP (i : Fin n) : (W i).starProjection u = 0 := by
    have hEi := one_sub_partialSweep_apply (fun j => (W j).starProjection) i u
    rw [sum_eq_zero fun j _ => h0' j, sub_eq_zero] at hEi
    simpa [← hEi] using h0' i
  have hu' : u ∈ (⨆ i, W i)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    exact fun i => (W i).starProjection_apply_eq_zero_iff.mp (hP i)
  rwa [hW, Submodule.top_orthogonal_eq_bot] at hu'


/-- **The minimum-energy characterisation** of the Xu–Zikatanov energies. If
`(1 - E).symmetrized u = v`, that is `(1 - E† E) u = v`, for the sweep `E` of the orthogonal
projections onto `W 0, …, W (n - 1)`, then the least Xu–Zikatanov energy of `v` is
`re ⟪v, u⟫ - ‖v‖ ^ 2`. -/
theorem isLeast_xzEnergies {u v : V}
    (huv : (1 - sweep fun i => (W i).starProjection).symmetrized u = v) :
    IsLeast (xzEnergies W v) (re ⟪v, u⟫_𝕜 - ‖v‖ ^ 2) := by
  have hq : re ⟪v, u⟫_𝕜 =
      ∑ i, ‖(W i).starProjection (partialSweep (fun j => (W j).starProjection) i u)‖ ^ 2 := by
    rw [← huv, re_inner_symmetrized_one_sub_sweep]
  refine ⟨?_, fun s ⟨w, hv, hs⟩ => ?_⟩
  · -- The decomposition whose tested terms are the corrections `P i (E_i u)` is optimal.
    obtain ⟨w, hw⟩ := exists_add_starProjection_eq W fun i =>
      ⟨(W i).starProjection (partialSweep (fun j => (W j).starProjection) i u),
        (W i).starProjection_apply_mem _⟩
    have hv : v = ∑ i, (w i : V) := by
      refine ext_inner_right 𝕜 fun x => ?_
      rw [inner_sum_eq_sum_inner, ← huv, inner_symmetrized_one_sub_sweep]
      exact sum_congr rfl fun i _ => by rw [hw i]
    refine ⟨w, hv, ?_⟩
    have h := sum_norm_add_starProjection_sq W w
    simp only [hw] at h
    rw [← hv, ← hq] at h
    linarith
  · -- Every decomposition has at least this energy, by the Cauchy–Schwarz estimate at `u`.
    have h := sq_re_inner_le W w u
    rw [← hv, huv, hq, ← hs] at h
    rw [hq]
    have ha : 0 ≤ ∑ i,
        ‖(W i).starProjection (partialSweep (fun j => (W j).starProjection) i u)‖ ^ 2 :=
      sum_nonneg fun i _ => sq_nonneg _
    have hs0 : 0 ≤ s := hs ▸ sum_nonneg fun i _ => sq_nonneg _
    rcases ha.eq_or_lt with ha | ha
    · rw [← ha]
      linarith [sq_nonneg ‖v‖]
    · nlinarith

section Inverse

variable {S : V →L[𝕜] V}

/-- Through a right inverse `S` of the symmetrized sweep, the least energy of every `v` is at
most `xzConstant W * ‖v‖ ^ 2`. -/
private theorem re_inner_sub_norm_sq_le_xzConstant
    (hS : ∀ v, (1 - sweep fun i => (W i).starProjection).symmetrized (S v) = v) (v : V) :
    re ⟪v, S v⟫_𝕜 - ‖v‖ ^ 2 ≤ xzConstant W * ‖v‖ ^ 2 := by
  set q : V → ℝ := fun v => re ⟪v, S v⟫_𝕜 - ‖v‖ ^ 2
  have hc : xzConstant W = sSup (q '' {v : V | ‖v‖ = 1}) := by
    rw [xzConstant_def]
    congr 1
    exact Set.image_congr fun v _ => (isLeast_xzEnergies W (hS v)).csInf_eq
  have hbdd : BddAbove (q '' {v : V | ‖v‖ = 1}) := by
    refine ⟨‖S‖, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have h1 := re_inner_le_norm (𝕜 := 𝕜) v (S v)
    have h2 := S.le_opNorm v
    rw [Set.mem_ofPred_eq] at hv
    simp only [q, hv] at h1 h2 ⊢
    nlinarith [sq_nonneg ‖v‖]
  -- The goal is `q v ≤ xzConstant W * ‖v‖ ^ 2` up to beta reduction; restate it through `q`.
  change q v ≤ _
  rcases eq_or_ne v 0 with rfl | hv
  · simp [q]
  -- Scale `v` to the unit vector `v₁`; the quadratic form `q` is homogeneous of degree two.
  have hn : (‖v‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
  set v₁ := ((‖v‖ : 𝕜)⁻¹) • v
  have hv₁ : ‖v₁‖ = 1 := norm_smul_inv_norm hv
  have hvv : v = (‖v‖ : 𝕜) • v₁ := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hle : q v₁ ≤ xzConstant W := hc ▸ le_csSup hbdd ⟨v₁, hv₁, rfl⟩
  have hqv : q v = ‖v‖ ^ 2 * q v₁ := by
    rw [hvv]
    simp only [q, map_smul, inner_smul_left, inner_smul_right, norm_smul, RCLike.conj_ofReal,
      hv₁, RCLike.norm_ofReal, abs_norm]
    rw [← mul_assoc, ← RCLike.ofReal_mul, RCLike.re_ofReal_mul]
    ring
  rw [hqv, mul_comm (xzConstant W)]
  exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)

/-- The upper half of the Xu–Zikatanov identity, pointwise:
`(1 + c₀) ‖E x‖ ^ 2 ≤ c₀ ‖x‖ ^ 2`. -/
private theorem one_add_xzConstant_mul_norm_sweep_apply_sq_le
    (hS : ∀ v, (1 - sweep fun i => (W i).starProjection).symmetrized (S v) = v) (x : V) :
    (1 + xzConstant W) * ‖sweep (fun i => (W i).starProjection) x‖ ^ 2 ≤
      xzConstant W * ‖x‖ ^ 2 := by
  set E := sweep fun i => (W i).starProjection
  set c := xzConstant W
  have hT : re ⟪(1 - E).symmetrized x, x⟫_𝕜 = ‖x‖ ^ 2 - ‖E x‖ ^ 2 := by
    rw [re_inner_symmetrized_apply, sub_sub_cancel]
  obtain ⟨w, hx, hs⟩ := (isLeast_xzEnergies W (hS x)).1
  have h := sq_re_inner_le W w x
  rw [← hx, ← hs, inner_self_eq_norm_sq, hT] at h
  have hD : 0 ≤ ‖x‖ ^ 2 - ‖E x‖ ^ 2 :=
    hT ▸ (re_inner_symmetrized_one_sub_sweep W x).symm ▸ sum_nonneg fun i _ => sq_nonneg _
  have h3 : (‖x‖ ^ 2) ^ 2 ≤ ((1 + c) * ‖x‖ ^ 2) * (‖x‖ ^ 2 - ‖E x‖ ^ 2) :=
    h.trans (mul_le_mul_of_nonneg_right
      (by linarith [re_inner_sub_norm_sq_le_xzConstant W hS x]) hD)
  rcases (sq_nonneg ‖x‖).eq_or_lt with h0 | h0
  · have hx0 : x = 0 := by simpa using h0.symm
    simp [hx0]
  · have h4 : ‖x‖ ^ 2 ≤ (1 + c) * (‖x‖ ^ 2 - ‖E x‖ ^ 2) := by nlinarith
    linarith

/-- The lower half of the Xu–Zikatanov identity: `c₀ (1 - ‖E‖ ^ 2) ≤ ‖E‖ ^ 2` when `‖E‖ < 1`. -/
private theorem xzConstant_mul_one_sub_norm_sweep_sq_le
    (hS : ∀ v, (1 - sweep fun i => (W i).starProjection).symmetrized (S v) = v)
    (hE : ‖sweep (fun i => (W i).starProjection)‖ ^ 2 < 1) :
    xzConstant W * (1 - ‖sweep (fun i => (W i).starProjection)‖ ^ 2) ≤
      ‖sweep (fun i => (W i).starProjection)‖ ^ 2 := by
  set E := sweep fun i => (W i).starProjection
  have hs : 0 < 1 - ‖E‖ ^ 2 := by linarith
  -- For a unit vector `v` and `u = S v`: `(1 - ‖E‖ ^ 2) ‖u‖ ^ 2 ≤ re ⟪v, u⟫ ≤ ‖u‖`.
  have hB (v : V) (hv : ‖v‖ = 1) : (1 - ‖E‖ ^ 2) * re ⟪v, S v⟫_𝕜 ≤ 1 := by
    have h1 : (1 - ‖E‖ ^ 2) * ‖S v‖ ^ 2 ≤ re ⟪v, S v⟫_𝕜 := by
      have h := (1 - E).mul_norm_sq_le_re_inner_symmetrized (S v)
      rwa [sub_sub_cancel, hS] at h
    have hle : re ⟪v, S v⟫_𝕜 ≤ ‖S v‖ := by
      simpa [hv] using re_inner_le_norm (𝕜 := 𝕜) v (S v)
    have h2 : ((1 - ‖E‖ ^ 2) * ‖S v‖) ^ 2 ≤ (1 - ‖E‖ ^ 2) * ‖S v‖ := by nlinarith
    have h3 : (1 - ‖E‖ ^ 2) * ‖S v‖ ≤ 1 := by nlinarith [norm_nonneg (S v)]
    nlinarith
  have : xzConstant W ≤ ‖E‖ ^ 2 / (1 - ‖E‖ ^ 2) := by
    rw [xzConstant_def]
    refine Real.sSup_le ?_ (div_nonneg (sq_nonneg _) hs.le)
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    rw [(isLeast_xzEnergies W (hS v)).csInf_eq, le_div_iff₀ hs]
    rw [Set.mem_ofPred_eq] at hv
    rw [hv]
    linarith [hB v hv]
  rwa [le_div_iff₀ hs] at this

end Inverse

end CompleteSpace

end Helpers

variable (W : Fin n → Submodule 𝕜 V) [FiniteDimensional 𝕜 V]

/-- **The Xu–Zikatanov identity** (Xu–Zikatanov, Theorem 4.5 with the exact-solver form (4.26)
of `c₀`). For subspaces `W 0, …, W (n - 1)` spanning a finite-dimensional space, the sweep
`E = (1 - P (n - 1)) * ⋯ * (1 - P 0)` of the orthogonal projections `P i` onto `W i` satisfies
`‖E‖ ^ 2 = 1 - 1 / (1 + c₀)` with `c₀ = xzConstant W`, and `‖E‖ < 1`. -/
theorem norm_sweep_sq_eq_xuZikatanov (hW : ⨆ i, W i = ⊤) :
    ‖sweep (fun i => (W i).starProjection)‖ ^ 2 = 1 - 1 / (1 + xzConstant W) ∧
      ‖sweep (fun i => (W i).starProjection)‖ < 1 := by
  have := FiniteDimensional.completeSpace 𝕜 V
  set E := sweep fun i => (W i).starProjection
  set c := xzConstant W
  have hc0 : 0 ≤ c := xzConstant_nonneg W
  -- The symmetrized sweep `(1 - E).symmetrized = 1 - E† E` is injective, hence invertible.
  set e := LinearEquiv.ofInjectiveEndo ((1 - E).symmetrized : V →ₗ[𝕜] V)
    (injective_symmetrized_one_sub_sweep W hW)
  set S : V →L[𝕜] V := LinearMap.toContinuousLinearMap (e.symm : V →ₗ[𝕜] V)
  have hS (v : V) : (1 - E).symmetrized (S v) = v := e.apply_symm_apply v
  -- Upper bound: `‖E‖ ^ 2 ≤ c / (1 + c)`.
  have hEle : ‖E‖ ≤ √(c / (1 + c)) := by
    refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    rw [← Real.sqrt_sq (norm_nonneg (E x)), ← Real.sqrt_sq (norm_nonneg x),
      ← Real.sqrt_mul (div_nonneg hc0 (by linarith))]
    refine Real.sqrt_le_sqrt ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith [one_add_xzConstant_mul_norm_sweep_apply_sq_le W hS x]
  have hκ : ‖E‖ ^ 2 ≤ c / (1 + c) :=
    (pow_le_pow_left₀ (norm_nonneg _) hEle 2).trans_eq
      (Real.sq_sqrt (div_nonneg hc0 (by linarith)))
  have hκ1 : ‖E‖ ^ 2 < 1 := hκ.trans_lt ((div_lt_one (by linarith)).mpr (by linarith))
  -- Lower bound: `c / (1 + c) ≤ ‖E‖ ^ 2`.
  have hcle := xzConstant_mul_one_sub_norm_sweep_sq_le W hS hκ1
  have heq : ‖E‖ ^ 2 = c / (1 + c) :=
    le_antisymm hκ ((div_le_iff₀ (by linarith)).mpr (by nlinarith))
  refine ⟨by rw [heq]; field_simp; ring, ?_⟩
  nlinarith [norm_nonneg E]

end InnerProduct

end TauCeti
