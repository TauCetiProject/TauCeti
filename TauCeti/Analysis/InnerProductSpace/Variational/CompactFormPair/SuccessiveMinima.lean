/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CourantFischer
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
import TauCeti.Analysis.InnerProductSpace.OrthonormalSplitting
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Codimension

/-!
# Successive Rayleigh minima and the ordered eigenbasis of a compact form pair

Let `P` be a compact form pair over `𝕜 = ℝ` or `ℂ`: a compact injective inclusion `j : V → H` of
dense range and a bounded Hermitian form `a` on `V` whose energy `q(u) = re a(u, u)` satisfies
`c ‖u‖² ≤ q(u) + ω ‖j u‖²` with `c > 0`. When `V` and `H` are complete, this file constructs an
eigenbasis of the pair by **successive minimization**: `u₀` minimizes `q` on the sphere
`‖j u‖ = 1`, and `uₙ` minimizes `q` on the part of that sphere where `j u` is orthogonal to
`j u₀, …, j uₙ₋₁`. The family is indexed by `ℕ` when `H` is infinite dimensional and by
`Fin (dim H)` when `H` is finite dimensional. The constraint of the `n`-th step is
`TauCeti.CompactFormPair.successiveConstraint`, and `TauCeti.CompactFormPair.IsSuccessiveMinima`
says that every `uₙ` is such a minimizer.

* Each step is possible (`TauCeti.CompactFormPair.exists_isSuccessiveMinima` and
  `TauCeti.CompactFormPair.exists_isSuccessiveMinima_fin`): as long as `j u₀, …, j uₙ₋₁` do not
  span `H`, the orthogonal complement of their span meets the range of `j` outside `0`
  (`TauCeti.CompactFormPair.unitConstraint_orthogonal_nonempty_of_ne_top`), so the
  constrained minimum of `TauCeti.CompactFormPair.exists_isMinOn_energy_unitConstraint` exists.
* The images `j uₙ` are orthonormal and the eigenvalues `λₙ = q(uₙ)` are nondecreasing, since the
  spheres shrink.
* Every `uₙ` satisfies the **full** weak eigen-equation `a(uₙ, v) = λₙ ⟪j uₙ, j v⟫` for every
  `v : V` (`TauCeti.CompactFormPair.IsSuccessiveMinima.mem_formEigenspace`). The Euler–Lagrange
  equation of a constrained minimum only gives it for `j v` orthogonal to `j u₀, …, j uₙ₋₁`; for
  `v = uₖ` with `k < n` both sides vanish by the Hermitian law and the equation of `uₖ`.
* `λₙ → +∞` (`TauCeti.CompactFormPair.IsSuccessiveMinima.tendsto_energy_atTop`), because only
  finitely many eigenvectors with orthonormal images have eigenvalue below any bound
  (`TauCeti.CompactFormPair.tendsto_eigenvalue_cofinite_atTop`).
* **Completeness**: the `j uₙ` form a Hilbert basis of `H`
  (`TauCeti.CompactFormPair.IsSuccessiveMinima.hilbertBasis`). A nonzero `v` with `j v`
  orthogonal to every `j uₙ` would be a competitor at every step, giving `λₙ ‖j v‖² ≤ q(v)` for
  all `n`, against `λₙ → +∞`. For `x ∈ H` orthogonal to every `j uₙ`, the solution `w` of the
  shifted weak equation `a(w, v) + ω ⟪j w, j v⟫ = ⟪x, j v⟫` has `j w` orthogonal to every `j uₙ`,
  since `a(uₙ, ·) + ω ⟪j uₙ, j ·⟫ = (λₙ + ω) ⟪j uₙ, j ·⟫` with `λₙ + ω > 0`; so `w = 0`, and `x`
  is orthogonal to the dense range of `j`.

In finite dimension the `dim H` orthonormal vectors `j uᵢ` form a basis
(`TauCeti.CompactFormPair.IsSuccessiveMinima.orthonormalBasis`).

Together these give the ordered eigenbasis: `TauCeti.CompactFormPair.exists_ordered_eigenbasis`
when `H` is infinite dimensional and `TauCeti.CompactFormPair.exists_ordered_eigenbasis_fin` when it
is finite dimensional. The first, indexed by `ℕ`, discharges the eigenbasis hypothesis of
Courant–Fischer: the successive minima are the min–max values
(`TauCeti.CompactFormPair.IsSuccessiveMinima.energy_eq_rayleighMinMax`).

In both cases only finitely many of the min–max values `rayleighMinMax ⊤ n`, for `n + 1` at most the
dimension of `V`, lie below any given bound
(`TauCeti.CompactFormPair.exists_forall_le_rayleighMinMax_top`). This needs no completeness: `j` is
small on a subspace of finite codimension.

## References

* V. Ivrii, *Partial Differential Equations*, Chapter 13, §13.1, Theorem 4 and its proof.
* J. K. Hunter, *Notes on Partial Differential Equations*, Chapter 4, Theorem 4.25.
-/

public section

noncomputable section

open Filter RCLike Set Submodule
open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (P : CompactFormPair 𝕜 V H)

/-! ### Spheres orthogonal to finitely many vectors -/

/-- The constrained sphere of the orthogonal complement of a proper finite-dimensional submodule `K`
of `H` is nonempty: some `u : V` has `j u ⊥ K` and `‖j u‖ = 1`. So a further constrained minimum can
be taken as long as fewer than `dim H` vectors have been chosen. -/
theorem unitConstraint_orthogonal_nonempty_of_ne_top {K : Submodule 𝕜 H} [FiniteDimensional 𝕜 K]
    (hK : K ≠ ⊤) : (P.unitConstraint Kᗮ).Nonempty := by
  refine unitConstraint_nonempty_iff.2 ?_
  by_contra! h
  -- Otherwise `u ↦ P_K (j u)` is injective, so `V` is finite dimensional, the dense range of `j` is
  -- closed and equal to `H`, and `dim H ≤ dim V ≤ dim K`.
  let f : V →ₗ[𝕜] K := K.orthogonalProjectionOnto.toLinearMap ∘ₗ (P.inclusion : V →ₗ[𝕜] H)
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun u hu ↦ P.injective ?_
    rw [map_zero]
    exact h u (orthogonalProjectionOnto_eq_zero_iff.1 hu)
  have : FiniteDimensional 𝕜 V := Module.Finite.of_injective f hf
  have hclosed : IsClosed (range P.inclusion) := by
    simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using
      (LinearMap.range (P.inclusion : V →ₗ[𝕜] H)).isClosed_of_finiteDimensional
  have hsurj : Function.Surjective P.inclusion := by
    rw [← range_eq_univ, ← hclosed.closure_eq, P.denseRange.closure_range]
  have : FiniteDimensional 𝕜 H := Module.Finite.of_surjective (P.inclusion : V →ₗ[𝕜] H) hsurj
  exact hK (eq_top_of_finrank_eq (K.finrank_le.antisymm
    ((LinearMap.finrank_le_finrank_of_surjective (f := (P.inclusion : V →ₗ[𝕜] H)) hsurj).trans
      (LinearMap.finrank_le_finrank_of_injective hf))))

/-! ### Successive constraints -/

section Preorder

variable {ι : Type*} [Preorder ι]

/-- The constraint of the `n`-th successive minimum along a family `u : ι → V` indexed by a
preorder: the orthogonal complement in `H` of the vectors `j uₖ` with `k < n`. For `ι = ℕ` these are
`j u₀, …, j uₙ₋₁`. -/
def successiveConstraint (u : ι → V) (n : ι) : Submodule 𝕜 H :=
  (span 𝕜 (P.inclusion '' (u '' Iio n)))ᗮ

variable {P} {u : ι → V} {n : ι}

theorem successiveConstraint_def (u : ι → V) (n : ι) :
    P.successiveConstraint u n = (span 𝕜 (P.inclusion '' (u '' Iio n)))ᗮ :=
  (rfl)

@[simp]
theorem mem_successiveConstraint {x : H} :
    x ∈ P.successiveConstraint u n ↔ ∀ k < n, ⟪P.inclusion (u k), x⟫_𝕜 = 0 := by
  rw [successiveConstraint_def, ← image_comp]
  exact (mem_orthogonalBilin_span (B := innerₛₗ 𝕜)).trans forall_mem_image

variable (P u) in
/-- At a minimal index `n` the successive constraint is all of `H`: no orthogonality is
imposed. -/
theorem successiveConstraint_of_isMin (hn : IsMin n) : P.successiveConstraint u n = ⊤ := by
  simp [successiveConstraint_def, hn.Iio_eq]

variable (P u) in
@[simp]
theorem successiveConstraint_bot [OrderBot ι] : P.successiveConstraint u ⊥ = ⊤ :=
  P.successiveConstraint_of_isMin u isMin_bot

variable (P u) in
/-- The successive constraints shrink. -/
theorem antitone_successiveConstraint : Antitone (P.successiveConstraint u) :=
  fun _ _ hmn ↦ orthogonal_le (span_mono (image_mono (image_mono (Iio_subset_Iio hmn))))

variable (P u n) in
theorem isClosed_successiveConstraint : IsClosed (P.successiveConstraint u n : Set H) :=
  isClosed_orthogonal _

/-! ### Successive minima -/

variable (P) in
/-- `u : ι → V` is a family of **successive Rayleigh minimizers** of a compact form pair: every
`uₙ` minimizes the energy on the constrained sphere `{v | ‖j v‖ = 1, j v ⊥ j uₖ for k < n}`. The
index is `ℕ` when `H` is infinite dimensional and `Fin (dim H)` when it is finite dimensional. -/
def IsSuccessiveMinima (u : ι → V) : Prop :=
  ∀ n, u n ∈ P.unitConstraint (P.successiveConstraint u n) ∧
    IsMinOn P.energy (P.unitConstraint (P.successiveConstraint u n)) (u n)

theorem isSuccessiveMinima_iff :
    P.IsSuccessiveMinima u ↔ ∀ n, u n ∈ P.unitConstraint (P.successiveConstraint u n) ∧
      IsMinOn P.energy (P.unitConstraint (P.successiveConstraint u n)) (u n) :=
  Iff.rfl

end Preorder

variable {P} in
@[simp]
theorem successiveConstraint_zero (u : ℕ → V) : P.successiveConstraint u 0 = ⊤ :=
  P.successiveConstraint_bot u

variable {P} in
@[simp]
theorem successiveConstraint_fin_zero {m : ℕ} (u : Fin (m + 1) → V) :
    P.successiveConstraint u 0 = ⊤ :=
  P.successiveConstraint_bot u

variable {P}

variable (P) in
/-- The construction by successive minimization, as long as it can go on: when `V` is complete,
there is a sequence `u : ℕ → V` such that `uₙ` minimizes the energy on the sphere of the
orthogonal complement of `j u₀, …, j uₙ₋₁` whenever these vectors do not span `H`. -/
private theorem exists_seq_isMinOn [CompleteSpace V] :
    ∃ u : ℕ → V, ∀ n, span 𝕜 (P.inclusion '' (u '' Iio n)) ≠ ⊤ →
      u n ∈ P.unitConstraint (P.successiveConstraint u n) ∧
        IsMinOn P.energy (P.unitConstraint (P.successiveConstraint u n)) (u n) := by
  simp only [successiveConstraint_def]
  refine seq_of_forall_finite_exists (P := fun (c : V) (t : Set V) ↦
    span 𝕜 (P.inclusion '' t) ≠ ⊤ → c ∈ P.unitConstraint (span 𝕜 (P.inclusion '' t))ᗮ ∧
      IsMinOn P.energy (P.unitConstraint (span 𝕜 (P.inclusion '' t))ᗮ) c) fun t ht ↦ ?_
  by_cases hne : span 𝕜 (P.inclusion '' t) = ⊤
  · exact ⟨0, fun h ↦ absurd hne h⟩
  · have : FiniteDimensional 𝕜 (span 𝕜 (P.inclusion '' t)) :=
      FiniteDimensional.span_of_finite 𝕜 (ht.image _)
    obtain ⟨c, hc⟩ := P.exists_isMinOn_energy_unitConstraint _ (isClosed_orthogonal _)
      (P.unitConstraint_orthogonal_nonempty_of_ne_top hne)
    exact ⟨c, fun _ ↦ hc⟩

variable (P) in
/-- **Successive minima exist** when `V` is complete and `H` is infinite dimensional. -/
theorem exists_isSuccessiveMinima [CompleteSpace V] (hH : ¬ FiniteDimensional 𝕜 H) :
    ∃ u : ℕ → V, P.IsSuccessiveMinima u := by
  obtain ⟨u, hu⟩ := P.exists_seq_isMinOn
  refine ⟨u, isSuccessiveMinima_iff.2 fun n ↦ hu n fun htop ↦ hH ?_⟩
  have := FiniteDimensional.span_of_finite 𝕜 (((finite_Iio n).image u).image P.inclusion)
  rw [htop] at this
  exact Module.Finite.equiv (topEquiv (R := 𝕜) (M := H))

variable (P) in
/-- **Successive minima exist in finite dimension**: when `H` is finite dimensional, the
construction runs for `dim H` steps. -/
theorem exists_isSuccessiveMinima_fin [FiniteDimensional 𝕜 H] :
    ∃ u : Fin (Module.finrank 𝕜 H) → V, P.IsSuccessiveMinima u := by
  have : FiniteDimensional 𝕜 V :=
    Module.Finite.of_injective (P.inclusion : V →ₗ[𝕜] H) P.injective
  have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  obtain ⟨u, hu⟩ := P.exists_seq_isMinOn
  have himage (i : Fin (Module.finrank 𝕜 H)) :
      (fun k : Fin (Module.finrank 𝕜 H) ↦ u k) '' Iio i = u '' Iio (i : ℕ) := by
    rw [← Fin.image_val_Iio, image_image]
  refine ⟨fun i ↦ u i, isSuccessiveMinima_iff.2 fun i ↦ ?_⟩
  -- The span of the first `i < dim H` vectors has dimension at most `i`, so it is not `H`.
  have hne : span 𝕜 (P.inclusion '' (u '' Iio (i : ℕ))) ≠ ⊤ := fun htop ↦ by
    have hfin := ((finite_Iio (i : ℕ)).image u).image P.inclusion
    have hcard : (P.inclusion '' (u '' Iio (i : ℕ))).ncard ≤ i := by
      refine (ncard_image_le ((finite_Iio _).image u)).trans
        ((ncard_image_le (finite_Iio _)).trans ?_)
      simp [ncard_eq_toFinset_card']
    have hle := finrank_span_le_ncard (R := 𝕜) _ hfin
    rw [htop, finrank_top] at hle
    exact absurd i.isLt (not_lt.2 (hle.trans hcard))
  simpa only [successiveConstraint_def, himage] using hu i hne

namespace IsSuccessiveMinima

section Index

variable {ι : Type*} [LinearOrder ι] {u : ι → V} (hu : P.IsSuccessiveMinima u)
include hu

theorem mem_unitConstraint (n : ι) : u n ∈ P.unitConstraint (P.successiveConstraint u n) :=
  (hu n).1

theorem isMinOn (n : ι) :
    IsMinOn P.energy (P.unitConstraint (P.successiveConstraint u n)) (u n) :=
  (hu n).2

theorem norm_inclusion (n : ι) : ‖P.inclusion (u n)‖ = 1 :=
  (CompactFormPair.mem_unitConstraint.1 (hu.mem_unitConstraint n)).2

theorem inclusion_mem_successiveConstraint (n : ι) :
    P.inclusion (u n) ∈ P.successiveConstraint u n :=
  (CompactFormPair.mem_unitConstraint.1 (hu.mem_unitConstraint n)).1

theorem ne_zero (n : ι) : u n ≠ 0 :=
  fun h ↦ by simpa [h] using hu.norm_inclusion n

/-- The images `j uₙ` of successive minimizers are orthonormal. -/
theorem orthonormal : Orthonormal 𝕜 fun n ↦ P.inclusion (u n) := by
  have h {k n : ι} (hkn : k < n) : ⟪P.inclusion (u k), P.inclusion (u n)⟫_𝕜 = 0 :=
    mem_successiveConstraint.1 (hu.inclusion_mem_successiveConstraint n) k hkn
  refine ⟨hu.norm_inclusion, fun k n hkn ↦ ?_⟩
  rcases lt_or_gt_of_ne hkn with hlt | hlt
  · exact h hlt
  · rw [inner_eq_zero_symm]
    exact h hlt

/-- The successive minima `λₙ = q(uₙ)` are nondecreasing. -/
theorem monotone_energy : Monotone fun n ↦ P.energy (u n) :=
  fun m n hmn ↦ hu.isMinOn m
    (unitConstraint_mono (P.antitone_successiveConstraint u hmn) (hu.mem_unitConstraint n))

/-- **The full eigen-equation.** Every successive minimizer `uₙ` is a variational eigenvector with
eigenvalue `λₙ = q(uₙ)`: `a(uₙ, v) = λₙ ⟪j uₙ, j v⟫` for every `v : V`, not only for the `v` with
`j v` orthogonal to the earlier `j uₖ`. -/
theorem mem_formEigenspace [LocallyFiniteOrderBot ι] (n : ι) :
    u n ∈ P.formEigenspace (P.energy (u n)) := by
  induction n using WellFoundedLT.induction with | _ n ih
  have hon := hu.orthonormal
  have hon' : Orthonormal 𝕜 fun k : Iio n ↦ P.inclusion (u k) :=
    hon.comp _ Subtype.val_injective
  -- The earlier eigenvectors are invisible to `a(uₙ, ·)` and to `⟪j uₙ, j ·⟫`.
  have hinner (k : Iio n) : ⟪P.inclusion (u n), P.inclusion (u k)⟫_𝕜 = 0 :=
    hon.2 k.property.ne'
  have hform (k : Iio n) : P.form (u n) (u k) = 0 := by
    rw [P.hermitian, CompactFormPair.mem_formEigenspace.1 (ih k k.property),
      inner_eq_zero_symm.1 (hinner k), mul_zero, star_zero]
  refine CompactFormPair.mem_formEigenspace.2 fun v ↦ ?_
  -- Split off the components of `v` along the finitely many `uₖ` with `k < n`.
  set c : Iio n → 𝕜 := fun k ↦ ⟪P.inclusion (u k), P.inclusion v⟫_𝕜
  set w := v - ∑ k, c k • u k
  have hw : P.inclusion w ∈ P.successiveConstraint u n := by
    have h : P.inclusion w ∈ (span 𝕜 (range fun k : Iio n ↦ P.inclusion (u k)))ᗮ := by
      simpa only [w, c, map_sub, map_sum, map_smul] using
        hon'.sub_sum_inner_smul_mem_orthogonal (P.inclusion v)
    exact mem_successiveConstraint.2 fun m hm ↦ mem_orthogonal_span_range_iff.1 h ⟨m, hm⟩
  have hEL := form_apply_eq_mul_inner_of_isMinOn (hu.mem_unitConstraint n) (hu.isMinOn n) hw
  have hv : v = w + ∑ k, c k • u k := by simp [w]
  rw [hv, map_add, map_add, inner_add_right, hEL, map_sum, map_sum, inner_sum]
  simp [hform, hinner, inner_smul_right]

end Index

section Finite

variable [FiniteDimensional 𝕜 H] {u : Fin (Module.finrank 𝕜 H) → V} (hu : P.IsSuccessiveMinima u)

/-- The orthonormal basis of a finite-dimensional `H` formed by the images `j uᵢ` of the `dim H`
successive minimizers (`TauCeti.CompactFormPair.IsSuccessiveMinima.coe_orthonormalBasis`). -/
def orthonormalBasis : OrthonormalBasis (Fin (Module.finrank 𝕜 H)) 𝕜 H :=
  OrthonormalBasis.mk hu.orthonormal
    (hu.orthonormal.linearIndependent.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge

@[simp]
theorem coe_orthonormalBasis : ⇑hu.orthonormalBasis = fun i ↦ P.inclusion (u i) :=
  OrthonormalBasis.coe_mk _ _

end Finite

variable {u : ℕ → V} (hu : P.IsSuccessiveMinima u)
include hu

/-- **The successive minima tend to `+∞`.** -/
theorem tendsto_energy_atTop : Tendsto (fun n ↦ P.energy (u n)) atTop atTop :=
  Nat.cofinite_eq_atTop ▸ tendsto_eigenvalue_cofinite_atTop
    (linearIndependent_of_orthonormal_inclusion hu.orthonormal) hu.mem_formEigenspace

/-- A form-domain vector `v` with `j v` orthogonal to every `j uₙ` is zero. -/
theorem eq_zero_of_forall_inner_eq_zero {v : V}
    (hv : ∀ n, ⟪P.inclusion (u n), P.inclusion v⟫_𝕜 = 0) : v = 0 := by
  -- Otherwise `v` competes at every step: `λₙ ‖j v‖² ≤ q(v)` for every `n`, against `λₙ → +∞`.
  by_contra hv0
  have hj := P.norm_inclusion_pos hv0
  obtain ⟨n, hn⟩ := (hu.tendsto_energy_atTop.eventually_gt_atTop
    (P.energy v / ‖P.inclusion v‖ ^ 2)).exists
  have h := mul_norm_sq_le_energy_of_isMinOn (hu.isMinOn n)
    (mem_successiveConstraint.2 fun k _ ↦ hv k)
  rw [div_lt_iff₀ (by positivity)] at hn
  linarith

/-- **Completeness.** When `V` is complete, the orthogonal complement of the span of the images
`j uₙ` of successive minimizers is trivial. -/
theorem orthogonal_span_eq_bot [CompleteSpace V] :
    (span 𝕜 (range fun n ↦ P.inclusion (u n)))ᗮ = ⊥ := by
  obtain ⟨c, hc, ω, h⟩ := P.exists_mul_norm_sq_le_energy_add
  have hunit := ContinuousLinearMap.isUnit_continuousLinearMapOfBilin_shiftedForm P.inclusion hc
    le_rfl fun u ↦ by simpa only [energy_def] using h u
  set a := ContinuousLinearMap.shiftedForm P.inclusion P.form ω
  refine eq_bot_iff.2 fun x hx ↦ (mem_bot 𝕜).2 ?_
  have hx' (n : ℕ) : ⟪x, P.inclusion (u n)⟫_𝕜 = 0 := by
    rw [inner_eq_zero_symm]
    exact inner_right_of_mem_orthogonal (subset_span (mem_range_self n)) hx
  -- The solution `w` of `a(w, v) + ω ⟪j w, j v⟫ = ⟪x, j v⟫` vanishes.
  have hsol (v : V) :
      a (InnerProductSpace.formSolutionMap a hunit P.inclusion x) v = ⟪x, P.inclusion v⟫_𝕜 :=
    InnerProductSpace.apply_formSolutionMap a hunit P.inclusion x v
  generalize InnerProductSpace.formSolutionMap a hunit P.inclusion x = w at hsol
  have hw : w = 0 := by
    refine hu.eq_zero_of_forall_inner_eq_zero fun n ↦ ?_
    have hpos : 0 < P.energy (u n) + ω :=
      neg_lt_iff_pos_add.1 (neg_lt_of_formEigenspace_ne_bot hc h
        ((Submodule.ne_bot_iff _).2 ⟨u n, hu.mem_formEigenspace n, hu.ne_zero n⟩))
    have h1 : a (u n) w = ((P.energy (u n) + ω : ℝ) : 𝕜) *
        ⟪P.inclusion (u n), P.inclusion w⟫_𝕜 := by
      rw [ContinuousLinearMap.shiftedForm_apply,
        CompactFormPair.mem_formEigenspace.1 (hu.mem_formEigenspace n),
        ofReal_add, add_mul]
    have h2 : a (u n) w = 0 := by
      rw [ContinuousLinearMap.shiftedForm_eq_star P.inclusion P.hermitian ω, hsol, hx', star_zero]
    rw [h2, eq_comm, mul_eq_zero] at h1
    exact h1.resolve_left (ofReal_ne_zero.2 hpos.ne')
  have h0 (v : V) : ⟪x, P.inclusion v⟫_𝕜 = 0 := by
    rw [← hsol v, hw]
    simp
  exact P.denseRange.eq_zero_of_inner_left 𝕜 h0

variable [CompleteSpace V] [CompleteSpace H]

/-- The Hilbert basis of `H` formed by the images `j uₙ` of successive minimizers
(`TauCeti.CompactFormPair.IsSuccessiveMinima.coe_hilbertBasis`). -/
def hilbertBasis : HilbertBasis ℕ 𝕜 H :=
  HilbertBasis.mkOfOrthogonalEqBot hu.orthonormal hu.orthogonal_span_eq_bot

@[simp]
theorem coe_hilbertBasis : ⇑hu.hilbertBasis = fun n ↦ P.inclusion (u n) :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- **The successive minima are the min–max values**: `q(uₙ)` is the infimum, over the
`(n + 1)`-dimensional subspaces `M` of `V`, of the largest Rayleigh quotient on `M`. -/
theorem energy_eq_rayleighMinMax (n : ℕ) : P.energy (u n) = P.rayleighMinMax ⊤ n :=
  eigenvalue_eq_rayleighMinMax hu.hilbertBasis (by simp) hu.monotone_energy
    hu.mem_formEigenspace n

end IsSuccessiveMinima

variable (P) in
/-- **The ordered eigenbasis of a compact form pair.** If `V` and `H` are complete and `H` is
infinite dimensional, there are `uₙ ∈ V` whose images `j uₙ` form a Hilbert basis of `H`, and
nondecreasing reals `λₙ → +∞`, such that `a(uₙ, v) = λₙ ⟪j uₙ, j v⟫` for every `n` and every
`v : V`. -/
theorem exists_ordered_eigenbasis [CompleteSpace V] [CompleteSpace H]
    (hH : ¬ FiniteDimensional 𝕜 H) :
    ∃ (b : HilbertBasis ℕ 𝕜 H) (u : ℕ → V) (lam : ℕ → ℝ), (∀ n, P.inclusion (u n) = b n) ∧
      Monotone lam ∧ Tendsto lam atTop atTop ∧ ∀ n, u n ∈ P.formEigenspace (lam n) := by
  obtain ⟨u, hu⟩ := P.exists_isSuccessiveMinima hH
  exact ⟨hu.hilbertBasis, u, fun n ↦ P.energy (u n), by simp, hu.monotone_energy,
    hu.tendsto_energy_atTop, hu.mem_formEigenspace⟩

variable (P) in
/-- **The ordered eigenbasis of a compact form pair in finite dimension.** If `H` is finite
dimensional, there are `u₀, …, u_{d-1} ∈ V`, `d = dim H`, whose images `j uᵢ` form an orthonormal
basis of `H`, and nondecreasing reals `λᵢ`, such that `a(uᵢ, v) = λᵢ ⟪j uᵢ, j v⟫` for every `i` and
every `v : V`. For `H = 0` the family is empty. -/
theorem exists_ordered_eigenbasis_fin [FiniteDimensional 𝕜 H] :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank 𝕜 H)) 𝕜 H) (u : Fin (Module.finrank 𝕜 H) → V)
      (lam : Fin (Module.finrank 𝕜 H) → ℝ), (∀ i, P.inclusion (u i) = b i) ∧
      Monotone lam ∧ ∀ i, u i ∈ P.formEigenspace (lam i) := by
  obtain ⟨u, hu⟩ := P.exists_isSuccessiveMinima_fin
  exact ⟨hu.orthonormalBasis, u, fun i ↦ P.energy (u i), by simp, hu.monotone_energy,
    hu.mem_formEigenspace⟩

variable (P) in
/-- **All but finitely many min–max values exceed a given bound.** For every real `c` there is `N`
such that `c ≤ rayleighMinMax ⊤ n` for every `n ≥ N` for which `V` has an `(n + 1)`-dimensional
submodule; for the other `n` the min–max value is the junk value `0`. Completeness of `V` and `H`
is not needed. When both are complete these min–max values are the eigenvalues of the pair. -/
theorem exists_forall_le_rayleighMinMax_top (c : ℝ) :
    ∃ N, ∀ n ≥ N, (∃ M : Submodule 𝕜 V, Module.finrank 𝕜 M = n + 1) →
      c ≤ P.rayleighMinMax ⊤ n := by
  obtain ⟨c₀, hc₀, ω, h⟩ := P.exists_mul_norm_sq_le_energy_add
  -- `j` is small on a subspace `W` of finite codimension, so `c ‖j u‖² ≤ q(u)` there. A submodule
  -- of dimension greater than the codimension of `W` meets `W` outside `0`.
  have hK : 0 < |c + ω| + 1 := by positivity
  obtain ⟨W, -, hW, hjW⟩ :=
    P.isCompactOperator.exists_finiteDimensional_quotient_norm_comp_subtype_le
      (Real.sqrt_pos.2 (div_pos hc₀ hK))
  refine ⟨Module.finrank 𝕜 (V ⧸ W), fun n hn ⟨M₀, hM₀⟩ ↦
    le_rayleighMinMax ⟨M₀, le_top, hM₀⟩ fun M _ hM ↦ ?_⟩
  have : FiniteDimensional 𝕜 M := Module.finite_of_finrank_pos (by omega)
  obtain ⟨u, hu, hu0⟩ := exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := W.mkQ ∘ₗ M.subtype) (by omega))
  have huW : (u : V) ∈ W := by simpa using hu
  have hu0' : (u : V) ≠ 0 := fun h ↦ hu0 (Subtype.ext h)
  refine ⟨u, u.property, hu0', (le_div_iff₀ (pow_pos (P.norm_inclusion_pos hu0') 2)).2 ?_⟩
  have hju : ‖P.inclusion u‖ ≤ √(c₀ / (|c + ω| + 1)) * ‖(u : V)‖ :=
    (P.inclusion.comp W.subtypeL).le_of_opNorm_le hjW ⟨u, huW⟩
  have hsq : (|c + ω| + 1) * ‖P.inclusion u‖ ^ 2 ≤ c₀ * ‖(u : V)‖ ^ 2 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hju 2
    rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀' hK] at h2
    exact h2
  have hle : (c + ω) * ‖P.inclusion u‖ ^ 2 ≤ (|c + ω| + 1) * ‖P.inclusion u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (lt_add_one _).le) (sq_nonneg _)
  linarith [h u]

end CompactFormPair

end TauCeti
