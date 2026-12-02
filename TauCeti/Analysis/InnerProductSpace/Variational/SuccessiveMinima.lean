/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.FormEigenspace
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Normed.Operator.Compact.Orthonormal

/-!
# Successive Rayleigh minima of a compact form pair

Let `P` be a compact form pair (`TauCeti.CompactFormPair 𝕜 V H`): a compact injective map
`j : V → H` of dense range and a bounded Hermitian form `a` on `V` with energy `q(u) = re a(u, u)`
and a shifted coercivity bound `c ‖u‖² ≤ q(u) + ω ‖j u‖²`. Its eigenvectors are found one at a
time: `u₀` minimizes `q` on the sphere `{‖j u‖ = 1}`, and `uₙ` minimizes `q` on the constrained
sphere of the orthogonal complement of `j u₀, …, j uₙ₋₁`.

This file carries out that construction when `H` is infinite dimensional and `V` is complete
(`TauCeti.CompactFormPair.exists_successive_minima`). It produces `u : ℕ → V` with

* `j uₙ` orthonormal in `H`, and `uₙ` a minimizer of the energy on the constrained sphere of
  `{j u₀, …, j uₙ₋₁}ᗮ`;
* the **full** weak eigen-equation `a(uₙ, v) = λₙ ⟪j uₙ, j v⟫` for every `v : V`, with `λₙ = q(uₙ)`;
* `λ₀ ≤ λ₁ ≤ ⋯` and `λₙ → +∞`.

The constrained Euler–Lagrange equation
(`TauCeti.CompactFormPair.form_apply_eq_mul_inner_of_isMinOn`) only gives the eigen-equation for
the `v` with `j v` in the constraint space. The remaining directions are the earlier eigenvectors,
and on them both sides vanish by the Hermitian law: if `a(e, v) = μ ⟪j e, j v⟫` for every `v`
and `j u ⊥ j e`, then `a(u, e) = star (a(e, u)) = 0`
(`TauCeti.CompactFormPair.mem_formEigenspace_of_isMinOn_orthogonal_span`). This needs a
decomposition `j v = j (v - k) + j k` with `k` in the span of the earlier eigenvectors and
`j (v - k)` orthogonal to them, which the orthogonal projection onto their finite-dimensional image
span provides (`TauCeti.CompactFormPair.exists_mem_span_inclusion_sub_mem_orthogonal`).

Each constrained sphere is nonempty because `H` is infinite dimensional: for a set `s` of
form-domain vectors whose image span `K` admits an orthogonal projection, the constrained sphere
of `Kᗮ` is nonempty exactly when `K ≠ H`
(`TauCeti.CompactFormPair.unitConstraint_orthogonal_span_nonempty_iff`), by density of the range
of `j`. The eigenvalues are nondecreasing because the constraint spheres shrink. They tend to `+∞`
because the energies along any family with orthonormal images do
(`TauCeti.CompactFormPair.tendsto_energy_cofinite_atTop_of_orthonormal`): the vectors of energy
at most `M` are bounded in `V` (`c ‖u‖² ≤ M + ω` when `‖j u‖ = 1`), and a compact map sends no
infinite bounded family to an orthonormal one
(`IsCompactOperator.finite_setOf_le_norm_of_apply_eq_smul`).

Completeness of the family `j uₙ` in `H` is a separate statement, which uses the minimality
recorded here.

## Main results

* `TauCeti.CompactFormPair.exists_mem_span_inclusion_sub_mem_orthogonal`: the decomposition of
  `j v` along the closed span of `j s`.
* `TauCeti.CompactFormPair.unitConstraint_orthogonal_span_nonempty_iff`: nonemptiness of the
  constrained sphere orthogonal to `j s`.
* `TauCeti.CompactFormPair.mem_formEigenspace_of_isMinOn_orthogonal_span`: a minimizer orthogonal
  to finitely many eigenvectors is an eigenvector.
* `TauCeti.CompactFormPair.exists_isMinOn_energy_unitConstraint_orthogonal_span`: existence of
  the minimum orthogonal to `j s`.
* `TauCeti.CompactFormPair.tendsto_energy_cofinite_atTop_of_orthonormal`: energies along a family
  with orthonormal images tend to `+∞`.
* `TauCeti.CompactFormPair.exists_successive_minima`: the ordered family of successive minima.

## References

* V. Ivrii, *Partial Differential Equations*, Chapter 13, §13.1, Theorem 4 and its proof.
* J. K. Hunter, *Notes on Partial Differential Equations*, Chapter 4, Theorem 4.25.
-/

public section

open Filter RCLike Set Submodule
open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {P : CompactFormPair 𝕜 V H}
  {s : Set V} {u₀ : V}

/-! ### Constrained spheres orthogonal to finitely many vectors -/

/-- **Splitting off the span of `j s`.** If the span `K` of `j s` admits an orthogonal projection
(for instance, if `s` is finite), every `v : V` differs from some `k` in the span of `s` by a
vector with `j (v - k) ⊥ K`; then `j k` is the orthogonal projection of `j v` on `K`. -/
theorem exists_mem_span_inclusion_sub_mem_orthogonal
    [(span 𝕜 (P.inclusion '' s)).HasOrthogonalProjection] (v : V) :
    ∃ k ∈ span 𝕜 s, P.inclusion (v - k) ∈ (span 𝕜 (P.inclusion '' s))ᗮ := by
  set K := span 𝕜 (P.inclusion '' s)
  have hproj : K.starProjection (P.inclusion v) ∈ (span 𝕜 s).map (P.inclusion : V →ₗ[𝕜] H) := by
    rw [← span_image]
    exact (K.orthogonalProjectionOnto (P.inclusion v)).property
  obtain ⟨k, hk, hjk⟩ := Submodule.mem_map.1 hproj
  refine ⟨k, hk, ?_⟩
  rw [map_sub]
  convert K.sub_starProjection_mem_orthogonal (P.inclusion v) using 2

/-- **Nonemptiness of a constrained sphere orthogonal to `j s`.** If the span `K` of `j s` admits
an orthogonal projection, the constrained sphere of `Kᗮ` is nonempty exactly when `K ≠ H`. -/
theorem unitConstraint_orthogonal_span_nonempty_iff
    [(span 𝕜 (P.inclusion '' s)).HasOrthogonalProjection] :
    (P.unitConstraint (span 𝕜 (P.inclusion '' s))ᗮ).Nonempty ↔
      span 𝕜 (P.inclusion '' s) ≠ ⊤ := by
  set K := span 𝕜 (P.inclusion '' s)
  rw [unitConstraint_nonempty_iff]
  constructor
  · rintro ⟨u, hu, hu0⟩ hK
    rw [hK, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hu
    exact hu0 hu
  · intro hK
    by_contra! h
    refine hK (Submodule.eq_top_iff'.2 fun x ↦ ?_)
    -- Every `j v` lies in the closed submodule `K`, which therefore contains the closure of the
    -- dense range of `j`.
    have hrange : range P.inclusion ⊆ (K : Set H) := by
      rintro _ ⟨v, rfl⟩
      obtain ⟨k, hk, hvk⟩ := exists_mem_span_inclusion_sub_mem_orthogonal (P := P) (s := s) v
      have h0 := h _ hvk
      rw [map_sub, sub_eq_zero] at h0
      rw [SetLike.mem_coe, h0]
      exact apply_mem_span_image_of_mem_span (P.inclusion : V →ₗ[𝕜] H) hk
    have hKcl : IsClosed (K : Set H) := by
      rw [← Submodule.orthogonal_orthogonal K]
      exact Submodule.isClosed_orthogonal _
    exact closure_minimal hrange hKcl (P.denseRange.closure_range ▸ mem_univ x)

/-- **A minimizer orthogonal to eigenvectors is an eigenvector.** Let `s` be a set of variational
eigenvectors whose image span `K` admits an orthogonal projection (for instance, a finite set). A
minimizer `u₀` of the energy on the constrained sphere of `Kᗮ` satisfies the full eigen-equation
`a(u₀, v) = q(u₀) ⟪j u₀, j v⟫` for every `v`, not only for those with `j v ⊥ K`. -/
theorem mem_formEigenspace_of_isMinOn_orthogonal_span
    [(span 𝕜 (P.inclusion '' s)).HasOrthogonalProjection]
    (hs : ∀ e ∈ s, ∃ μ : ℝ, e ∈ P.formEigenspace μ)
    (hu₀ : u₀ ∈ P.unitConstraint (span 𝕜 (P.inclusion '' s))ᗮ)
    (hmin : IsMinOn P.energy (P.unitConstraint (span 𝕜 (P.inclusion '' s))ᗮ) u₀) :
    u₀ ∈ P.formEigenspace (P.energy u₀) := by
  set K := span 𝕜 (P.inclusion '' s)
  have hK : P.inclusion u₀ ∈ Kᗮ := (mem_unitConstraint.1 hu₀).1
  -- Both sides of the eigen-equation vanish on the span of `s`.
  have hinner {k : V} (hk : k ∈ span 𝕜 s) : ⟪P.inclusion u₀, P.inclusion k⟫_𝕜 = 0 :=
    Submodule.inner_left_of_mem_orthogonal
      (apply_mem_span_image_of_mem_span (P.inclusion : V →ₗ[𝕜] H) hk) hK
  have hform {k : V} (hk : k ∈ span 𝕜 s) : P.form u₀ k = 0 := by
    induction hk using Submodule.span_induction with
    | mem e he =>
      obtain ⟨μ, hμ⟩ := hs e he
      have h0 : ⟪P.inclusion e, P.inclusion u₀⟫_𝕜 = 0 :=
        Submodule.inner_right_of_mem_orthogonal (subset_span (mem_image_of_mem _ he)) hK
      rw [P.hermitian, mem_formEigenspace.1 hμ u₀, h0, mul_zero, star_zero]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul t x _ hx => simp [hx]
  refine mem_formEigenspace.2 fun v ↦ ?_
  obtain ⟨k, hk, hvk⟩ := exists_mem_span_inclusion_sub_mem_orthogonal (P := P) (s := s) v
  have h := form_apply_eq_mul_inner_of_isMinOn hu₀ hmin hvk
  rw [map_sub, map_sub, inner_sub_right, hform hk, hinner hk, sub_zero, sub_zero] at h
  exact h

/-- When `V` is complete, the energy attains its minimum on the constrained sphere orthogonal to
`j s`, provided that the span `K` of `j s` admits an orthogonal projection (for instance, if `s`
is finite) and `K ≠ H`. -/
theorem exists_isMinOn_energy_unitConstraint_orthogonal_span [CompleteSpace V]
    [(span 𝕜 (P.inclusion '' s)).HasOrthogonalProjection] (hK : span 𝕜 (P.inclusion '' s) ≠ ⊤) :
    ∃ u ∈ P.unitConstraint (span 𝕜 (P.inclusion '' s))ᗮ,
      IsMinOn P.energy (P.unitConstraint (span 𝕜 (P.inclusion '' s))ᗮ) u :=
  P.exists_isMinOn_energy_unitConstraint _ (Submodule.isClosed_orthogonal _)
    (unitConstraint_orthogonal_span_nonempty_iff.2 hK)

/-! ### The ordered construction -/

/-- **Energies along an orthonormal family tend to `+∞`.** If the images `j uᵢ` of a family of
form-domain vectors are orthonormal in `H`, then only finitely many `uᵢ` have energy below any
bound. -/
theorem tendsto_energy_cofinite_atTop_of_orthonormal {ι : Type*} {u : ι → V}
    (hu : Orthonormal 𝕜 (P.inclusion ∘ u)) : Tendsto (P.energy ∘ u) cofinite atTop := by
  refine tendsto_atTop.2 fun M ↦ eventually_cofinite.2 ?_
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    ((P.hasBoundedSublevelsOn_energy_unitConstraint ⊤).isBounded_sublevel M)
  set S := {i | ¬M ≤ (P.energy ∘ u) i}
  have hbound (i : S) : ‖u i‖ ≤ C :=
    hC _ ⟨by simpa using hu.1 i, (not_le.1 i.property).le⟩
  have hfin := IsCompactOperator.finite_setOf_le_norm_of_apply_eq_smul
    (T := (P.inclusion : V →ₗ[𝕜] H)) P.isCompactOperator hbound
    (hu.comp _ Subtype.val_injective) (μ := fun _ ↦ 1) (fun i ↦ by simp) one_pos
  simp only [norm_one, le_refl, ofPred_true] at hfin
  exact finite_coe_iff.1 (finite_univ_iff.1 hfin)

variable (P) in
/-- **Successive Rayleigh minima.** If `V` is complete and `H` is infinite dimensional, there is a
sequence `u : ℕ → V` such that

* the images `j uₙ` are orthonormal in `H`;
* `uₙ` minimizes the energy on the constrained sphere of `{j u₀, …, j uₙ₋₁}ᗮ`;
* every `uₙ` satisfies the full weak eigen-equation `a(uₙ, v) = λₙ ⟪j uₙ, j v⟫` for every `v`,
  with eigenvalue `λₙ = q(uₙ)`;
* the eigenvalues `λₙ` are nondecreasing and tend to `+∞`.

Completeness of `(j uₙ)` in `H` is not part of this statement. -/
theorem exists_successive_minima [CompleteSpace V] (hH : ¬FiniteDimensional 𝕜 H) :
    ∃ u : ℕ → V, Orthonormal 𝕜 (P.inclusion ∘ u) ∧
      (∀ n, u n ∈ P.unitConstraint (span 𝕜 ((P.inclusion ∘ u) '' Iio n))ᗮ ∧
        IsMinOn P.energy (P.unitConstraint (span 𝕜 ((P.inclusion ∘ u) '' Iio n))ᗮ) (u n)) ∧
      (∀ n, u n ∈ P.formEigenspace (P.energy (u n))) ∧
      Monotone (P.energy ∘ u) ∧ Tendsto (P.energy ∘ u) atTop atTop := by
  classical
  -- The span of the images of a finite set is finite dimensional, so it is not all of `H`.
  have hfin (t : Finset V) : FiniteDimensional 𝕜 (span 𝕜 (P.inclusion '' (t : Set V))) :=
    FiniteDimensional.span_of_finite 𝕜 (t.finite_toSet.image _)
  have hne (t : Finset V) : span 𝕜 (P.inclusion '' (t : Set V)) ≠ ⊤ := fun htop ↦
    hH (Module.finite_def.2 (htop ▸ fg_span (t.finite_toSet.image _)))
  choose next hnext hmin using fun t : Finset V ↦
    exists_isMinOn_energy_unitConstraint_orthogonal_span (P := P) (hne t)
  -- `F n` is the finite set `{u₀, …, uₙ₋₁}` of the minimizers already found.
  obtain ⟨F, hF0, hFsucc⟩ : ∃ F : ℕ → Finset V,
      F 0 = ∅ ∧ ∀ n, F (n + 1) = insert (next (F n)) (F n) :=
    ⟨fun n ↦ Nat.rec ∅ (fun _ t ↦ insert (next t) t) n, rfl, fun _ ↦ rfl⟩
  set u : ℕ → V := fun n ↦ next (F n)
  have hF (n : ℕ) : (F n : Set V) = u '' Iio n := by
    induction n with
    | zero => simp [hF0]
    | succ n ih =>
      rw [hFsucc, Finset.coe_insert, ih, ← Order.succ_eq_add_one, Order.Iio_succ_eq_insert,
        image_insert_eq]
  set W : ℕ → Submodule 𝕜 H := fun n ↦ (span 𝕜 ((P.inclusion ∘ u) '' Iio n))ᗮ
  have hWF (n : ℕ) : W n = (span 𝕜 (P.inclusion '' (F n : Set V)))ᗮ := by
    rw [hF, ← image_comp]
  have hmem (n : ℕ) : u n ∈ P.unitConstraint (W n) := by
    rw [hWF]
    exact hnext (F n)
  have hminW (n : ℕ) : IsMinOn P.energy (P.unitConstraint (W n)) (u n) := by
    rw [hWF]
    exact hmin (F n)
  -- `j uₖ` lies in the span that `j uₙ` is orthogonal to, for `k < n`.
  have hspan {k n : ℕ} (hkn : k < n) : P.inclusion (u k) ∈ span 𝕜 ((P.inclusion ∘ u) '' Iio n) :=
    subset_span ⟨k, hkn, rfl⟩
  have horth : Orthonormal 𝕜 (P.inclusion ∘ u) := by
    refine ⟨fun n ↦ (mem_unitConstraint.1 (hmem n)).2, fun k n hkn ↦ ?_⟩
    rcases lt_or_gt_of_ne hkn with h | h
    · exact Submodule.inner_right_of_mem_orthogonal (hspan h) (mem_unitConstraint.1 (hmem n)).1
    · exact Submodule.inner_left_of_mem_orthogonal (hspan h) (mem_unitConstraint.1 (hmem k)).1
  -- The full eigen-equation, by strong induction: the earlier minimizers are eigenvectors.
  have heig (n : ℕ) : u n ∈ P.formEigenspace (P.energy (u n)) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      refine mem_formEigenspace_of_isMinOn_orthogonal_span (s := (F n : Set V)) ?_
        (hnext (F n)) (hmin (F n))
      rw [hF]
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨_, ih k hk⟩
  -- The constraint spheres shrink, so the minima increase.
  have hmono : Monotone (P.energy ∘ u) := by
    refine monotone_nat_of_le_succ fun n ↦ hminW n (unitConstraint_mono ?_ (hmem (n + 1)))
    exact Submodule.orthogonal_le (span_mono (image_mono (Iio_subset_Iio n.le_succ)))
  exact ⟨u, horth, fun n ↦ ⟨hmem n, hminW n⟩, heig, hmono,
    Nat.cofinite_eq_atTop ▸ tendsto_energy_cofinite_atTop_of_orthonormal horth⟩

end CompactFormPair

end TauCeti
