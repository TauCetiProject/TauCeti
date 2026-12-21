/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CourantFischer

/-!
# Ritz–Galerkin approximation of the eigenvalues of a compact form pair

Let `P` be a compact form pair over `𝕜 = ℝ` or `ℂ`: a compact injective inclusion `j : V → H` of
dense range and a bounded Hermitian form `a` on `V` with energy `q(u) = re a(u, u)`. Let
`j u₀, j u₁, …` be a Hilbert basis of `H` formed by variational eigenvectors,
`a(uₖ, v) = λₖ ⟪j uₖ, j v⟫`, with `λ₀ ≤ λ₁ ≤ ⋯`. The **Rayleigh–Ritz method** approximates `λₙ` by
the min–max value `TauCeti.CompactFormPair.rayleighMinMax L n` of a subspace `L` of `V`, typically
finite dimensional (a finite element or spectral trial space): the `n`-th **Ritz value** of `L`.
This file proves that the Ritz values converge to the eigenvalues as the trial spaces exhaust `V`.

* For every `L` with an `(n + 1)`-dimensional subspace, `λₙ ≤ rayleighMinMax L n`
  (`TauCeti.CompactFormPair.eigenvalue_le_rayleighMinMax`): Ritz values are upper bounds.
* If `L` contains `u₀, …, uₙ`, the bound is an equality
  (`TauCeti.CompactFormPair.eigenvalue_eq_rayleighMinMax_of_forall_mem`).
* On the span of `u₀, …, uₙ` every nontrivial combination has `q(v) < (λₙ + ε) ‖j v‖²` for
  `ε > 0` (`TauCeti.CompactFormPair.energy_sum_smul_lt`).
* A strict Rayleigh bound `q(v) < C ‖j v‖²` on the nonzero combinations of a finite family is
  preserved under small perturbations of the family
  (`TauCeti.CompactFormPair.eventually_forall_energy_sum_lt`), and any such family of `n + 1`
  vectors in `L` bounds the min–max value of `L` by `C`
  (`TauCeti.CompactFormPair.rayleighMinMax_le_of_forall_energy_sum_lt`).
* **Convergence** (`TauCeti.CompactFormPair.tendsto_rayleighMinMax_of_tendsto_infDist`): if the
  distance in `V` from each of `u₀, …, uₙ` to `Lₘ` tends to `0`, then
  `rayleighMinMax Lₘ n → λₙ`. In particular this holds for a nested family of trial spaces with
  dense union (`TauCeti.CompactFormPair.tendsto_rayleighMinMax`).

The upper estimate approximates `u₀, …, uₙ` in the norm of `V` by vectors of `Lₘ`: on the span of
the `uᵢ` the Rayleigh quotient is at most `λₙ`, so it is below `λₙ + ε`, and this strict bound
survives the approximation by compactness of the unit sphere of coefficients. The lower estimate
is Courant–Fischer (`TauCeti.CompactFormPair.eigenvalue_eq_rayleighMinMax`) together with the
monotonicity of the min–max value in the subspace. Neither finite dimensionality of the trial
spaces nor completeness of `V` is used, and only the first `n + 1` eigenvectors need to be
approximated.

## References

* I. Babuška and J. Osborn, *Eigenvalue problems*, in *Handbook of Numerical Analysis*, Vol. II,
  North-Holland, 1991, pp. 641–787, §8 (the Rayleigh–Ritz method).
* V. Ivrii, *Partial Differential Equations*, Chapter 13, §13.1, Corollary 1, for the min–max
  principle behind the lower estimate. As printed it imposes `n` obstacle conditions on an
  `n`-dimensional subspace, which may leave only `0`; the count used here is `n` conditions on an
  `(n + 1)`-dimensional subspace.
-/

public section

open Filter Topology Metric RCLike
open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {P : CompactFormPair 𝕜 V H}

/-! ### Upper bounds from test families -/

/-- A family `w₀, …, wₙ` on whose nontrivial combinations the energy is strictly below
`C ‖j ·‖²` spans an `(n + 1)`-dimensional submodule: it is linearly independent, since a vanishing
combination would give `0 < 0`. -/
private theorem finrank_span_eq_of_forall_energy_sum_lt {n : ℕ} {w : Fin (n + 1) → V} {C : ℝ}
    (h : ∀ c : Fin (n + 1) → 𝕜, c ≠ 0 →
      P.energy (∑ i, c i • w i) < C * ‖P.inclusion (∑ i, c i • w i)‖ ^ 2) :
    Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range w)) = n + 1 := by
  have hli : LinearIndependent 𝕜 w := by
    refine Fintype.linearIndependent_iff.2 fun g hg i ↦ ?_
    by_contra hgi
    have := h g fun h0 ↦ hgi (congrFun h0 i)
    simp [hg] at this
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- **Upper bound by a test family.** If `w₀, …, wₙ` lie in `L` and `q(v) < C ‖j v‖²` for every
nontrivial combination `v = ∑ cᵢ wᵢ`, then the min–max value of `L` is at most `C`. -/
theorem rayleighMinMax_le_of_forall_energy_sum_lt {L : Submodule 𝕜 V} {n : ℕ}
    {w : Fin (n + 1) → V} {C : ℝ} (hwL : ∀ i, w i ∈ L)
    (h : ∀ c : Fin (n + 1) → 𝕜, c ≠ 0 →
      P.energy (∑ i, c i • w i) < C * ‖P.inclusion (∑ i, c i • w i)‖ ^ 2) :
    P.rayleighMinMax L n ≤ C := by
  refine rayleighMinMax_le_of_forall_mem (Submodule.span_le.2 (Set.range_subset_iff.2 hwL))
    (finrank_span_eq_of_forall_energy_sum_lt h) fun v hv ↦ ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).1 hv
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (h c hc).le

/-- **Stability of a strict Rayleigh bound.** If `q(v) < C ‖j v‖²` for every nontrivial
combination `v = ∑ cᵢ uᵢ` of a finite family `u`, then the same holds for every family `w` close
enough to `u` in `V`. -/
theorem eventually_forall_energy_sum_lt {ι : Type*} [Fintype ι] {u : ι → V} {C : ℝ}
    (h : ∀ c : ι → 𝕜, c ≠ 0 →
      P.energy (∑ i, c i • u i) < C * ‖P.inclusion (∑ i, c i • u i)‖ ^ 2) :
    ∀ᶠ w in 𝓝 u, ∀ c : ι → 𝕜, c ≠ 0 →
      P.energy (∑ i, c i • w i) < C * ‖P.inclusion (∑ i, c i • w i)‖ ^ 2 := by
  -- The defect `F (w, c) = q(∑ cᵢ wᵢ) - C ‖j (∑ cᵢ wᵢ)‖²` is continuous and negative on `{u} × S`
  -- for the compact unit sphere `S` of coefficients, hence on `U × S` for a neighbourhood `U` of
  -- `u`. Homogeneity of degree two extends the bound from `S` to every `c ≠ 0`.
  let F : (ι → V) × (ι → 𝕜) → ℝ := fun z ↦
    P.energy (∑ i, z.2 i • z.1 i) - C * ‖P.inclusion (∑ i, z.2 i • z.1 i)‖ ^ 2
  have hs : Continuous fun z : (ι → V) × (ι → 𝕜) ↦ ∑ i, z.2 i • z.1 i :=
    continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_snd).smul ((continuous_apply i).comp continuous_fst)
  have hF : Continuous F := (P.continuous_energy.comp hs).sub
    (continuous_const.mul ((P.inclusion.continuous.comp hs).norm.pow 2))
  have hS := (isCompact_sphere (0 : ι → 𝕜) 1).eventually_forall_of_forall_eventually
    (P := fun w c ↦ F (w, c) < 0) fun c hc ↦ by
      have hc0 : c ≠ 0 := by rintro rfl; simp at hc
      exact hF.continuousAt.eventually_lt continuousAt_const (sub_neg.2 (h c hc0))
  filter_upwards [hS] with w hw c hc
  have hc' : (‖c‖⁻¹ : 𝕜) • c ∈ sphere (0 : ι → 𝕜) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul_inv_norm hc]
  have hneg := hw _ hc'
  simp only [F, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, energy_smul, map_smul,
    norm_smul, mul_pow] at hneg
  have hpos : 0 < ‖(‖c‖⁻¹ : 𝕜)‖ ^ 2 := by
    have : 0 < ‖c‖ := norm_pos_iff.2 hc
    simp only [norm_inv, norm_algebraMap', norm_norm]
    positivity
  have : ‖(‖c‖⁻¹ : 𝕜)‖ ^ 2 * (P.energy (∑ i, c i • w i) -
      C * ‖P.inclusion (∑ i, c i • w i)‖ ^ 2) < 0 := by linarith
  exact sub_neg.1 (neg_of_mul_neg_right this hpos.le)

/-! ### Ritz values of a compact form pair -/

section Eigenvectors

/-- On the span of variational eigenvectors `u₀, …, uₙ` with orthonormal images and eigenvalues
`λᵢ ≤ λₙ`, every nontrivial combination has Rayleigh quotient strictly below `λₙ + ε`. -/
theorem energy_sum_smul_lt {u : ℕ → V} {lam : ℕ → ℝ} {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hlam : ∀ i ≤ n, lam i ≤ lam n) (hu : Orthonormal 𝕜 fun i : Fin (n + 1) ↦ P.inclusion (u i))
    (heq : ∀ k ≤ n, u k ∈ P.formEigenspace (lam k)) (c : Fin (n + 1) → 𝕜) (hc : c ≠ 0) :
    P.energy (∑ i, c i • u i) < (lam n + ε) * ‖P.inclusion (∑ i, c i • u i)‖ ^ 2 := by
  have hv : ∑ i, c i • u i ∈ Submodule.span 𝕜 (Set.range fun i : Fin (n + 1) ↦ u i) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli : LinearIndependent 𝕜 fun i : Fin (n + 1) ↦ P.inclusion (u i) := hu.linearIndependent
  have hj : P.inclusion (∑ i, c i • u i) ≠ 0 := by
    rw [map_sum]
    simp only [map_smul]
    exact fun h0 ↦ hc (funext (Fintype.linearIndependent_iff.1 hli c h0))
  have hle := energy_le_mul_norm_sq_of_mem_span hlam hu heq hv
  have : 0 < ‖P.inclusion (∑ i, c i • u i)‖ ^ 2 := by positivity
  nlinarith

/-- If `u₀, …, uₙ` are approximated by `Lₘ` along `l`, then eventually `Lₘ` contains a family
`w₀, …, wₙ` on whose nontrivial combinations the Rayleigh quotient is below `λₙ + ε`. -/
private theorem eventually_exists_forall_mem_energy_sum_lt {α : Type*} {l : Filter α}
    {L : α → Submodule 𝕜 V} {u : ℕ → V} {lam : ℕ → ℝ} {n : ℕ}
    (hlam : ∀ i ≤ n, lam i ≤ lam n) (hu : Orthonormal 𝕜 fun k ↦ P.inclusion (u k))
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k))
    (hL : ∀ i ≤ n, Tendsto (fun m ↦ infDist (u i) (L m : Set V)) l (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ m in l, ∃ w : Fin (n + 1) → V, (∀ i, w i ∈ L m) ∧ ∀ c : Fin (n + 1) → 𝕜, c ≠ 0 →
      P.energy (∑ i, c i • w i) < (lam n + ε) * ‖P.inclusion (∑ i, c i • w i)‖ ^ 2 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_forall_energy_sum_lt
      (energy_sum_smul_lt hε hlam (hu.comp _ Fin.val_injective) fun k _ ↦ heq k))
  have hclose : ∀ᶠ m in l, ∀ i : Fin (n + 1), infDist (u i) (L m : Set V) < δ :=
    eventually_all.2 fun i ↦ (tendsto_order.1 (hL i i.is_le)).2 δ hδ
  filter_upwards [hclose] with m hm
  choose w hwL hwd using fun i ↦ (infDist_lt_iff ⟨0, (L m).zero_mem⟩).1 (hm i)
  exact ⟨w, hwL, hball ((dist_pi_lt_iff hδ).2 fun i ↦ by rw [dist_comm]; exact hwd i)⟩

variable (b : HilbertBasis ℕ 𝕜 H) {u : ℕ → V} {lam : ℕ → ℝ}

/-- **Ritz values are upper bounds.** Let `j u₀, j u₁, …` be a Hilbert basis of `H` formed by
variational eigenvectors with nondecreasing eigenvalues `λₖ`. Every submodule `L` of `V` with an
`(n + 1)`-dimensional submodule has `λₙ ≤ rayleighMinMax L n`. -/
theorem eigenvalue_le_rayleighMinMax (hb : ∀ k, P.inclusion (u k) = b k) (hlam : Monotone lam)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) {L : Submodule 𝕜 V} {n : ℕ}
    (hL : ∃ M ≤ L, Module.finrank 𝕜 M = n + 1) :
    lam n ≤ P.rayleighMinMax L n :=
  (eigenvalue_eq_rayleighMinMax b hb hlam heq n).trans_le
    (rayleighMinMax_le_rayleighMinMax_of_le le_top hL)

/-- **Exact Ritz values.** In the setting of
`TauCeti.CompactFormPair.eigenvalue_le_rayleighMinMax`, a submodule `L` of `V` containing
`u₀, …, uₙ` has `rayleighMinMax L n = λₙ`. -/
theorem eigenvalue_eq_rayleighMinMax_of_forall_mem (hb : ∀ k, P.inclusion (u k) = b k)
    (hlam : Monotone lam) (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) {L : Submodule 𝕜 V}
    {n : ℕ} (hL : ∀ i ≤ n, u i ∈ L) :
    lam n = P.rayleighMinMax L n := by
  have hu := orthonormal_inclusion_of_hilbertBasis b hb
  have hspan := finrank_span_eq_of_orthonormal hu n
  have hspanL : Submodule.span 𝕜 (Set.range fun i : Fin (n + 1) ↦ u i) ≤ L :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ hL i i.is_le)
  exact le_antisymm (eigenvalue_le_rayleighMinMax b hb hlam heq ⟨_, hspanL, hspan⟩)
    ((rayleighMinMax_le_iSup hspanL hspan).trans
      (iSup_rayleigh_span_eq (fun _ hi ↦ hlam hi) hu heq).le)

/-- **Convergence of the Ritz values.** Let `j u₀, j u₁, …` be a Hilbert basis of `H` formed by
variational eigenvectors with nondecreasing eigenvalues `λₖ`, and let `Lₘ` be submodules of `V`
such that the distance in `V` from each of `u₀, …, uₙ` to `Lₘ` tends to `0` along a filter `l`.
Then the `n`-th Ritz value `rayleighMinMax Lₘ n` tends to `λₙ` along `l`. -/
theorem tendsto_rayleighMinMax_of_tendsto_infDist {α : Type*} {l : Filter α}
    {L : α → Submodule 𝕜 V} (hb : ∀ k, P.inclusion (u k) = b k) (hlam : Monotone lam)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) {n : ℕ}
    (hL : ∀ i ≤ n, Tendsto (fun m ↦ infDist (u i) (L m : Set V)) l (𝓝 0)) :
    Tendsto (fun m ↦ P.rayleighMinMax (L m) n) l (𝓝 (lam n)) := by
  have hu := orthonormal_inclusion_of_hilbertBasis b hb
  have key {ε : ℝ} (hε : 0 < ε) :=
    eventually_exists_forall_mem_energy_sum_lt (fun _ hi ↦ hlam hi) hu heq hL hε
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · -- Eventually `Lₘ` has an `(n + 1)`-dimensional submodule, so `λₙ` is a lower bound.
    filter_upwards [key one_pos] with m ⟨w, hwL, hw⟩
    exact ha.trans_le (eigenvalue_le_rayleighMinMax b hb hlam heq
      ⟨_, Submodule.span_le.2 (Set.range_subset_iff.2 hwL),
        finrank_span_eq_of_forall_energy_sum_lt hw⟩)
  · -- Eventually `Lₘ` contains a test family with Rayleigh quotients below `(λₙ + a) / 2`.
    filter_upwards [key (half_pos (sub_pos.2 ha))] with m ⟨w, hwL, hw⟩
    exact (rayleighMinMax_le_of_forall_energy_sum_lt hwL hw).trans_lt (by linarith)

/-- **Ritz–Galerkin convergence.** Let `j u₀, j u₁, …` be a Hilbert basis of `H` formed by
variational eigenvectors with nondecreasing eigenvalues `λₖ`, and let `L₀ ≤ L₁ ≤ ⋯` be submodules
of `V` whose union is dense in `V`. Then for every `n` the `n`-th Ritz value
`rayleighMinMax Lₘ n` tends to `λₙ`. -/
theorem tendsto_rayleighMinMax {α : Type*} [Preorder α] {L : α → Submodule 𝕜 V}
    (hb : ∀ k, P.inclusion (u k) = b k) (hlam : Monotone lam)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) (hmono : Monotone L)
    (hdense : Dense (⋃ m, (L m : Set V))) (n : ℕ) :
    Tendsto (fun m ↦ P.rayleighMinMax (L m) n) atTop (𝓝 (lam n)) := by
  refine tendsto_rayleighMinMax_of_tendsto_infDist b hb hlam heq fun i _ ↦
    tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun m ↦ ha.trans_le infDist_nonneg,
      fun ε hε ↦ ?_⟩
  obtain ⟨w, hw, hwd⟩ := Metric.mem_closure_iff.1 (hdense (u i)) ε hε
  obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.1 hw
  filter_upwards [eventually_ge_atTop m₀] with m hm
  exact (infDist_le_dist_of_mem (hmono hm hm₀)).trans_lt hwd

end Eigenvectors

end CompactFormPair

end TauCeti
