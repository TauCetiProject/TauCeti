/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

/-!
# Equicontinuity from bounds on derivatives

A family of differentiable maps on an open subset of a proper real normed space is
equicontinuous if its derivatives are uniformly bounded on each compact subset. The
mean-value inequality supplies a common Lipschitz bound on a small ball around each point.
This criterion is useful when applying Arzelà–Ascoli to families controlled by interior
estimates, without requiring a global bound on the derivatives. The same holds up to the
boundary of a closed convex set `s`, for maps on `s ∩ Ω` with `Ω` open whose derivatives within
`s` are bounded on compact subsets of `s ∩ Ω`
(`TauCeti.equicontinuousOn_inter_of_forall_isCompact_norm_fderivWithin_le`), the form needed for
estimates up to the boundary of a half-space.

For maps `uₙ` into a compact subset `K` of a topological space, such as a manifold, the derivatives
are those of `e ∘ uₙ` for a continuous injection `e` of `K` into a normed space. Bounds on them give
a subsequence converging locally uniformly through `e`, with a limit in `K`
(`IsCompact.exists_strictMono_tendstoLocallyUniformlyOn_comp_of_norm_fderiv_le`).

Applied to the derivatives themselves, Arzelà–Ascoli gives convergence in `C¹`
(`TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_fderiv`): if `uₙ → v` pointwise on an open
subset of a finite-dimensional space, with values in a finite-dimensional space, and the
derivatives `Duₙ` are equicontinuous and bounded at each point, then along a subsequence
`Duₙ → Dv` locally uniformly, and `v` is `C¹`. Equicontinuity of the derivatives is what interior
estimates for second derivatives provide.

Iterating the `C¹` statement gives **Arzelà–Ascoli in `Cᵏ`**
(`TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_iteratedFDeriv`): if the derivatives of
order at most `k + 1` of the `uₙ` are bounded on each compact subset of `Ω`, uniformly in `n`,
then along a subsequence the `uₙ` converge to a `Cᵏ` map together with their derivatives of order
at most `k`, locally uniformly on `Ω`. Locally uniform convergence of the derivatives of order `0`
is that of the maps themselves (`TauCeti.tendstoLocallyUniformlyOn_iteratedFDeriv_zero_iff`, and
on the whole space `TauCeti.tendstoLocallyUniformly_iteratedFDeriv_zero_iff`), and locally uniform
convergence of the derivatives of orders at most `ℓ` of `C^ℓ` maps bounds them on compact sets
uniformly along the sequence
(`TauCeti.exists_forall_norm_iteratedFDeriv_le_of_tendstoLocallyUniformly`).

On an open subset of a locally compact domain, uniform convergence of the derivatives
of order `0` on every compact subset gives locally uniform convergence of the maps
(`IsOpen.tendstoLocallyUniformlyOn_of_forall_isCompact_iteratedFDeriv_zero`).

For `1`-periodic curves on `ℝ`, a bound on the velocities over one period suffices: such curves in
a compact set are uniformly Lipschitz, so a subsequence converges uniformly on `ℝ` to a continuous
`1`-periodic curve (`TauCeti.exists_strictMono_tendstoUniformly_of_periodic_of_norm_deriv_le`).

For maps on a convex set parametrized by the plane through a Lipschitz map, such as a closed
half-plane of `ℂ`, a bound on the derivatives on growing balls, with values in a compact set, gives
a subsequence converging pointwise on the set
(`TauCeti.exists_subseq_tendsto_of_norm_fderivWithin_le`, and on the whole space
`TauCeti.exists_subseq_tendsto_of_norm_fderiv_le`).
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace TauCeti

/-- Locally uniform convergence of the derivatives of order `0` is locally uniform convergence of
the maps themselves. -/
theorem tendstoLocallyUniformlyOn_iteratedFDeriv_zero_iff {𝕜 E F ι : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {u : ι → E → F} {v : E → F} {l : Filter ι} {s : Set E} :
    TendstoLocallyUniformlyOn (fun n ↦ iteratedFDeriv 𝕜 0 (u n)) (iteratedFDeriv 𝕜 0 v) l s ↔
      TendstoLocallyUniformlyOn u v l s := by
  let e := continuousMultilinearCurryFin0 𝕜 E F
  simp only [iteratedFDeriv_zero_eq_comp]
  refine ⟨fun h ↦ ?_, e.symm.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn⟩
  simpa [Function.comp_def, e] using e.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn h

/-- Uniform convergence of the derivatives of order zero on compact subsets of an open set
implies locally uniform convergence of the maps. -/
theorem _root_.IsOpen.tendstoLocallyUniformlyOn_of_forall_isCompact_iteratedFDeriv_zero
    {𝕜 E F ι : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [LocallyCompactSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {u : ι → E → F} {v : E → F} {l : Filter ι} {s : Set E} (hs : IsOpen s)
    (h : ∀ K, IsCompact K → K ⊆ s →
      TendstoUniformlyOn (fun i ↦ iteratedFDeriv 𝕜 0 (u i)) (iteratedFDeriv 𝕜 0 v) l K) :
    TendstoLocallyUniformlyOn u v l s :=
  tendstoLocallyUniformlyOn_iteratedFDeriv_zero_iff.1
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hs).2 fun K hKs hK ↦ h K hK hKs)

/-- Locally uniform convergence of the derivatives of order `0` on the whole space is locally
uniform convergence of the maps themselves: the case `s = univ` of
`TauCeti.tendstoLocallyUniformlyOn_iteratedFDeriv_zero_iff`. -/
theorem tendstoLocallyUniformly_iteratedFDeriv_zero_iff {𝕜 E F ι : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {u : ι → E → F} {v : E → F} {l : Filter ι} :
    TendstoLocallyUniformly (fun n ↦ iteratedFDeriv 𝕜 0 (u n)) (iteratedFDeriv 𝕜 0 v) l ↔
      TendstoLocallyUniformly u v l := by
  simp only [← tendstoLocallyUniformlyOn_univ, tendstoLocallyUniformlyOn_iteratedFDeriv_zero_iff]

/-- **Uniform `C^ℓ` bounds from `C^ℓ` convergence.** If maps `u n` of class `C^ℓ` have derivatives
of orders at most `ℓ` converging locally uniformly, then on every compact set `K` those
derivatives are bounded uniformly in `n` and in the order. -/
theorem exists_forall_norm_iteratedFDeriv_le_of_tendstoLocallyUniformly {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {ℓ : ℕ} {u : ℕ → E → F} {v : E → F} (hu : ∀ n, ContDiff 𝕜 ℓ (u n))
    (h : ∀ i ≤ ℓ, TendstoLocallyUniformly (fun n ↦ iteratedFDeriv 𝕜 i (u n))
      (iteratedFDeriv 𝕜 i v) atTop)
    {K : Set E} (hK : IsCompact K) :
    ∃ B : ℝ, ∀ n, ∀ i ≤ ℓ, ∀ x ∈ K, ‖iteratedFDeriv 𝕜 i (u n) x‖ ≤ B := by
  have h1 (i : ℕ) (hi : i ≤ ℓ) : ∃ B : ℝ, ∀ n, ∀ x ∈ K, ‖iteratedFDeriv 𝕜 i (u n) x‖ ≤ B :=
    TendstoUniformlyOn.exists_forall_norm_le_of_isCompact
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
        (h i hi).tendstoLocallyUniformlyOn) hK
      fun n ↦ ((hu n).continuous_iteratedFDeriv (by exact_mod_cast hi)).continuousOn
  choose! B hB using h1
  obtain ⟨M, hM⟩ := ((Set.finite_Iic ℓ).image B).bddAbove
  exact ⟨M, fun n i hi x hx ↦ (hB i hi n x hx).trans (hM ⟨i, hi, rfl⟩)⟩

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} {u : ι → E → F}

/-- **Equicontinuity up to the boundary of a closed convex set.** Let `s` be a closed convex set
and `Ω` an open set. Maps differentiable on `s ∩ Ω` whose derivatives within `s` are bounded on
each compact subset of `s ∩ Ω`, uniformly in the index, are equicontinuous on `s ∩ Ω`, up to the
boundary of `s`. No compactness or completeness assumption on the target is needed. -/
theorem equicontinuousOn_inter_of_forall_isCompact_norm_fderivWithin_le {s : Set E}
    (hs : Convex ℝ s) (hsc : IsClosed s) (hΩ : IsOpen Ω)
    (hu : ∀ i, DifferentiableOn ℝ (u i) (s ∩ Ω))
    (hb : ∀ C, IsCompact C → C ⊆ s ∩ Ω → ∃ M, ∀ i, ∀ x ∈ C, ‖fderivWithin ℝ (u i) s x‖ ≤ M) :
    EquicontinuousOn u (s ∩ Ω) := by
  rw [← equicontinuous_restrict_iff]
  intro x
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp hΩ x x.property.2
  have hball : s ∩ closedBall (x : E) (r / 2) ⊆ s ∩ Ω :=
    inter_subset_inter_right _ ((closedBall_subset_ball (by linarith : r / 2 < r)).trans hrΩ)
  obtain ⟨M, hM⟩ := hb _ ((isCompact_closedBall (x : E) (r / 2)).inter_left hsc) hball
  let L : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  -- On `s ∩ closedBall x (r / 2)` the derivative within `s` is a derivative within this set.
  have hLip : ∀ i, LipschitzOnWith L (u i) (s ∩ closedBall (x : E) (r / 2)) := by
    intro i
    have hconv : Convex ℝ (s ∩ closedBall (x : E) (r / 2)) := hs.inter (convex_closedBall _ _)
    refine hconv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (f' := fderivWithin ℝ (u i) s)
      (fun y hy ↦ ?_) fun y hy ↦ ?_
    · have hyΩ := hball hy
      exact (((differentiableWithinAt_inter (hΩ.mem_nhds hyΩ.2)).1
        (hu i y hyΩ)).hasFDerivWithinAt).mono inter_subset_left
    · exact_mod_cast (hM i y hy).trans (le_max_left M 0)
  have hmod : Continuous (fun y : ↥(s ∩ Ω) ↦ (L : ℝ) * dist (x : E) (y : E)) :=
    continuous_const.mul (continuous_const.dist continuous_subtypeVal)
  apply Metric.equicontinuousAt_of_continuity_modulus
    (fun y : ↥(s ∩ Ω) ↦ (L : ℝ) * dist (x : E) (y : E))
    (by simpa using (hmod.continuousAt (x := x)).tendsto) _
  have hnear : ∀ᶠ y : ↥(s ∩ Ω) in 𝓝 x, (y : E) ∈ ball (x : E) (r / 2) :=
    continuous_subtypeVal.continuousAt (ball_mem_nhds (x : E) (by positivity))
  filter_upwards [hnear] with y hy i
  exact (hLip i).dist_le_mul _ ⟨x.property.1, mem_closedBall_self (by positivity)⟩ _
    ⟨y.property.1, ball_subset_closedBall hy⟩

/-- Uniform bounds on derivatives on compact subsets of an open set imply equicontinuity
there. No compactness or completeness assumption on the target is needed. This is the case
`s = univ` of `TauCeti.equicontinuousOn_inter_of_forall_isCompact_norm_fderivWithin_le`. -/
theorem equicontinuousOn_of_forall_isCompact_norm_fderiv_le
    (hΩ : IsOpen Ω) (hu : ∀ i, DifferentiableOn ℝ (u i) Ω)
    (hb : ∀ C, IsCompact C → C ⊆ Ω → ∃ M, ∀ i, ∀ x ∈ C, ‖fderiv ℝ (u i) x‖ ≤ M) :
    EquicontinuousOn u Ω := by
  simpa using equicontinuousOn_inter_of_forall_isCompact_norm_fderivWithin_le convex_univ
    isClosed_univ hΩ (by simpa using hu) (by simpa [fderivWithin_univ] using hb)

/-- **Arzelà–Ascoli for maps into a compact set, read through an injection.** Let `uₙ` map an open
subset `Ω` of a finite-dimensional space into a compact set `K` of a topological space `M`, and let
`e : M → F` be a map into a normed space, continuous and injective on `K`, such as an embedding of a
manifold. If the maps `e ∘ uₙ` are differentiable on `Ω`, with derivatives uniformly bounded on
every compact subset of `Ω`, then a subsequence converges, locally uniformly on `Ω` after applying
`e` and pointwise in `M`, to a map `v` continuous on `Ω` with values in `K`. -/
theorem _root_.IsCompact.exists_strictMono_tendstoLocallyUniformlyOn_comp_of_norm_fderiv_le
    {M : Type*} [TopologicalSpace M] {K : Set M} (hK : IsCompact K) {e : M → F}
    (he : ContinuousOn e K) (he_inj : InjOn e K) (hΩ : IsOpen Ω) {u : ℕ → E → M}
    (hu : ∀ n, DifferentiableOn ℝ (e ∘ u n) Ω) (huK : ∀ n, MapsTo (u n) Ω K)
    (hb : ∀ C, IsCompact C → C ⊆ Ω → ∃ B, ∀ n, ∀ x ∈ C, ‖fderiv ℝ (e ∘ u n) x‖ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : E → M, ContinuousOn v Ω ∧ MapsTo v Ω K ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop Ω ∧
      ∀ x ∈ Ω, Tendsto (fun n ↦ u (φ n) x) atTop (𝓝 (v x)) := by
  -- Arzelà–Ascoli for the maps `e ∘ uₙ`, with values in the compact set `e(K)`.
  obtain ⟨φ, hφ, G, hGc, hconvG⟩ := exists_strictMono_tendstoLocallyUniformlyOn_of_equicontinuousOn
    hΩ (equicontinuousOn_of_forall_isCompact_norm_fderiv_le hΩ hu hb)
    fun x hx ↦ ⟨e '' K, hK.image_of_continuousOn he, fun n ↦ mem_image_of_mem e (huK n hx)⟩
  -- The limit is read back in `K` through `e`.
  obtain ⟨v, hv, hvK, hev, hpt⟩ := hK.exists_tendsto_of_tendsto_comp he he_inj
    (fun x hx ↦ .of_forall fun n ↦ huK (φ n) hx) hGc fun x hx ↦ hconvG.tendsto_at hx
  exact ⟨φ, hφ, v, hv, hvK, hconvG.congr_right hev.symm, hpt⟩

/-- **Arzelà–Ascoli in `C¹`.** Let `uₙ` be differentiable on an open subset `Ω` of a
finite-dimensional space, with values in a finite-dimensional space, and converge pointwise on
`Ω` to `v`. If the derivatives `Duₙ` are equicontinuous on `Ω` and bounded at each point, then
`v` is `C¹` on `Ω` and, along a subsequence, `Duₙ → Dv` locally uniformly on `Ω`. -/
theorem exists_strictMono_tendstoLocallyUniformlyOn_fderiv [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {u : ℕ → E → F} {v : E → F} (hΩ : IsOpen Ω)
    (hu : ∀ n, DifferentiableOn ℝ (u n) Ω) (hequi : EquicontinuousOn (fun n ↦ fderiv ℝ (u n)) Ω)
    (hbd : ∀ x ∈ Ω, ∃ M, ∀ n, ‖fderiv ℝ (u n) x‖ ≤ M)
    (hlim : ∀ x ∈ Ω, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ContDiffOn ℝ 1 v Ω ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop Ω := by
  obtain ⟨φ, hφ, G, hGc, hconv⟩ :=
    exists_strictMono_tendstoLocallyUniformlyOn_of_equicontinuousOn hΩ hequi fun x hx ↦
      ⟨closedBall 0 (hbd x hx).choose, isCompact_closedBall _ _,
        fun n ↦ mem_closedBall_zero_iff.2 ((hbd x hx).choose_spec n)⟩
  -- The limit of the derivatives is the derivative of the limit.
  have hderiv : ∀ x ∈ Ω, HasFDerivAt v (G x) x := fun x hx ↦
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hconv
      (fun n y hy ↦ ((hu (φ n)) y hy).differentiableAt (hΩ.mem_nhds hy) |>.hasFDerivAt)
      (fun y hy ↦ (hlim y hy).comp hφ.tendsto_atTop) hx
  have hfd : EqOn (fderiv ℝ v) G Ω := fun x hx ↦ (hderiv x hx).fderiv
  refine ⟨φ, hφ, ?_, hconv.congr_right fun x hx ↦ (hfd hx).symm⟩
  exact (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hΩ).2
    ⟨fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.2 (hGc.congr hfd)⟩

/-- The case `k = 0` of `TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_iteratedFDeriv`. -/
private theorem exists_strictMono_tendstoLocallyUniformlyOn_iteratedFDeriv_zero
    [FiniteDimensional ℝ F] {u : ℕ → E → F} (hΩ : IsOpen Ω)
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) Ω)
    (hbd : ∀ K, IsCompact K → K ⊆ Ω → ∃ M, ∀ n, ∀ j ≤ 1, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (u n) x‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : E → F, ContinuousOn v Ω ∧
      TendstoLocallyUniformlyOn (fun n ↦ iteratedFDeriv ℝ 0 (u (φ n))) (iteratedFDeriv ℝ 0 v)
        atTop Ω := by
  -- Arzelà–Ascoli for the maps themselves, which are equicontinuous by the mean value bound.
  have hequi : EquicontinuousOn u Ω :=
    equicontinuousOn_of_forall_isCompact_norm_fderiv_le hΩ
      (fun n ↦ (hu n).differentiableOn (by simp)) fun K hK hKΩ ↦
        let ⟨M, hM⟩ := hbd K hK hKΩ
        ⟨M, fun n x hx ↦ by simpa [norm_iteratedFDeriv_one] using hM n 1 le_rfl x hx⟩
  obtain ⟨φ, hφ, v, hconv⟩ := hequi.exists_strictMono_tendstoLocallyUniformlyOn hΩ fun x hx ↦
    let ⟨M, hM⟩ := hbd {x} isCompact_singleton (singleton_subset_iff.2 hx)
    ⟨closedBall 0 M, isCompact_closedBall _ _, fun n ↦ mem_closedBall_zero_iff.2 <| by
      simpa [norm_iteratedFDeriv_zero] using hM n 0 (Nat.zero_le _) x rfl⟩
  exact ⟨φ, hφ, v, hconv.continuousOn (Eventually.of_forall fun n ↦
    hequi.continuousOn (φ n)).frequently, tendstoLocallyUniformlyOn_iteratedFDeriv_zero_iff.2 hconv⟩

/-- The inductive step of `TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_iteratedFDeriv`:
if the derivatives of order `k` of the `uₙ` converge to those of a `Cᵏ` map `v`, and the
derivatives of order `k + 1` and `k + 2` are bounded on compact sets, then along a further
subsequence the derivatives of order `k + 1` converge to those of `v`, which is `C^(k+1)`. -/
private theorem exists_strictMono_tendstoLocallyUniformlyOn_iteratedFDeriv_succ
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {u : ℕ → E → F} {v : E → F} (hΩ : IsOpen Ω)
    {k : ℕ} (hu : ∀ n, ContDiffOn ℝ (k + 2) (u n) Ω)
    (hbd : ∀ K, IsCompact K → K ⊆ Ω → ∃ M, ∀ n, ∀ j ≤ k + 2, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (u n) x‖ ≤ M)
    (hv : ContDiffOn ℝ k v Ω)
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ iteratedFDeriv ℝ k (u n)) (iteratedFDeriv ℝ k v)
      atTop Ω) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ContDiffOn ℝ (k + 1 : ℕ) v Ω ∧
      TendstoLocallyUniformlyOn (fun n ↦ iteratedFDeriv ℝ (k + 1) (u (ψ n)))
        (iteratedFDeriv ℝ (k + 1) v) atTop Ω := by
  -- The derivative of the `k`-th derivative is the `(k + 1)`-th derivative, up to currying.
  let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F
  -- The `(k + 1)`-th derivatives are equicontinuous, by the bound on the next derivative.
  have hequi : EquicontinuousOn (fun n ↦ fderiv ℝ (iteratedFDeriv ℝ k (u n))) Ω := by
    simp only [fderiv_iteratedFDeriv]
    refine e.isometry.isUniformInducing.equicontinuousOn_iff.1 ?_
    refine equicontinuousOn_of_forall_isCompact_norm_fderiv_le hΩ
      (fun n ↦ (hu n).differentiableOn_iteratedFDeriv_of_isOpen (by norm_cast; omega) hΩ)
      fun K hK hKΩ ↦ ?_
    obtain ⟨M, hM⟩ := hbd K hK hKΩ
    exact ⟨M, fun n x hx ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hM n (k + 2) le_rfl x hx⟩
  obtain ⟨ψ, hψ, hvk, hconvk⟩ := exists_strictMono_tendstoLocallyUniformlyOn_fderiv hΩ
    (fun n ↦ (hu n).differentiableOn_iteratedFDeriv_of_isOpen (by norm_cast; omega) hΩ) hequi
    (fun x hx ↦
      let ⟨M, hM⟩ := hbd {x} isCompact_singleton (singleton_subset_iff.2 hx)
      ⟨M, fun n ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hM n (k + 1) (by omega) x rfl⟩)
    fun x hx ↦ hconv.tendsto_at hx
  refine ⟨ψ, hψ, ?_, ?_⟩
  · -- `v` is `Cᵏ` and its `k`-th derivative is `C¹`, so `v` is `C^(k+1)`.
    have hEq (m : ℕ) : EqOn (iteratedFDerivWithin ℝ m v Ω) (iteratedFDeriv ℝ m v) Ω :=
      fun _ hx ↦ iteratedFDerivWithin_of_isOpen m hΩ hx
    refine contDiffOn_of_continuousOn_differentiableOn (fun m hm ↦ ?_) fun m hm ↦ ?_
    · rcases (show m ≤ k ∨ m = k + 1 by norm_cast at hm; omega) with hm | rfl
      · exact hv.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm) hΩ.uniqueDiffOn
      · refine ContinuousOn.congr ?_ (hEq (k + 1))
        rw [iteratedFDeriv_succ_eq_comp_left]
        exact e.symm.continuous.comp_continuousOn (hvk.continuousOn_fderiv_of_isOpen hΩ le_rfl)
    · rcases (show m < k ∨ m = k by norm_cast at hm; omega) with hm | rfl
      · exact hv.differentiableOn_iteratedFDerivWithin (by exact_mod_cast hm) hΩ.uniqueDiffOn
      · exact (hvk.differentiableOn one_ne_zero).congr (hEq m)
  · simp only [iteratedFDeriv_succ_eq_comp_left]
    exact e.symm.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn hconvk

/-- **Arzelà–Ascoli in `Cᵏ`.** Let `uₙ` be `C^(k+1)` on an open subset `Ω` of a
finite-dimensional space, with values in a finite-dimensional space, and suppose that on each
compact subset of `Ω` their derivatives of order at most `k + 1` are bounded uniformly in `n`.
Then along a subsequence the `uₙ` converge to a map `v` that is `Cᵏ` on `Ω`, together with their
derivatives of order at most `k`, locally uniformly on `Ω`. -/
theorem exists_strictMono_tendstoLocallyUniformlyOn_iteratedFDeriv [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {u : ℕ → E → F} (hΩ : IsOpen Ω) (k : ℕ)
    (hu : ∀ n, ContDiffOn ℝ (k + 1) (u n) Ω)
    (hbd : ∀ K, IsCompact K → K ⊆ Ω → ∃ M, ∀ n, ∀ j ≤ k + 1, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (u n) x‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : E → F, ContDiffOn ℝ k v Ω ∧
      ∀ j ≤ k, TendstoLocallyUniformlyOn (fun n ↦ iteratedFDeriv ℝ j (u (φ n)))
        (iteratedFDeriv ℝ j v) atTop Ω := by
  induction k with
  | zero =>
    obtain ⟨φ, hφ, v, hv, hconv⟩ :=
      exists_strictMono_tendstoLocallyUniformlyOn_iteratedFDeriv_zero hΩ hu hbd
    exact ⟨φ, hφ, v, contDiffOn_zero.2 hv, fun j hj ↦ Nat.le_zero.1 hj ▸ hconv⟩
  | succ k ih =>
    -- Extract a subsequence along which the derivatives of order at most `k` converge, then a
    -- further one for the derivatives of order `k + 1`.
    obtain ⟨φ, hφ, v, hv, hconv⟩ := ih (fun n ↦ (hu n).of_le (by norm_cast; omega))
      fun K hK hKΩ ↦
        let ⟨M, hM⟩ := hbd K hK hKΩ
        ⟨M, fun n j hj ↦ hM n j (by omega)⟩
    obtain ⟨ψ, hψ, hv', hlast⟩ := exists_strictMono_tendstoLocallyUniformlyOn_iteratedFDeriv_succ
      hΩ (fun n ↦ hu (φ n)) (fun K hK hKΩ ↦
        let ⟨M, hM⟩ := hbd K hK hKΩ
        ⟨M, fun n ↦ hM (φ n)⟩) hv (hconv k le_rfl)
    refine ⟨φ ∘ ψ, hφ.comp hψ, v, hv', fun j hj ↦ ?_⟩
    rcases (show j ≤ k ∨ j = k + 1 by omega) with hj | rfl
    · exact (hconv j hj).comp_tendsto hψ.tendsto_atTop
    · exact hlast

/-- **Periodic Arzelà–Ascoli for curves of bounded velocity.** A sequence of `1`-periodic curves
`u n` in a compact set `K`, whose derivatives `u' n` are bounded on `[0, 1]` uniformly in `n`, has
a subsequence converging uniformly on `ℝ` to a continuous `1`-periodic curve. -/
theorem exists_strictMono_tendstoUniformly_of_periodic_of_norm_deriv_le {K : Set F}
    (hK : IsCompact K) {u u' : ℕ → ℝ → F} (hper : ∀ n, Function.Periodic (u n) 1)
    (huK : ∀ n t, u n t ∈ K) (hu : ∀ n t, HasDerivAt (u n) (u' n t) t) {B : ℝ}
    (hB : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, ‖u' n t‖ ≤ B) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ z : ℝ → F, Function.Periodic z 1 ∧ Continuous z ∧
      TendstoUniformly (fun n ↦ u (ψ n)) z atTop := by
  -- The curves are uniformly Lipschitz on `[0, 1]`, by the mean value inequality.
  refine exists_tendstoUniformly_subseq_of_periodic_of_modulus hK
    (fun n ↦ continuous_iff_continuousAt.2 fun t ↦ (hu n t).continuousAt) hper huK
    (ρ := fun h ↦ B * h) (by simpa using (continuous_const_mul B).tendsto 0)
    fun n t₁ ht₁ t₂ ht₂ h₁₂ ↦ ?_
  rw [dist_eq_norm]
  exact norm_image_sub_le_of_norm_deriv_le_segment' (fun t _ ↦ (hu n t).hasDerivWithinAt)
    (fun t ht ↦ hB n t ⟨ht₁.1.trans ht.1, ht.2.le.trans ht₂.2⟩) t₂ ⟨h₁₂, le_rfl⟩

omit [ProperSpace E] in
/-- **Arzelà–Ascoli from a derivative bound on a parametrized convex set.** Let `s` be a convex set,
the range of a Lipschitz map `Q : ℝ × ℝ → E`. Maps that are eventually differentiable on the
pieces `ball (Q 0) ρₙ ∩ s`, with values there in a compact set and derivatives within `s` of norm
at most `M`, where `ρₙ → ∞`, have a subsequence converging pointwise on `s`. -/
theorem exists_subseq_tendsto_of_norm_fderivWithin_le {K : Set F} (hK : IsCompact K) {s : Set E}
    (hs : Convex ℝ s) {Q : ℝ × ℝ → E} {C : ℝ≥0} (hQ : LipschitzWith C Q) (hQs : range Q = s)
    {v : ℕ → E → F} {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop atTop) {M : ℝ}
    (h : ∀ᶠ n in atTop, DifferentiableOn ℝ (v n) (ball (Q 0) (ρ n) ∩ s) ∧
      MapsTo (v n) (ball (Q 0) (ρ n) ∩ s) K ∧
      ∀ y ∈ ball (Q 0) (ρ n) ∩ s, ‖fderivWithin ℝ (v n) s y‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : E → F), StrictMono φ ∧
      ∀ y ∈ s, Tendsto (fun n ↦ v (φ n) y) atTop (𝓝 (g y)) := by
  refine exists_subseq_tendsto_of_lipschitzOnWith_inter_closedBall hK hQ hQs (L := M.toNNReal)
    (tendsto_atTop_add_const_right _ (-1) hρ) (h.mono fun n ⟨hd, hnK, hbd⟩ ↦ ?_)
  -- The maps are `M`-Lipschitz on the convex pieces `s ∩ closedBall (Q 0) (ρₙ - 1)`.
  have hsub : s ∩ closedBall (Q 0) (ρ n + -1) ⊆ ball (Q 0) (ρ n) ∩ s :=
    fun w hw ↦ ⟨closedBall_subset_ball (by linarith) hw.2, hw.1⟩
  refine ⟨(hs.inter (convex_closedBall _ _)).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := fderivWithin ℝ (v n) s) (fun w hw ↦ ?_) (fun w hw ↦ ?_), fun w hw ↦ hnK (hsub hw)⟩
  · have hdw := hd w (hsub hw)
    rw [inter_comm] at hdw
    exact ((differentiableWithinAt_inter (isOpen_ball.mem_nhds (hsub hw).1)).1
      hdw).hasFDerivWithinAt.mono inter_subset_left
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
    exact le_max_of_le_left (hbd w (hsub hw))

omit [ProperSpace E] in
/-- **Arzelà–Ascoli from a derivative bound on growing balls.** Let `Q : ℝ × ℝ → E` be a
Lipschitz surjection. Maps that are eventually differentiable on the balls `ball (Q 0) ρₙ`, with
values there in a compact set and derivatives of norm at most `M`, where `ρₙ → ∞`, have a
subsequence converging pointwise. This is the case `s = univ` of
`TauCeti.exists_subseq_tendsto_of_norm_fderivWithin_le`. -/
theorem exists_subseq_tendsto_of_norm_fderiv_le {K : Set F} (hK : IsCompact K) {Q : ℝ × ℝ → E}
    {C : ℝ≥0} (hQ : LipschitzWith C Q) (hQs : Function.Surjective Q) {v : ℕ → E → F}
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop atTop) {M : ℝ}
    (h : ∀ᶠ n in atTop, DifferentiableOn ℝ (v n) (ball (Q 0) (ρ n)) ∧
      MapsTo (v n) (ball (Q 0) (ρ n)) K ∧ ∀ y ∈ ball (Q 0) (ρ n), ‖fderiv ℝ (v n) y‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : E → F), StrictMono φ ∧ ∀ y, Tendsto (fun n ↦ v (φ n) y) atTop (𝓝 (g y)) := by
  obtain ⟨φ, g, hφ, hg⟩ := exists_subseq_tendsto_of_norm_fderivWithin_le hK convex_univ hQ
    hQs.range_eq hρ (by simpa only [inter_univ, fderivWithin_univ] using h)
  exact ⟨φ, g, hφ, fun y ↦ hg y (mem_univ y)⟩

end TauCeti
