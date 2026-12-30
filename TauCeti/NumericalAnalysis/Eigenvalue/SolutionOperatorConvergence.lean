/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SolutionMap
import TauCeti.NumericalAnalysis.Galerkin.QuasiOptimality
import TauCeti.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence
import TauCeti.Analysis.Normed.Operator.Dense.Basic
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Norm convergence of discrete solution maps for coercive forms

Let `P` be a real compact form pair, with compact injective inclusion `j : V → H` and bounded
symmetric form `a` on `V`, which is coercive: `α ‖u‖² ≤ a(u, u)` with `α > 0`. Let `S₀` be its
solution map on `V` and `Sᵢ` its solution maps on a family of subspaces `Lᵢ` of `V`
(`TauCeti.CompactFormPair.IsSolutionMap`). The solution operators `T = j ∘ S₀` and `Tᵢ = j ∘ Sᵢ`
on `H` are the objects whose spectra are compared in the spectral approximation of the
variational eigenproblem: the nonzero eigenvalues of `T` are the reciprocals of the eigenvalues
of the pair, and the nonzero eigenvalues of `Tᵢ` the reciprocals of the Ritz values on `Lᵢ`.

For Hilbert spaces, the solution maps converge in the operator norm of `H →L[ℝ] V` if and only
if `Tᵢ f → T f` for every `f ∈ H`. The subspaces `Lᵢ` are arbitrary. Without completeness,
`α ‖S₀ - Sᵢ‖² ≤ ‖T - Tᵢ‖`, so norm convergence of the solution operators on `H` gives norm
convergence of the solution maps.
For convergence in the operator norm on `H` under the weaker assumption of nonnegative energy,
see `TauCeti.CompactFormPair.tendsto_norm_of_tendsto_apply` in
`TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.NormConvergence`.

The argument runs as follows.
* The energy of the error `S₀ f - Sᵢ f` is `⟪f, (T - Tᵢ) f⟫`, so `Tᵢ f → T f` in `H` gives
  `Sᵢ f → S₀ f` in `V` (`TauCeti.CompactFormPair.tendsto_apply_of_tendsto_inclusion_apply`).
* By Céa's lemma, `‖S₀ f - Sᵢ f‖ ≤ √(‖a‖ / α) dist(S₀ f, Lᵢ)`
  (`TauCeti.CompactFormPair.norm_solutionMap_sub_le_infDist`). The distance to `Lᵢ` is the norm
  of the orthogonal projection `Aᵢ` onto the orthogonal complement of the closure of `Lᵢ`.
* The `Aᵢ` have norm at most `1` and tend to zero pointwise on the range of `S₀`, which is
  dense, hence on all of `V`. Since `S₀ : H → V` is compact, `‖Aᵢ ∘ S₀‖ → 0`, and therefore
  `‖S₀ - Sᵢ‖ → 0`.

## Main results

* `TauCeti.CompactFormPair.tendsto_iff_forall_tendsto_inclusion_apply`: `Sᵢ → S₀` in operator
  norm if and only if `j (Sᵢ f) → j (S₀ f)` for every `f`.
* `TauCeti.CompactFormPair.norm_solutionMap_sub_le_sqrt`: `‖S₀ - S‖ ≤ √(‖j ∘ S₀ - j ∘ S‖ / α)`, and
  hence `TauCeti.CompactFormPair.tendsto_solutionMap_of_tendsto_norm`: if `‖T - Tᵢ‖ → 0`, then
  `Sᵢ → S₀` in operator norm.
* `TauCeti.CompactFormPair.tendsto_solutionMap_apply_of_forall_form_eq_inner`: if the Galerkin
  approximations `Sᵢ f` of a solution `u` of `a(u, v) = ⟪f, j v⟫` converge to `u` in `H`, then they
  converge to `u` in `V`. This needs no coercivity of `a`. The case of an eigenvector `u` is
  `TauCeti.CompactFormPair.tendsto_solutionMap_smul_inclusion_of_mem_formEigenspace`; its hypothesis
  holds if `‖T - Tᵢ‖ → 0`
  (`TauCeti.CompactFormPair.tendsto_solutionMap_smul_inclusion_of_tendsto_norm`).
* `TauCeti.CompactFormPair.eventually_eq_top_of_finiteDimensional`: if `H` is finite dimensional and
  `‖T - Tᵢ‖ → 0`, then `Lᵢ = V` eventually.

## References

* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, Proposition 7.6, pp. 50–51 (stated there with the hypothesis on the energy projections
  instead of on the `Tᵢ`).
-/

public section

open Filter Metric Topology
open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- **Céa's lemma for solution maps.** For a coercive pair, `α ‖u‖² ≤ a(u, u)` with `α > 0`,
the solution map `S` on a subspace `L` is quasi-optimal:
`‖S₀ f - S f‖ ≤ √(‖a‖ / α) * dist(S₀ f, L)`. -/
theorem norm_solutionMap_sub_le_infDist (P : CompactFormPair ℝ V H) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u) {L : Submodule ℝ V} {S₀ S : H →L[ℝ] V}
    (h₀ : P.IsSolutionMap ⊤ S₀) (h : P.IsSolutionMap L S) (f : H) :
    ‖S₀ f - S f‖ ≤ √(‖P.form‖ / α) * infDist (S₀ f) (L : Set V) :=
  -- Over `ℝ`, `starRingEnd ℝ` is definitionally `RingHom.id ℝ`, so `P.form` is a real bilinear
  -- form `V →L[ℝ] StrongDual ℝ V`.
  ContinuousLinearMap.norm_sub_le_of_coercive_of_symm (P.form : V →L[ℝ] StrongDual ℝ V) L hα
    (fun v ↦ (hcoer v).trans_eq (by rw [energy_def, RCLike.re_to_real]))
    (fun v w ↦ (P.hermitian v w).trans (star_trivial _)) (uh := ⟨S f, h.apply_mem f⟩)
    fun w ↦ P.form_solutionMap_sub_eq_zero h₀ h f w.property

/-- **Convergence in `H` of Galerkin approximations implies convergence in `V`.** Let `u` solve the
source problem `a(u, v) = ⟪f, j v⟫` for every `v`, and let `Sᵢ` be solution maps on subspaces `Lᵢ`.
If the Galerkin approximations `Sᵢ f` of `u` converge to `u` in `H`, then they converge to `u` in
`V`. Only the shifted coercivity of a compact form pair is used. -/
theorem tendsto_solutionMap_apply_of_forall_form_eq_inner (P : CompactFormPair ℝ V H)
    {ι : Type*} {l : Filter ι} {L : ι → Submodule ℝ V} {S : ι → H →L[ℝ] V}
    (hS : ∀ i, P.IsSolutionMap (L i) (S i)) {f : H} {u : V}
    (hu : ∀ v, P.form u v = ⟪f, P.inclusion v⟫_ℝ)
    (hf : Tendsto (fun i ↦ P.inclusion (S i f)) l (𝓝 (P.inclusion u))) :
    Tendsto (fun i ↦ S i f) l (𝓝 u) := by
  obtain ⟨c, hc, ω, hω⟩ := P.exists_mul_norm_sq_le_energy_add
  -- For `x = Sᵢ f`, the equations of `x` and `u` give `a(x - u, x - u) = ⟪f, j (u - x)⟫`.
  have henergy (i : ι) : P.energy (S i f - u) = ⟪f, P.inclusion u - P.inclusion (S i f)⟫_ℝ := by
    have hx := (hS i).form_apply f ((hS i).apply_mem f)
    have hxu := P.hermitian (S i f) u
    rw [star_trivial, hu] at hxu
    simp only [energy_def, RCLike.re_to_real, map_sub, sub_apply, inner_sub_right, hu, hx, hxu]
    ring
  have hsub := hf.const_sub (P.inclusion u)
  rw [sub_self] at hsub
  have hlim := ((tendsto_const_nhds (x := f)).inner hsub).add
    ((hsub.norm.pow 2).const_mul ω) |>.div_const c
  rw [show (⟪f, 0⟫_ℝ + ω * ‖(0 : H)‖ ^ 2) / c = 0 by simp] at hlim
  refine tendsto_of_dist_pow_le_of_tendsto_zero (n := 2) (.of_forall fun i ↦ ?_) hlim
  have h := hω (S i f - u)
  rw [henergy, map_sub, norm_sub_rev (P.inclusion _)] at h
  rwa [dist_eq_norm, le_div_iff₀' hc]

/-- If the solution operators converge at `f`, `j (Sᵢ f) → j (S₀ f)` in `H`, then the solution
maps converge at `f` in `V`: `Sᵢ f → S₀ f`. No coercivity of `a` is needed. -/
theorem tendsto_apply_of_tendsto_inclusion_apply (P : CompactFormPair ℝ V H)
    {ι : Type*} {l : Filter ι} {L : ι → Submodule ℝ V} {S₀ : H →L[ℝ] V} {S : ι → H →L[ℝ] V}
    (h₀ : P.IsSolutionMap ⊤ S₀) (hS : ∀ i, P.IsSolutionMap (L i) (S i)) {f : H}
    (hf : Tendsto (fun i ↦ P.inclusion (S i f)) l (𝓝 (P.inclusion (S₀ f)))) :
    Tendsto (fun i ↦ S i f) l (𝓝 (S₀ f)) :=
  P.tendsto_solutionMap_apply_of_forall_form_eq_inner hS
    (fun _ ↦ h₀.form_apply f Submodule.mem_top) hf

/-- For a coercive pair, the solution maps are controlled by the solution operators:
`‖S₀ - S‖ ≤ √(‖j ∘ S₀ - j ∘ S‖ / α)`. -/
theorem norm_solutionMap_sub_le_sqrt (P : CompactFormPair ℝ V H) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u) {L : Submodule ℝ V} {S₀ S : H →L[ℝ] V}
    (h₀ : P.IsSolutionMap ⊤ S₀) (h : P.IsSolutionMap L S) :
    ‖S₀ - S‖ ≤ √(‖P.inclusion ∘L S₀ - P.inclusion ∘L S‖ / α) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
  have hT : ‖P.inclusion (S₀ f - S f)‖ ≤ ‖P.inclusion ∘L S₀ - P.inclusion ∘L S‖ * ‖f‖ := by
    simpa [map_sub] using (P.inclusion ∘L S₀ - P.inclusion ∘L S).le_opNorm f
  -- The energy identity `a(S₀ f - S f, S₀ f - S f) = ⟪f, j (S₀ f - S f)⟫` and coercivity.
  have hle := (hcoer (S₀ f - S f)).trans_eq (P.energy_solutionMap_sub_eq_inner h₀ h f)
  have hin := real_inner_le_norm f (P.inclusion (S₀ f - S f))
  rw [sub_apply, ← Real.sqrt_sq (norm_nonneg f), ← Real.sqrt_mul' _ (sq_nonneg _),
    Real.le_sqrt (norm_nonneg _) (by positivity), div_mul_eq_mul_div, le_div_iff₀ hα]
  nlinarith [mul_le_mul_of_nonneg_left hT (norm_nonneg f)]

/-- For a coercive pair, norm convergence of the solution operators, `‖j ∘ S₀ - j ∘ Sᵢ‖ → 0` in
`H →L[ℝ] H`, implies norm convergence of the solution maps, `Sᵢ → S₀` in `H →L[ℝ] V`. Neither
space need be complete. -/
theorem tendsto_solutionMap_of_tendsto_norm (P : CompactFormPair ℝ V H) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u) {ι : Type*} {l : Filter ι} {L : ι → Submodule ℝ V}
    {S₀ : H →L[ℝ] V} {S : ι → H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀)
    (hS : ∀ i, P.IsSolutionMap (L i) (S i))
    (hconv : Tendsto (fun i ↦ ‖P.inclusion ∘L S₀ - P.inclusion ∘L S i‖) l (𝓝 0)) :
    Tendsto S l (𝓝 S₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ (norm_sub_rev _ _).trans_le
    (P.norm_solutionMap_sub_le_sqrt hα hcoer h₀ (hS i))) ?_
  have h := hconv.div_const α
  rw [zero_div] at h
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h

/-- **The Galerkin approximations of an eigenvector converge to it.** Let `e` be a variational
eigenvector of eigenvalue `λ`, and let `Sᵢ` be solution maps on subspaces `Lᵢ`. If the Galerkin
approximations `Sᵢ (λ j e) ∈ Lᵢ` of `e` converge to `e` in `H`, then they converge to `e` in `V`.
This is `TauCeti.CompactFormPair.tendsto_solutionMap_apply_of_forall_form_eq_inner` for the source
`λ j e`. When the solution operators converge in norm to that of a solution map on `V`, the
hypothesis holds (`TauCeti.CompactFormPair.tendsto_solutionMap_smul_inclusion_of_tendsto_norm`). -/
theorem tendsto_solutionMap_smul_inclusion_of_mem_formEigenspace (P : CompactFormPair ℝ V H)
    {ι : Type*} {l : Filter ι} {L : ι → Submodule ℝ V} {S : ι → H →L[ℝ] V}
    (hS : ∀ i, P.IsSolutionMap (L i) (S i)) {lam : ℝ} {e : V} (he : e ∈ P.formEigenspace lam)
    (hconv : Tendsto (fun i ↦ P.inclusion (S i (lam • P.inclusion e))) l (𝓝 (P.inclusion e))) :
    Tendsto (fun i ↦ S i (lam • P.inclusion e)) l (𝓝 e) :=
  P.tendsto_solutionMap_apply_of_forall_form_eq_inner hS
    (fun v ↦ by simpa [real_inner_smul_left] using mem_formEigenspace.1 he v) hconv

/-- **Norm convergence gives convergence of the Galerkin approximations of an eigenvector.** Let `e`
be a variational eigenvector of eigenvalue `λ`. If the solution operators of solution maps `Sᵢ` on
subspaces `Lᵢ` converge in norm to that of a solution map `S₀` on `V`, `‖j ∘ S₀ - j ∘ Sᵢ‖ → 0`, then
`Sᵢ (λ j e) → e` in `V`. Neither coercivity nor completeness is needed. -/
theorem tendsto_solutionMap_smul_inclusion_of_tendsto_norm (P : CompactFormPair ℝ V H)
    {ι : Type*} {l : Filter ι} {L : ι → Submodule ℝ V} {S₀ : H →L[ℝ] V} {S : ι → H →L[ℝ] V}
    (h₀ : P.IsSolutionMap ⊤ S₀) (hS : ∀ i, P.IsSolutionMap (L i) (S i))
    (hconv : Tendsto (fun i ↦ ‖P.inclusion ∘L S₀ - P.inclusion ∘L S i‖) l (𝓝 0)) {lam : ℝ} {e : V}
    (he : e ∈ P.formEigenspace lam) :
    Tendsto (fun i ↦ S i (lam • P.inclusion e)) l (𝓝 e) := by
  have hT : Tendsto (fun i ↦ P.inclusion (S i (lam • P.inclusion e))) l
      (𝓝 (P.inclusion (S₀ (lam • P.inclusion e)))) :=
    ContinuousLinearMap.tendsto_apply_of_tendsto_norm_sub (D := fun i ↦ P.inclusion ∘L S i)
      (T := fun _ ↦ P.inclusion ∘L S₀) (by simpa only [norm_sub_rev] using hconv)
      (.of_forall fun _ ↦ le_rfl) tendsto_const_nhds
  rw [h₀.apply_smul_inclusion_of_mem_formEigenspace he] at hT
  exact P.tendsto_solutionMap_smul_inclusion_of_mem_formEigenspace hS he hT

/-- If `H` is finite dimensional, norm convergence of the solution operators forces `L i = V`
eventually along `l`. No completeness of `V` and no coercivity is needed. -/
theorem eventually_eq_top_of_finiteDimensional [FiniteDimensional ℝ H]
    (P : CompactFormPair ℝ V H) {ι : Type*} {l : Filter ι} {L : ι → Submodule ℝ V}
    {S₀ : H →L[ℝ] V} {S : ι → H →L[ℝ] V} (hS₀ : P.IsSolutionMap ⊤ S₀)
    (hS : ∀ i, P.IsSolutionMap (L i) (S i))
    (hconv : Tendsto (fun i ↦ ‖P.inclusion ∘L S₀ - P.inclusion ∘L S i‖) l (𝓝 0)) :
    ∀ᶠ i in l, L i = ⊤ := by
  -- `j ∘ S₀` is injective: `S₀ f = 0` makes `f` orthogonal to the dense range of `j`. Hence its
  -- perturbations `j ∘ S i` are eventually injective, so surjective, and `range (S i) ≤ L i`.
  have hinj : Function.Injective (P.inclusion ∘L S₀) := by
    refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
    have h0 : S₀ f = 0 := P.injective (by simpa using hf)
    exact P.denseRange.eq_zero_of_inner_left ℝ fun v ↦ by
      rw [← hS₀.form_apply f Submodule.mem_top, h0, map_zero, zero_apply]
  have hT : Tendsto (fun i ↦ P.inclusion ∘L S i) l (𝓝 (P.inclusion ∘L S₀)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (by simpa only [norm_sub_rev] using hconv)
  filter_upwards [hT.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hinj)] with i hinj'
  have hsurj :=
    (LinearMap.injective_iff_surjective (f := (P.inclusion ∘L S i : H →ₗ[ℝ] H))).1 hinj'
  refine eq_top_iff.2 fun v _ ↦ ?_
  obtain ⟨f, hf⟩ := hsurj (P.inclusion v)
  have hfv : S i f = v := P.injective hf
  exact hfv ▸ (hS i).apply_mem f

variable [CompleteSpace V] [CompleteSpace H]

/-- **Norm convergence of solution maps.** For a coercive pair on Hilbert spaces, the solution
maps `Sᵢ` on arbitrary subspaces `Lᵢ` converge to the solution map `S₀` on `V` in the operator
norm of `H →L[ℝ] V` if and only if the solution operators converge pointwise in `H`:
`j (Sᵢ f) → j (S₀ f)` for every `f`. -/
theorem tendsto_iff_forall_tendsto_inclusion_apply (P : CompactFormPair ℝ V H) {α : ℝ}
    (hα : 0 < α) (hcoer : ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u) {ι : Type*} {l : Filter ι}
    {L : ι → Submodule ℝ V} {S₀ : H →L[ℝ] V} {S : ι → H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀)
    (hS : ∀ i, P.IsSolutionMap (L i) (S i)) :
    Tendsto S l (𝓝 S₀) ↔
      ∀ f, Tendsto (fun i ↦ P.inclusion (S i f)) l (𝓝 (P.inclusion (S₀ f))) := by
  refine ⟨fun h f ↦ ((P.inclusion.comp (ContinuousLinearMap.apply ℝ V f)).continuous.tendsto
    S₀).comp h, fun hpt ↦ ?_⟩
  have hB : IsUnit (InnerProductSpace.continuousLinearMapOfBilin P.form) :=
    InnerProductSpace.isUnit_continuousLinearMapOfBilin_of_coercive P.form hα
      fun u ↦ (hcoer u).trans_eq (energy_def P u)
  -- `A i` is the orthogonal projection onto the complement of the closure of `L i`; it measures
  -- the distance to `L i` and kills `L i`.
  let A : ι → V →L[ℝ] V := fun i ↦ (L i).topologicalClosureᗮ.starProjection
  have hA : ∀ i, ‖A i‖ ≤ 1 := fun i ↦ Submodule.starProjection_norm_le _
  have hAS : ∀ f, Tendsto (fun i ↦ A i (S₀ f)) l (𝓝 0) := fun f ↦ by
    have hconv := tendsto_iff_norm_sub_tendsto_zero.mp
      (P.tendsto_apply_of_tendsto_inclusion_apply h₀ hS (hpt f))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun i ↦ ?_) (by simpa [norm_sub_rev] using hconv)
    have hzero : A i (S i f) = 0 := Submodule.starProjection_orthogonal_apply_eq_zero
      ((L i).le_topologicalClosure ((hS i).apply_mem f))
    calc ‖A i (S₀ f)‖ = ‖A i (S₀ f - S i f)‖ := by rw [map_sub, hzero, sub_zero]
      _ ≤ ‖S₀ f - S i f‖ := Submodule.norm_starProjection_apply_le _ _
  -- The `A i` are uniformly bounded and tend to zero on the dense range of `S₀`.
  have hAall : ∀ u, Tendsto (fun i ↦ A i u) l (𝓝 0) := fun u ↦ by
    simpa using ContinuousLinearMap.tendsto_apply_of_dense (h₀.denseRange hB) (g := 0)
      (Eventually.of_forall hA) (by rintro _ ⟨f, rfl⟩; simpa using hAS f) u
  have hcomp := ContinuousLinearMap.tendsto_comp_zero_of_isCompactOperator hA hAall S₀
    (h₀.isCompactOperator hB)
  have hbound : ∀ i, ‖S i - S₀‖ ≤ √(‖P.form‖ / α) * ‖A i ∘L S₀‖ := fun i ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ by
      have hdist : infDist (S₀ f) (L i : Set V) ≤ ‖A i (S₀ f)‖ := by
        rw [Submodule.norm_starProjection_eq_infDist, Submodule.orthogonal_orthogonal,
          Submodule.topologicalClosure_coe, infDist_closure]
      calc ‖(S i - S₀) f‖ = ‖S₀ f - S i f‖ := by
            rw [sub_apply, norm_sub_rev]
        _ ≤ √(‖P.form‖ / α) * infDist (S₀ f) (L i : Set V) :=
            P.norm_solutionMap_sub_le_infDist hα hcoer h₀ (hS i) f
        _ ≤ √(‖P.form‖ / α) * (‖A i ∘L S₀‖ * ‖f‖) := by
            gcongr
            exact hdist.trans ((A i ∘L S₀).le_opNorm f)
        _ = √(‖P.form‖ / α) * ‖A i ∘L S₀‖ * ‖f‖ := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
    (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hcomp).const_mul √(‖P.form‖ / α))

end CompactFormPair

end TauCeti
