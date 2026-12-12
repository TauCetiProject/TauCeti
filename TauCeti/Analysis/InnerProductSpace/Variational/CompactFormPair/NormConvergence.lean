/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SolutionMap
public import TauCeti.Analysis.InnerProductSpace.Positive.Compact

/-!
# Pointwise convergence of discrete solution operators implies norm convergence

Let `P` be a real compact form pair with inclusion `j : V → H` and form `a`, and let `S₀` be its
solution map on `V` and `S` a solution map on a subspace `L`. The solution operators `j ∘ S` and
`j ∘ S₀ - j ∘ S` on `H` are symmetric, with quadratic forms

* `⟪f, j (S f)⟫ = a(S f, S f)`
  (`TauCeti.CompactFormPair.IsSolutionMap.inner_inclusion_apply`), and
* `⟪f, j (S₀ f - S f)⟫ = a(S₀ f - S f, S₀ f - S f)`
  (`TauCeti.CompactFormPair.IsSolutionMap.form_sub_apply_sub_apply`, by Galerkin
  orthogonality),

so they are positive operators when the energy of `P` is nonnegative
(`TauCeti.CompactFormPair.isPositive_inclusion_comp_of_inner_eq_form`,
`TauCeti.CompactFormPair.IsSolutionMap.isPositive_inclusion_comp`,
`TauCeti.CompactFormPair.IsSolutionMap.isPositive_inclusion_comp_sub`). Hence the errors
`T - T_n = j ∘ S₀ - j ∘ S n` of a family of discrete solution operators lie between `0` and the
compact operator `T = j ∘ S₀` in the Loewner order, and pointwise convergence `T_n f → T f` for
every `f` implies `‖T - T_n‖ → 0` (`TauCeti.CompactFormPair.tendsto_norm_of_tendsto_apply`).
The subspaces need not be closed or finite-dimensional, and neither `V` nor `H` need be complete.

## Main results

* `TauCeti.CompactFormPair.tendsto_norm_of_tendsto_apply`: if the energy is nonnegative and
  `j (S n f) → j (S₀ f)` for every `f`, then `‖j ∘ S₀ - j ∘ S n‖ → 0`.

## References

* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, Proposition 7.6, pp. 50–51.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- For a solution map `S` on any subspace, `⟪f, j (S g)⟫ = a(S f, S g)`. -/
theorem IsSolutionMap.inner_inclusion_apply {P : CompactFormPair ℝ V H} {L : Submodule ℝ V}
    {S : H →L[ℝ] V} (h : P.IsSolutionMap L S) (f g : H) :
    ⟪f, P.inclusion (S g)⟫_ℝ = P.form (S f) (S g) :=
  (h.form_apply f (h.apply_mem g)).symm

/-- For the solution maps `S₀` on `V` and `S` on a subspace, the form of the errors is the
inner product `a(S₀ f - S f, S₀ g - S g) = ⟪f, j (S₀ g - S g)⟫`. -/
theorem IsSolutionMap.form_sub_apply_sub_apply {P : CompactFormPair ℝ V H}
    {L : Submodule ℝ V} {S₀ S : H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀)
    (h : P.IsSolutionMap L S) (f g : H) :
    P.form ((S₀ - S) f) ((S₀ - S) g) = ⟪f, P.inclusion ((S₀ - S) g)⟫_ℝ := by
  -- Galerkin orthogonality, with the arguments of the symmetric form swapped.
  have horth : P.form (S f) (S₀ g - S g) = 0 := by
    rw [P.hermitian, P.form_solutionMap_sub_eq_zero h₀ h g (h.apply_mem f), star_zero]
  rw [sub_apply S₀ S f, sub_apply S₀ S g, map_sub P.form, sub_apply, horth, sub_zero,
    h₀.form_apply f Submodule.mem_top]

/-- An operator `R : H → V` with `⟪f, j (R g)⟫ = a(R f, R g)` for all `f`, `g`, whose values have
nonnegative energy, gives a positive operator `j ∘ R` on `H`. -/
theorem isPositive_inclusion_comp_of_inner_eq_form {P : CompactFormPair ℝ V H} {R : H →L[ℝ] V}
    (hR : ∀ f g, ⟪f, P.inclusion (R g)⟫_ℝ = P.form (R f) (R g))
    (hpos : ∀ f, 0 ≤ P.energy (R f)) : (P.inclusion ∘L R).IsPositive := by
  refine ContinuousLinearMap.isPositive_def.mpr ⟨fun f g ↦ ?_, fun f ↦ ?_⟩
  · rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, real_inner_comm, hR, hR, P.hermitian, star_trivial]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, ContinuousLinearMap.comp_apply,
      real_inner_comm, hR, ← energy_def]
    exact hpos f

/-- If the energy is nonnegative on `L`, the solution operator `j ∘ S` of a solution map `S` on
`L` is a positive operator on `H`. -/
theorem IsSolutionMap.isPositive_inclusion_comp {P : CompactFormPair ℝ V H}
    {L : Submodule ℝ V} {S : H →L[ℝ] V} (h : P.IsSolutionMap L S)
    (hpos : ∀ u ∈ L, 0 ≤ P.energy u) : (P.inclusion ∘L S).IsPositive :=
  isPositive_inclusion_comp_of_inner_eq_form h.inner_inclusion_apply
    fun f ↦ hpos _ (h.apply_mem f)

/-- If the energy is nonnegative, the error operator `j ∘ (S₀ - S)` of the solution maps `S₀` on
`V` and `S` on a subspace is a positive operator on `H`. -/
theorem IsSolutionMap.isPositive_inclusion_comp_sub {P : CompactFormPair ℝ V H}
    {L : Submodule ℝ V} {S₀ S : H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀)
    (h : P.IsSolutionMap L S) (hpos : ∀ u, 0 ≤ P.energy u) :
    (P.inclusion ∘L (S₀ - S)).IsPositive :=
  isPositive_inclusion_comp_of_inner_eq_form
    (fun f g ↦ (h₀.form_sub_apply_sub_apply h f g).symm) fun _ ↦ hpos _

/-- **Pointwise convergence of the discrete solution operators implies norm convergence**
(Boffi, Proposition 7.6). Let `P` be a real compact form pair with nonnegative energy, `S₀` its
solution map on `V`, and `S i` solution maps on arbitrary subspaces `Vn i`. If
`j (S i f) → j (S₀ f)` along `l` for every `f`, then `‖j ∘ S₀ - j ∘ S i‖ → 0`. -/
theorem tendsto_norm_of_tendsto_apply {ι : Type*} {l : Filter ι} (P : CompactFormPair ℝ V H)
    (hpos : ∀ u, 0 ≤ P.energy u) (Vn : ι → Submodule ℝ V) {S₀ : H →L[ℝ] V}
    (hS₀ : P.IsSolutionMap ⊤ S₀) {S : ι → H →L[ℝ] V} (hS : ∀ i, P.IsSolutionMap (Vn i) (S i))
    (hpt : ∀ f, Tendsto (fun i ↦ P.inclusion (S i f)) l (𝓝 (P.inclusion (S₀ f)))) :
    Tendsto (fun i ↦ ‖P.inclusion ∘L S₀ - P.inclusion ∘L S i‖) l (𝓝 0) := by
  refine ContinuousLinearMap.tendsto_norm_of_nonneg_of_le (C := P.inclusion ∘L S₀)
    (P.isCompactOperator.comp_clm S₀) (fun i ↦ ?_) (fun i ↦ ?_) fun f ↦ ?_
  · rw [← ContinuousLinearMap.comp_sub, ContinuousLinearMap.nonneg_iff_isPositive]
    exact hS₀.isPositive_inclusion_comp_sub (hS i) hpos
  · rw [ContinuousLinearMap.le_def, sub_sub_cancel]
    exact (hS i).isPositive_inclusion_comp fun u _ ↦ hpos u
  · have hlim : Tendsto (fun i ↦ (P.inclusion ∘L S₀ - P.inclusion ∘L S i) f) l (𝓝 0) := by
      simpa only [sub_apply, ContinuousLinearMap.comp_apply, sub_self] using
        (tendsto_const_nhds (x := P.inclusion (S₀ f))).sub (hpt f)
    simpa only [RCLike.re_to_real, inner_zero_left] using hlim.inner tendsto_const_nhds

end CompactFormPair

end TauCeti
