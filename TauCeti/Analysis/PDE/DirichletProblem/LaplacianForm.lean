/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SolutionMap
public import TauCeti.Analysis.PDE.DirichletProblem.Poincare
public import TauCeti.Analysis.PDE.Spectrum.Basic
public import TauCeti.Analysis.PDE.WeakLaplacian
import TauCeti.Analysis.Sobolev.W1p.ConnectedComponents

/-!
# The Dirichlet form of the Laplacian

On an open set `Ω ⊆ ℝᵈ`, the Dirichlet form `a(u, v) = ∫_Ω ∇u · ∇v` on `H¹₀(Ω)` is the energy
form of `-Δ`. On a bounded open set, it forms a compact form pair with the value inclusion
`H¹₀(Ω) → L²(Ω)`: the bound `‖u‖² ≤ a(u, u) + ‖u‖²_{L²}` is shifted coercivity with constant and
shift `1`, so no positivity of the dimension is needed. In positive dimension, the Poincaré
inequality makes the form coercive, and the pivot composition of any solution map on `H¹₀(Ω)` is
the Dirichlet solution operator of `-Δ`.

## Main definitions

* `TauCeti.dirichletFormH1L0 Ω`: the Dirichlet form on `H¹₀(Ω)`.
* `TauCeti.dirichletLaplacianFormPair`: the compact form pair of the Dirichlet Laplacian.

## Main results

* `TauCeti.dirichletFormH1L0_apply`: the Dirichlet form is the energy form with coefficient matrix
  `1` and no lower-order terms.
* `TauCeti.dirichletFormH1L0_apply_eq_inner`: `a(u, v) = ⟪∇u, ∇v⟫`; hence `a` is symmetric
  (`TauCeti.dirichletFormH1L0_comm`), `a(u, u) = ‖∇u‖²` (`TauCeti.dirichletFormH1L0_self`) and
  `|a(u, v)| ≤ ‖∇u‖ ‖∇v‖` (`TauCeti.abs_dirichletFormH1L0_le`).
* `TauCeti.dirichletFormH1L0_self_nonneg`, `TauCeti.dirichletFormH1L0_self_eq_zero_iff`,
  `TauCeti.dirichletFormH1L0_self_pos`: `a(u, u) ≥ 0`, with equality only for `u = 0` when `d ≥ 1`.
* `TauCeti.isCoercive_dirichletFormH1L0`: coercivity on a bounded open set in positive dimension,
  the corollary of `TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded` for this form.
* `TauCeti.dirichletLaplacianFormPair_energy_nonneg` and
  `TauCeti.exists_isSolutionMap_dirichletLaplacianFormPair`: the form pair has nonnegative energy
  and, in positive dimension, a solution map on every closed subspace of `H¹₀(Ω)`.
* `TauCeti.CompactFormPair.IsSolutionMap.valueL_comp_eq_dirichletSolutionOperator`: the pivot
  composition of a solution map of the form pair on `H¹₀(Ω)` is
  `TauCeti.PDE.dirichletSolutionOperator`.
* `TauCeti.CompactFormPair.IsSolutionMap.eq_apply_neg_laplacianL`: by Green's identity, a function
  `v ∈ H¹₀(Ω)` that also lies in `H²(Ω)` satisfies `v = U(-Δv)` for the solution map `U` on
  `H¹₀(Ω)`, so `H² ∩ H¹₀` lies in the domain of the Dirichlet Laplacian.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Lemma 3.1, p. 38, identifying the domain of the Dirichlet Laplacian with `H² ∩ H¹₀`.
-/

public section

open Bornology MeasureTheory TopologicalSpace Set TauCeti.PDE
open scoped InnerProductSpace

namespace TauCeti

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

variable (Ω) in
/-- The **Dirichlet form** `a(u, v) = ∫_Ω ∇u · ∇v` on `H¹₀(Ω)`: the energy form with coefficient
matrix `1` and no lower-order terms, the weak form of `-Δ`. -/
noncomputable def dirichletFormH1L0 :
    W1p0 volume Ω 2 →L[ℝ] W1p0 volume Ω 2 →L[ℝ] ℝ :=
  energyFormH1L0 (a := fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) (b := 0) (c := 0)
    (memLp_top_const (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (energyIntegrand (1 : Matrix (Fin d) (Fin d) ℝ) (0 : EuclideanSpace ℝ (Fin d)) (0 : ℝ)))

/-- The Dirichlet form is the energy form on `H¹₀(Ω)` with coefficient matrix `1`. -/
theorem dirichletFormH1L0_def :
    dirichletFormH1L0 Ω = energyFormH1L0 (a := fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) (b := 0)
      (c := 0) (memLp_top_const (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (energyIntegrand (1 : Matrix (Fin d) (Fin d) ℝ) (0 : EuclideanSpace ℝ (Fin d)) (0 : ℝ))) :=
  (rfl)

/-- The Dirichlet form is the energy form of `-Δ` on the underlying Sobolev functions. -/
theorem dirichletFormH1L0_apply (u v : W1p0 volume Ω 2) :
    dirichletFormH1L0 Ω u v = energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
      (u : W1p volume Ω 2) (v : W1p volume Ω 2) :=
  energyFormH1L0_apply _ u v

/-- The Dirichlet form is the `L²` inner product of the gradients: `a(u, v) = ⟪∇u, ∇v⟫`. -/
theorem dirichletFormH1L0_apply_eq_inner (u v : W1p0 volume Ω 2) :
    dirichletFormH1L0 Ω u v =
      ⟪W1p.gradient (u : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ := by
  rw [dirichletFormH1L0_apply, energyFormH1_one_zero_zero_eq_inner]

/-- The Dirichlet form is symmetric. -/
theorem dirichletFormH1L0_comm (u v : W1p0 volume Ω 2) :
    dirichletFormH1L0 Ω u v = dirichletFormH1L0 Ω v u := by
  rw [dirichletFormH1L0_apply, dirichletFormH1L0_apply, energyFormH1_one_zero_zero_comm]

/-- The Dirichlet form is bounded by the gradients: `|a(u, v)| ≤ ‖∇u‖ ‖∇v‖`. -/
theorem abs_dirichletFormH1L0_le (u v : W1p0 volume Ω 2) :
    |dirichletFormH1L0 Ω u v| ≤
      ‖W1p.gradient (u : W1p volume Ω 2)‖ * ‖W1p.gradient (v : W1p volume Ω 2)‖ := by
  rw [dirichletFormH1L0_apply_eq_inner]
  exact abs_real_inner_le_norm _ _

/-- The Dirichlet form of `u` with itself is the squared `L²` norm of the gradient of `u`. -/
@[simp]
theorem dirichletFormH1L0_self (u : W1p0 volume Ω 2) :
    dirichletFormH1L0 Ω u u = ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 := by
  rw [dirichletFormH1L0_apply_eq_inner, real_inner_self_eq_norm_sq]

/-- The Dirichlet form is nonnegative on the diagonal: `0 ≤ a(u, u)`. -/
theorem dirichletFormH1L0_self_nonneg (u : W1p0 volume Ω 2) : 0 ≤ dirichletFormH1L0 Ω u u := by
  rw [dirichletFormH1L0_self]
  positivity

/-- **The Dirichlet form is positive definite** on `H¹₀(Ω)` in dimension at least one:
`a(u, u) = 0` only for `u = 0`, since an element of `H¹₀(Ω)` with zero gradient vanishes. -/
theorem dirichletFormH1L0_self_eq_zero_iff [NeZero d] (u : W1p0 volume Ω 2) :
    dirichletFormH1L0 Ω u u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ W1p0.eq_zero_of_gradient_eq_zero ENNReal.ofNat_ne_top ?_, fun h ↦ by simp [h]⟩
  rwa [dirichletFormH1L0_self, sq_eq_zero_iff, norm_eq_zero] at h

/-- The Dirichlet form is positive on the nonzero elements of `H¹₀(Ω)`, in dimension at least
one. -/
theorem dirichletFormH1L0_self_pos [NeZero d] {u : W1p0 volume Ω 2} (hu : u ≠ 0) :
    0 < dirichletFormH1L0 Ω u u :=
  (dirichletFormH1L0_self_nonneg u).lt_of_ne' ((dirichletFormH1L0_self_eq_zero_iff u).not.2 hu)

/-- The Dirichlet form of the Laplacian is coercive on a bounded open set of positive dimension. -/
theorem isCoercive_dirichletFormH1L0 [NeZero d]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCoercive (dirichletFormH1L0 Ω) := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    obtain ⟨_, h⟩ := exists_isCoercive_laplacian_of_isBounded hΩ
    rwa [dirichletFormH1L0_def]

/-- The compact form pair of the Dirichlet Laplacian on a bounded open set, with form domain
`H¹₀(Ω)` and pivot `L²(Ω)`. Its shifted coercivity bound is `‖u‖² ≤ a(u, u) + ‖u‖²_{L²}`. -/
noncomputable def dirichletLaplacianFormPair
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    CompactFormPair ℝ (W1p0 volume Ω 2)
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) where
  inclusion := W1p0.valueL
  injective := W1p0.valueL_injective
  denseRange := W1p0.denseRange_valueL_two
  isCompactOperator := W1p0.isCompactOperator_valueL (by simp) hΩ
  form := dirichletFormH1L0 Ω
  hermitian u v := by simpa only [star_trivial] using dirichletFormH1L0_comm u v
  exists_shifted_coercive := by
    refine ⟨1, one_pos, 1, fun u ↦ ?_⟩
    have h := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u : W1p volume Ω 2)
    rw [RCLike.re_to_real, dirichletFormH1L0_self, W1p0.valueL_apply, one_mul, one_mul]
    exact (h.trans (add_comm _ _)).le

/-- The inclusion of the Dirichlet Laplacian form pair sends a Sobolev jet to its value. -/
@[simp]
theorem dirichletLaplacianFormPair_inclusion
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    (dirichletLaplacianFormPair hΩ).inclusion = W1p0.valueL :=
  (rfl)

/-- The form of the Dirichlet Laplacian form pair is the Dirichlet form. -/
@[simp]
theorem dirichletLaplacianFormPair_form
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    (dirichletLaplacianFormPair hΩ).form = dirichletFormH1L0 Ω :=
  (rfl)

/-- The energy of the Dirichlet Laplacian form pair is nonnegative: `0 ≤ a(u, u)`. -/
theorem dirichletLaplacianFormPair_energy_nonneg
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (u : W1p0 volume Ω 2) :
    0 ≤ (dirichletLaplacianFormPair hΩ).energy u := by
  rw [CompactFormPair.energy_def, dirichletLaplacianFormPair_form, RCLike.re_to_real]
  exact dirichletFormH1L0_self_nonneg u

/-- On a bounded open set of positive dimension, the Dirichlet Laplacian form pair has a solution
map on every closed subspace of `H¹₀(Ω)`, in particular on `H¹₀(Ω)` itself and on every
finite-dimensional trial space. -/
theorem exists_isSolutionMap_dirichletLaplacianFormPair [NeZero d]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {L : Submodule ℝ (W1p0 volume Ω 2)}
    (hL : IsClosed (L : Set (W1p0 volume Ω 2))) :
    ∃ U, (dirichletLaplacianFormPair hΩ).IsSolutionMap L U := by
  obtain ⟨α, hα, hcoer⟩ := isCoercive_dirichletFormH1L0 hΩ
  obtain ⟨U, hU, -⟩ := (dirichletLaplacianFormPair hΩ).existsUnique_isSolutionMap hα
    (fun w _ ↦ by
      simpa only [CompactFormPair.energy_def, dirichletLaplacianFormPair_form, RCLike.re_to_real,
        pow_two, mul_assoc] using hcoer w) hL
  exact ⟨U, hU⟩

/-- The value of a solution map of the Dirichlet Laplacian form pair on all of `H¹₀(Ω)` is the
Dirichlet solution operator of `-Δ`, for any integrability witness and coercivity proof of the
energy form. -/
theorem CompactFormPair.IsSolutionMap.valueL_comp_eq_dirichletSolutionOperator
    {hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {U : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] W1p0 volume Ω 2}
    (hU : (dirichletLaplacianFormPair hΩ).IsSolutionMap ⊤ U)
    (hcoeff : MemLp (fun x ↦ energyIntegrand
        ((fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)
        ((0 : EuclideanSpace ℝ (Fin d) → ℝ) x)) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) :
    W1p0.valueL.comp U = dirichletSolutionOperator hcoeff hcoercive := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [dirichletSolutionOperator_def, IsCoercive.formSolutionOperator_apply,
    ContinuousLinearMap.comp_apply]
  refine congrArg W1p0.valueL (hU.eq_apply_of_mem Submodule.mem_top fun v _ ↦ ?_).symm
  rw [dirichletLaplacianFormPair_form, dirichletLaplacianFormPair_inclusion, dirichletFormH1L0_def]
  exact hcoercive.apply_formSolutionMap W1p0.valueL f v

/-- A function `v ∈ H¹₀(Ω)` with the same value as `ws ∈ H²(Ω)` is the weak solution of
`-Δv = -Δws`: it is the value at `-Δws` of the solution map of the Dirichlet Laplacian form pair
on `H¹₀(Ω)`. -/
theorem CompactFormPair.IsSolutionMap.eq_apply_neg_laplacianL
    {hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {U : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] W1p0 volume Ω 2}
    (hU : (dirichletLaplacianFormPair hΩ).IsSolutionMap ⊤ U) {v : W1p0 volume Ω 2}
    {ws : Wkp volume Ω 2 2} (hws : Wkp.value 2 ws = W1p.value (v : W1p volume Ω 2)) :
    v = U (-Wkp.value 0 (Wkp.laplacianL 0 ws)) := by
  have hws1 : Wkp.firstOrder 1 ws = (v : W1p volume Ω 2) :=
    W1p.value_injective (by rw [Wkp.value_firstOrder, hws])
  refine hU.eq_apply_of_mem Submodule.mem_top fun w _ ↦ ?_
  rw [dirichletLaplacianFormPair_form, dirichletLaplacianFormPair_inclusion,
    dirichletFormH1L0_apply_eq_inner, ← hws1, inner_gradient_firstOrder_eq_neg_inner_laplacianL,
    W1p0.valueL_apply, inner_neg_left]

end TauCeti
