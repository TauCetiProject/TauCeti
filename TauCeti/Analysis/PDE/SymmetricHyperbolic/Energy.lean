/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Matrix.ContDiff
import TauCeti.Topology.Instances.Matrix.MulVec

/-!
# The energy identity for linear symmetric hyperbolic systems

For a linear system `A⁰ ∂ₜu + Σⱼ Aʲ ∂ⱼu + B u` with symmetric principal coefficients, the
quadratic forms `⟪A⁰u, u⟫` and `⟪Aʲu, u⟫` satisfy the pointwise identity

    ∂ₜ⟪A⁰u, u⟫ + Σⱼ ∂ⱼ⟪Aʲu, u⟫ = ⟪K u, u⟫ + 2⟪L u, u⟫,
    K = ∂ₜA⁰ + Σⱼ ∂ⱼAʲ − B − Bᵀ,

where `L u` is the differential expression `LinearSystem.apply` and `⟪v, w⟫ = v ⬝ᵥ w`.

* `LinearSystem.energyMatrix S t x` is the matrix `K`, jointly continuous when `A⁰`, `Aʲ` are
  `C¹` and `B` is continuous (`LinearSystem.continuous_energyMatrix`);
* `LinearSystem.energy_identity` is the identity at a point where `A⁰` is differentiable in
  `t`, `Aʲ` is differentiable in `x`, the unknown is differentiable in `t` and in `x`, and
  `A⁰`, `Aʲ` are symmetric;
* `LinearSystem.IsClassicalSolution.energy_identity` is the identity with `L u = F` for a
  classical solution, at a point of the open slab where `A⁰`, `Aʲ` are symmetric and
  differentiable in `(t, x)`.

Symmetry of `Aʲ` is used exactly in `∂ⱼ⟪Aʲu, u⟫ = ⟪(∂ⱼAʲ)u, u⟫ + 2⟪Aʲ∂ⱼu, u⟫`
(`Matrix.IsSymm.fderiv_dotProduct_mulVec_self_apply`).

Integrating the identity over space, for a classical solution that vanishes outside a fixed ball,
removes the divergence terms `∂ⱼ⟪Aʲu, u⟫`. This controls the energy `E(t) = ∫ ⟪A⁰u, u⟫(t)`, the
quantity bounded by the `L²` energy estimate:

* `LinearSystem.continuousOn_integral_dotProduct_A0`: `E` is continuous on `[0, T]`;
* `LinearSystem.IsClassicalSolution.hasDerivAt_integral_dotProduct_A0`: on `(0, T)`,
  `E' = ∫ (⟪K u, u⟫ + 2⟪u, F⟫)`;
* `LinearSystem.IsClassicalSolution.integral_dotProduct_A0_sub_eq`: the integrated energy
  identity `E(t) − E(0) = ∫₀ᵗ ∫ (⟪K u, u⟫ + 2⟪u, F⟫) dx ds` for `t ∈ [0, T]`.

Only the time coefficient `A⁰` needs joint regularity; the `Aʲ` enter through their spatial
derivatives at each fixed time, and `B` and `F` need no regularity, because on the open slab the
integrand equals the time derivative of the energy density plus spatial divergences.

## References

* F. John, *Partial Differential Equations* (1982), Ch. 5, (3.5a)–(3.5b), p. 164, and
  (3.6)–(3.8), p. 164.
-/

public section

open Function Matrix Set

namespace TauCeti.SymmetricHyperbolic

variable {n N : ℕ}

/-- The matrix `K = ∂ₜA⁰ + Σⱼ ∂ⱼAʲ − B − Bᵀ` of the energy identity. -/
noncomputable def LinearSystem.energyMatrix (S : LinearSystem n N) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin N) (Fin N) ℝ :=
  matDt S.A0 t x + ∑ j, matDx (S.A j) j t x - S.B t x - (S.B t x)ᵀ

/-- The defining formula of the energy matrix. -/
theorem LinearSystem.energyMatrix_def (S : LinearSystem n N) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    S.energyMatrix t x = matDt S.A0 t x + ∑ j, matDx (S.A j) j t x - S.B t x - (S.B t x)ᵀ := by
  rw [LinearSystem.energyMatrix]

/-- The energy matrix is jointly continuous when `A⁰` and the `Aʲ` are jointly `C¹` and `B` is
jointly continuous. -/
theorem LinearSystem.continuous_energyMatrix (S : LinearSystem n N)
    (hA0 : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (hA : ∀ j, ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A j p.1 p.2))
    (hB : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.B p.1 p.2) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.energyMatrix p.1 p.2 := by
  simp only [LinearSystem.energyMatrix_def]
  exact (((continuous_matDt hA0).add (continuous_finsetSum _ fun j _ ↦
    continuous_matDx (hA j) j)).sub hB).sub hB.matrix_transpose

/-- **The energy identity** at a point:
`∂ₜ⟪A⁰u, u⟫ + Σⱼ ∂ⱼ⟪Aʲu, u⟫ = ⟪K u, u⟫ + 2⟪L u, u⟫`, where `L u = S.apply u` and
`K = S.energyMatrix`. It needs, at the point, differentiability of `A⁰` in `t`, (Fréchet)
differentiability of `Aʲ` in `x` (in all space directions), differentiability of `u` in `t` and
(Fréchet) in `x`, and symmetry of `A⁰` and `Aʲ`. -/
theorem LinearSystem.energy_identity (S : LinearSystem n N)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hA0 : ∀ a b, DifferentiableAt ℝ (fun s ↦ S.A0 s x a b) t)
    (hA : ∀ j a b, DifferentiableAt ℝ (fun y ↦ S.A j t y a b) x)
    (hut : DifferentiableAt ℝ (fun s ↦ u s x) t) (hux : DifferentiableAt ℝ (u t) x)
    (hS0 : (S.A0 t x).IsSymm) (hS : ∀ j, (S.A j t x).IsSymm) :
    deriv (fun s ↦ u s x ⬝ᵥ (S.A0 s x *ᵥ u s x)) t +
        ∑ j, fderiv ℝ (fun y ↦ u t y ⬝ᵥ (S.A j t y *ᵥ u t y)) x (EuclideanSpace.single j 1) =
      u t x ⬝ᵥ (S.energyMatrix t x *ᵥ u t x) + 2 * (u t x ⬝ᵥ S.apply u t x) := by
  have htime : deriv (fun s ↦ u s x ⬝ᵥ (S.A0 s x *ᵥ u s x)) t =
      u t x ⬝ᵥ (matDt S.A0 t x *ᵥ u t x) +
        2 * (u t x ⬝ᵥ (S.A0 t x *ᵥ deriv (fun s ↦ u s x) t)) := by
    refine (Matrix.IsSymm.hasDerivAt_dotProduct_mulVec_self_of_entries
      (M := fun s ↦ S.A0 s x) (u := fun s ↦ u s x) hS0 (fun a b ↦ ?_) hut.hasDerivAt).deriv
    rw [matDt_apply]
    exact (hA0 a b).hasDerivAt
  have hspace (j : Fin n) :
      fderiv ℝ (fun y ↦ u t y ⬝ᵥ (S.A j t y *ᵥ u t y)) x (EuclideanSpace.single j 1) =
        u t x ⬝ᵥ (matDx (S.A j) j t x *ᵥ u t x) +
          2 * (u t x ⬝ᵥ (S.A j t x *ᵥ fderiv ℝ (u t) x (EuclideanSpace.single j 1))) := by
    rw [(hS j).fderiv_dotProduct_mulVec_self_apply (hA j) hux]
    congr 3
    ext a b
    rw [matDx_apply, of_apply]
  have hBt : u t x ⬝ᵥ ((S.B t x)ᵀ *ᵥ u t x) = u t x ⬝ᵥ (S.B t x *ᵥ u t x) := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  simp only [htime, hspace, Finset.sum_add_distrib, LinearSystem.energyMatrix_def,
    LinearSystem.apply_def, sub_mulVec, add_mulVec, sum_mulVec, dotProduct_sub, dotProduct_add,
    dotProduct_sum, hBt, mul_add, Finset.mul_sum]
  ring

/-- **The energy identity for classical solutions.** For a classical solution `u` with source
`F`, at a point `(t, x)` of the open slab `(0, T) × ℝⁿ` where the coefficients `A⁰` and `Aʲ` are
symmetric and differentiable in `(t, x)`,
`∂ₜ⟪A⁰u, u⟫ + Σⱼ ∂ⱼ⟪Aʲu, u⟫ = ⟪K u, u⟫ + 2⟪F, u⟫`. -/
theorem LinearSystem.IsClassicalSolution.energy_identity {S : LinearSystem n N}
    {F u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)} {T t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : S.IsClassicalSolution F T u) (ht : t ∈ Ioo 0 T)
    (hA0 : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
      (t, x))
    (hA : ∀ j, DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      of.symm (S.A j p.1 p.2)) (t, x))
    (hS0 : (S.A0 t x).IsSymm) (hS : ∀ j, (S.A j t x).IsSymm) :
    deriv (fun s ↦ u s x ⬝ᵥ (S.A0 s x *ᵥ u s x)) t +
        ∑ j, fderiv ℝ (fun y ↦ u t y ⬝ᵥ (S.A j t y *ᵥ u t y)) x (EuclideanSpace.single j 1) =
      u t x ⬝ᵥ (S.energyMatrix t x *ᵥ u t x) + 2 * (u t x ⬝ᵥ F t x) := by
  rw [S.energy_identity (differentiableAt_entry_fst hA0)
    (fun j ↦ differentiableAt_entry_snd (hA j))
    (hu.differentiableAt_time ht x) (hu.differentiableAt_space ht x) hS0 hS, hu.apply_eq ht x]

/-- The source of a classical solution agrees on the open slab with a function continuous on the
closed slab, when the coefficients are jointly continuous: there `F = S.apply u`, and the first
derivatives of `u` extend continuously to the closed slab. -/
theorem LinearSystem.IsClassicalSolution.exists_continuousOn_eq_source {S : LinearSystem n N}
    {F u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)} {T : ℝ} (hu : S.IsClassicalSolution F T u)
    (hA0 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.A0 p.1 p.2)
    (hA : ∀ j, Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.A j p.1 p.2)
    (hB : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.B p.1 p.2) :
    ∃ G : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ),
      ContinuousOn (uncurry G) (Icc 0 T ×ˢ univ) ∧ ∀ t ∈ Ioo 0 T, G t = F t := by
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨0, continuousOn_const, fun t ht ↦ absurd (ht.1.trans ht.2) hT.not_gt⟩
  let D := fderivWithin ℝ (uncurry u) (Icc 0 T ×ˢ univ)
  have hD (v) : ContinuousOn (fun p ↦ D p v) (Icc 0 T ×ˢ univ) :=
    (hu.contDiffOn.continuousOn_fderivWithin ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)
      le_rfl).clm_apply continuousOn_const
  refine ⟨fun t x ↦ S.A0 t x *ᵥ D (t, x) (1, 0) +
      (∑ j, S.A j t x *ᵥ D (t, x) (0, EuclideanSpace.single j 1)) + S.B t x *ᵥ u t x,
    ((hA0.continuousOn.matrix_mulVec (hD _)).add (continuousOn_finsetSum _ fun j _ ↦
      (hA j).continuousOn.matrix_mulVec (hD _))).add
      (hB.continuousOn.matrix_mulVec hu.contDiffOn.continuousOn),
    fun t ht ↦ funext fun x ↦ ?_⟩
  rw [← hu.apply_eq ht x, S.apply_eq_fderiv_uncurry (hu.differentiableAt_uncurry ht x)]
  simp only [D, fderivWithin_of_mem_nhds
    (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) Filter.univ_mem)]

/-! ### The integrated energy identity -/

section Integrated

open MeasureTheory Metric

variable {S : LinearSystem n N} {F u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)} {T R : ℝ}

/-- The time derivative of `u` within the closed slab `[0, T] × ℝⁿ`. On the open slab it is the
time derivative of `u`; for a classical solution it is continuous up to the boundary. -/
private noncomputable def timeDeriv (u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)) (T t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin N → ℝ :=
  fderivWithin ℝ (uncurry u) (Icc 0 T ×ˢ univ) (t, x) (1, 0)

/-- The time derivative of the energy density `⟪A⁰u, u⟫`, written with `timeDeriv` so that it is
continuous on the closed slab. -/
private noncomputable def energyDensityDeriv (S : LinearSystem n N)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)) (T t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  timeDeriv u T t x ⬝ᵥ (S.A0 t x *ᵥ u t x) + u t x ⬝ᵥ (matDt S.A0 t x *ᵥ u t x) +
    u t x ⬝ᵥ (S.A0 t x *ᵥ timeDeriv u T t x)

private theorem continuousOn_timeDeriv (hu : S.IsClassicalSolution F T u) (hT : 0 < T) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ timeDeriv u T p.1 p.2)
      (Icc 0 T ×ˢ univ) :=
  (hu.contDiffOn.continuousOn_fderivWithin ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)
    le_rfl).clm_apply continuousOn_const

private theorem hasDerivAt_timeDeriv (hu : S.IsClassicalSolution F T u) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ u s x) (timeDeriv u T t x) t := by
  rw [timeDeriv, fderivWithin_of_mem_nhds
    (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) Filter.univ_mem)]
  exact TauCeti.hasDerivAt_slice_left (hu.differentiableAt_uncurry ht x)

private theorem continuousOn_energyDensityDeriv (hu : S.IsClassicalSolution F T u) (hT : 0 < T)
    (hA0 : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2)) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ energyDensityDeriv S u T p.1 p.2)
      (Icc 0 T ×ˢ univ) := by
  have hdot : Continuous fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ q.1 ⬝ᵥ q.2 :=
    continuous_fst.dotProduct continuous_snd
  have hmv : Continuous fun q : Matrix (Fin N) (Fin N) ℝ × (Fin N → ℝ) ↦ q.1 *ᵥ q.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  have hv := continuousOn_timeDeriv hu hT
  have hw : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u p.1 p.2) (Icc 0 T ×ˢ univ) :=
    hu.contDiffOn.continuousOn
  have hM := hA0.continuous.continuousOn (s := Icc 0 T ×ˢ univ)
  have hM' := (continuous_matDt hA0).continuousOn (s := Icc 0 T ×ˢ univ)
  exact ((hdot.comp_continuousOn (hv.prodMk (hmv.comp_continuousOn (hM.prodMk hw)))).add
    (hdot.comp_continuousOn (hw.prodMk (hmv.comp_continuousOn (hM'.prodMk hw))))).add
    (hdot.comp_continuousOn (hw.prodMk (hmv.comp_continuousOn (hM.prodMk hv))))

private theorem hasDerivAt_energyDensity (hu : S.IsClassicalSolution F T u) {t : ℝ}
    (ht : t ∈ Ioo 0 T)
    (hA0 : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ u s x ⬝ᵥ (S.A0 s x *ᵥ u s x)) (energyDensityDeriv S u T t x) t :=
  hasDerivAt_dotProduct_mulVec_self_of_entries (fun a b ↦ by
    rw [matDt_apply]
    exact (differentiableAt_entry_fst (hA0.differentiable one_ne_zero (t, x)) a b).hasDerivAt)
    (hasDerivAt_timeDeriv hu ht x)

private theorem energyDensityDeriv_eq_zero {t : ℝ} (ht : t ∈ Icc 0 T)
    (hR : ∀ s ∈ Icc 0 T, ∀ x, R < ‖x‖ → u s x = 0) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ closedBall 0 R) : energyDensityDeriv S u T t x = 0 := by
  simp [energyDensityDeriv, hR t ht x (by simpa using hx)]

private theorem integrable_energyDensityDeriv (hu : S.IsClassicalSolution F T u) (hT : 0 < T)
    (hA0 : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (hR : ∀ s ∈ Icc 0 T, ∀ x, R < ‖x‖ → u s x = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (energyDensityDeriv S u T t) :=
  (continuousOn_univ.1 ((continuousOn_energyDensityDeriv hu hT hA0).comp
    (continuous_const.prodMk continuous_id).continuousOn fun x _ ↦ ⟨ht, mem_univ x⟩)
    ).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 R) fun _ hx ↦
      energyDensityDeriv_eq_zero ht hR hx)

/-- At a time of the open slab, the integral of `⟪K u, u⟫ + 2⟪u, F⟫` is the integral of the time
derivative of the energy density: the spatial divergence terms of the energy identity integrate
to zero. -/
private theorem integral_energyMatrix_eq (hu : S.IsClassicalSolution F T u) {t : ℝ}
    (ht : t ∈ Ioo 0 T)
    (hA0 : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (hA : ∀ j, ContDiff ℝ 1 fun y ↦ of.symm (S.A j t y))
    (hS0 : ∀ x, (S.A0 t x).IsSymm) (hS : ∀ j x, (S.A j t x).IsSymm)
    (hR : ∀ s ∈ Icc 0 T, ∀ x, R < ‖x‖ → u s x = 0) :
    ∫ x, (u t x ⬝ᵥ (S.energyMatrix t x *ᵥ u t x) + 2 * (u t x ⬝ᵥ F t x)) =
      ∫ x, energyDensityDeriv S u T t x := by
  have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hut := hu.contDiff_space ht
  have hq (j : Fin n) : ContDiff ℝ 1 fun y ↦ u t y ⬝ᵥ (S.A j t y *ᵥ u t y) :=
    hut.dotProduct ((hA j).matrix_mulVec hut)
  have hqs (j : Fin n) : HasCompactSupport fun y ↦ u t y ⬝ᵥ (S.A j t y *ᵥ u t y) :=
    HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx ↦ by
      simp [hR t ht' x (by simpa using hx)]
  have hpt (x : EuclideanSpace ℝ (Fin n)) :
      u t x ⬝ᵥ (S.energyMatrix t x *ᵥ u t x) + 2 * (u t x ⬝ᵥ F t x) =
        energyDensityDeriv S u T t x +
          ∑ j, fderiv ℝ (fun y ↦ u t y ⬝ᵥ (S.A j t y *ᵥ u t y)) x (EuclideanSpace.single j 1) := by
    have h := S.energy_identity
      (fun a b ↦ differentiableAt_entry_fst (hA0.differentiable one_ne_zero (t, x)) a b)
      (fun j a b ↦ differentiableAt_pi.1
        (differentiableAt_pi.1 ((hA j).differentiable one_ne_zero x) a) b)
      (hasDerivAt_timeDeriv hu ht x).differentiableAt (hu.differentiableAt_space ht x)
      (hS0 x) (fun j ↦ hS j x)
    rw [hu.apply_eq ht x, (hasDerivAt_energyDensity hu ht hA0 x).deriv] at h
    exact h.symm
  have hint (j : Fin n) := integrable_fderiv_apply_of_hasCompactSupport (μ := volume) (hq j) (hqs j)
    (EuclideanSpace.single j 1)
  simp_rw [hpt]
  rw [integral_add (integrable_energyDensityDeriv hu (ht.1.trans ht.2) hA0 hR ht')
      (integrable_finsetSum _ fun j _ ↦ hint j),
    integral_finsetSum _ fun j _ ↦ hint j]
  simp [integral_fderiv_apply_eq_zero_of_hasCompactSupport (hq _) (hqs _)]

/-- The energy `t ↦ ∫ ⟪A⁰u, u⟫(t)` is continuous on `[0, T]` when `u` is continuous on the closed
slab `[0, T] × ℝⁿ` and vanishes outside the closed ball of radius `R` at every time of `[0, T]`,
and `A⁰` is jointly continuous. -/
theorem LinearSystem.continuousOn_integral_dotProduct_A0 (S : LinearSystem n N)
    (hu : ContinuousOn (uncurry u) (Icc 0 T ×ˢ univ))
    (hA0 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (hR : ∀ t ∈ Icc 0 T, ∀ x, R < ‖x‖ → u t x = 0) :
    ContinuousOn (fun t ↦ ∫ x, u t x ⬝ᵥ (S.A0 t x *ᵥ u t x)) (Icc 0 T) := by
  have hdot : Continuous fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ q.1 ⬝ᵥ q.2 :=
    continuous_fst.dotProduct continuous_snd
  have hmv : Continuous fun q : Matrix (Fin N) (Fin N) ℝ × (Fin N → ℝ) ↦ q.1 *ᵥ q.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  refine continuousOn_integral_of_compact_support (isCompact_closedBall 0 R)
    (hdot.comp_continuousOn (hu.prodMk
      (hmv.comp_continuousOn (hA0.continuousOn.prodMk hu)))) fun t x ht hx ↦ ?_
  simp [hR t ht x (by simpa using hx)]

/-- **Derivative of the energy.** For a classical solution `u` on `[0, T]` vanishing outside the
closed ball of radius `R` at every time of `[0, T]`, with `A⁰` jointly `C¹`, the energy
`E(s) = ∫ ⟪A⁰u, u⟫(s)` has derivative `∫ (⟪K u, u⟫ + 2⟪u, F⟫)` at every `t ∈ (0, T)` where `A⁰`
and the `Aʲ` are symmetric and the `Aʲ` are `C¹` in space, `K` being `S.energyMatrix`. -/
theorem LinearSystem.IsClassicalSolution.hasDerivAt_integral_dotProduct_A0
    (hu : S.IsClassicalSolution F T u) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hA0 : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (hA : ∀ j, ContDiff ℝ 1 fun y ↦ of.symm (S.A j t y))
    (hS0 : ∀ x, (S.A0 t x).IsSymm) (hS : ∀ j x, (S.A j t x).IsSymm)
    (hR : ∀ s ∈ Icc 0 T, ∀ x, R < ‖x‖ → u s x = 0) :
    HasDerivAt (fun s ↦ ∫ x, u s x ⬝ᵥ (S.A0 s x *ᵥ u s x))
      (∫ x, (u t x ⬝ᵥ (S.energyMatrix t x *ᵥ u t x) + 2 * (u t x ⬝ᵥ F t x))) t := by
  have hcont (s : ℝ) (hs : s ∈ Ioo 0 T) :
      Continuous fun x ↦ u s x ⬝ᵥ (S.A0 s x *ᵥ u s x) :=
    have hus := (hu.contDiff_space hs).continuous
    hus.dotProduct ((hA0.continuous.comp (continuous_const.prodMk continuous_id)).matrix_mulVec hus)
  rw [integral_energyMatrix_eq hu ht hA0 hA hS0 hS hR]
  exact hasDerivAt_integral_of_compact_support (Ioo_mem_nhds ht.1 ht.2)
    (isCompact_closedBall 0 R) hcont
    ((continuousOn_energyDensityDeriv hu (ht.1.trans ht.2) hA0).mono
      (prod_mono Ioo_subset_Icc_self subset_rfl))
    (fun s hs x ↦ hasDerivAt_energyDensity hu hs hA0 x)
    fun s hs x hx ↦ by simp [hR s (Ioo_subset_Icc_self hs) x (by simpa using hx)]

/-- **The integrated energy identity.** For a classical solution `u` on `[0, T]` vanishing
outside the closed ball of radius `R` at every time of `[0, T]`, with `A⁰` jointly `C¹`, and with
`A⁰`, `Aʲ` symmetric and the `Aʲ` `C¹` in space at every time of `(0, T)`, for `t ∈ [0, T]`
`∫ ⟪A⁰u, u⟫(t) − ∫ ⟪A⁰u, u⟫(0) = ∫₀ᵗ ∫ (⟪K u, u⟫ + 2⟪u, F⟫) dx ds`, `K` being
`S.energyMatrix`. -/
theorem LinearSystem.IsClassicalSolution.integral_dotProduct_A0_sub_eq
    (hu : S.IsClassicalSolution F T u)
    (hA0 : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (hA : ∀ j, ∀ s ∈ Ioo 0 T, ContDiff ℝ 1 fun y ↦ of.symm (S.A j s y))
    (hS0 : ∀ s ∈ Ioo 0 T, ∀ x, (S.A0 s x).IsSymm)
    (hS : ∀ j, ∀ s ∈ Ioo 0 T, ∀ x, (S.A j s x).IsSymm)
    (hR : ∀ s ∈ Icc 0 T, ∀ x, R < ‖x‖ → u s x = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x, u t x ⬝ᵥ (S.A0 t x *ᵥ u t x)) - ∫ x, u 0 x ⬝ᵥ (S.A0 0 x *ᵥ u 0 x) =
      ∫ s in 0..t, ∫ x, (u s x ⬝ᵥ (S.energyMatrix s x *ᵥ u s x) + 2 * (u s x ⬝ᵥ F s x)) := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp
  have hT : 0 < T := ht0.trans_le ht.2
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hIoo : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  -- The integrand agrees on `(0, t)` with the integral of the derivative of the energy density,
  -- which is continuous on `[0, T]`.
  have hcont : ContinuousOn (fun s ↦ ∫ x, energyDensityDeriv S u T s x) (Icc 0 T) :=
    continuousOn_integral_of_compact_support (isCompact_closedBall 0 R)
      (continuousOn_energyDensityDeriv hu hT hA0) fun s x hs hx ↦
        energyDensityDeriv_eq_zero hs hR hx
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0.le
    ((S.continuousOn_integral_dotProduct_A0 hu.contDiffOn.continuousOn hA0.continuous hR).mono
      hsub)
    (fun s hs ↦ hu.hasDerivAt_integral_dotProduct_A0 (hIoo hs) hA0 (fun j ↦ hA j s (hIoo hs))
      (hS0 s (hIoo hs)) (fun j ↦ hS j s (hIoo hs)) hR) ?_).symm
  refine ((hcont.mono hsub).intervalIntegrable_of_Icc ht0.le).congr_uIoo fun s hs ↦ ?_
  rw [uIoo_of_le ht0.le] at hs
  exact (integral_energyMatrix_eq hu (hIoo hs) hA0 (fun j ↦ hA j s (hIoo hs)) (hS0 s (hIoo hs))
    (fun j ↦ hS j s (hIoo hs)) hR).symm

end Integrated

end TauCeti.SymmetricHyperbolic
