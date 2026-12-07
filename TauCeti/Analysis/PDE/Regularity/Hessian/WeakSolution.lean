/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.RieszTransform
import TauCeti.Analysis.PDE.Regularity.Hessian.Classical
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Laplacian
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled
import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Topology.MetricSpace.Holder

/-!
# The Hessian of weak solutions of Poisson's equation

Let `Ω ⊆ ℝ^{n+1}` be open and let `u ∈ H¹(Ω)` be a weak solution of Poisson's equation
`-Δu = f` in `Ω`, that is `∫_Ω ∇u · ∇v = ∫_Ω f v` for every `v ∈ H¹₀(Ω)`, with no boundary
condition. The main example is the weak solution of the Dirichlet problem, `u ∈ H¹₀(Ω)`
(`TauCeti.PDE.IsWeakSolutionDirichlet`, through `TauCeti.PDE.isWeakSolutionDirichlet_iff`), which
exists and is unique when `Ω` lies in a ball
(`TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball`).

The Laplacian has two regularity theories, each with its own notion of solution: the
divergence-form theory of weak solutions in `H¹`, and the non-divergence theory of classical
`C²` solutions, with its Calderón–Zygmund and Schauder estimates. This file shows that for smooth
data both describe the same function, the precise representative `U` of `u`.

* **Weak solutions with smooth data are smooth.** If `f` is smooth on `Ω`, then `U` is smooth on
  `Ω` and solves `-ΔU = f` at every point of `Ω`
  (`TauCeti.PDE.contDiffOn_preciseRepresentative_and_neg_laplacian_eq_of_contDiffOn`). This is
  interior regularity of weak solutions
  (`TauCeti.PDE.UniformlyEllipticOn.exists_contDiffOn_ae_eq_of_contDiffOn`) combined with the
  identification of the precise representative as a classical solution
  (`TauCeti.PDE.contDiffOn_preciseRepresentative_and_neg_laplacian_eq`).
* **Second derivatives are Riesz transforms.** If `f` is smooth with compact support on `ℝ^{n+1}`,
  there is a function `h` harmonic in `Ω` with

  `D²U(v, w) = R_v R_w f + D²h(v, w)` almost everywhere on `Ω`

  (`TauCeti.PDE.exists_harmonicOnNhd_and_ae_iteratedFDeriv_preciseRepresentative_eq`), namely
  `h = U - P` for the potential `P` of
  `TauCeti.exists_contDiff_laplacian_eq_neg_and_rieszTransform_ae_eq`. The harmonic part depends
  on `Ω` and on the boundary values of `u` and is smooth in `Ω`; the singular integral part
  `R_v R_w f` depends on neither.
* **The interior Schauder estimate.** There is `C`, depending only on the dimension and on
  `α ∈ (0, 1)`, such that whenever `B(x₀, 2r) ⊆ Ω`, `|U| ≤ M` there and `f` is `α`-Hölder there
  with constant `K`,

  `[D²U]_{α; B[x₀, r]} ≤ C (r^{-2-α} M + K)`

  (`TauCeti.PDE.exists_holderOnWith_iteratedFDeriv_two_preciseRepresentative_closedBall`). No
  regularity of `f` outside the ball is needed: `U` is a classical solution on the ball, to which
  the scaled interior Schauder estimate of the non-divergence theory applies.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.3.1, Theorem 3.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 6.2 and Section 9.4.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter III,
  §1.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set Filter TopologicalSpace TauCeti.MeasureTheory
open scoped NNReal ContDiff Laplacian Topology

namespace TauCeti.PDE

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {u : W1p volume Omega 2}

/-- **Weak solutions of Poisson's equation with smooth data are smooth classical solutions.** Let
`u ∈ H¹(Ω)` be a weak solution of `-Δu = f` in `Ω`, with `f ∈ L²(Ω)` smooth on `Ω`. Then the
precise representative `U` of `u` is smooth on `Ω` and solves `-ΔU = f` at every point of `Ω`. No
boundary condition on `u` and no regularity of `∂Ω` is assumed. -/
theorem contDiffOn_preciseRepresentative_and_neg_laplacian_eq_of_contDiffOn
    (hf : ContDiffOn ℝ ∞ f Omega) (hf2 : MemLp f 2 (volume.restrict Omega))
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ => 1) 0 0 u (v : W1p volume Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p volume Omega 2) x) :
    ContDiffOn ℝ ∞ (preciseRepresentative volume (W1p.value u)) Omega ∧
      ∀ x ∈ Omega, -Δ (preciseRepresentative volume (W1p.value u)) x = f x := by
  -- Interior regularity: `u` agrees almost everywhere on `Ω` with a smooth function, since `f` is
  -- in every `W^{k,2}` of a ball compactly contained in `Ω`.
  obtain ⟨g, hg, hug⟩ :=
    (uniformlyEllipticOn_const_one_one
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))).exists_contDiffOn_ae_eq_of_contDiffOn
      (fun _ _ => contDiffOn_const) contDiffOn_const contDiffOn_const
      (fun x hx => by
        obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Omega.isOpen.mem_nhds hx)
        exact ⟨⟨ball x r, isOpen_ball⟩, mem_ball_self hr, fun k =>
          Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k Omega.isOpen
            (hf.of_le (by exact_mod_cast le_top)) (isCompact_closedBall x r)
            ball_subset_closedBall hrΩ⟩) hu
  have heq : EqOn (preciseRepresentative volume (W1p.value u)) g Omega :=
    eqOn_preciseRepresentative_of_continuousOn Omega.isOpen
      (W1p.hasWeakFDerivOn u).locallyIntegrableOn hug hg.continuousOn
  refine ⟨hg.congr fun x hx => heq hx, ?_⟩
  -- `f` is `C¹`, hence `1/2`-Hölder, on a closed ball around each point of `Ω`.
  refine (contDiffOn_preciseRepresentative_and_neg_laplacian_eq (α := 1 / 2) (by norm_num)
    (by norm_num) hf2 hu le_rfl fun x hx => ?_).2
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Omega.isOpen.mem_nhds hx)
  obtain ⟨K, hK⟩ := (((hf.mono hrΩ).of_le (by simp)).locallyLipschitzOn
    (convex_closedBall x r)).exists_holderOnWith_of_isCompact (α := 1 / 2) (by norm_num)
    (isCompact_closedBall x r) subset_rfl
  exact ⟨closedBall x r, closedBall_mem_nhds x hr, K, hK⟩

/-- **The second derivatives of a weak solution of Poisson's equation are Riesz transforms, up to
a harmonic function.** Let `f` be smooth with compact support on `ℝ^{n+1}`, let
`F ∈ L²(ℝ^{n+1}; ℂ)` be `f` read as a complex function, and let `u ∈ H¹(Ω)` be a weak solution of
`-Δu = f` in `Ω`. Then there is a function `h` harmonic in `Ω` such that the precise
representative `U` of `u` satisfies

`D²U(v, w) = R_v R_w F + D²h(v, w)` almost everywhere on `Ω`, for all `v, w`.

The function `h` is `U - P` for the potential `P` of
`TauCeti.exists_contDiff_laplacian_eq_neg_and_rieszTransform_ae_eq`. It carries the boundary
values of `u`, while `R_v R_w F` does not depend on `Ω` or on `u`. -/
theorem exists_harmonicOnNhd_and_ae_iteratedFDeriv_preciseRepresentative_eq
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ => 1) 0 0 u (v : W1p volume Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p volume Omega 2) x)
    {F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))}
    (hF : F =ᵐ[volume] fun x => (f x : ℂ)) :
    ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, HarmonicOnNhd h Omega ∧
      ∀ v w : EuclideanSpace ℝ (Fin (n + 1)),
        ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          (iteratedFDeriv ℝ 2 (preciseRepresentative volume (W1p.value u)) x ![v, w] : ℂ) =
            rieszTransform ℂ v (rieszTransform ℂ w F) x + iteratedFDeriv ℝ 2 h x ![v, w] := by
  set U := preciseRepresentative volume (W1p.value u)
  obtain ⟨hU, hΔU⟩ := contDiffOn_preciseRepresentative_and_neg_laplacian_eq_of_contDiffOn
    hf.contDiffOn ((hf.continuous.memLp_of_hasCompactSupport hfc).restrict _) hu
  obtain ⟨P, hP, hΔP, hR⟩ := exists_contDiff_laplacian_eq_neg_and_rieszTransform_ae_eq hf hfc hF
  have hU2 : ∀ x ∈ Omega, ContDiffAt ℝ 2 U x := fun x hx =>
    (hU.contDiffAt (Omega.isOpen.mem_nhds hx)).of_le (by simp)
  have hP2 : ∀ x, ContDiffAt ℝ 2 P x := fun x => (hP.of_le (by simp)).contDiffAt
  refine ⟨U - P, fun x hx => ⟨(hU2 x hx).sub (hP2 x), ?_⟩, fun v w => ?_⟩
  · -- `Δ(U - P) = -f + f = 0` near `x`.
    filter_upwards [Omega.isOpen.mem_nhds hx] with y hy
    rw [(hU2 y hy).laplacian_sub (hP2 y), hΔP, Pi.zero_apply, Pi.neg_apply]
    linarith [hΔU y hy]
  · filter_upwards [ae_restrict_of_ae (hR v w), ae_restrict_mem Omega.isOpen.measurableSet]
      with x hx hxΩ
    rw [hx, iteratedFDeriv_sub_apply (hU2 x hxΩ) (hP2 x)]
    simp

/-- **The interior Schauder estimate for weak solutions of Poisson's equation.** Let
`0 < α < 1`. There is a constant `C ≥ 0`, depending only on the dimension and on `α`, with the
following property. Let `u ∈ H¹(Ω)` be a weak solution of `-Δu = f` in `Ω`, with `f ∈ L²(Ω)`. If
`B(x₀, 2r) ⊆ Ω`, the precise representative `U` of `u` is bounded by `M` on `B(x₀, 2r)` and `f`
is `α`-Hölder there with constant `K`, then

`[D²U]_{α; B[x₀, r]} ≤ C (r^{-2-α} M + K)`.

The constant does not depend on `Ω`, `f`, `u`, `x₀` or `r`, and nothing is assumed of `f` outside
the ball beyond `f ∈ L²(Ω)`. That `U` is `C²` on the ball, so that `D²U` is its classical
Hessian, is `TauCeti.PDE.contDiffOn_preciseRepresentative_and_neg_laplacian_eq`. -/
theorem exists_holderOnWith_iteratedFDeriv_two_preciseRepresentative_closedBall {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
      {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {u : W1p volume Omega 2}
      {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} {M K : ℝ≥0},
      MemLp f 2 (volume.restrict Omega) →
      (∀ v : W1p0 volume Omega 2,
        energyFormH1 (fun _ => 1) 0 0 u (v : W1p volume Omega 2) =
          ∫ x in Omega, f x * W1p.value (v : W1p volume Omega 2) x) →
      0 < r → ball x₀ (2 * r) ⊆ Omega →
      (∀ x ∈ ball x₀ (2 * r), |preciseRepresentative volume (W1p.value u) x| ≤ M) →
      HolderOnWith K α f (ball x₀ (2 * r)) →
      HolderOnWith (C * (r ^ (-(2 + (α : ℝ))) * M + K)).toNNReal α
        (iteratedFDeriv ℝ 2 (preciseRepresentative volume (W1p.value u))) (closedBall x₀ r) := by
  obtain ⟨C, hC, hS⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
      hα hα1 1 1 0 (n := n)
  refine ⟨C, hC, fun {Omega f u x₀ r M K} hf2 hu hr hball hM hK => ?_⟩
  set U := preciseRepresentative volume (W1p.value u)
  -- `U` is a classical solution on the ball, where `f` is Hölder.
  obtain ⟨hU, hΔU⟩ := contDiffOn_preciseRepresentative_and_neg_laplacian_eq hα hα1 hf2 hu
    (U := ⟨ball x₀ (2 * r), isOpen_ball⟩) hball
    fun x hx => ⟨ball x₀ (2 * r), isOpen_ball.mem_nhds hx, K, hK⟩
  -- With `a = 1`, `b = 0` and `c = 0` the operator of the estimate is `Δ`, and `ΔU = -f` on the
  -- ball.
  have hL : EqOn (-f) (fun x => ∑ i, ∑ j, (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j •
      fderiv ℝ (fderiv ℝ U) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ U x ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x) +
          (0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x * U x) (ball x₀ (2 * r)) := fun x hx => by
    have hsum := congrFun (sum_one_smul_fderiv_fderiv_eq_laplacian U) x
    simp only [Pi.zero_apply, map_zero, zero_mul, add_zero, hsum, Pi.neg_apply]
    linarith [hΔU x hx]
  exact hS (a := fun _ => 1) (b := 0) (c := 0) (Ka := 0) (Kb := 0) (Mb := 0) (Kc := 0)
    (Mc := 0) hr (uniformlyEllipticOn_const_one_one _)
    (fun _ _ => HolderWith.const.holderOnWith _) (by simp)
    (HolderWith.const.holderOnWith _) (by simp) (by simp) (by simp)
    (HolderWith.const.holderOnWith _) (by simp) (by simp) (by simp) hU hM (hK.neg.congr hL)

end TauCeti.PDE
