/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Stokes.Mini
import TauCeti.Analysis.Sobolev.W1p.Divergence.Zero
import TauCeti.NumericalAnalysis.FiniteElement.Bubble.Orthogonality
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.TaylorHood

/-!
# Uniform Stokes stability of the Taylor–Hood element

Consider a shape-regular family of meshes on a common connected Lipschitz domain.
Assume that in each cell the internal edge directions span the ambient space.
Then continuous piecewise quadratic velocities with zero boundary values uniformly test
mean-zero continuous piecewise affine pressures.

Write `|q|_h² = ∑_K h_K² ‖∇q‖²_{L²(K)}`. If this quantity is large compared with the
squared pressure norm, the edge velocities of
`TauCeti.SimplicialMesh.exists_taylorHood_lift` give the test after rescaling.
Otherwise take the affine part of a MINI test. Energy orthogonality bounds the cost
of that part, and the discarded bubbles pair only with pressure differences within
each cell. Young's inequality bounds the loss in terms of `|q|_h²` and the bubble energy.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Lemmas 54.5, 54.8 and 54.9.
-/

public section

open MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "H" => W1p volume M.domainOpens 2
local notation "V" => W1p0 volume M.domainOpens 2
local notation "energy(" v ")" => (∑ j : Fin d, ‖W1p.gradient ((v) j : H)‖ ^ 2)
local notation "weighted(" q ")" =>
  (∑ i, Affine.Simplex.cellDiam (M.cell i) ^ 2 *
    ∫ x in Affine.Simplex.closedInterior (M.cell i), ‖W1p.gradient (q) x‖ ^ 2)
local notation "pair(" v ", " q ")" =>
  (∫ x in M.domainOpens, (∑ j : Fin d, W1p.gradient ((v) j : H) x j) * W1p.value (q) x)

-- For small weighted gradient the affine part alone retains a quarter of the MINI bound.
private theorem exists_affine_test_of_weighted_le {β : ℝ} (hβ : 0 < β) {q : H}
    (hq : q ∈ M.lagrangeSubmoduleW1p 1 M.domainOpens 2)
    (hsmall : 2 * d * weighted(q) ≤ β ^ 2 * ‖W1p.value q‖ ^ 2)
    {u : Fin d → V} (hu : ∀ j, u j ∈ M.miniSubmoduleW1p0 M.domainOpens 2)
    (hgrad : √energy(u) ≤ ‖W1p.value q‖)
    (htest : β * ‖W1p.value q‖ ^ 2 ≤ pair(u, q)) :
    ∃ a : Fin d → V, (∀ j, a j ∈ M.lagrangeSubmoduleW1p0 1 M.domainOpens 2) ∧
      √energy(a) ≤ ‖W1p.value q‖ ∧ β / 4 * ‖W1p.value q‖ ^ 2 ≤ pair(a, q) := by
  choose b a hb ha he hen using fun j ↦ M.exists_add_of_mem_miniSubmoduleW1p0 (hu j)
  have hsum := (Real.sqrt_le_iff.mp hgrad).2
  rw [Finset.sum_congr rfl (fun j _ ↦ hen j), Finset.sum_add_distrib] at hsum
  have hbnd : energy(b) ≤ ‖W1p.value q‖ ^ 2 :=
    (le_add_of_nonneg_right (by positivity)).trans hsum
  refine ⟨a, ha, Real.sqrt_le_iff.mpr ⟨norm_nonneg _,
    (le_add_of_nonneg_left (by positivity)).trans hsum⟩, ?_⟩
  have hpair : pair(u, q) = pair(b, q) + pair(a, q) := by
    have heq : u = b + a := funext he
    simp only [← W1p.inner_divergenceL, ← W1p0.divergenceL_apply, heq, map_add, inner_add_right]
  rw [hpair] at htest
  apply le_of_mul_le_mul_left _ hβ
  linarith only [mul_le_mul_of_nonneg_left htest hβ.le, hsmall,
    mul_le_mul_of_nonneg_left hbnd (sq_nonneg β),
    M.mul_setIntegral_div_mul_value_le_of_mem_bubbleSpace (b := fun j ↦ (b j : H)) hb hq β]

-- In the complementary case the weighted norm is positive. Normalize the energy bound
-- from the weighted gradient to the pressure norm itself.
private theorem exists_quadratic_test_of_lt_weighted {β γ : ℝ} (hγ : 0 ≤ γ)
    {q : H} (hlarge : β ^ 2 * ‖W1p.value q‖ ^ 2 < 2 * d * weighted(q))
    {v : Fin d → V} (hv : ∀ j, v j ∈ M.lagrangeSubmoduleW1p0 2 M.domainOpens 2)
    (hgrad : energy(v) ≤ weighted(q)) (htest : γ * weighted(q) ≤ pair(v, q)) :
    ∃ w : Fin d → V, (∀ j, w j ∈ M.lagrangeSubmoduleW1p0 2 M.domainOpens 2) ∧
      √energy(w) ≤ ‖W1p.value q‖ ∧
      γ * (β / √(2 * d)) * ‖W1p.value q‖ ^ 2 ≤ pair(w, q) := by
  have hd := NeZero.pos d
  have hW : β / √(2 * d) * ‖W1p.value q‖ < √weighted(q) := by
    apply Real.lt_sqrt_of_sq_lt
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity), mul_comm _ (2 * d : ℝ)]
    exact hlarge
  have hpos := Real.sqrt_pos.mpr
    (pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) hlarge) (by positivity))
  let t := ‖W1p.value q‖ / √weighted(q)
  have ht : 0 ≤ t := by unfold t; positivity
  have htn : t * √weighted(q) = ‖W1p.value q‖ := div_mul_cancel₀ _ hpos.ne'
  refine ⟨t • v, fun j ↦ Submodule.smul_mem _ t (hv j), ?_, ?_⟩
  · simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, map_smul, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht, mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgrad) ht).trans_eq htn
  · rw [← W1p.inner_divergenceL, ← W1p0.divergenceL_apply, map_smul, real_inner_smul_right,
      W1p0.divergenceL_apply, W1p.inner_divergenceL]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left htest ht)
    calc
      _ = γ * ‖W1p.value q‖ * (β / √(2 * d) * ‖W1p.value q‖) := by ring
      _ ≤ γ * ‖W1p.value q‖ * √weighted(q) := by gcongr
      _ = _ := by
        rw [← htn, mul_assoc γ, mul_assoc t, Real.mul_self_sqrt (by positivity)]
        ring

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Uniform Taylor–Hood inf-sup condition.** On a shape-regular family of meshes of
a connected Lipschitz domain, assume the edges not contained in the boundary span
the ambient space on each cell. Then continuous piecewise quadratic velocities with
zero boundary values stably test mean-zero continuous piecewise affine pressures.
The result holds in every positive dimension. -/
theorem isUniformStokesStable_taylorHood {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hΩ : (Ω : Set E).IsLipschitzDomain X) (hc : IsPreconnected (Ω : Set E))
    {T : ℕ → SimplicialMesh d} (hT : ∀ n, (T n).domainOpens = Ω)
    {σ : ℝ} (hσ : IsShapeRegular T σ)
    (hedge : ∀ n i, Submodule.span ℝ ((T n).internalEdgeVectors i) = ⊤) :
    letI : IsFiniteMeasure (volume.restrict (Ω : Set E)) := by rw [← hT 0]; infer_instance
    Ω.IsUniformStokesStable (fun n ↦ (T n).lagrangeSubmoduleW1p0 2 Ω 2)
      (fun n ↦ (T n).lagrangeSubmoduleW1p 1 Ω 2) := by
  have hd := NeZero.pos d
  let : IsFiniteMeasure (volume.restrict (Ω : Set E)) := by rw [← hT 0]; infer_instance
  obtain ⟨β, hβ, hmini⟩ :=
    Opens.isUniformStokesStable_iff.mp (isUniformStokesStable_mini hΩ hc hT hσ)
  obtain ⟨γ, hγ, hedgeTest⟩ := exists_taylorHood_lift (d := d) σ
  refine Opens.isUniformStokesStable_iff.mpr
    ⟨min (β / 4) (γ * (β / √(2 * d))), by positivity, fun n q hq hz ↦ ?_⟩
  obtain rfl := hT n
  have hcell (i) : ((T n).cell i).cellDiam ≤ σ * ((T n).cell i).cellInball := by
    simpa only [Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def] using
      isShapeRegular_iff.mp hσ n i
  by_cases hs : 2 * d * (∑ i, ((T n).cell i).cellDiam ^ 2 *
      ∫ x in ((T n).cell i).closedInterior, ‖W1p.gradient q x‖ ^ 2) ≤ β ^ 2 * ‖W1p.value q‖ ^ 2
  · obtain ⟨u, hu, hug, hup⟩ := hmini n q hq hz
    obtain ⟨a, ha, hag, hap⟩ := (T n).exists_affine_test_of_weighted_le hβ hq hs hu hug hup
    exact ⟨a, fun j ↦ (T n).lagrangeSubmoduleW1p0_le_of_lagrangeSpace_le
      ((T n).lagrangeSpace_mono (by decide : 1 ≤ 2)) (ha j), hag,
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hap⟩
  · obtain ⟨v, hv, hvg, hvp⟩ := hedgeTest (T n) hcell (hedge n) q hq
    obtain ⟨w, hw, hwg, hwp⟩ := (T n).exists_quadratic_test_of_lt_weighted hγ.le
      (lt_of_not_ge hs) hv hvg hvp
    exact ⟨w, hw, hwg, (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hwp⟩

end TauCeti.SimplicialMesh
