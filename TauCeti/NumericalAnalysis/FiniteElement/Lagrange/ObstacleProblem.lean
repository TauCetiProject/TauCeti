/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.ObstacleProblem
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.GlobalInterpolation
import TauCeti.NumericalAnalysis.FiniteElement.VanishingBoundary
import TauCeti.NumericalAnalysis.Galerkin.ObstacleProblem

/-!
# Piecewise linear approximation of the obstacle problem

Let `Ω ⊆ ℝᵈ`, `d ≤ 3`, be the open region covered by a simplicial mesh of mesh size `h`. The
piecewise linear approximation of the obstacle problem for `-Δ` with datum `f ∈ L²(Ω)` and
obstacle `χ` replaces the functions of `H¹₀(Ω)` above `χ` by the continuous piecewise linear
functions with zero boundary values that lie above `χ` at the vertices of the mesh
(`TauCeti.discreteObstacleSet`). Such a function may lie below `χ` inside a cell, so the
approximation is not conforming.

If the solution `u` and the obstacle belong to `H²(Ω)`, the error is of first order in the energy
norm (`TauCeti.exists_obstacle_P1_rate`):

`‖∇(u - u_h)‖² ≤ C h² ((‖f‖ + |u|_{2,2}) (|χ|_{2,2} + |u|_{2,2}) + |u|_{2,2}²)`,

with `C` depending only on `d` and the shape regularity of the mesh. By Falk's estimate it is enough
to find `v_h` in the discrete set and `v` above the obstacle such that `‖u - v_h‖` and `‖u_h - v‖`
are of order `h²` in `L²(Ω)` and `‖∇(u - v_h)‖` is of order `h`. The nodal interpolant
of `u` serves as `v_h`, and `v = max u_h χ`, for which `0 ≤ v - u_h ≤ |χ - I_h χ|`, since `u_h` lies
above the nodal interpolant `I_h χ` at the vertices and hence everywhere.

## References

* S. Bartels, *Numerical Approximation of Partial Differential Equations*, Springer, 2016,
  Theorem 5.8.
* R. S. Falk, *Error estimates for the approximation of a class of variational inequalities*,
  Math. Comp. 28 (1974), 963–971.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

open PDE

variable {d : ℕ}

/-- The convex set of the piecewise linear discretization of the obstacle problem: the functions of
`H¹₀(Ω)` represented by a continuous piecewise linear function on the mesh `M` that lies above the
obstacle `χ` at the vertices of the mesh. -/
def discreteObstacleSet (Ω : Opens (EuclideanSpace ℝ (Fin d))) (M : SimplicialMesh d)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) : Set (W1p0 volume Ω 2) :=
  {v | ∃ w ∈ M.lagrangeSpace 1,
    W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] w ∧
      ∀ i a, χ ((M.cell i).points a) ≤ w ((M.cell i).points a)}

@[simp]
theorem mem_discreteObstacleSet {Ω : Opens (EuclideanSpace ℝ (Fin d))} {M : SimplicialMesh d}
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} {v : W1p0 volume Ω 2} :
    v ∈ discreteObstacleSet Ω M χ ↔ ∃ w ∈ M.lagrangeSpace 1,
      W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] w ∧
        ∀ i a, χ ((M.cell i).points a) ≤ w ((M.cell i).points a) :=
  Iff.rfl

/-- The set of the discrete obstacle problem is convex. -/
theorem convex_discreteObstacleSet {Ω : Opens (EuclideanSpace ℝ (Fin d))} {M : SimplicialMesh d}
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} : Convex ℝ (discreteObstacleSet Ω M χ) := by
  rintro v ⟨v', hv', hvv', hv⟩ w ⟨w', hw', hww', hw⟩ a b ha hb hab
  refine ⟨a • v' + b • w', add_mem (Submodule.smul_mem _ a hv') (Submodule.smul_mem _ b hw'), ?_,
    fun i l => convex_Ici (χ ((M.cell i).points l)) (hv i l) (hw i l) ha hb hab⟩
  rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
  filter_upwards [hvv', hww',
    W1p.value_add_ae (a • (v : W1p volume Ω 2)) (b • (w : W1p volume Ω 2)),
    W1p.value_smul_ae a (v : W1p volume Ω 2), W1p.value_smul_ae b (w : W1p volume Ω 2)]
    with x h₁ h₂ h h₃ h₄
  rw [h, Pi.add_apply, h₃, h₄, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h₁, h₂, Pi.smul_apply,
    Pi.smul_apply]

/-- An obstacle continuous on the mesh region that lies below a function of `H¹₀` almost everywhere
lies below every continuous representative of it on the whole mesh region. -/
private theorem le_of_mem_obstacleSet {M : SimplicialMesh d} {χ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : ContinuousOn χ M.domain) {u : W1p0 volume M.domainOpens 2}
    (hu : u ∈ obstacleSet volume M.domainOpens χ) (hg : ContinuousOn g M.domain)
    (hug : W1p.value (u : W1p volume M.domainOpens 2) =ᵐ[volume.restrict M.domainOpens] g)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ M.domain) : χ x ≤ g x := by
  have hmin : ContinuousOn (fun x => min (χ x) (g x)) M.domain := hχ.inf hg
  have hΩ : EqOn (fun x => min (χ x) (g x)) χ M.domainOpens := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ M.domainOpens.isOpen
      (hmin.mono M.domainOpens_subset_domain) (hχ.mono M.domainOpens_subset_domain)
    filter_upwards [mem_obstacleSet.1 hu, hug] with x h₁ h₂
    exact min_eq_left (h₂ ▸ h₁)
  exact min_eq_left_iff.1 <|
    hΩ.of_subset_closure hmin hχ M.domainOpens_subset_domain M.closure_domainOpens.ge hx

/-- **The nodal interpolant is a discrete competitor.** Let `g` be continuous on the mesh region,
zero on its frontier and above the obstacle `χ`. Then the piecewise linear nodal interpolant of `g`
represents an element of the discrete obstacle set. -/
private theorem exists_mem_discreteObstacleSet_eqOn_globalNodes {M : SimplicialMesh d}
    {χ g : EuclideanSpace ℝ (Fin d) → ℝ} (hg0 : EqOn g 0 (frontier M.domain))
    (hχg : ∀ x ∈ M.domain, χ x ≤ g x) :
    ∃ V : W1p0 volume M.domainOpens 2, V ∈ discreteObstacleSet M.domainOpens M χ ∧
      ∃ v ∈ M.lagrangeSpace 1, EqOn v g (M.globalNodes 1) ∧
        W1p.value (V : W1p volume M.domainOpens 2) =ᵐ[volume.restrict M.domainOpens] v := by
  obtain ⟨v, hv, hvg⟩ := M.exists_mem_lagrangeSpace_eqOn_nodes one_pos g
  have hv0 : EqOn v 0 (frontier M.domain) :=
    (M.eqOn_frontier_iff_eqOn_globalNodes one_pos hv (zero_mem _)).2 fun x hx =>
      (hvg hx.1).trans (hg0 hx.2)
  obtain ⟨V, hV, -⟩ := M.exists_W1p0_of_mem_lagrangeSpace (p := 2) (by norm_num) hv hv0
  refine ⟨V, ⟨v, hv, hV, fun i a => ?_⟩, v, hv, hvg, hV⟩
  rw [hvg (M.points_mem_globalNodes_one i a)]
  exact hχg _ (M.closedInterior_subset_domain i ((M.cell i).point_mem_closedInterior a))

/-- **Lifting a discrete function above the obstacle.** Let the obstacle `χ` be continuous on the
mesh region, nonpositive on its frontier and represent `G ∈ H¹`, and let `X ∈ H¹` be represented by
its piecewise linear nodal interpolant. For `u_h` in the discrete obstacle set there is `v ∈ H¹₀`
above the obstacle, namely `max u_h χ`, with `‖u_h - v‖ ≤ ‖G - X‖` in `L²`. -/
private theorem exists_mem_obstacleSet_norm_value_sub_le {M : SimplicialMesh d}
    {χ x' : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : ContinuousOn χ M.domain)
    (hχ0 : ∀ x ∈ frontier M.domain, χ x ≤ 0) {G X : W1p volume M.domainOpens 2}
    (hG : W1p.value G =ᵐ[volume.restrict M.domainOpens] χ) (hx' : x' ∈ M.lagrangeSpace 1)
    (hxχ : EqOn x' χ (M.globalNodes 1))
    (hX : W1p.value X =ᵐ[volume.restrict M.domainOpens] x') {uh : W1p0 volume M.domainOpens 2}
    (huh : uh ∈ discreteObstacleSet M.domainOpens M χ) :
    ∃ v : W1p0 volume M.domainOpens 2, v ∈ obstacleSet volume M.domainOpens χ ∧
      ‖W1p.value ((uh : W1p volume M.domainOpens 2) - (v : W1p volume M.domainOpens 2))‖ ≤
        ‖W1p.value (G - X)‖ := by
  obtain ⟨w, hw, huw, hχw⟩ := huh
  obtain ⟨v, hv, hvmax⟩ := exists_mem_obstacleSet_value_ae_eq_max
    (M.isCompact_domain.isBounded.subset M.domainOpens_subset_domain)
    (by rwa [M.closure_domainOpens])
    (by rwa [M.coe_domainOpens, M.frontier_interior_domain]) hG uh
  refine ⟨v, hv, Lp.norm_le_norm_of_ae_le ?_⟩
  filter_upwards [hvmax, huw, hG, hX, W1p.value_sub_ae G X,
    W1p.value_sub_ae (uh : W1p volume M.domainOpens 2) (v : W1p volume M.domainOpens 2),
    ae_restrict_mem M.domainOpens.isOpen.measurableSet] with x h₁ h₂ h₃ h₄ h₅ h₆ hx
  -- At `x`, the discrete function lies above the interpolant of the obstacle.
  have hle : x' x ≤ w x := M.le_of_forall_points_le hx' hw
    (fun i a => (hxχ (M.points_mem_globalNodes_one i a)).trans_le (hχw i a))
    (M.domainOpens_subset_domain hx)
  rw [h₅, h₆, Pi.sub_apply, Pi.sub_apply, h₁, h₂, h₃, h₄, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total (w x) (χ x) with h | h
  · rw [max_eq_right h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact (sub_le_sub_left hle _).trans (le_abs_self _)
  · rw [max_eq_left h, sub_self, abs_zero]
    exact abs_nonneg _

/-- Collecting the interpolation bounds in Falk's estimate into one constant. -/
private theorem falk_bound_le {C h A S X e₀ e₁ e₂ n : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hX : 0 ≤ X) (hn : 0 ≤ n) (he₂ : 0 ≤ e₂) (h₀ : e₀ ≤ C * h ^ (1 + 1) * X)
    (h₁ : e₁ ≤ C * h ^ (1 + 1) * S) (h₂ : e₂ ≤ C * h ^ 1 * S) :
    2 * (A + n * S) * (e₀ + e₁) + e₂ ^ 2 ≤
      (2 * (1 + n) * C + C ^ 2) * h ^ 2 * ((A + S) * (X + S) + S ^ 2) := by
  calc 2 * (A + n * S) * (e₀ + e₁) + e₂ ^ 2
      ≤ 2 * (A + n * S) * (C * h ^ (1 + 1) * X + C * h ^ (1 + 1) * S) + (C * h ^ 1 * S) ^ 2 := by
        gcongr
    _ = (2 * (1 + n) * C + C ^ 2) * h ^ 2 * ((A + S) * (X + S) + S ^ 2) -
          h ^ 2 * (2 * C * (X + S) * (n * A + S) + 2 * (1 + n) * C * S ^ 2 +
            C ^ 2 * ((A + S) * (X + S))) := by ring
    _ ≤ _ := sub_le_self _ (by positivity)

/-- **Convergence rate of the piecewise linear obstacle problem.** Let `1 ≤ d ≤ 3`. For every real
`σ` there is `C ≥ 0` such that the following holds for every family of simplicial meshes of a domain
`Ω ⊆ ℝᵈ` that is shape regular with constant `σ`. Let the obstacle `χ` be continuous on `closure Ω`
and in `H²(Ω)`, and let the solution `u` of the obstacle problem with datum `f ∈ L²(Ω)` be in
`H²(Ω)`. Then every solution `u_h` of the discrete obstacle problem on a mesh of the family of mesh
size `h` satisfies
`‖∇(u - u_h)‖² ≤ C h² ((‖f‖ + |u|_{2,2}) (|χ|_{2,2} + |u|_{2,2}) + |u|_{2,2}²)`. That `χ ≤ 0` on
`frontier Ω` need not be assumed: it follows from `χ ≤ u`. -/
theorem exists_obstacle_P1_rate [NeZero d] (hd : d ≤ 3) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d))) (T : ℕ → SimplicialMesh d),
      (∀ n, (T n).domainOpens = Ω) → IsShapeRegular T σ →
      ∀ (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (χ : EuclideanSpace ℝ (Fin d) → ℝ) (wχ : Wkp volume Ω 2 2) (u : W1p0 volume Ω 2)
        (w : Wkp volume Ω 2 2),
        ContinuousOn χ (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
        Wkp.value 2 wχ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] χ →
        Wkp.firstOrder 1 w = (u : W1p volume Ω 2) →
        IsObstacleSolution (obstacleSet volume Ω χ) f u → ∀ (n : ℕ) (uh : W1p0 volume Ω 2),
        IsObstacleSolution (discreteObstacleSet Ω (T n) χ) f uh →
        ‖W1p.gradient ((u : W1p volume Ω 2) - (uh : W1p volume Ω 2))‖ ^ 2 ≤
          C * (T n).meshSize ^ 2 *
            ((‖f‖ + Wkp.seminorm 2 2 le_rfl w) *
                (Wkp.seminorm 2 2 le_rfl wχ + Wkp.seminorm 2 2 le_rfl w) +
              Wkp.seminorm 2 2 le_rfl w ^ 2) := by
  have hsob : (d : ℝ≥0∞) < (1 + 1 : ℕ) * 2 ∨ ((2 : ℝ≥0∞) = 1 ∧ d ≤ 1 + 1) :=
    .inl (by exact_mod_cast (by omega : d < (1 + 1) * 2))
  obtain ⟨C, hC, hCM⟩ := exists_norm_value_sub_le_and_norm_gradient_sub_le_of_eqOn_globalNodes
    (d := d) (p := 2) σ le_rfl le_rfl hsob
  refine ⟨2 * (1 + d) * C + C ^ 2, by positivity, ?_⟩
  intro Ω T hΩ hσ f χ wχ u w hχ hwχ hw hu n uh huh
  obtain rfl := hΩ n
  have hshape (i) : ((T n).cell i).cellDiam ≤ σ * ((T n).cell i).cellInball := by
    rw [Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def]
    exact isShapeRegular_iff.1 hσ n i
  rw [(T n).closure_domainOpens] at hχ
  -- `v_h` is the nodal interpolant of `u`.
  obtain ⟨g, hg, hg0, hwg⟩ := (T n).exists_continuousOn_domain_eqOn_zero_frontier
    hsob (u := w) (hw ▸ u.property)
  have hχg (x) (hx : x ∈ (T n).domain) : χ x ≤ g x :=
    le_of_mem_obstacleSet hχ hu.mem hg (by rwa [← hw, Wkp.value_firstOrder]) hx
  obtain ⟨V, hVmem, v', hv', hv'g, hV⟩ :=
    exists_mem_discreteObstacleSet_eqOn_globalNodes hg0 hχg
  obtain ⟨hV₀, hV₁⟩ := hCM (T n) hshape w g v' hg hwg hv' hv'g V hV
  -- `v` is the maximum of `u_h` and the obstacle.
  obtain ⟨x', hx', hx'χ⟩ := (T n).exists_mem_lagrangeSpace_eqOn_nodes one_pos χ
  obtain ⟨X, hX, -⟩ := (T n).exists_W1p_of_mem_lagrangeSpace (p := 2) hx'
  obtain ⟨v, hv, huv⟩ := exists_mem_obstacleSet_norm_value_sub_le hχ
    (fun x hx => (hχg x ((T n).isClosed_domain.frontier_subset hx)).trans_eq (hg0 hx))
    (G := Wkp.firstOrder 1 wχ) (by rwa [Wkp.value_firstOrder]) hx' hx'χ hX huh.mem
  have hX₀ := huv.trans (hCM (T n) hshape wχ χ x' hχ hwχ hx' hx'χ X hX).1
  rw [hw] at hV₀ hV₁
  refine (IsObstacleSolution.norm_gradient_sub_sq_le hw hu huh hv hVmem).trans ?_
  rw [Fintype.card_fin]
  exact falk_bound_le hC (norm_nonneg _) (apply_nonneg _ _) (apply_nonneg _ _) d.cast_nonneg
    (norm_nonneg _) hX₀ hV₀ hV₁

end TauCeti
