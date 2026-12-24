/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# The obstacle problem

Let `Ω` be an open set, `f ∈ L²(Ω)` and `χ` a real function, the *obstacle*. The obstacle problem is
the variational inequality for the Dirichlet form over the convex set of functions of `H¹₀(Ω)` lying
above `χ`: find `u ∈ H¹₀(Ω)` with `u ≥ χ` almost everywhere such that

`∫_Ω f (v - u) ≤ ∫_Ω ∇u · ∇(v - u)` for every `v ∈ H¹₀(Ω)` with `v ≥ χ`.

It describes the equilibrium of an elastic membrane, fixed at the boundary and loaded by `f`, that
is kept above `χ`. Its Galerkin discretizations replace the convex set by another one, usually not a
subset of it, so the notion of solution is defined for an arbitrary set of competitors.

## Main declarations

* `TauCeti.PDE.obstacleSet`: the functions of `H¹₀(Ω)` lying above the obstacle, a convex set
  (`TauCeti.PDE.convex_obstacleSet`).
* `TauCeti.PDE.mem_obstacleSet_iff_of_continuousOn`: for functions continuous on `closure Ω`, lying
  above the obstacle means lying above it at every point of `closure Ω`.
* `TauCeti.PDE.exists_mem_obstacleSet_value_ae_eq_max`: if the obstacle set of an obstacle in
  `H¹(Ω)` is nonempty, it contains the maximum of the obstacle and any function of `H¹₀(Ω)`.
* `TauCeti.PDE.obstacleSet_nonempty`: on a bounded domain, the obstacle set of an obstacle in
  `H¹(Ω) ∩ C(closure Ω)` that is nonpositive on the frontier is nonempty.
* `TauCeti.PDE.IsObstacleSolution`: solutions of the variational inequality over a set.

## References

* S. Bartels, *Numerical Approximation of Partial Differential Equations*, Springer, 2016,
  Section 5.1.
* D. Kinderlehrer and G. Stampacchia, *An Introduction to Variational Inequalities and Their
  Applications*, Academic Press, 1980, Chapter II, Section 6.
-/

public section

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {χ : EuclideanSpace ℝ ι → ℝ}

/-! ### The convex set of the obstacle problem -/

variable (mu Omega χ) in
/-- The functions of `H¹₀(Ω)` that lie above the obstacle `χ` almost everywhere on `Ω`. -/
def obstacleSet : Set (W1p0 mu Omega 2) :=
  {v | ∀ᵐ x ∂mu.restrict (Omega : Set (EuclideanSpace ℝ ι)),
    χ x ≤ W1p.value (v : W1p mu Omega 2) x}

@[simp]
theorem mem_obstacleSet {v : W1p0 mu Omega 2} :
    v ∈ obstacleSet mu Omega χ ↔ ∀ᵐ x ∂mu.restrict (Omega : Set (EuclideanSpace ℝ ι)),
      χ x ≤ W1p.value (v : W1p mu Omega 2) x :=
  Iff.rfl

/-- The functions of `H¹₀(Ω)` lying above an obstacle form a convex set. -/
theorem convex_obstacleSet : Convex ℝ (obstacleSet mu Omega χ) := by
  intro v hv w hw a b ha hb hab
  rw [mem_obstacleSet] at hv hw ⊢
  rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
  filter_upwards [hv, hw, W1p.value_add_ae_of_ae_eq
    (W1p.value_smul_ae_of_ae_eq a (Filter.EventuallyEq.refl _ (W1p.value (v : W1p mu Omega 2))))
    (W1p.value_smul_ae_of_ae_eq b (Filter.EventuallyEq.refl _ (W1p.value (w : W1p mu Omega 2))))]
    with x hvx hwx h
  rw [h]
  exact convex_Ici (χ x) hvx hwx ha hb hab

/-- **The obstacle condition for continuous functions.** If the obstacle `χ` and a representative
`g` of `u ∈ H¹₀(Ω)` are continuous on `closure Ω`, then `u` lies above the obstacle if and only if
`χ ≤ g` at every point of `closure Ω`. -/
theorem mem_obstacleSet_iff_of_continuousOn {g : EuclideanSpace ℝ ι → ℝ}
    (hχ : ContinuousOn χ (closure (Omega : Set (EuclideanSpace ℝ ι))))
    (hg : ContinuousOn g (closure (Omega : Set (EuclideanSpace ℝ ι)))) {u : W1p0 mu Omega 2}
    (hug : W1p.value (u : W1p mu Omega 2) =ᵐ[mu.restrict Omega] g) :
    u ∈ obstacleSet mu Omega χ ↔ ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ ι)), χ x ≤ g x := by
  rw [mem_obstacleSet]
  refine ⟨fun hu => le_on_closure (ContinuousOn.le_of_ae_le (μ := mu) Omega.isOpen
    (hχ.mono subset_closure) (hg.mono subset_closure) ?_) hχ hg, fun h => ?_⟩
  · filter_upwards [hu, hug] with x hx hgx
    exact hgx ▸ hx
  · filter_upwards [hug, ae_restrict_mem Omega.isOpen.measurableSet] with x hgx hx
    exact hgx ▸ h x (subset_closure hx)

/-- **Lifting above the obstacle.** Let the obstacle `χ` represent an element of `H¹(Ω)`, and
suppose that some function of `H¹₀(Ω)` lies above it. Then for every `w ∈ H¹₀(Ω)` the function
`max w χ` belongs to `H¹₀(Ω)`, and it lies above the obstacle. -/
theorem exists_mem_obstacleSet_value_ae_eq_max (hne : (obstacleSet mu Omega χ).Nonempty)
    {G : W1p mu Omega 2} (hG : W1p.value G =ᵐ[mu.restrict Omega] χ) (w : W1p0 mu Omega 2) :
    ∃ v ∈ obstacleSet mu Omega χ, W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega]
      fun x => max (W1p.value (w : W1p mu Omega 2) x) (χ x) := by
  obtain ⟨u, hu⟩ := hne
  -- `max w χ = w + (χ - w)⁺`, and `χ - w` lies below `u - w ∈ H¹₀(Ω)`.
  have hP : W1p.posPart (p := 2) (by norm_num) (G - (w : W1p mu Omega 2)) ∈
      w1p0Submodule mu Omega 2 := by
    refine W1p.posPart_sub_mem_w1p0Submodule_of_le _ (w - u).property ?_
    filter_upwards [hG, mem_obstacleSet.1 hu] with x hx hux
    exact hx ▸ hux
  set P := W1p.posPart (p := 2) (by norm_num) (G - (w : W1p mu Omega 2))
  have hval : W1p.value ((w + ⟨P, hP⟩ : W1p0 mu Omega 2) : W1p mu Omega 2) =ᵐ[mu.restrict Omega]
      fun x => max (W1p.value (w : W1p mu Omega 2) x) (χ x) := by
    rw [Submodule.coe_add]
    filter_upwards [W1p.value_add_ae (w : W1p mu Omega 2) P,
      Lp.coeFn_posPart (W1p.value (G - (w : W1p mu Omega 2))),
      W1p.value_sub_ae G (w : W1p mu Omega 2), hG] with x h₁ h₂ h₃ h₄
    rw [h₁, Pi.add_apply, W1p.value_posPart, h₂, h₃, Pi.sub_apply, h₄, ← max_add_add_left,
      add_zero, add_sub_cancel, max_comm]
  refine ⟨_, ?_, hval⟩
  rw [mem_obstacleSet]
  filter_upwards [hval] with x hx
  exact hx ▸ le_max_right _ _

/-- **The obstacle problem has competitors.** If `Ω` is bounded and the obstacle `χ` is continuous
on `closure Ω`, nonpositive on `frontier Ω` and represents an element of `H¹(Ω)`, then some function
of `H¹₀(Ω)` lies above it, for instance its positive part. -/
theorem obstacleSet_nonempty (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hχ : ContinuousOn χ (closure (Omega : Set (EuclideanSpace ℝ ι))))
    (hχ0 : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)), χ x ≤ 0) {G : W1p mu Omega 2}
    (hG : W1p.value G =ᵐ[mu.restrict Omega] χ) : (obstacleSet mu Omega χ).Nonempty := by
  have hP := W1p.posPart_add_mem_w1p0Submodule (p := 2) (by norm_num) hb (zero_mem _) hχ hχ0 hG
  rw [zero_add] at hP
  refine ⟨⟨_, hP⟩, ?_⟩
  rw [mem_obstacleSet]
  filter_upwards [Lp.coeFn_posPart (W1p.value G), hG] with x h₁ h₂
  rw [W1p.value_posPart, h₁, h₂]
  exact le_max_left _ _

/-! ### Solutions of the variational inequality -/

section

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable [DecidableEq ι] {K : Set (W1p0 mu Omega 2)} {f : Lp ℝ 2 (mu.restrict Omega)}
  {u v : W1p0 mu Omega 2}

/-- `u` solves the variational inequality for `-Δ` with datum `f` over the set `K`: `u ∈ K` and
`∫_Ω f (v - u) ≤ ∫_Ω ∇u · ∇(v - u)` for every `v ∈ K`. For `K = obstacleSet mu Omega χ` this is the
obstacle problem. -/
def IsObstacleSolution (K : Set (W1p0 mu Omega 2)) (f : Lp ℝ 2 (mu.restrict Omega))
    (u : W1p0 mu Omega 2) : Prop :=
  u ∈ K ∧ ∀ v ∈ K, dirichletForcing f (v - u) ≤
    energyFormH1 (fun _ => 1) 0 0 (u : W1p mu Omega 2) ((v - u : W1p0 mu Omega 2) : W1p mu Omega 2)

/-- The variational inequality in terms of the inner products of `L²(Ω)`. -/
theorem isObstacleSolution_iff_inner :
    IsObstacleSolution K f u ↔ u ∈ K ∧ ∀ v ∈ K,
      ⟪f, W1p.value ((v - u : W1p0 mu Omega 2) : W1p mu Omega 2)⟫_ℝ ≤
        ⟪W1p.gradient (u : W1p mu Omega 2),
          W1p.gradient ((v - u : W1p0 mu Omega 2) : W1p mu Omega 2)⟫_ℝ := by
  simp only [IsObstacleSolution, dirichletForcing_apply, energyFormH1_one_zero_zero_eq_inner]

/-- A solution of the variational inequality over `K` belongs to `K`. -/
theorem IsObstacleSolution.mem (h : IsObstacleSolution K f u) : u ∈ K :=
  h.1

/-- The variational inequality in terms of the inner products of `L²(Ω)`, for one competitor. -/
theorem IsObstacleSolution.inner_value_sub_le (h : IsObstacleSolution K f u) (hv : v ∈ K) :
    ⟪f, W1p.value ((v - u : W1p0 mu Omega 2) : W1p mu Omega 2)⟫_ℝ ≤
      ⟪W1p.gradient (u : W1p mu Omega 2),
        W1p.gradient ((v - u : W1p0 mu Omega 2) : W1p mu Omega 2)⟫_ℝ :=
  (isObstacleSolution_iff_inner.1 h).2 v hv

/-- Over the whole space `H¹₀(Ω)` the variational inequality is the weak form of the Dirichlet
problem `-Δu = f` in `Ω`, `u = 0` on `∂Ω`. -/
theorem isObstacleSolution_univ_iff :
    IsObstacleSolution Set.univ f u ↔ IsWeakSolutionDirichlet (fun _ => 1) 0 0 f u := by
  simp only [IsObstacleSolution, isWeakSolutionDirichlet_iff_inner, Set.mem_univ, true_and,
    forall_const, dirichletForcing_apply]
  refine ⟨fun h v => le_antisymm ?_ ?_, fun h v => (h (v - u)).ge⟩
  · -- Test with `u - v`.
    have h₁ := h (u - v)
    rw [sub_sub_cancel_left] at h₁
    simpa only [Submodule.coe_neg, map_neg, energyFormH1_one_zero_zero_eq_inner, inner_neg_right,
      neg_le_neg_iff] using h₁
  · simpa only [add_sub_cancel_left] using h (u + v)

end

end TauCeti.PDE
