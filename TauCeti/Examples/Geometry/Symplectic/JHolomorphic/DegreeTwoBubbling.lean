/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.MappingDegree
public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction.Degree
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere
public import TauCeti.Topology.Compactification.OnePoint.Nhds
import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Examples: a family of degree-two spheres bubbling off a line

On the Riemann sphere `S² = ℂ ∪ {∞}` with its complex structure, consider the holomorphic maps

`u_ε(z) = z + ε / z = (z² + ε) / z`

(`TauCeti.Examples.DegreeTwoBubbling.bubblingMap`). This file checks that, as `ε → 0`, they
degenerate into the two-component nodal sphere formed by the line `u₀(z) = z` and the bubble
`v(w) = 1 / w` (`TauCeti.Examples.DegreeTwoBubbling.bubble`), joined at the node `u₀(0) = 0 = v(∞)`,
and that the degree and the area are conserved in the limit, while the pointwise limit alone loses
half of both.

* For `ε ≠ 0` the map `u_ε` has degree two
  (`TauCeti.Examples.DegreeTwoBubbling.degree_bubblingMap`), while `u₀` is the identity, of degree
  one, and so is the bubble (`TauCeti.Examples.DegreeTwoBubbling.degree_bubble`): the degree is
  conserved, `2 = 1 + 1`
  (`TauCeti.Examples.DegreeTwoBubbling.degree_bubblingMap_eq_degree_add_degree_bubble`).
* For every closed two-form `σ` on the sphere, `u_ε` has twice the area `L` of the identity, while
  `u₀` and `v` have area `L` each: the area, which is the energy of a holomorphic sphere, is
  conserved, `2 L = L + L`
  (`TauCeti.Examples.DegreeTwoBubbling.sphereIntegral_bubblingMap_eq_add`).
* Away from the node `z = 0` the maps `u_ε` converge to `u₀` jointly in the point:
  `u_ε(z') → u₀(z)` as `(ε, z') → (0, z)`, also at `z = ∞`
  (`TauCeti.Examples.DegreeTwoBubbling.tendsto_bubblingMap`). For maps into the compact sphere this
  is locally uniform convergence on `S² \ {0}`.
* The rescaled maps `w ↦ u_ε(ε w) = ε w + 1 / w` converge to the bubble `v` on the complement `ℂ`
  of its node `w = ∞`, including at its pole `w = 0`
  (`TauCeti.Examples.DegreeTwoBubbling.tendsto_bubblingMap_mul`).
* At the intermediate scale `√ε`, the maps `w ↦ u_ε(√ε w) = √ε (w + 1 / w)` converge to the
  constant `0` on `ℂ \ {0}` (`TauCeti.Examples.DegreeTwoBubbling.tendsto_bubblingMap_sq_mul`),
  with `ε = δ²` so that no square root has to be chosen. The rescalings at this scale therefore
  also converge, to a constant sphere with the two special points `0` and `∞`. Without the
  stability condition, which requires three special points on each constant component, the family
  would converge to the three-component configuration obtained by inserting this constant sphere
  at the node, as well as to the two-component one: stability is what makes the limit unique.

These are the components of the Gromov convergence of `u_ε` to the stable map `(u₀, v)` in the
sense of McDuff and Salamon: convergence of each component off its nodes after reparametrization,
matching nodes, and conservation of the class and the energy.

## Main definitions

* `TauCeti.Examples.DegreeTwoBubbling.bubblingMap`: the map `z ↦ z + ε / z` of the sphere.
* `TauCeti.Examples.DegreeTwoBubbling.bubble`: the map `w ↦ 1 / w` of the sphere.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 5.2 (Gromov convergence of stable maps).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic Geometry and Topology*, IAS/Park City
  Mathematics Series 7, AMS, 1999, Section 4.2 (stable maps, Definitions 4.3–4.5).
-/

public noncomputable section

open Filter Polynomial Set Topology
open TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction
open scoped OnePoint Manifold TauCeti.ComplexManifold

namespace TauCeti.Examples.DegreeTwoBubbling

/-- The rational function `(X² + ε) / X`. -/
def bubblingRatFunc (ε : ℂ) : RatFunc ℂ :=
  algebraMap ℂ[X] (RatFunc ℂ) (X ^ 2 + C ε) / algebraMap ℂ[X] (RatFunc ℂ) X

/-- The holomorphic map `u_ε(z) = z + ε / z = (z² + ε) / z` of the Riemann sphere, which fixes
`∞` and, for `ε ≠ 0`, sends `0` to `∞`. -/
def bubblingMap (ε : ℂ) : OnePoint ℂ → OnePoint ℂ :=
  ratFuncEquiv (bubblingRatFunc ε)

/-- The bubble `v(w) = 1 / w` of the Riemann sphere, which exchanges `0` and `∞`. -/
def bubble : OnePoint ℂ → OnePoint ℂ :=
  ratFuncEquiv RatFunc.X⁻¹

theorem bubblingMap_def (ε : ℂ) : bubblingMap ε = ratFuncEquiv (bubblingRatFunc ε) :=
  (rfl)

theorem bubble_def : bubble = ratFuncEquiv RatFunc.X⁻¹ :=
  (rfl)

/-- For `ε ≠ 0`, the rational function `(X² + ε) / X` is in lowest terms, with numerator
`X² + ε` and monic denominator `X`. -/
private theorem num_and_denom_bubblingRatFunc {ε : ℂ} (hε : ε ≠ 0) :
    (bubblingRatFunc ε).num = X ^ 2 + C ε ∧ (bubblingRatFunc ε).denom = X := by
  refine (TauCeti.RatFunc.num_eq_and_denom_eq_iff_eq_div ?_ monic_X).2 rfl
  refine ((irreducible_X (R := ℂ)).coprime_iff_not_dvd.2 ?_).symm
  simpa [X_dvd_iff] using hε

/-- The rational function `X⁻¹` has numerator `1` and denominator `X`. -/
private theorem num_and_denom_X_inv :
    (RatFunc.X⁻¹ : RatFunc ℂ).num = 1 ∧ (RatFunc.X⁻¹ : RatFunc ℂ).denom = X := by
  refine (TauCeti.RatFunc.num_eq_and_denom_eq_iff_eq_div isCoprime_one_left monic_X).2 ?_
  rw [map_one, RatFunc.algebraMap_X, one_div]

/-- At `ε = 0` the map is the identity: `(z² + 0) / z = z`. -/
@[simp]
theorem bubblingMap_zero : bubblingMap 0 = id := by
  have h : bubblingRatFunc 0 = RatFunc.X := by
    rw [bubblingRatFunc, map_zero, add_zero, map_pow, RatFunc.algebraMap_X, sq,
      mul_div_cancel_right₀ _ RatFunc.X_ne_zero]
  ext x
  rw [bubblingMap_def, h, ratFuncEquiv_X, coordinate_apply, id]

/-- **The values of `u_ε` at finite nonzero points**: `u_ε(z) = z + ε / z`. -/
theorem bubblingMap_coe (ε : ℂ) {z : ℂ} (hz : z ≠ 0) : bubblingMap ε z = ↑(z + ε / z) := by
  rcases eq_or_ne ε 0 with rfl | hε
  · simp
  obtain ⟨hnum, hden⟩ := num_and_denom_bubblingRatFunc hε
  rw [bubblingMap_def, ratFuncEquiv_apply_coe _ (by simpa [hden] using hz),
    RatFunc.eval_id_eq_div, hnum, hden]
  congr 1
  simp only [eval_add, eval_pow, eval_X, eval_C]
  field_simp

/-- For `ε ≠ 0` the map `u_ε` has a pole at `0`. -/
theorem bubblingMap_coe_zero {ε : ℂ} (hε : ε ≠ 0) : bubblingMap ε (0 : ℂ) = ∞ := by
  rw [bubblingMap_def, ratFuncEquiv_apply_coe_eq_infty_iff,
    (num_and_denom_bubblingRatFunc hε).2]
  simp

/-- The map `u_ε` fixes `∞`. -/
@[simp]
theorem bubblingMap_infty (ε : ℂ) : bubblingMap ε ∞ = ∞ := by
  rcases eq_or_ne ε 0 with rfl | hε
  · simp
  obtain ⟨hnum, hden⟩ := num_and_denom_bubblingRatFunc hε
  rw [bubblingMap_def, ratFuncEquiv_apply_infty_eq_infty_iff, RatFunc.intDegree, hnum, hden,
    natDegree_X_pow_add_C, natDegree_X]
  norm_num

/-- The bubble takes the value `1 / w` at a finite nonzero point `w`. -/
theorem bubble_coe {w : ℂ} (hw : w ≠ 0) : bubble w = ↑w⁻¹ := by
  obtain ⟨hnum, hden⟩ := num_and_denom_X_inv
  rw [bubble_def, ratFuncEquiv_apply_coe _ (by simpa [hden] using hw), RatFunc.eval_id_eq_div,
    hnum, hden]
  simp

/-- The bubble has a pole at `0`. -/
@[simp]
theorem bubble_coe_zero : bubble (0 : ℂ) = ∞ := by
  rw [bubble_def, ratFuncEquiv_apply_coe_eq_infty_iff, num_and_denom_X_inv.2]
  simp

/-- The bubble vanishes at `∞`: this is the node at which it is attached to the line. -/
@[simp]
theorem bubble_infty : bubble ∞ = (0 : ℂ) := by
  obtain ⟨hnum, hden⟩ := num_and_denom_X_inv
  refine ratFuncEquiv_apply_infty_of_intDegree_neg ?_
  rw [RatFunc.intDegree, hnum, hden, natDegree_one, natDegree_X]
  norm_num

/-- **The node matches**: the line `u₀` at its special point `0` and the bubble at its special
point `∞` take the same value. -/
theorem bubblingMap_zero_coe_zero_eq_bubble_infty : bubblingMap 0 (0 : ℂ) = bubble ∞ := by
  simp

/-! ### Degrees -/

/-- **The maps `u_ε` have degree two** for `ε ≠ 0`. -/
theorem degree_bubblingMap {ε : ℂ} (hε : ε ≠ 0) : RiemannSurface.degree (bubblingMap ε) = 2 := by
  obtain ⟨hnum, hden⟩ := num_and_denom_bubblingRatFunc hε
  rw [bubblingMap_def, degree_ratFuncEquiv, hnum, hden, natDegree_X_pow_add_C, natDegree_X]
  rfl

/-- The bubble has degree one. -/
@[simp]
theorem degree_bubble : RiemannSurface.degree bubble = 1 := by
  obtain ⟨hnum, hden⟩ := num_and_denom_X_inv
  rw [bubble_def, degree_ratFuncEquiv, hnum, hden, natDegree_one, natDegree_X]
  rfl

/-- **Conservation of the degree**: for `ε ≠ 0` the degree two of `u_ε` is the sum of the degrees
of the line `u₀` and of the bubble, while the pointwise limit `u₀` alone has degree one. -/
theorem degree_bubblingMap_eq_degree_add_degree_bubble {ε : ℂ} (hε : ε ≠ 0) :
    RiemannSurface.degree (bubblingMap ε) =
      RiemannSurface.degree (bubblingMap 0) + RiemannSurface.degree bubble := by
  have hid : RiemannSurface.degree (bubblingMap 0) = 1 := by
    rw [bubblingMap_zero]
    simpa using (Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ⊤).degree_eq_one (by simp)
  rw [degree_bubblingMap hε, hid, degree_bubble]

/-! ### Areas -/

/-- The maps `u_ε` are smooth as maps of real manifolds. -/
theorem contMDiff_bubblingMap (ε : ℂ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (bubblingMap ε) := by
  rw [bubblingMap_def]
  simpa only [modelWithCornersSelf_restrictScalars] using
    ((ratFuncEquiv (bubblingRatFunc ε)).mdifferentiable.contMDiff (n := (⊤ : ℕ∞))).restrictScalars ℝ

/-- The bubble is smooth as a map of real manifolds. -/
theorem contMDiff_bubble : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) bubble := by
  rw [bubble_def]
  simpa only [modelWithCornersSelf_restrictScalars] using
    ((ratFuncEquiv RatFunc.X⁻¹).mdifferentiable.contMDiff (n := (⊤ : ℕ∞))).restrictScalars ℝ

/-- The area of a smooth self-map `f` of the sphere, for a closed two-form `σ`: the integral of `σ`
over the class `f_*[S²]`. -/
private theorem sphereIntegral_eq_degree_mul {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hσ : σ.IsClosed) {f : OnePoint ℂ → OnePoint ℂ} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) f)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hne : ∃ x x', f x ≠ f x') :
    sphereIntegral σ.val (f ∞) (HomotopyGroup.map ⟨f, hf.continuous⟩ rfl ⟦riemannSphereSquare⟧) =
      (RiemannSurface.degree f : ℝ) * sphereIntegral σ.val ∞
        (HomotopyGroup.map ⟨id, continuous_id⟩ rfl ⟦riemannSphereSquare⟧) := by
  have h := SmoothTwoForm.sphereIntegral_comp_eq_degree_mul hσ contMDiff_id hf
  rw [hhol.degree_reindex_complexManifoldOrientation_of_ne hne] at h
  exact_mod_cast h

/-- **Conservation of the area.** For a closed two-form `σ` on the sphere and `ε ≠ 0`, the area of
`u_ε`, the integral of `σ` over its class, is the sum of the areas of the line `u₀` and of the
bubble. Each of these is the area `L` of the identity, so this is `2 L = L + L`; for a holomorphic
sphere the area is its energy. -/
theorem sphereIntegral_bubblingMap_eq_add (σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ))
    (hσ : σ.IsClosed) {ε : ℂ} (hε : ε ≠ 0) :
    sphereIntegral σ.val (bubblingMap ε ∞)
        (HomotopyGroup.map ⟨bubblingMap ε, (contMDiff_bubblingMap ε).continuous⟩ rfl
          ⟦riemannSphereSquare⟧) =
      sphereIntegral σ.val (bubblingMap 0 ∞)
          (HomotopyGroup.map ⟨bubblingMap 0, (contMDiff_bubblingMap 0).continuous⟩ rfl
            ⟦riemannSphereSquare⟧) +
        sphereIntegral σ.val (bubble ∞)
          (HomotopyGroup.map ⟨bubble, contMDiff_bubble.continuous⟩ rfl ⟦riemannSphereSquare⟧) := by
  have hne (f : OnePoint ℂ → OnePoint ℂ) (h1 : f (1 : ℂ) ≠ f ∞) : ∃ x x', f x ≠ f x' :=
    ⟨_, _, h1⟩
  rw [sphereIntegral_eq_degree_mul hσ (contMDiff_bubblingMap ε)
      (ratFuncEquiv (bubblingRatFunc ε)).mdifferentiable
      (hne _ (by simp [bubblingMap_coe ε one_ne_zero])),
    sphereIntegral_eq_degree_mul hσ (contMDiff_bubblingMap 0)
      (ratFuncEquiv (bubblingRatFunc 0)).mdifferentiable
      (hne _ (by simp)),
    sphereIntegral_eq_degree_mul hσ contMDiff_bubble (ratFuncEquiv RatFunc.X⁻¹).mdifferentiable
      (hne _ (by simp [bubble_coe one_ne_zero])),
    degree_bubblingMap_eq_degree_add_degree_bubble hε]
  push_cast
  ring

/-! ### Convergence of the components -/

/-- **Convergence off the node.** At every point `z ≠ 0` of the sphere, `u_ε(z')` tends to
`u₀(z) = z` as `(ε, z') → (0, z)`. For maps into the compact sphere this joint convergence is
locally uniform convergence of `u_ε` to `u₀` on `S² \ {0}`. -/
theorem tendsto_bubblingMap {z : OnePoint ℂ} (hz : z ≠ (0 : ℂ)) :
    Tendsto (fun p : ℂ × OnePoint ℂ ↦ bubblingMap p.1 p.2) (𝓝 0 ×ˢ 𝓝 z) (𝓝 z) := by
  induction z using OnePoint.rec with
  | infty =>
    refine TauCeti.tendsto_nhds_infty_of_forall_eventually_lt_dist 0 fun R ↦ ?_
    -- Near `(0, ∞)`, either `z' = ∞`, where `u_ε(z') = ∞`, or `z' = w` with `|w|` large, where
    -- `|w + ε / w| ≥ |w| - 1`.
    have hfar : ∀ᶠ x : OnePoint ℂ in 𝓝 ∞, ∀ w : ℂ, x = ↑w → R + 1 < ‖w‖ ∧ 1 ≤ ‖w‖ := by
      refine OnePoint.hasBasis_nhds_infty.eventually_iff.2 ⟨Metric.closedBall 0 (max (R + 1) 1),
        ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩, fun x hx w hxw ↦ ?_⟩
      subst hxw
      rcases hx with ⟨w', hw', hw'w⟩ | hx
      · obtain rfl := OnePoint.coe_injective hw'w
        simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le,
          max_lt_iff] at hw'
        exact ⟨hw'.1, hw'.2.le⟩
      · simp at hx
    filter_upwards [prod_mem_prod (Metric.closedBall_mem_nhds (0 : ℂ) one_pos) hfar]
      with ⟨ε, x⟩ ⟨hε, hx⟩ y hy
    induction x using OnePoint.rec with
    | infty => simp at hy
    | coe w =>
      obtain ⟨hRw, hw1⟩ := hx w rfl
      have hw0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hw1)
      simp only [bubblingMap_coe ε hw0, OnePoint.coe_eq_coe] at hy
      subst hy
      rw [Metric.mem_closedBall, dist_zero_right] at hε
      have hsmall : ‖ε / w‖ ≤ 1 := by
        rw [norm_div]
        exact div_le_one_of_le₀ (hε.trans hw1) (norm_nonneg _)
      calc R < ‖w‖ - 1 := by linarith
        _ ≤ ‖w‖ - ‖ε / w‖ := by linarith
        _ ≤ ‖w + ε / w‖ := by simpa using norm_sub_norm_le w (-(ε / w))
        _ = dist (w + ε / w) 0 := (dist_zero_right _).symm
  | coe z₀ =>
    have hz₀ : z₀ ≠ 0 := fun h ↦ hz (by rw [h])
    rw [OnePoint.nhds_coe_eq, Filter.prod_map_right]
    have hcont : ContinuousAt (fun p : ℂ × ℂ ↦ p.2 + p.1 / p.2) (0, z₀) :=
      continuousAt_snd.add (continuousAt_fst.div continuousAt_snd hz₀)
    have hlim := (OnePoint.continuous_coe.tendsto _).comp (hcont.tendsto)
    rw [nhds_prod_eq] at hlim
    refine (tendsto_map'_iff.2 ?_)
    refine hlim.congr' ?_ |>.mono_right (by simp [OnePoint.nhds_coe_eq])
    filter_upwards [prod_mem_prod univ_mem (isOpen_ne.mem_nhds hz₀)] with p hp
    simp [Function.comp, bubblingMap_coe p.1 hp.2]

/-- **Convergence of the bubble.** At every point `w` of the plane, the complement of the node `∞`
of the bubble, `u_ε(ε w')` tends to `v(w) = 1 / w` as `ε → 0` with `ε ≠ 0` and `w' → w`. At `w = 0`
the limit is the pole `∞` of the bubble. -/
theorem tendsto_bubblingMap_mul (w : ℂ) :
    Tendsto (fun p : ℂ × ℂ ↦ bubblingMap p.1 ↑(p.1 * p.2)) (𝓝[≠] 0 ×ˢ 𝓝 w) (𝓝 (bubble w)) := by
  -- Off `w' = 0`, `u_ε(ε w') = ε w' + 1 / w'`.
  have hval {ε w' : ℂ} (hε : ε ≠ 0) (hw' : w' ≠ 0) :
      bubblingMap ε ↑(ε * w') = ↑(ε * w' + w'⁻¹) := by
    rw [bubblingMap_coe ε (mul_ne_zero hε hw')]
    congr 1
    field_simp
  rcases eq_or_ne w 0 with rfl | hw
  · rw [bubble_coe_zero]
    refine TauCeti.tendsto_nhds_infty_of_forall_eventually_lt_dist 0 fun R ↦ ?_
    -- Near `(0, 0)`, `|ε w' + 1 / w'| ≥ 1 / |w'| - 1`, which is large.
    have hR : (0 : ℝ) < (max (R + 1) 1)⁻¹ := inv_pos.2 (lt_max_of_lt_right one_pos)
    filter_upwards [prod_mem_prod (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)))
      (Metric.ball_mem_nhds (0 : ℂ) hR)] with ⟨ε, w'⟩ ⟨⟨hε, hε1⟩, hw'⟩ y hy
    simp only [mem_compl_iff, mem_singleton_iff] at hε
    simp only [Metric.mem_closedBall, dist_zero_right] at hε1
    simp only [Metric.mem_ball, dist_zero_right] at hw'
    rcases eq_or_ne w' 0 with rfl | hw'0
    · simp [bubblingMap_coe_zero hε] at hy
    rw [hval hε hw'0, OnePoint.coe_eq_coe] at hy
    subst hy
    have hw'1 : ‖w'‖ < 1 := hw'.trans_le (inv_le_one_of_one_le₀ (le_max_right _ _))
    have hinv : max (R + 1) 1 < ‖w'⁻¹‖ := by
      rw [norm_inv]
      exact (lt_inv_comm₀ (lt_max_of_lt_right one_pos) (norm_pos_iff.2 hw'0)).2 hw'
    have hεw : ‖ε * w'‖ ≤ 1 := by
      rw [norm_mul]
      nlinarith [norm_nonneg ε, norm_nonneg w']
    calc R < ‖w'⁻¹‖ - 1 := by linarith [le_max_left (R + 1) 1]
      _ ≤ ‖w'⁻¹‖ - ‖ε * w'‖ := by linarith
      _ ≤ ‖ε * w' + w'⁻¹‖ := by
        simpa [add_comm] using norm_sub_norm_le w'⁻¹ (-(ε * w'))
      _ = dist (ε * w' + w'⁻¹) 0 := (dist_zero_right _).symm
  · rw [bubble_coe hw]
    have hcont : ContinuousAt (fun p : ℂ × ℂ ↦ p.1 * p.2 + p.2⁻¹) (0, w) :=
      (continuousAt_fst.mul continuousAt_snd).add (continuousAt_snd.inv₀ hw)
    have hlim := (OnePoint.continuous_coe.tendsto _).comp hcont.tendsto
    rw [nhds_prod_eq] at hlim
    refine (hlim.mono_left (prod_mono nhdsWithin_le_nhds le_rfl)).congr' ?_ |>.mono_right
      (by simp)
    filter_upwards [prod_mem_prod self_mem_nhdsWithin (isOpen_ne.mem_nhds hw)] with p hp
    have hε : p.1 ≠ 0 := hp.1
    have hw' : p.2 ≠ 0 := hp.2
    simp [Function.comp, hval hε hw']

/-- **The intermediate scale.** Write `ε = δ²`. At every point `w ≠ 0`,
`u_{δ²}(δ w') = δ (w' + 1 / w')` tends to `0` as `(δ, w') → (0, w)`: rescaled at the scale `√ε`,
the maps `u_ε` converge on `ℂ \ {0}` to the constant sphere at the node. -/
theorem tendsto_bubblingMap_sq_mul {w : ℂ} (hw : w ≠ 0) :
    Tendsto (fun p : ℂ × ℂ ↦ bubblingMap (p.1 ^ 2) ↑(p.1 * p.2)) (𝓝 0 ×ˢ 𝓝 w)
      (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
  have hcont : ContinuousAt (fun p : ℂ × ℂ ↦ p.1 * (p.2 + p.2⁻¹)) (0, w) :=
    continuousAt_fst.mul (continuousAt_snd.add (continuousAt_snd.inv₀ hw))
  have hlim := (OnePoint.continuous_coe.tendsto _).comp hcont.tendsto
  rw [nhds_prod_eq] at hlim
  refine hlim.congr' ?_ |>.mono_right (by simp)
  filter_upwards [prod_mem_prod univ_mem (isOpen_ne.mem_nhds hw)] with ⟨δ, w'⟩ hδw'
  have hw' : w' ≠ 0 := hδw'.2
  rcases eq_or_ne δ 0 with rfl | hδ
  · simp
  simp only [Function.comp, bubblingMap_coe _ (mul_ne_zero hδ hw')]
  congr 1
  field_simp

end TauCeti.Examples.DegreeTwoBubbling
