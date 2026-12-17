/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.Instances.AddCircle
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Algebra.AddCircle
import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Covering
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.Instances.AddCircle.Lift

/-!
# Lifts of circle diffeomorphisms and of circle-valued homotopies

Every `C^n` diffeomorphism `φ` of the circle `AddCircle T`, `n ≠ 0`, has a `C^n` lift
`F : ℝ → ℝ`, `φ x = F x`, with either `F (x + T) = F x + T` and `F' > 0` (the
orientation-preserving case) or `F (x + T) = F x - T` and `F' < 0` (the orientation-reversing
case). A continuous lift exists by `AddCircle.exists_continuous_lift`, and it is `C^n` by
`AddCircle.contDiff_of_comp_coe_eq`. There is a continuous lift `G` of `φ⁻¹` with `G ∘ F = id`
(`Homeomorph.exists_addCircle_lift_symm_leftInverse_rightInverse`), so `G' (F x) F' x = 1` and `F'`
never vanishes, while the lift of a homeomorphism is monotone of degree one or antitone of degree
`-1` (`AddCircle.strictMono_or_strictAnti_of_lift`).

The projection `ℝ → AddCircle T` is a covering map and a smooth local diffeomorphism, so smooth
circle-valued homotopies lift smoothly as well. A `C^n` map `g : [0, 1] × M → AddCircle T` whose
restriction to time zero lifts to a continuous `f : M → ℝ` has a `C^n` lift `G` with
`G (0, x) = f x` (`AddCircle.exists_contMDiff_lift_unitInterval_prod`): Mathlib's homotopy lifting
for covering maps (`IsCoveringMap.liftHomotopy`) gives a continuous lift, and a continuous lift of
a `C^n` map through a `C^n` local diffeomorphism is `C^n`. For the same reason a `C^n` map from a
simply connected manifold to a torus `ι → AddCircle T` has a `C^n` lift to `ι → ℝ`
(`AddCircle.exists_contMDiff_lift_pi_of_simplyConnectedSpace`), by Mathlib's lifting criterion for
covering maps (`IsCoveringMap.existsUnique_continuousMap_lifts`).

Near `0` the projection `ℝ → AddCircle T` also has a smooth section defined on the whole circle
(`AddCircle.exists_contMDiff_coe_eq_of_norm_lt`): the chart at `0`, cut off by a smooth bump
function.

On a simply connected manifold `M`, every `C^n` map `g : M → AddCircle T` has, for each base
point `x₀`, a unique `C^n` **angle lift** `θ : M → ℝ` with `θ x₀ = 0` and `[θ x] = g x - g x₀`
(`ContMDiffMap.addCircleLift`, characterized by `ContMDiffMap.eq_addCircleLift_iff`), by the
lifting criterion through the covering map and `C^n` local diffeomorphism `ℝ → AddCircle T`
(`IsCoveringMap.exists_contMDiff_lift`).
If `g` vanishes near a preconnected set containing `x₀`, so does its angle lift
(`ContMDiffMap.addCircleLift_eventually_eq_zero`).

## Main declarations

* `AddCircle.deriv_pos_or_deriv_neg_of_lift`: a continuous lift of a `C^n` diffeomorphism of the
  circle, `n ≠ 0`, has degree one and positive derivative, or degree `-1` and negative derivative.
* `Diffeomorph.exists_addCircle_lift`: every `C^n` diffeomorphism of the circle, `n ≠ 0`, has a
  `C^n` lift of one of these two kinds; `Diffeomorph.exists_addCircle_lift_degree` states this
  with an integer degree `d = ±1`.
* `AddCircle.exists_contMDiff_lift_unitInterval_prod`: smooth homotopy lifting for the circle.
* `AddCircle.exists_contMDiff_lift_pi_of_simplyConnectedSpace`: smooth torus-valued maps on a
  simply connected manifold lift to `ι → ℝ`.
* `AddCircle.exists_contMDiff_coe_eq_of_norm_lt`: a smooth real function on the circle which is
  a section of the projection `ℝ → AddCircle T` near `0`.
* `ContMDiffMap.addCircleLift`: the angle lift of a `C^n` map into `AddCircle T` relative to a
  base point; `ContMDiffMap.eq_addCircleLift_iff` characterizes it.
* `ContMDiffMap.addCircleLift_eventually_eq_zero`: a map vanishing near a preconnected set
  containing the base point has an angle lift vanishing near that set.

## References

* B. Farb, D. Margalit, *A Primer on Mapping Class Groups*, Section 2.1, for lifts of circle
  homeomorphisms.
* A. Hatcher, *Algebraic Topology*, Proposition 1.30, for the homotopy lifting property of
  covering maps, and Proposition 1.33, for the lifting criterion.
-/

public section

open scoped Manifold ContDiff Topology

namespace AddCircle

variable {T : ℝ} [Fact (0 < T)] {n : ℕ∞ω} {F : ℝ → ℝ}

/-- **Lifts of circle diffeomorphisms.** A continuous lift `F` of a `C^n` diffeomorphism `φ` of
`AddCircle T`, `n ≠ 0`, either satisfies `F (x + T) = F x + T` and has positive derivative (the
orientation-preserving case), or satisfies `F (x + T) = F x - T` and has negative derivative (the
orientation-reversing case). Such a lift is `C^n` by `AddCircle.contDiff_of_comp_coe_eq`. -/
theorem deriv_pos_or_deriv_neg_of_lift {φ : AddCircle T ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle T}
    (hn : n ≠ 0) (hF : Continuous F) (hφ : ∀ x : ℝ, φ x = F x) :
    ((∀ x, F (x + T) = F x + T) ∧ ∀ x, 0 < deriv F x) ∨
      ((∀ x, F (x + T) = F x - T) ∧ ∀ x, deriv F x < 0) := by
  have hFs : ContDiff ℝ n F := contDiff_of_comp_coe_eq (funext hφ) hF φ.contMDiff
  obtain ⟨G, hG, hψ, hGF, hFG⟩ :=
    φ.toHomeomorph.exists_addCircle_lift_symm_leftInverse_rightInverse hF hφ
  have hGs : ContDiff ℝ n G := contDiff_of_comp_coe_eq (funext hψ) hG φ.symm.contMDiff
  have hne (x : ℝ) : deriv F x ≠ 0 := by
    intro h
    have hzero : HasDerivAt F 0 (G (F x)) := by
      rw [hGF x, ← h]
      exact ((hFs.differentiable hn) x).hasDerivAt
    exact not_differentiableAt_of_local_left_inverse_hasDerivAt_zero hzero
      (Filter.Eventually.of_forall hFG) (hGs.differentiable hn (F x))
  rcases strictMono_or_strictAnti_of_lift (φ := φ.toHomeomorph) hF hφ with ⟨hm, hper⟩ | ⟨ha, hper⟩
  · exact .inl ⟨hper, fun x ↦ hm.monotone.deriv_nonneg.lt_of_ne' (hne x)⟩
  · exact .inr ⟨hper, fun x ↦ ha.antitone.deriv_nonpos.lt_of_ne (hne x)⟩

section Homotopy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **Smooth homotopy lifting for the circle.** A `C^n` map `g : [0, 1] × M → AddCircle T` whose
restriction to time zero lifts to a continuous real function `f` has a `C^n` real lift `G`,
`g q = G q`, with `G (0, x) = f x`. -/
theorem exists_contMDiff_lift_unitInterval_prod {g : unitInterval × M → AddCircle T}
    (hg : ContMDiff ((𝓡∂ 1).prod I) 𝓘(ℝ) n g) {f : M → ℝ} (hf : Continuous f)
    (h₀ : ∀ x, g (0, x) = f x) :
    ∃ G : unitInterval × M → ℝ, ContMDiff ((𝓡∂ 1).prod I) 𝓘(ℝ) n G ∧ (∀ q, g q = G q) ∧
      ∀ x, G (0, x) = f x := by
  have cov := isCoveringMap_coe T
  have hlift := cov.liftHomotopy_lifts ⟨g, hg.continuous⟩ ⟨f, hf⟩ h₀
  refine ⟨cov.liftHomotopy ⟨g, hg.continuous⟩ ⟨f, hf⟩ h₀, ?_,
    fun q ↦ (congr_fun hlift q).symm, cov.liftHomotopy_zero _ _ h₀⟩
  -- The continuous lift is `C^n` because the projection is a `C^n` local diffeomorphism.
  exact ((isLocalDiffeomorph_coe T n).comp_contMDiff_iff (ContinuousMap.continuous _)).1
    (by rw [hlift]; exact hg)

/-- **Smooth lifts of torus-valued maps on simply connected manifolds.** A `C^n` map `g` from a
simply connected manifold to the torus `ι → AddCircle T` has a `C^n` lift `G : M → ι → ℝ`,
`g x = ([G x i])ᵢ`. -/
theorem exists_contMDiff_lift_pi_of_simplyConnectedSpace [SimplyConnectedSpace M] {ι : Type*}
    [Fintype ι] {g : M → ι → AddCircle T}
    (hg : ContMDiff I (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) n g) :
    ∃ G : M → ι → ℝ, ContMDiff I 𝓘(ℝ, ι → ℝ) n G ∧
      ∀ x, (fun i ↦ (G x i : AddCircle T)) = g x := by
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨t₀, ht₀⟩ := exists_pi_coe_eq (g x₀)
  obtain ⟨G, ⟨-, hG⟩, -⟩ := (isCoveringMap_coe_pi T (ι := ι)).existsUnique_continuousMap_lifts
    ⟨g, hg.continuous⟩ x₀ t₀ ht₀
  -- The continuous lift is `C^n` because the projection is a `C^n` local diffeomorphism.
  exact ⟨G, ((isLocalDiffeomorph_coe_pi (fun _ : ι ↦ T) n).comp_contMDiff_iff G.continuous).1
    (by rw [hG]; exact hg), fun x ↦ congrFun hG x⟩

end Homotopy

/-- **A smooth local section of the projection near zero.** There is a smooth real function `σ` on
the circle and a radius `δ > 0` such that `σ θ` is a real representative of `θ` whenever
`‖θ‖ < δ`. -/
theorem exists_contMDiff_coe_eq_of_norm_lt :
    ∃ σ : AddCircle T → ℝ, ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ σ ∧
      ∃ δ > 0, ∀ θ : AddCircle T, ‖θ‖ < δ → ((σ θ : ℝ) : AddCircle T) = θ := by
  -- Cut off the chart at `0` by a smooth bump function, which is `1` near `0`.
  let b := Classical.arbitrary (SmoothBumpFunction 𝓘(ℝ) (0 : AddCircle T))
  have hσ : ∀ᶠ θ in 𝓝 (0 : AddCircle T), ((b θ • chartAt ℝ (0 : AddCircle T) θ : ℝ) :
      AddCircle T) = θ := by
    filter_upwards [b.eventuallyEq_one,
      (chartAt ℝ (0 : AddCircle T)).open_source.mem_nhds (mem_chart_source ℝ 0)] with θ h₁ h₂
    rw [h₁, Pi.one_apply, one_smul]
    exact coe_apply_of_mem_atlas (chart_mem_atlas ℝ _) h₂
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hσ
  exact ⟨fun θ ↦ b θ • chartAt ℝ (0 : AddCircle T) θ, b.contMDiff_smul contMDiffOn_chart, δ, hδ,
    fun θ hθ ↦ h (by rwa [dist_zero_right])⟩

end AddCircle

namespace Diffeomorph

variable {T : ℝ} [Fact (0 < T)] {n : ℕ∞ω}

/-- **Every circle diffeomorphism has a lift.** A `C^n` diffeomorphism `φ` of `AddCircle T`,
`n ≠ 0`, has a `C^n` lift `F`, `φ x = F x`, which either satisfies `F (x + T) = F x + T` and has
positive derivative, or satisfies `F (x + T) = F x - T` and has negative derivative. -/
theorem exists_addCircle_lift (φ : AddCircle T ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle T) (hn : n ≠ 0) :
    ∃ F : ℝ → ℝ, ContDiff ℝ n F ∧ (∀ x : ℝ, φ x = F x) ∧
      (((∀ x, F (x + T) = F x + T) ∧ ∀ x, 0 < deriv F x) ∨
        ((∀ x, F (x + T) = F x - T) ∧ ∀ x, deriv F x < 0)) := by
  obtain ⟨F, hF, hφ⟩ := AddCircle.exists_continuous_lift φ.continuous
  exact ⟨F, AddCircle.contDiff_of_comp_coe_eq (funext hφ) hF φ.contMDiff, hφ,
    AddCircle.deriv_pos_or_deriv_neg_of_lift hn hF hφ⟩

/-- **Every circle diffeomorphism has a lift of degree `±1`.** A `C^n` diffeomorphism `φ` of
`AddCircle T`, `n ≠ 0`, has a `C^n` lift `F`, `φ x = F x`, of some degree `d` with `d * d = 1`,
`F (x + T) = F x + d * T`, whose derivative has the sign of `d`. -/
theorem exists_addCircle_lift_degree (φ : AddCircle T ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle T) (hn : n ≠ 0) :
    ∃ F : ℝ → ℝ, ContDiff ℝ n F ∧ (∀ x : ℝ, φ x = F x) ∧
      ∃ d : ℤ, d * d = 1 ∧ (∀ x, F (x + T) = F x + d * T) ∧ ∀ x, 0 < d * deriv F x := by
  obtain ⟨F, hF, hφ, hlift⟩ := φ.exists_addCircle_lift hn
  refine ⟨F, hF, hφ, ?_⟩
  rcases hlift with ⟨hper, hpos⟩ | ⟨hper, hneg⟩
  · exact ⟨1, rfl, fun x ↦ by simp [hper], fun x ↦ by simpa using hpos x⟩
  · exact ⟨-1, rfl, fun x ↦ by simp [hper, sub_eq_add_neg], fun x ↦ by simpa using hneg x⟩

end Diffeomorph

namespace ContMDiffMap

open Set Filter

/-! ### Angle lifts of circle-valued maps on simply connected manifolds -/

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [SimplyConnectedSpace M]
  {T : ℝ} [Fact (0 < T)] {n : ℕ∞ω}

/-- **Angle lifts exist.** On a simply connected manifold, every `C^n` map `g` into `AddCircle T`
has, for each base point `x₀`, a `C^n` real function `θ` with `θ x₀ = 0` and
`[θ x] = g x - g x₀`. -/
theorem exists_addCircleLift (g : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯) (x₀ : M) :
    ∃ θ : C^n⟮I, M; 𝓘(ℝ), ℝ⟯, θ x₀ = 0 ∧ ∀ x, (θ x : AddCircle T) = g x - g x₀ := by
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  obtain ⟨θ, hθ, hθg, h₀⟩ := (AddCircle.isCoveringMap_coe T).exists_contMDiff_lift
    (AddCircle.isLocalDiffeomorph_coe T n) (f := fun x ↦ g x - g x₀)
    (g.contMDiff.sub contMDiff_const) x₀ (x₀ := (0 : ℝ)) (by simp)
  exact ⟨⟨θ, hθ⟩, h₀, fun x ↦ congrFun hθg x⟩

/-- The **angle lift** of a `C^n` map `g` from a simply connected manifold to `AddCircle T`,
relative to a base point `x₀`: the unique `C^n` real function `θ` with `θ x₀ = 0` and
`[θ x] = g x - g x₀` for every `x` (`ContMDiffMap.eq_addCircleLift_iff`). -/
noncomputable def addCircleLift (g : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯) (x₀ : M) : C^n⟮I, M; 𝓘(ℝ), ℝ⟯ :=
  (g.exists_addCircleLift x₀).choose

variable (g : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯) (x₀ : M)

/-- The angle lift vanishes at its base point. -/
@[simp]
theorem addCircleLift_apply_self : g.addCircleLift x₀ x₀ = 0 :=
  (g.exists_addCircleLift x₀).choose_spec.1

/-- The angle lift relative to `x₀` represents `g - g x₀`. -/
@[simp]
theorem coe_addCircleLift_apply (x : M) :
    (g.addCircleLift x₀ x : AddCircle T) = g x - g x₀ :=
  (g.exists_addCircleLift x₀).choose_spec.2 x

/-- **Characterization of the angle lift.** A `C^n` real function is the angle lift of `g`
relative to `x₀` exactly when it vanishes at `x₀` and represents `g - g x₀`. -/
theorem eq_addCircleLift_iff {θ : C^n⟮I, M; 𝓘(ℝ), ℝ⟯} :
    θ = g.addCircleLift x₀ ↔ θ x₀ = 0 ∧ ∀ x, (θ x : AddCircle T) = g x - g x₀ := by
  refine ⟨?_, fun ⟨h₀, h⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨addCircleLift_apply_self g x₀, coe_addCircleLift_apply g x₀⟩
  -- Continuous lifts through a covering map agreeing at one point of a connected space agree.
  refine ContMDiffMap.ext fun x ↦ congrFun ((AddCircle.isCoveringMap_coe T).eq_of_comp_eq
    θ.contMDiff.continuous (g.addCircleLift x₀).contMDiff.continuous (funext fun y ↦ ?_) x₀ ?_) x
  · simp [h]
  · simp [h₀]

variable {g x₀} {K : Set M}

/-- **Angle lifts of maps vanishing near a set.** If `g` vanishes on a neighbourhood of a
preconnected set `K` containing the base point `x₀`, then so does its angle lift relative to
`x₀`. -/
theorem addCircleLift_eventually_eq_zero (hK : IsPreconnected K) (hx₀ : x₀ ∈ K)
    (hg : ∀ᶠ x in 𝓝ˢ K, g x = 0) : ∀ᶠ x in 𝓝ˢ K, g.addCircleLift x₀ x = 0 := by
  have hg₀ : g x₀ = 0 := hg.self_of_nhdsSet x₀ hx₀
  have hθ := (g.addCircleLift x₀).contMDiff.continuous
  -- On `K` the angle lift and `0` lift the same map, so they agree.
  have hK₀ : EqOn (g.addCircleLift x₀) 0 K :=
    (AddCircle.isCoveringMap_coe T).eqOn_of_comp_eqOn hK hθ.continuousOn continuousOn_const
      (fun x hx ↦ by simp [hg₀, hg.self_of_nhdsSet x hx]) hx₀ (by simp)
  -- Near `K`, the angle lift is a multiple of `T` of absolute value less than `T`.
  have hsmall : ∀ᶠ x in 𝓝ˢ K, |g.addCircleLift x₀ x| < T :=
    ((isOpen_lt (continuous_abs.comp hθ) continuous_const).mem_nhdsSet).2 fun x hx ↦ by
      simp [hK₀ hx, (Fact.out : 0 < T)]
  filter_upwards [hg, hsmall] with x hx hxT
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff T).1 (by simp [hg₀, hx] :
    (g.addCircleLift x₀ x : AddCircle T) = 0)
  rw [← hm, zsmul_eq_mul, abs_mul, abs_of_pos (Fact.out : 0 < T),
    mul_lt_iff_lt_one_left (Fact.out : 0 < T)] at hxT
  have hm₀ : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hxT)
  rw [← hm, hm₀, zero_smul]

end ContMDiffMap
