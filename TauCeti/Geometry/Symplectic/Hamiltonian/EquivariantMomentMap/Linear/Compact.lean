/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Linear
import TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import TauCeti.Geometry.Symplectic.Invariants
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Geometry.Lie.FundamentalVectorField.Linear.Exponential

/-!
# Quadratic moment maps of compact groups are open onto their image at the origin

Let a compact Lie group `G` act linearly on a symplectic vector space `(V, ω)`, preserving `ω`. The
moment map of this action is the quadratic map `μ(v)(ξ) = ½ ω(ξ_V v, v)`
(`TauCeti.SymplecticForm.linearActionMomentMap`). Its zero level is a cone, in general not reduced
to the origin, so a small value of `μ` can be attained at large vectors. This file shows that it is
also attained at small ones: `μ(v) = μ(w)` for some `w` with `‖w‖² ≤ C ‖μ(v)‖`.

## Main result

* `TauCeti.SymplecticForm.exists_forall_exists_linearActionMomentMap_eq_norm_sq_le`.

## Proof

Choose a compatible complex structure `J` commuting with `G`, and a point `w` of the level of `v` at
which `ω(w, J w)`, the square of a norm, is smallest. If the level were regular at `w`, the Lagrange
multiplier would give `ξ ∈ 𝔤` with `ξ_V w = J w`; in general `w` is a limit of points with this
property, the minima of the penalized functions `x ↦ ω(x, J x) + n ‖μ(x) - μ(v)‖²`.

It remains to bound `μ` below on the unit vectors `w` with `ξ_V w = J w` for some `ξ`. For such `w`
the curve `t ↦ exp (t ξ) w` is the rotation `cos t w + sin t J w`, so `(exp (t ξ), e^{-it})`
stabilizes `w` in `G × S¹`, where `S¹` rotates by `J`. Near a unit vector `u`, stabilizers are
conjugate to subgroups of the stabilizer of `u`, by the slice theorem. So if there are such `w`
arbitrarily near `u`, then `η_V u = J u` for some `η ∈ 𝔤`, and `μ(u)(η) = ½ ω(J u, u) < 0`. Hence
`μ(u) ≠ 0`, and the bound follows by compactness of the sphere.

## References

* R. Sjamaar, *Convexity properties of the moment mapping re-examined*, Adv. Math. 138 (1998),
  46–91.
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Non-abelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259 (arXiv:dg-ga/9603015).
-/

public section

noncomputable section

open Filter Set Topology
open scoped Manifold

namespace TauCeti

open Lie

namespace SymplecticForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] finrank_real_complex_fact'

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (⊤ : ℕ∞) G]
  [CompactSpace G] [T2Space G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContMDiffSMul I 𝓘(ℝ, V) (⊤ : ℕ∞) G V]
  {ω : SymplecticForm V}

attribute [local instance] contMDiffSMulOneOfInfty

/-- The action of `G × S¹` on `V` in which `e^{it}` rotates by `cos t + sin t J`, for a complex
structure `J` commuting with `G`. -/
@[instance_reducible]
private def prodCircleAction (J : AlmostComplexStructure V)
    (hJ : ∀ (g : G) v, J (g • v) = g • J v) : MulAction (G × Circle) V where
  smul p v := (p.2 : ℂ).re • p.1 • v + (p.2 : ℂ).im • J (p.1 • v)
  one_smul v := by
    change ((1 : Circle) : ℂ).re • (1 : G) • v + ((1 : Circle) : ℂ).im • J ((1 : G) • v) = v
    simp
  mul_smul p q v := by
    change ((p.2 * q.2 : Circle) : ℂ).re • (p.1 * q.1) • v +
        ((p.2 * q.2 : Circle) : ℂ).im • J ((p.1 * q.1) • v) =
      (p.2 : ℂ).re • p.1 • ((q.2 : ℂ).re • q.1 • v + (q.2 : ℂ).im • J (q.1 • v)) +
        (p.2 : ℂ).im • J (p.1 • ((q.2 : ℂ).re • q.1 • v + (q.2 : ℂ).im • J (q.1 • v)))
    simp only [Circle.coe_mul, Complex.mul_re, Complex.mul_im, mul_smul, smul_add, hJ,
      J.apply_add, J.apply_smul, J.apply_apply, smul_comm p.1 (_ : ℝ), smul_neg]
    generalize p.1 • q.1 • v = a, p.1 • q.1 • J v = b
    module

omit [I.Boundaryless] [CompactSpace G] [T2Space G] [LieGroup I (⊤ : ℕ∞) G]
  [FiniteDimensional ℝ E] in
/-- The action of `G × S¹` is smooth. -/
private theorem contMDiffSMul_prodCircleAction {J : AlmostComplexStructure V}
    (hJ : ∀ (g : G) v, J (g • v) = g • J v) :
    letI := prodCircleAction J hJ
    ContMDiffSMul (I.prod (𝓡 1)) 𝓘(ℝ, V) (⊤ : ℕ∞) (G × Circle) V := by
  let _ := prodCircleAction J hJ
  refine ⟨?_⟩
  have h1 : ContMDiff ((I.prod (𝓡 1)).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) (⊤ : ℕ∞)
      fun p : (G × Circle) × V ↦ p.1.1 • p.2 :=
    (contMDiff_smul (I := I) (I' := 𝓘(ℝ, V)) (n := (⊤ : ℕ∞))).comp
      ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)
  have h2 : ContMDiff ((I.prod (𝓡 1)).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℂ) (⊤ : ℕ∞)
      fun p : (G × Circle) × V ↦ (p.1.2 : ℂ) :=
    contMDiff_coe_sphere.comp (contMDiff_snd.comp contMDiff_fst)
  have h3 := (LinearMap.toContinuousLinearMap J.toLinearMap).contMDiff.comp h1
  exact ((Complex.reCLM.contMDiff.comp h2).smul h1).add
    ((Complex.imCLM.contMDiff.comp h2).smul h3)

omit [CompactSpace G] in
/-- If `ξ_V w = J w`, then `exp (t ξ)` rotates `w` by the angle `t`. -/
private theorem mulInvariantExp_smul_smul_eq_of_eq {J : AlmostComplexStructure V}
    (hJ : ∀ (g : G) v, J (g • v) = g • J v) {ξ : GroupLieAlgebra I G} {w : V}
    (hw : fundamentalLinearMap I G V ξ w = J w) (t : ℝ) :
    mulInvariantExp (I := I) (t • ξ) • w = Real.cos t • w + Real.sin t • J w := by
  have hJc (v : V) : fundamentalLinearMap I G V ξ (J v) = J (fundamentalLinearMap I G V ξ v) :=
    ((LinearMap.toContinuousLinearMap J.toLinearMap).map_fundamentalLinearMap hJ ξ v).symm
  let A : V →L[ℝ] V := LinearMap.toContinuousLinearMap (fundamentalLinearMap I G V ξ)
  have hg (s : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.cos s • w + Real.sin s • J w)
      (A (Real.cos s • w + Real.sin s • J w)) s := by
    convert ((Real.hasDerivAt_cos s).smul_const w).add
      ((Real.hasDerivAt_sin s).smul_const (J w)) using 1
    simp [A, hw, hJc, add_comm]
  exact congrFun (ODE_solution_unique_univ (v := fun _ ↦ A) (s := fun _ ↦ univ) (K := ‖A‖₊)
    (t₀ := 0) (fun _ ↦ A.lipschitzWith.lipschitzOnWith)
    (fun s ↦ ⟨hasDerivAt_mulInvariantExp_smul_smul ξ w s, mem_univ _⟩)
    (fun s ↦ ⟨hg s, mem_univ _⟩) (by simp)) t

open _root_.MulAction in
/-- If `u ≠ 0` lies on the zero level, then no `w` near `u` satisfies `ξ_V w = J w`. -/
private theorem eventually_forall_fundamentalLinearMap_ne {J : AlmostComplexStructure V}
    (hωJ : ω.Tames J) (hJ : ∀ (g : G) v, J (g • v) = g • J v) {u : V} (hu : u ≠ 0)
    (hμ : linearActionMomentMap I G ω u = 0) :
    ∀ᶠ w in 𝓝 u, ∀ ξ : GroupLieAlgebra I G, fundamentalLinearMap I G V ξ w ≠ J w := by
  let _ := prodCircleAction J hJ
  have hsmul (p : G × Circle) (v : V) :
      p • v = (p.2 : ℂ).re • p.1 • v + (p.2 : ℂ).im • J (p.1 • v) := rfl
  have hexp {ξ : GroupLieAlgebra I G} {w : V} (hw : fundamentalLinearMap I G V ξ w = J w) (t : ℝ) :
      (mulInvariantExp (I := I) (t • ξ), Circle.exp (-t)) ∈ stabilizer (G × Circle) w := by
    rw [mem_stabilizer_iff, hsmul, mulInvariantExp_smul_smul_eq_of_eq hJ hw]
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg, J.apply_add, J.apply_smul, J.apply_apply]
    have h : (Real.cos t ^ 2 + Real.sin t ^ 2) • w = w := by rw [Real.cos_sq_add_sin_sq, one_smul]
    conv_rhs => rw [← h]
    module
  have := contMDiffSMul_prodCircleAction (I := I) hJ
  have := ContMDiffSMul.continuousSMul (I := I.prod (𝓡 1)) (I' := 𝓘(ℝ, V)) (G := G × Circle)
    (M := V) (⊤ : ℕ∞)
  have := properSMul_of_compactSpace (G × Circle) V
  filter_upwards [ProperSMul.eventually_exists_stabilizer_smul_le (I.prod (𝓡 1)) 𝓘(ℝ, V)
    (G := G × Circle) u] with w ⟨⟨g, z⟩, hg⟩ ξ hw
  -- The conjugate `η = Ad_g ξ` acts on `u` in the same way as `ξ` on `w`.
  set η := adjointContinuousLinearEquiv (I := I) g ξ
  have hη (t : ℝ) : mulInvariantExp (I := I) (t • η) • u = Real.cos t • u + Real.sin t • J u := by
    have hmem : (g, z) * (mulInvariantExp (I := I) (t • ξ), Circle.exp (-t)) * (g, z)⁻¹ ∈
        stabilizer (G × Circle) u := by
      refine hg ?_
      rw [stabilizer_smul_eq_stabilizer_map_conj]
      exact ⟨_, hexp hw t, rfl⟩
    have hconj := conj_mulInvariantExp_eq_adjointContinuousLinearEquiv (I := I) g (t • ξ)
    rw [Prod.inv_mk, Prod.mk_mul_mk, Prod.mk_mul_mk, hconj, map_smul, mul_inv_cancel_comm,
      mem_stabilizer_iff, hsmul] at hmem
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg] at hmem
    -- Undo the rotation by `-t`.
    generalize mulInvariantExp (I := I) (t • η) • u = x at hmem ⊢
    have h : (Real.cos t ^ 2 + Real.sin t ^ 2) • x = x := by rw [Real.cos_sq_add_sin_sq, one_smul]
    rw [← hmem, J.apply_add, J.apply_smul, J.apply_smul, J.apply_apply]
    conv_lhs => rw [← h]
    module
  have hηu : fundamentalLinearMap I G V η u = J u := by
    have h1 := hasDerivAt_mulInvariantExp_smul_smul (I := I) η u 0
    have h2 := ((Real.hasDerivAt_cos 0).smul_const u).add
      ((Real.hasDerivAt_sin 0).smul_const (J u))
    simpa using h1.unique (h2.congr_of_eventuallyEq (.of_forall hη))
  -- So `μ(u)(η) = ½ ω(J u, u)`, which is negative.
  have h := DFunLike.congr_fun hμ η
  rw [linearActionMomentMap_apply, hηu, LinearMap.zero_apply] at h
  linarith [hωJ u hu, ω.neg_eq (J u) u]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I (⊤ : ℕ∞) G] [CompactSpace G]
  [T2Space G] in
/-- Each component of the quadratic moment map has the expected derivative. -/
private theorem hasFDerivAt_linearActionMomentMap
    (hω : ∀ (g : G) (u w : V), ω (g • u) (g • w) = ω u w) (ξ : GroupLieAlgebra I G) (w : V) :
    HasFDerivAt (fun v ↦ linearActionMomentMap I G ω v ξ)
      (ω.toBilinForm.toContinuousBilinearMap (fundamentalLinearMap I G V ξ w)) w := by
  have hd : DifferentiableAt ℝ (fun v ↦ linearActionMomentMap I G ω v ξ) w := by
    simpa using (((contDiff_linearActionMomentMap_comp ω
      (ContinuousLinearMap.toSpanSingleton ℝ ξ)).differentiable (by simp)) w).clm_apply
        (differentiableAt_const (1 : ℝ))
  convert hd.hasFDerivAt using 1
  ext x
  rw [fderiv_linearActionMomentMap_apply ω hω, LinearMap.toContinuousBilinearMap_apply]

/-- On the vectors `w` with `ξ_V w = J w` for some `ξ`, the moment map bounds `‖w‖²`. -/
private theorem exists_pos_forall_mul_norm_sq_le_of_fundamentalLinearMap_eq
    {J : AlmostComplexStructure V} (hωJ : ω.Tames J) (hJ : ∀ (g : G) v, J (g • v) = g • J v)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) :
    ∃ c > (0 : ℝ), ∀ (w : V) (ξ : GroupLieAlgebra I G), fundamentalLinearMap I G V ξ w = J w →
      c * ‖w‖ ^ 2 ≤ ‖fun i ↦ linearActionMomentMap I G ω w (b i)‖ := by
  have hcont : Continuous fun w : V ↦ fun i ↦ linearActionMomentMap I G ω w (b i) :=
    continuous_pi fun i ↦ continuous_linearActionMomentMap_apply ω (b i)
  -- On the unit sphere, by compactness it is enough to bound the moment map below near each point.
  obtain ⟨c, hc, h⟩ : ∃ c > (0 : ℝ), ∀ w ∈ Metric.sphere (0 : V) 1, ∀ ξ : GroupLieAlgebra I G,
      fundamentalLinearMap I G V ξ w = J w →
        c ≤ ‖fun i ↦ linearActionMomentMap I G ω w (b i)‖ := by
    refine (isCompact_sphere (0 : V) 1).induction_on (p := fun s ↦ ∃ c > (0 : ℝ), ∀ w ∈ s,
      ∀ ξ : GroupLieAlgebra I G, fundamentalLinearMap I G V ξ w = J w →
        c ≤ ‖fun i ↦ linearActionMomentMap I G ω w (b i)‖)
      ⟨1, one_pos, by simp⟩ (fun s t hst ⟨c, hc, h⟩ ↦ ⟨c, hc, fun w hw ↦ h w (hst hw)⟩)
      (fun s t ⟨c, hc, h⟩ ⟨c', hc', h'⟩ ↦ ⟨min c c', lt_min hc hc', ?_⟩) fun u hu ↦ ?_
    · rintro w (hw | hw) ξ hξ
      exacts [(min_le_left _ _).trans (h w hw ξ hξ), (min_le_right _ _).trans (h' w hw ξ hξ)]
    have hu0 : u ≠ 0 := ne_zero_of_mem_unit_sphere ⟨u, hu⟩
    by_cases hμ : linearActionMomentMap I G ω u = 0
    · exact ⟨_, mem_nhdsWithin_of_mem_nhds
        (eventually_forall_fundamentalLinearMap_ne hωJ hJ hu0 hμ),
        1, one_pos, fun w hw ξ hξ ↦ (hw ξ hξ).elim⟩
    · have hpos : 0 < ‖fun i ↦ linearActionMomentMap I G ω u (b i)‖ := by
        refine norm_pos_iff.2 fun h ↦ hμ (b.ext fun i ↦ ?_)
        exact congrFun h i
      exact ⟨_, mem_nhdsWithin_of_mem_nhds
        (hcont.norm.continuousAt.eventually_const_le
          (half_lt_self hpos)), _, half_pos hpos, fun w hw _ _ ↦ hw⟩
  refine ⟨c, hc, fun w ξ hξ ↦ ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hw' := norm_pos_iff.2 hw
  have h1 := h (‖w‖⁻¹ • w) (by simp [norm_smul, hw'.ne']) ξ (by simp [hξ])
  have h2 : (fun i ↦ linearActionMomentMap I G ω (‖w‖⁻¹ • w) (b i)) =
      ‖w‖⁻¹ ^ 2 • fun i ↦ linearActionMomentMap I G ω w (b i) := by
    funext i
    rw [linearActionMomentMap_real_smul]
    rfl
  rw [h2, norm_smul, norm_pow, norm_inv, norm_norm,
    inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
  exact h1

omit [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I (⊤ : ℕ∞) G] [CompactSpace G]
  [T2Space G] in
/-- A minimum of `v ↦ ω(v, J v) + n Σᵢ (μ(v)(bᵢ) - cᵢ)²` satisfies `ξ_V w = J w` for some `ξ`. -/
private theorem exists_fundamentalLinearMap_eq_of_isLocalMin {J : AlmostComplexStructure V}
    (hωJ : ω.Compatible J) (hω : ∀ (g : G) (u w : V), ω (g • u) (g • w) = ω u w)
    {ι : Type*} [Fintype ι] (b : ι → GroupLieAlgebra I G) (c : ι → ℝ) (n : ℝ) {w : V}
    (hw : IsLocalMin (fun v ↦ ω v (J v) +
      n * ∑ i, (linearActionMomentMap I G ω v (b i) - c i) ^ 2) w) :
    ∃ ξ : GroupLieAlgebra I G, fundamentalLinearMap I G V ξ w = J w := by
  let B := ω.toBilinForm.toContinuousBilinearMap
  let Jc := LinearMap.toContinuousLinearMap J.toLinearMap
  have hμ (i : ι) := hasFDerivAt_linearActionMomentMap hω (b i) w
  have hq := (B.hasFDerivAt (x := w)).clm_apply (Jc.hasFDerivAt (x := w))
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    ((hμ i).sub_const (c i)).pow 2).const_mul n
  have h0 := hw.hasFDerivAt_eq_zero (hq.add hsum)
  refine ⟨n • ∑ i, (linearActionMomentMap I G ω w (b i) - c i) • b i, ?_⟩
  refine sub_eq_zero.1 (ω.nondegenerate.1 _ fun x ↦ ?_)
  have hx := DFunLike.congr_fun h0 x
  have hJx : ω w (J x) = -ω (J w) x := by
    rw [← hωJ.invariant_apply w (J x), J.apply_apply]
    exact map_neg (ω.toBilinForm (J w)) x
  have hxJ : ω x (J w) = -ω (J w) x := (ω.neg_eq (J w) x).symm
  simp [B, Jc] at hx ⊢
  simp only [mul_assoc, ← Finset.mul_sum] at hx
  simp only at hJx hxJ
  linarith

omit [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I (⊤ : ℕ∞) G] [CompactSpace G]
  [T2Space G] in
/-- For `n ≥ 0`, the function `x ↦ ω(x, J x) + n Σᵢ (μ(x)(bᵢ) - μ(v)(bᵢ))²` has a minimum `w`, at
which both terms are at most `ω(v, J v)`, its value at `v`, and `ξ_V w = J w` for some `ξ`. -/
private theorem exists_fundamentalLinearMap_eq_and_le {J : AlmostComplexStructure V}
    (hωJ : ω.Compatible J) (hω : ∀ (g : G) (u w : V), ω (g • u) (g • w) = ω u w)
    {ι : Type*} [Fintype ι] (b : ι → GroupLieAlgebra I G) {a : ℝ} (ha : 0 < a)
    (hab : ∀ v, a * ‖v‖ ^ 2 ≤ ω v (J v)) (v : V) {n : ℝ} (hn : 0 ≤ n) :
    ∃ w : V, (∃ ξ : GroupLieAlgebra I G, fundamentalLinearMap I G V ξ w = J w) ∧
      a * ‖w‖ ^ 2 ≤ ω v (J v) ∧
      n * ∑ i, (linearActionMomentMap I G ω w (b i) - linearActionMomentMap I G ω v (b i)) ^ 2 ≤
        ω v (J v) := by
  let N (x : V) : ℝ := ∑ i, (linearActionMomentMap I G ω x (b i) -
    linearActionMomentMap I G ω v (b i)) ^ 2
  have hci := fun ξ ↦ continuous_linearActionMomentMap_apply (I := I) (G := G) ω ξ
  have hN : Continuous N := by fun_prop
  have hN0 (x : V) : 0 ≤ N x := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hq : Continuous fun x : V ↦ ω x (J x) := by
    simpa using (ω.toBilinForm.toContinuousBilinearMap.continuous.clm_apply
      (LinearMap.toContinuousLinearMap J.toLinearMap).continuous)
  obtain ⟨w, hw⟩ := (hq.add (continuous_const.mul hN)).exists_forall_le (X := V)
    (f := fun x ↦ ω x (J x) + n * N x) <| tendsto_atTop_mono
      (fun x ↦ (hab x).trans (le_add_of_nonneg_right (mul_nonneg hn (hN0 x))))
      (((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop).const_mul_atTop ha)
  have hv := hw v
  have hNv : N v = 0 := by simp [N]
  simp only [hNv, mul_zero, add_zero] at hv
  have h1 := hab w
  have h2 := mul_nonneg hn (hN0 w)
  have h3 : 0 ≤ a * ‖w‖ ^ 2 := by positivity
  exact ⟨w, exists_fundamentalLinearMap_eq_of_isLocalMin hωJ hω b _ n (.of_forall hw),
    by linarith, by linarith⟩

variable (I G) in
/-- **Values of a quadratic moment map are attained at vectors of controlled size.** Let a compact
Lie group `G` act linearly on a symplectic vector space `(V, ω)`, preserving `ω`, and let `μ` be
its quadratic moment map, `μ(v)(ξ) = ½ ω(ξ_V v, v)`. There is a constant `C` such that every value
`μ(v)` is also the value of `μ` at some `w` with `‖w‖² ≤ C ‖μ(v)‖`, the norm of a covector being
that of its coordinates in a basis `b` of `𝔤`.

So `μ` is open onto its image at the origin, although its zero level is in general not `{0}`. The
image itself need not be convex in `𝔤*`.

For an invariant compatible complex structure `J`, the vector `w` is a point of smallest norm
`ω(w, J w)` in the level of `v`, obtained as a limit of minima of penalized functions. At these
minima `ξ_V w = J w` for some `ξ ∈ 𝔤`, and on the vectors with this property `μ` bounds `‖w‖²` by
homogeneity, compactness of the sphere, and the slice theorem for `G × S¹`. -/
theorem exists_forall_exists_linearActionMomentMap_eq_norm_sq_le
    (hω : ∀ (g : G) (u w : V), ω (g • u) (g • w) = ω u w)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) :
    ∃ C > (0 : ℝ), ∀ v : V, ∃ w : V, linearActionMomentMap I G ω w = linearActionMomentMap I G ω v ∧
      ‖w‖ ^ 2 ≤ C * ‖fun i ↦ linearActionMomentMap I G ω v (b i)‖ := by
  have := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, V)) (G := G) (M := V) (⊤ : ℕ∞)
  have hπ : Continuous (Representation.ofDistribMulAction ℝ G V).toContRepresentation :=
    continuous_clm_apply.2 fun v ↦ by
      simp only [Representation.toContRepresentation_apply,
        Representation.ofDistribMulAction_apply_apply]
      fun_prop
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I (⊤ : ℕ∞)
  obtain ⟨J, hωJ, hπJ⟩ := ω.exists_compatible_forall_isComplexLinearMap _ hπ
    (by simpa using hω)
  have hJ (g : G) (v : V) : J (g • v) = g • J v := by
    simpa using ((isComplexLinearMap_iff_apply J J _).1 (hπJ g) v).symm
  obtain ⟨c, hc, hcle⟩ := exists_pos_forall_mul_norm_sq_le_of_fundamentalLinearMap_eq (I := I)
    hωJ.tames hJ b
  obtain ⟨a, ha, _, _, hab⟩ := ω.exists_pos_forall_mul_norm_sq_le_associatedBilinForm
    (X := Unit) (J := fun _ ↦ J) isCompact_univ continuousOn_const fun _ _ ↦ hωJ.tames
  have hale (v : V) : a * ‖v‖ ^ 2 ≤ ω v (J v) := (hab () (mem_univ _) v).1
  refine ⟨c⁻¹, inv_pos.2 hc, fun v ↦ ?_⟩
  let N (x : V) : ℝ := ∑ i, (linearActionMomentMap I G ω x (b i) -
    linearActionMomentMap I G ω v (b i)) ^ 2
  have hci := fun ξ ↦ continuous_linearActionMomentMap_apply (I := I) (G := G) ω ξ
  have hN : Continuous N := by fun_prop
  -- For each `n`, minimise the penalized function; the minimum is a critical point.
  choose w hwJ hwa hwN using fun n : ℕ ↦
    exists_fundamentalLinearMap_eq_and_le hωJ hω b ha hale v n.cast_nonneg
  -- The minima are bounded, so a subsequence converges.
  obtain ⟨x, -, φ, hφ, hx⟩ := (isCompact_closedBall (0 : V)
    (√(ω v (J v) / a))).tendsto_subseq (x := w) fun n ↦ by
      rw [mem_closedBall_zero_iff]
      exact Real.le_sqrt_of_sq_le ((le_div_iff₀' ha).2 (hwa n))
  have hNx : N x = 0 := by
    have h1 := (hN.tendsto x).comp hx
    refine tendsto_nhds_unique h1 (squeeze_zero'
      (.of_forall fun n ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) ?_
      ((tendsto_const_div_atTop_nhds_zero_nat (ω v (J v))).comp hφ.tendsto_atTop))
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < φ n := by exact_mod_cast hn.trans_le (hφ.id_le n)
    exact (le_div_iff₀' this).2 (hwN _)
  have hμx : linearActionMomentMap I G ω x = linearActionMomentMap I G ω v := b.ext fun i ↦ by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1 hNx i (Finset.mem_univ i)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  refine ⟨x, hμx, (le_inv_mul_iff₀ hc).2 ?_⟩
  simp only [← hμx]
  exact le_of_tendsto_of_tendsto'
    ((continuous_const.mul (continuous_norm.pow 2)).tendsto x |>.comp hx)
    (((continuous_pi fun i ↦ hci (b i)).norm.tendsto x).comp hx) fun n ↦
      (hwJ _).elim (hcle _)

end SymplecticForm

end TauCeti
