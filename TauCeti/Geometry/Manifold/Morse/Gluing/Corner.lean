/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Gluing.Corner
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Passage
public import TauCeti.Geometry.Manifold.Morse.Stable.Gluing
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Gluing a twice-broken Morse trajectory through two Morse boxes

Let `f` be a Morse function on a compact boundaryless manifold `M` and `X` a Morse–Smale
pseudo-gradient adapted to `f`. Near a trajectory from `p` to `q₃` broken twice, at critical
points `q₁` and `q₂` with `ind p = ind q₁ + 1 = ind q₂ + 2`, the compactified space of trajectories
from `p` to `q₃` is expected to have a corner, with one gluing parameter at each break. This file
instantiates the model of that corner in two split hyperbolic boxes
(`TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`) for the flow of `X`, in Morse
charts `φ₁` at `q₁` and `φ₂` at `q₂` in which `X` is linear
(`IsMorseSmale.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`).

The model needs four inputs, which the Morse–Smale condition supplies.

* **The entrance trace of `W^u(p)` in the first box**, a Lipschitz graph `y ↦ (g y, y)` in the
  entrance face, from the level cut `W^u(p) ∩ {f = f y₁}`, transverse to the stable plane of `q₁`
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_unstableSet_level_param`).
* **A family `σ` of exit directions from the first box**, on the sphere of radius `ε` of its
  expanding factor, whose image under the flow `Ψ` from the first box to the second is transverse to
  the stable plane of `q₂`. The level cut of `W^u(q₁)` through the entrance point `y₃` into the
  second box is transverse to that plane. Flowed back to the unstable plane of `q₁` and pushed
  radially to the sphere, it gives `σ`. The radial direction is the direction of the flow, which
  `Ψ` carries into the stable plane of `q₂`, so `Ψ` carries the directions of `σ` onto the
  expanding factor of `φ₂` as the level cut does. The same transversality shows that `σ` reaches
  every point of the sphere near the exit direction of `y₂`, by the inverse function theorem
  applied to `(z, t) ↦ eᵗ σ z`.
* **Injectivity of the reading in the second box**: two points of the first box near the broken exit
  point, on the sphere, whose images under `Ψ` lie on one model orbit of the second box, lie on one
  orbit of `X` at a short time apart, hence on one model orbit of the first box, which meets the
  sphere once.
* **The exit trace of `W^s(q₃)` in the second box**, from the level cut `W^s(q₃) ∩ {f = f y₄}`,
  a family of discs with a parameter in `ℝᵐ` when `ind q₂ = ind q₃ + m + 1`.

The faces of a box of a Morse chart are cubes for the sup norms of its split coordinates, and a
strictly differentiable family of exit directions cannot pass through a corner of a cube with
injective derivative. So the first box is read with Euclidean norms on the two factors, in which its
exit face is a round sphere; the model flow and the gluing are the same, and a Euclidean box of
radius `ε` lies in the sup-norm box of the same radius.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `contDiffAt_splitCoord_flow`: a time map of the flow, read between the split coordinates of two
  Morse charts, is smooth.
* `IsMorseSmale.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`: the corner chart of
  glued trajectories at a twice-broken trajectory, in the split coordinates of the two boxes.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (gluing of broken trajectories, using a pseudo-gradient that is linear near the
  critical points).
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Appendix A (the compactified trajectory spaces are manifolds with
  corners).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 5 (Theorem 5.2.1).
-/

public section

open Filter Metric Set Topology
open scoped Manifold ContDiff NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- Reading split coordinates with Euclidean norms on the two factors as split coordinates with sup
norms. The underlying vectors do not change. -/
private noncomputable def toSup (ιₛ ιᵤ : Type*) :
    WithLp 2 (EuclideanSpace ℝ ιₛ × EuclideanSpace ℝ ιᵤ) ≃L[ℝ] WithLp 2 ((ιₛ → ℝ) × (ιᵤ → ℝ)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).trans
    (((EuclideanSpace.equiv ιₛ ℝ).prodCongr (EuclideanSpace.equiv ιᵤ ℝ)).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm)

private theorem toSup_toLp {ιₛ ιᵤ : Type*} (u : EuclideanSpace ℝ ιₛ)
    (v : EuclideanSpace ℝ ιᵤ) :
    toSup ιₛ ιᵤ (WithLp.toLp 2 (u, v)) = WithLp.toLp 2 (WithLp.ofLp u, WithLp.ofLp v) :=
  (rfl)

private theorem snd_toSup {ιₛ ιᵤ : Type*}
    (a : WithLp 2 (EuclideanSpace ℝ ιₛ × EuclideanSpace ℝ ιᵤ)) :
    (toSup ιₛ ιᵤ a).snd = WithLp.ofLp a.snd :=
  (rfl)

private theorem toSup_toLp_zero {ιₛ ιᵤ : Type*}
    {a : WithLp 2 ((ιₛ → ℝ) × (ιᵤ → ℝ))} (ha : a.fst = 0) :
    toSup ιₛ ιᵤ (WithLp.toLp 2 (0, WithLp.toLp 2 a.snd)) = a := by
  rw [toSup_toLp]
  exact WithLp.ofLp_injective 2 (Prod.ext (by simp [ha]) (by simp))

private theorem toSup_symm_apply {ιₛ ιᵤ : Type*}
    (a : WithLp 2 ((ιₛ → ℝ) × (ιᵤ → ℝ))) :
    (toSup ιₛ ιᵤ).symm a = WithLp.toLp 2 (WithLp.toLp 2 a.fst, WithLp.toLp 2 a.snd) :=
  (rfl)

/-- The sup norm of a vector is at most its Euclidean norm. -/
private theorem norm_le_norm_toLp {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    ‖u‖ ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι)‖ := by
  simpa using PiLp.dist_ofLp_le (WithLp.toLp 2 u : EuclideanSpace ℝ ι) 0

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

/-- The time-`t` map of the flow, read from the split coordinates of one Morse chart to those of
another, is smooth at the coordinates of every point of the first chart sent into the second. -/
theorem contDiffAt_splitCoord_flow {x x' : M} (φ : MorseChart E f x) (φ' : MorseChart E f x')
    {t : ℝ} {m : M} (hm : m ∈ φ.toChart.source) (htm : hX.flow t m ∈ φ'.toChart.source) :
    ContDiffAt ℝ ∞ (fun a ↦ φ'.splitCoord (φ'.coord (φ'.toChart
      (hX.flow t (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm a)))))))
      (φ.splitCoord (φ.coord (φ.toChart m))) := by
  have h := ((contMDiffAt_iff_of_mem_maximalAtlas φ.mem_maximalAtlas φ'.mem_maximalAtlas hm
    htm).1 ((hX.contMDiff_flow_apply t).contMDiffAt)).2.contDiffAt (by simp)
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp] at h
  have h' : ContDiffAt ℝ ∞ (φ'.toChart ∘ hX.flow t ∘ φ.toChart.symm)
      (φ.splitCoordL.symm (φ.splitCoord (φ.coord (φ.toChart m)))) := by
    simpa using h
  refine ((φ'.splitCoordL.contDiff.contDiffAt).comp _
    (h'.comp _ φ.splitCoordL.symm.contDiff.contDiffAt)).congr_of_eventuallyEq
    (Eventually.of_forall fun a ↦ ?_)
  simp

/-- For a time `|s| ≤ log 2`, the split hyperbolic flow keeps a point of the box of radius `ε` in
the box of radius `2 ε`. -/
private theorem norm_splitQuadraticFlow_le_two_mul {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ]
    [NormedSpace ℝ Eₛ] [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ] {ε : ℝ}
    {a : WithLp 2 (Eₛ × Eᵤ)} (ha₁ : ‖a.fst‖ ≤ ε) (ha₂ : ‖a.snd‖ ≤ ε) {s : ℝ}
    (hs : |s| ≤ Real.log 2) :
    ‖(splitQuadraticFlow s a).fst‖ ≤ 2 * ε ∧ ‖(splitQuadraticFlow s a).snd‖ ≤ 2 * ε := by
  have h2 : ∀ u, |u| ≤ Real.log 2 → Real.exp u ≤ 2 := fun u hu ↦
    (Real.exp_le_exp.2 ((le_abs_self u).trans hu)).trans_eq (Real.exp_log two_pos)
  rw [norm_fst_splitQuadraticFlow, norm_snd_splitQuadraticFlow]
  constructor
  · nlinarith [h2 (-s) (by rwa [abs_neg]), Real.exp_pos (-s), norm_nonneg a.fst]
  · nlinarith [h2 s hs, Real.exp_pos s, norm_nonneg a.snd]

/-- **Near a Morse box the flow is the model flow for short times.** If `X` is linear in the Morse
chart `φ`, whose cube of radius `2 ε` lies in the chart, then from a point of the box of radius `ε`
the flow of `X` for a time `|s| ≤ log 2` is the split hyperbolic flow. -/
private theorem flow_toChart_symm_splitCoord_symm_of_abs_le {x : M} (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target)
    {a : WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ))}
    (ha₁ : ‖a.fst‖ ≤ ε) (ha₂ : ‖a.snd‖ ≤ ε) {s : ℝ} (hs : |s| ≤ Real.log 2) :
    hX.flow s (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm a))) =
      φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (splitQuadraticFlow s a))) :=
  hX.flow_toChart_symm_splitCoord_symm φ hφ hε₂ fun s' hs' ↦
    norm_splitQuadraticFlow_le_two_mul ha₁ ha₂ <| by
      simpa using (Set.abs_sub_left_of_mem_uIcc hs').trans (by simpa using hs)

/-- **A radially transverse family covers the sphere.** Let `σ` take values on the sphere of radius
`ε ≠ 0` near `0`, through `σ 0 = w₀`, and be strictly differentiable at `0` with derivative `σ'`,
such that `(z, t) ↦ σ' z + t w₀` is onto. Then every point of the sphere near `w₀` is `σ z` for some
`z` in any prescribed neighbourhood of `0`: by the inverse function theorem `(z, t) ↦ eᵗ σ z` is
open at `0`, and its value has norm `eᵗ ε`. -/
private theorem eventually_exists_eq_of_norm_eq {F V : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {σ : F → V} {σ' : F →L[ℝ] V} {w₀ : V} {ε : ℝ} (hε : ε ≠ 0) (hσ : HasStrictFDerivAt σ σ' 0)
    (hσ0 : σ 0 = w₀) (hσε : ∀ᶠ z in 𝓝 0, ‖σ z‖ = ε)
    (hsurj : LinearMap.range ((σ' ∘L ContinuousLinearMap.fst ℝ F ℝ +
      (ContinuousLinearMap.snd ℝ F ℝ).smulRight w₀ : F × ℝ →L[ℝ] V) : F × ℝ →ₗ[ℝ] V) = ⊤)
    {U' : Set F} (hU' : U' ∈ 𝓝 0) : ∀ᶠ u in 𝓝 w₀, ‖u‖ = ε → ∃ z ∈ U', σ z = u := by
  have hG : HasStrictFDerivAt (fun q : F × ℝ ↦ Real.exp q.2 • σ q.1)
      (σ' ∘L ContinuousLinearMap.fst ℝ F ℝ + (ContinuousLinearMap.snd ℝ F ℝ).smulRight w₀) 0 := by
    have h₁ : HasStrictFDerivAt (fun q : F × ℝ ↦ Real.exp q.2)
        (ContinuousLinearMap.snd ℝ F ℝ) 0 := by
      have h := (Real.hasStrictDerivAt_exp ((0 : F × ℝ).2)).comp_hasStrictFDerivAt (0 : F × ℝ)
        (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := (0 : F × ℝ)))
      rw [Prod.snd_zero, Real.exp_zero, one_smul] at h
      exact h
    have h₂ : HasStrictFDerivAt (fun q : F × ℝ ↦ σ q.1) (σ' ∘L ContinuousLinearMap.fst ℝ F ℝ) 0 :=
      hσ.comp (0 : F × ℝ) hasStrictFDerivAt_fst
    convert h₁.smul h₂ using 1
    simp [hσ0]
  have himg := image_mem_map (m := fun q : F × ℝ ↦ Real.exp q.2 • σ q.1)
    (prod_mem_nhds (inter_mem hU' hσε) (univ_mem : (univ : Set ℝ) ∈ 𝓝 (0 : ℝ)))
  rw [Prod.mk_zero_zero, hG.map_nhds_eq_of_surj hsurj] at himg
  simp only [Prod.fst_zero, Prod.snd_zero, Real.exp_zero, one_smul, hσ0] at himg
  filter_upwards [himg] with u ⟨⟨z, t⟩, ⟨⟨hzU, hzε⟩, _⟩, hzu⟩ hu
  refine ⟨z, hzU, ?_⟩
  rw [← hzu] at hu ⊢
  beta_reduce at hu ⊢
  have hzε' : ‖σ z‖ = ε := hzε
  have hexp : Real.exp t = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hzε'] at hu
    exact (mul_eq_right₀ hε).1 hu
  rw [hexp, one_smul]

/-- If `A ∘ σ'` is invertible and `A` kills `w₀ ≠ 0`, then `(z, t) ↦ σ' z + t w₀` is injective. -/
private theorem injective_comp_fst_add_snd_smulRight {F V W : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {σ' : F →L[ℝ] V} {A : V →L[ℝ] W} {w₀ : V} (hw₀ : w₀ ≠ 0) (hA : A w₀ = 0)
    (hinv : (A ∘L σ').IsInvertible) :
    Function.Injective (σ' ∘L ContinuousLinearMap.fst ℝ F ℝ +
      (ContinuousLinearMap.snd ℝ F ℝ).smulRight w₀) := by
  refine (injective_iff_map_eq_zero _).2 fun q hq ↦ ?_
  obtain ⟨e, he⟩ := hinv
  have hz : q.1 = 0 := by
    have := congrArg A hq
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      map_add, map_smul, hA, smul_zero, add_zero, map_zero] at this
    refine e.map_eq_zero_iff.1 ?_
    have h' : (e : F →L[ℝ] W) q.1 = 0 := by
      rw [he]
      exact this
    simpa using h'
  have ht : q.2 • w₀ = 0 := by simpa [hz] using hq
  exact Prod.ext hz ((smul_eq_zero.1 ht).resolve_right hw₀)

/-- **Pushing a family radially to a sphere.** If `v` is strictly differentiable at `0` with
`‖v 0‖ = ε > 0`, then `z ↦ (ε / ‖v z‖) • v z` takes values on the sphere of radius `ε` near `0`,
agrees with `v` at `0`, and is strictly differentiable at `0` with derivative `v'` plus a multiple
of `v 0`. -/
private theorem exists_hasStrictFDerivAt_div_norm_smul {F V : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v : F → V}
    {v' : F →L[ℝ] V} {ε : ℝ} (hε : 0 < ε) (hv : HasStrictFDerivAt v v' 0) (hv0 : ‖v 0‖ = ε) :
    ∃ c : V →L[ℝ] ℝ, HasStrictFDerivAt (fun z ↦ (ε / ‖v z‖) • v z)
        ((ContinuousLinearMap.id ℝ V + c.smulRight (v 0)) ∘L v') 0 ∧
      (ε / ‖v 0‖) • v 0 = v 0 ∧ ∀ᶠ z in 𝓝 0, ‖(ε / ‖v z‖) • v z‖ = ε := by
  have hw₀ : v 0 ≠ 0 := fun h0 ↦ hε.ne' (by rw [← hv0, h0, norm_zero])
  have hℓ : HasStrictFDerivAt (fun u : V ↦ ε / ‖u‖) (fderiv ℝ (fun u : V ↦ ε / ‖u‖) (v 0)) (v 0) :=
    (contDiffAt_const.div (contDiffAt_norm ℝ hw₀) (norm_ne_zero_iff.2 hw₀) :
      ContDiffAt ℝ ∞ (fun u : V ↦ ε / ‖u‖) (v 0)).hasStrictFDerivAt_fderiv (by simp)
  have hℓ0 : ε / ‖v 0‖ = 1 := by rw [hv0, div_self hε.ne']
  refine ⟨fderiv ℝ (fun u : V ↦ ε / ‖u‖) (v 0), ?_, by rw [hℓ0, one_smul], ?_⟩
  · have := (hℓ.smul (hasStrictFDerivAt_id (v 0))).comp (0 : F) hv
    rw [hℓ0, one_smul] at this
    exact this
  · filter_upwards [hv.continuousAt.eventually_ne hw₀] with z hz
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε (norm_pos_iff.2 hz)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]

/-- **The flow reads the level cut back.** Let `y₂` lie on the unstable plane of `φ₁`, near which
`W^u(q₁)` lies in that plane, and `y₃ = Φ_T y₂` in `φ₂`. For a family `ι` of points of `W^u(q₁)`
through `y₃`, flowing `ι z` back by `T`, reading its expanding coordinate in `φ₁`, and flowing the
point `(0, ·)` forward by `T` gives back `ι z`. -/
private theorem eventually_flow_toSup_toLp_zero_eq {q₁ q₂ : M} (φ₁ : MorseChart E f q₁)
    (φ₂ : MorseChart E f q₂) {y₂ y₃ : M} (hy₂φ : y₂ ∈ φ₁.toChart.source)
    (hloc₂ : ∀ᶠ w in 𝓝 y₂, w ∈ hX.flow.unstableSet q₁ →
      (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).fst = 0)
    {T : ℝ} (hT : hX.flow T y₂ = y₃) (hy₃φ : y₃ ∈ φ₂.toChart.source) {F : Type*}
    [TopologicalSpace F] [Zero F] {ι : F → M} (hι : ContinuousAt ι 0) (hι0 : ι 0 = y₃)
    (hιs : ∀ᶠ z in 𝓝 0, ι z ∈ hX.flow.unstableSet q₁) :
    ∀ᶠ z in 𝓝 0, φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T (φ₁.toChart.symm (φ₁.coord.symm
      (φ₁.splitCoord.symm (toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1}
        (WithLp.toLp 2 (0, WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart (hX.flow (-T)
          (φ₂.toChart.symm (φ₂.coord.symm (φ₂.splitCoord.symm
            (φ₂.splitCoord (φ₂.coord (φ₂.toChart (ι z))))))))))).snd))))))))) =
      φ₂.splitCoord (φ₂.coord (φ₂.toChart (ι z))) := by
  have hy₂' : hX.flow (-T) y₃ = y₂ := by
    rw [← hT, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
  have hm : ContinuousAt (fun z ↦ hX.flow (-T) (ι z)) 0 :=
    (hX.contMDiff_flow_apply (-T)).continuous.continuousAt.comp hι
  have h₁ : ∀ᶠ z in 𝓝 0, hX.flow (-T) (ι z) ∈ φ₁.toChart.source ∧
      (hX.flow (-T) (ι z) ∈ hX.flow.unstableSet q₁ →
        (φ₁.splitCoord (φ₁.coord (φ₁.toChart (hX.flow (-T) (ι z))))).fst = 0) := by
    refine hm.eventually (p := fun w ↦ w ∈ φ₁.toChart.source ∧
      (w ∈ hX.flow.unstableSet q₁ → (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).fst = 0)) ?_
    beta_reduce
    rw [hι0, hy₂']
    exact Filter.Eventually.and (φ₁.toChart.open_source.mem_nhds hy₂φ) hloc₂
  have h₂ : ∀ᶠ z in 𝓝 0, ι z ∈ φ₂.toChart.source :=
    hι.eventually (by rw [hι0]; exact φ₂.toChart.open_source.mem_nhds hy₃φ)
  filter_upwards [h₁, h₂, hιs] with z hz₁ hz₂ hz₃
  have hmu : hX.flow (-T) (ι z) ∈ hX.flow.unstableSet q₁ :=
    (Flow.apply_mem_unstableSet_iff _ _).2 hz₃
  rw [φ₂.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart hz₂,
    toSup_toLp_zero (hz₁.2 hmu),
    φ₁.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart hz₁.1, ← Flow.map_add,
    add_neg_cancel, Flow.map_zero_apply]

/-- The flow at time `T` from the split coordinates of `φ₁`, read with Euclidean norms, to those of
`φ₂` is strictly differentiable at a point reading a point `y₂` of the first chart sent into the
second. -/
private theorem hasStrictFDerivAt_flow_toSup {q₁ q₂ : M} (φ₁ : MorseChart E f q₁)
    (φ₂ : MorseChart E f q₂) {T : ℝ} {y₂ : M} (hy₂φ : y₂ ∈ φ₁.toChart.source)
    (hTy₂ : hX.flow T y₂ ∈ φ₂.toChart.source)
    {a : WithLp 2 (EuclideanSpace ℝ {i // φ₁.weight i = 1} ×
      EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})}
    (ha : toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1} a =
      φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))) :
    HasStrictFDerivAt (fun a ↦ φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T (φ₁.toChart.symm
      (φ₁.coord.symm (φ₁.splitCoord.symm (toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1}
        a))))))))
      (fderiv ℝ (fun a ↦ φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T (φ₁.toChart.symm
        (φ₁.coord.symm (φ₁.splitCoord.symm (toSup {i // φ₁.weight i = 1}
          {i // ¬φ₁.weight i = 1} a)))))))) a) a := by
  have hG : ContDiffAt ℝ ∞ (fun b ↦ φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
      (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm b)))))))
      (toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1} a) := by
    rw [ha]
    exact hX.contDiffAt_splitCoord_flow φ₁ φ₂ hy₂φ hTy₂
  have hc := hG.comp a
    ((toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1}).contDiff.contDiffAt (n := ∞))
  -- Elaborating the derivative before matching it against the goal avoids a costly unification.
  have := hc.hasStrictFDerivAt_fderiv (by simp)
  exact this

/-- **The flow direction lies in the stable plane of the second box.** Let `y₂` lie on the unstable
plane of `φ₁`, in which `X` is linear, with expanding coordinate `w₀` of Euclidean norm `ε`, and let
`y₃ = Φ_T y₂ ∈ W^s(q₂)` lie in `φ₂`, near which `W^s(q₂)` is the stable plane. Along the radial
curve `s ↦ (0, eˢ w₀)`, the flow `Ψ` at time `T` follows the orbit of `y₃`, so the derivative of
`Ψ` at `(0, w₀)` in the direction `(0, w₀)` has no expanding component. -/
private theorem sndL_fderiv_flow_toSup_toLp_zero {q₁ q₂ : M} (φ₁ : MorseChart E f q₁)
    (φ₂ : MorseChart E f q₂)
    (hφ₁ : ∀ y ∈ φ₁.toChart.source, φ₁.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁.toChart y (X y)) =
      fun i ↦ -(φ₁.weight i * φ₁.coord (φ₁.toChart y) i))
    {ε : ℝ} (hε : 0 < ε) (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ₁.coord.symm z ∈ φ₁.toChart.target)
    {y₂ y₃ : M} (hy₂φ : y₂ ∈ φ₁.toChart.source)
    (hy₂fst : (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).fst = 0)
    (hy₂ε : ‖(WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd :
      EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})‖ = ε)
    {T : ℝ} (hT : hX.flow T y₂ = y₃) (hy₃φ : y₃ ∈ φ₂.toChart.source)
    (hy₃ : y₃ ∈ hX.flow.stableSet q₂)
    (hloc₃ : ∀ᶠ w in 𝓝 y₃, w ∈ hX.flow.stableSet q₂ →
      (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).snd = 0) :
    WithLp.sndL 2 ℝ _ _ (fderiv ℝ (fun a ↦ φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
      (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (toSup {i // φ₁.weight i = 1}
        {i // ¬φ₁.weight i = 1} a))))))))
      (WithLp.toLp 2 (0, WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd))
      (WithLp.toLp 2 (0, WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd))) = 0 := by
  set w₀ : EuclideanSpace ℝ {i // ¬φ₁.weight i = 1} :=
    WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd
  set Ψ := fun a ↦ φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T (φ₁.toChart.symm
    (φ₁.coord.symm (φ₁.splitCoord.symm (toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1}
      a))))))) with hΨdef
  set L₀ := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ {i // φ₁.weight i = 1})
    (EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ {i // φ₁.weight i = 1})
      (EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}) with hL₀def
  have hL₀ (u : EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}) : L₀ u = WithLp.toLp 2 (0, u) := by
    simp [hL₀def]
  have hΨ : HasFDerivAt Ψ (fderiv ℝ Ψ (WithLp.toLp 2 (0, w₀))) (L₀ (Real.exp 0 • w₀)) := by
    rw [Real.exp_zero, one_smul, hL₀]
    exact (hX.hasStrictFDerivAt_flow_toSup φ₁ φ₂ hy₂φ (by rw [hT]; exact hy₃φ)
      (toSup_toLp_zero hy₂fst)).hasFDerivAt
  have hc : HasDerivAt (fun s : ℝ ↦ L₀ (Real.exp s • w₀)) (L₀ w₀) 0 := by
    have := (Real.hasDerivAt_exp 0).smul_const w₀
    rw [Real.exp_zero, one_smul] at this
    exact L₀.hasFDerivAt.comp_hasDerivAt 0 this
  have hd := (WithLp.sndL 2 ℝ ({i // φ₂.weight i = 1} → ℝ)
    ({i // ¬φ₂.weight i = 1} → ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hΨ.comp_hasDerivAt (0 : ℝ) hc)
  -- Along the radial curve, `Ψ` reads the orbit of `y₃`, whose expanding coordinate vanishes.
  have hev : (fun _ : ℝ ↦ (0 : {i // ¬φ₂.weight i = 1} → ℝ)) =ᶠ[𝓝 0]
      fun s ↦ WithLp.sndL 2 ℝ _ _ (Ψ (L₀ (Real.exp s • w₀))) := by
    have hlog : ∀ᶠ s : ℝ in 𝓝 0, |s| ≤ Real.log 2 :=
      (continuous_abs.tendsto' 0 0 abs_zero).eventually (Iic_mem_nhds (Real.log_pos one_lt_two))
    have hloc : ∀ᶠ s : ℝ in 𝓝 0, hX.flow s y₃ ∈ hX.flow.stableSet q₂ →
        (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow s y₃)))).snd = 0 := by
      refine (hX.flow.continuous continuous_id continuous_const).continuousAt.eventually
        (p := fun w ↦ w ∈ hX.flow.stableSet q₂ →
          (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).snd = 0) ?_
      simpa only [id_eq, Flow.map_zero_apply] using hloc₃
    filter_upwards [hlog, hloc] with s hs hsloc
    have hw : toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1} (L₀ (Real.exp s • w₀)) =
        splitQuadraticFlow s (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))) := by
      rw [hL₀, toSup_toLp, splitQuadraticFlow_apply, hy₂fst, smul_zero]
      rfl
    have hflow₁ := hX.flow_toChart_symm_splitCoord_symm_of_abs_le φ₁ hφ₁ hε₂
      (by rw [hy₂fst, norm_zero]; exact hε.le) ((norm_le_norm_toLp _).trans hy₂ε.le) hs
    rw [φ₁.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart hy₂φ] at hflow₁
    have hΨs : Ψ (L₀ (Real.exp s • w₀)) =
        φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow s y₃))) := by
      simp only [hΨdef, hw, ← hflow₁]
      rw [← hT, ← Flow.map_add, ← Flow.map_add, add_comm]
    rw [hΨs, WithLp.sndL_apply, hsloc ((Flow.apply_mem_stableSet_iff _ _).2 hy₃)]
  have := (hd.congr_of_eventuallyEq hev).unique (hasDerivAt_const _ _)
  rwa [hL₀] at this

variable {hX}

/-- **Exit directions from the first box, transverse after the flow.** Let `y₂` be a point of a
trajectory from `q₁` to `q₂`, `ind q₁ = ind q₂ + 1`, on the unstable plane of a Morse chart `φ₁` at
`q₁` in which `X` is linear, with Euclidean norm `ε` of its expanding split coordinate, and let
`y₃ = Φ_T y₂` lie in a Morse chart `φ₂` at `q₂` near which the stable manifold of `q₂` is the
stable plane. Then there is a family `σ` of points of the Euclidean sphere of radius `ε` in the
expanding factor of `φ₁`, through the expanding coordinate of `y₂`, strictly differentiable at `0`,
such that the flow `Ψ` from the split coordinates of `φ₁` (with Euclidean norms) to those of `φ₂`
at time `T` carries the unstable directions `(0, σ' h)` onto the expanding factor of `φ₂`. -/
private theorem exists_exitDirection (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {q₁ q₂ : M}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f q₁ = manifoldMorseIndex 𝓘(ℝ, E) f q₂ + 1)
    (φ₁ : MorseChart E f q₁) (φ₂ : MorseChart E f q₂)
    (hφ₁ : ∀ y ∈ φ₁.toChart.source, φ₁.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁.toChart y (X y)) =
      fun i ↦ -(φ₁.weight i * φ₁.coord (φ₁.toChart y) i))
    {ε : ℝ} (hε : 0 < ε) (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ₁.coord.symm z ∈ φ₁.toChart.target)
    {y₂ y₃ : M} (hy₂ : y₂ ∈ hX.flow.unstableSet q₁ ∩ hX.flow.stableSet q₂)
    (hy₂φ : y₂ ∈ φ₁.toChart.source)
    (hloc₂ : ∀ᶠ w in 𝓝 y₂, w ∈ hX.flow.unstableSet q₁ →
      (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).fst = 0)
    (hy₂ε : ‖(WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd :
      EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})‖ = ε)
    {T : ℝ} (hT : hX.flow T y₂ = y₃) (hy₃φ : y₃ ∈ φ₂.toChart.source)
    (hloc₃ : ∀ᶠ w in 𝓝 y₃, w ∈ hX.flow.stableSet q₂ →
      (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).snd = 0) :
    ∃ (F : Submodule ℝ E) (σ : F → EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})
      (σ' : F →L[ℝ] EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}),
      HasStrictFDerivAt σ σ' 0 ∧
      σ 0 = WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd ∧
      (∀ᶠ z in 𝓝 0, ‖σ z‖ = ε) ∧
      (WithLp.sndL 2 ℝ _ _ ∘L
        fderiv ℝ (fun a ↦ φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T (φ₁.toChart.symm
          (φ₁.coord.symm (φ₁.splitCoord.symm (toSup _ _ a))))))))
          (WithLp.toLp 2 (0, σ 0)) ∘L
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.inr ℝ _ _ ∘L σ').IsInvertible ∧
      ∀ U' ∈ 𝓝 (0 : F), ∀ᶠ u in 𝓝 (WithLp.toLp 2
        (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd), ‖u‖ = ε → ∃ z ∈ U', σ z = u := by
  -- Outline: flow the level cut of `W^u(q₁)` through `y₃` back to the unstable plane of `φ₁`
  -- (`v`), push it radially to the sphere (`σ`), compute the expanding component of `Ψ` on the
  -- directions of `σ` from the level cut and the radial direction (`hinv`), and deduce that `σ`
  -- covers the sphere near `w₀` (`hcov`).
  set Φ₁ : M → WithLp 2 (({i // φ₁.weight i = 1} → ℝ) × ({i // ¬φ₁.weight i = 1} → ℝ)) :=
    fun w ↦ φ₁.splitCoord (φ₁.coord (φ₁.toChart w)) with hΦ₁
  set Φ₂ : M → WithLp 2 (({i // φ₂.weight i = 1} → ℝ) × ({i // ¬φ₂.weight i = 1} → ℝ)) :=
    fun w ↦ φ₂.splitCoord (φ₂.coord (φ₂.toChart w)) with hΦ₂
  have hy₃ : y₃ ∈ hX.flow.unstableSet q₁ ∩ hX.flow.stableSet q₂ :=
    hT ▸ hX.flow.isInvariant_unstableSet_inter_stableSet q₁ q₂ T hy₂
  have hy₂' : hX.flow (-T) y₃ = y₂ := by
    rw [← hT, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
  -- The level cut of `W^u(q₁)` through `y₃`, transverse to the stable plane of `φ₂`.
  obtain ⟨F, ι, ψ', hι0, hι, hιs, hψ, hψinv, -⟩ :=
    h.exists_unstableSet_level_param hf hind φ₂ hy₃ hy₃φ hloc₃
  -- The flow back from the second chart to the first, at time `-T`, is smooth at `y₃`.
  set K := fun b ↦ φ₁.splitCoord (φ₁.coord (φ₁.toChart (hX.flow (-T)
    (φ₂.toChart.symm (φ₂.coord.symm (φ₂.splitCoord.symm b)))))) with hKdef
  have hK : HasStrictFDerivAt K (fderiv ℝ K (Φ₂ y₃)) (Φ₂ (ι 0)) := by
    rw [hι0]
    exact (hX.contDiffAt_splitCoord_flow φ₂ φ₁ hy₃φ
      (by rw [hy₂']; exact hy₂φ)).hasStrictFDerivAt_fderiv (by simp)
  have hK0 : K (Φ₂ y₃) = Φ₁ y₂ := by
    simp only [hKdef, hΦ₂, φ₂.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart hy₃φ,
      hy₂', hΦ₁]
  -- The expanding coordinates in `φ₁` of the level cut flowed back, with Euclidean norm.
  set v : F → EuclideanSpace ℝ {i // ¬φ₁.weight i = 1} :=
    fun z ↦ WithLp.toLp 2 (K (Φ₂ (ι z))).snd with hvdef
  set w₀ : EuclideanSpace ℝ {i // ¬φ₁.weight i = 1} := WithLp.toLp 2 (Φ₁ y₂).snd with hw₀def
  have hv : HasStrictFDerivAt v ((EuclideanSpace.equiv _ ℝ).symm.toContinuousLinearMap ∘L
      WithLp.sndL 2 ℝ _ _ ∘L fderiv ℝ K (Φ₂ y₃) ∘L ψ') 0 := by
    have hKψ : HasStrictFDerivAt (fun z ↦ K (Φ₂ (ι z))) (fderiv ℝ K (Φ₂ y₃) ∘L ψ') 0 :=
      hK.comp (0 : F) hψ
    have hL := ((EuclideanSpace.equiv {i // ¬φ₁.weight i = 1} ℝ).symm.toContinuousLinearMap ∘L
      WithLp.sndL 2 ℝ ({i // φ₁.weight i = 1} → ℝ)
        ({i // ¬φ₁.weight i = 1} → ℝ)).hasStrictFDerivAt (x := K (Φ₂ (ι 0)))
    -- Elaborating the composite before matching it against the goal avoids a costly unification.
    have := hL.comp (0 : F) hKψ
    exact this
  have hv0 : v 0 = w₀ := by
    simp only [hvdef, hι0, hK0, hw₀def]
  have hw₀ : w₀ ≠ 0 := fun h0 ↦ hε.ne' (by rw [← hy₂ε, h0, norm_zero])
  -- Normalizing to the sphere of radius `ε`.
  obtain ⟨c, hσ, hσ0, hσε⟩ :=
    exists_hasStrictFDerivAt_div_norm_smul hε hv (by rw [hv0]; exact hy₂ε)
  rw [hv0] at hσ
  set σ : F → EuclideanSpace ℝ {i // ¬φ₁.weight i = 1} := fun z ↦ (ε / ‖v z‖) • v z
  set σ' := (ContinuousLinearMap.id ℝ _ + c.smulRight w₀) ∘L
    ((EuclideanSpace.equiv {i // ¬φ₁.weight i = 1} ℝ).symm.toContinuousLinearMap ∘L
      WithLp.sndL 2 ℝ _ _ ∘L fderiv ℝ K (Φ₂ y₃) ∘L ψ') with hσ'def
  replace hσ0 : σ 0 = w₀ := hσ0.trans hv0
  set Ψ := fun a ↦ Φ₂ (hX.flow T (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm
    (toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1} a)))))
  set L₀ := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ {i // φ₁.weight i = 1})
    (EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ {i // φ₁.weight i = 1})
      (EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}) with hL₀def
  have hL₀ (u : EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}) : L₀ u = WithLp.toLp 2 (0, u) := by
    simp [hL₀def]
  have hy₂fst : (Φ₁ y₂).fst = 0 := hloc₂.self_of_nhds hy₂.1
  -- `Ψ` is smooth at the broken exit point.
  have hΨ : HasStrictFDerivAt Ψ (fderiv ℝ Ψ (WithLp.toLp 2 (0, w₀)))
      (WithLp.toLp 2 (0, w₀)) :=
    hX.hasStrictFDerivAt_flow_toSup φ₁ φ₂ hy₂φ (by rw [hT]; exact hy₃φ) (toSup_toLp_zero hy₂fst)
  set Ψ' := fderiv ℝ Ψ (WithLp.toLp 2 (0, w₀))
  set v' := (EuclideanSpace.equiv {i // ¬φ₁.weight i = 1} ℝ).symm.toContinuousLinearMap ∘L
    WithLp.sndL 2 ℝ _ _ ∘L fderiv ℝ K (Φ₂ y₃) ∘L ψ'
  -- Along the level cut flowed back to the unstable plane of `φ₁`, `Ψ` reads the level cut.
  have h2b : (fun z ↦ Φ₂ (ι z)) =ᶠ[𝓝 0] fun z ↦ Ψ (L₀ (v z)) := by
    filter_upwards [hX.eventually_flow_toSup_toLp_zero_eq φ₁ φ₂ hy₂φ hloc₂ hT hy₃φ hι hι0
      (hιs.mono fun _ h ↦ h.1)] with z hz
    rw [hL₀]
    exact hz.symm
  have h2 : Ψ' ∘L (L₀ ∘L v') = ψ' := by
    have hΨv : HasStrictFDerivAt Ψ Ψ' (L₀ (v 0)) := by rw [hL₀, hv0]; exact hΨ
    have hL₀v : HasStrictFDerivAt (fun z ↦ L₀ (v z)) (L₀ ∘L v') 0 :=
      L₀.hasStrictFDerivAt.comp (0 : F) hv
    have h2a := hΨv.comp (0 : F) hL₀v
    exact (h2a.hasFDerivAt.congr_of_eventuallyEq h2b).unique hψ.hasFDerivAt
  -- Along the radial direction `w₀`, `Ψ` follows the orbit of `y₃`, in the stable plane of `φ₂`.
  have h3 : WithLp.sndL 2 ℝ _ _ (Ψ' (L₀ w₀)) = 0 := by
    rw [hL₀]
    exact hX.sndL_fderiv_flow_toSup_toLp_zero φ₁ φ₂ hφ₁ hε hε₂ hy₂φ hy₂fst hy₂ε hT hy₃φ hy₃.2 hloc₃
  -- Hence the transverse component is that of the derivative of the level cut.
  have hfin : WithLp.sndL 2 ℝ _ _ ∘L Ψ' ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ {i // φ₁.weight i = 1})
        (EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ {i // φ₁.weight i = 1})
        (EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}) ∘L
      (ContinuousLinearMap.id ℝ _ + c.smulRight w₀) ∘L v' =
      WithLp.sndL 2 ℝ _ _ ∘L ψ' := by
    ext1 z
    have h2z := congrArg (fun L ↦ WithLp.sndL 2 ℝ _ _ (L z)) h2
    simp only [ContinuousLinearMap.comp_apply, hL₀def] at h2z h3
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul]
    rw [h2z, h3, smul_zero, add_zero]
  have hinv : (WithLp.sndL 2 ℝ _ _ ∘L Ψ' ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ {i // φ₁.weight i = 1})
        (EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ {i // φ₁.weight i = 1})
        (EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}) ∘L σ').IsInvertible := by
    rw [hσ'def, hfin]
    exact hψinv
  -- Every point of the sphere near `w₀` is reached: `(z, t) ↦ eᵗ σ z` is a local homeomorphism.
  have hcov : ∀ U' ∈ 𝓝 (0 : F), ∀ᶠ u in 𝓝 w₀, ‖u‖ = ε → ∃ z ∈ U', σ z = u := by
    intro U' hU'
    set Λ := σ' ∘L ContinuousLinearMap.fst ℝ F ℝ + (ContinuousLinearMap.snd ℝ F ℝ).smulRight w₀
    -- `Λ (z, t) = σ' z + t w₀` is injective: the transverse component kills `w₀` only.
    have hinj : Function.Injective Λ :=
      injective_comp_fst_add_snd_smulRight (A := WithLp.sndL 2 ℝ _ _ ∘L Ψ' ∘L L₀) hw₀
        (by simpa only [ContinuousLinearMap.comp_apply] using h3)
        (by simpa only [hL₀def, ContinuousLinearMap.comp_assoc] using hinv)
    have hdim : Module.finrank ℝ (F × ℝ) =
        Module.finrank ℝ (EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}) := by
      obtain ⟨e, -⟩ := hψinv
      rw [Module.finrank_prod (R := ℝ), Module.finrank_self, e.toLinearEquiv.finrank_eq,
        φ₂.finrank_snd_splitCoord, finrank_euclideanSpace,
        ← Module.finrank_fintype_fun_eq_card (R := ℝ), φ₁.finrank_snd_splitCoord, hind]
    exact eventually_exists_eq_of_norm_eq hε.ne' hσ hσ0 hσε (LinearMap.range_eq_top.2
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj)) hU'
  refine ⟨F, σ, σ', hσ, hσ0, hσε, ?_, hcov⟩
  rw [hσ0]
  exact hinv

/-- **The entry into the second box determines the point on the first slice.** With `Ψ` the flow at
time `T` from the split coordinates of `φ₁`, with Euclidean norms, to those of `φ₂`, and `X` linear
in both charts, two points `a` and `a'` near the broken exit point `(0, w₀)` whose expanding
coordinates have Euclidean norm `ε`, and whose images under `Ψ` lie on one model orbit of `φ₂`, are
equal. Indeed their points on `M` then lie on one orbit of `X`, at a short time `t` apart, so `a'`
is the image of `a` under the split hyperbolic flow at time `t`, which multiplies the expanding
coordinate by `eᵗ`. -/
private theorem exists_mem_nhds_eq_of_splitEntryTime_eq {q₁ q₂ : M} (φ₁ : MorseChart E f q₁)
    (φ₂ : MorseChart E f q₂)
    (hφ₁ : ∀ y ∈ φ₁.toChart.source, φ₁.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁.toChart y (X y)) =
      fun i ↦ -(φ₁.weight i * φ₁.coord (φ₁.toChart y) i))
    (hφ₂ : ∀ y ∈ φ₂.toChart.source, φ₂.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₂.toChart y (X y)) =
      fun i ↦ -(φ₂.weight i * φ₂.coord (φ₂.toChart y) i))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ₁.coord.symm z ∈ φ₁.toChart.target)
    (hδ₂ : ∀ z, ‖z‖ ≤ 2 * δ → φ₂.coord.symm z ∈ φ₂.toChart.target)
    {y₂ y₃ : M} (hy₂φ : y₂ ∈ φ₁.toChart.source)
    (hy₂fst : (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).fst = 0)
    {T : ℝ} (hT : hX.flow T y₂ = y₃) (hy₃φ : y₃ ∈ φ₂.toChart.source)
    (hy₃snd : (φ₂.splitCoord (φ₂.coord (φ₂.toChart y₃))).snd = 0)
    (hy₃δ : ‖(φ₂.splitCoord (φ₂.coord (φ₂.toChart y₃))).fst‖ = δ) :
    ∃ A ∈ 𝓝 (WithLp.toLp 2 (0, WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd) :
        WithLp 2 (EuclideanSpace ℝ {i // φ₁.weight i = 1} ×
          EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})),
      ∀ a ∈ A, ∀ a' ∈ A, ‖a.snd‖ = ε → ‖a'.snd‖ = ε →
        splitQuadraticFlow (splitEntryTime δ (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
          (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (toSup _ _ a))))))))) 
          (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
            (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (toSup _ _ a)))))))) =
        splitQuadraticFlow (splitEntryTime δ (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
          (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (toSup _ _ a')))))))))
          (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
            (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (toSup _ _ a')))))))) →
        a = a' := by
  -- Outline: choose a neighbourhood of the broken exit point on which the entry times into the
  -- second box are short and the flow there is the model flow; then two points with the same entry
  -- lie on one orbit a short time apart, which in the first box scales the expanding coordinate.
  set Φ₁i : WithLp 2 (({i // φ₁.weight i = 1} → ℝ) × ({i // ¬φ₁.weight i = 1} → ℝ)) → M :=
    fun b ↦ φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm b)) with hΦ₁i
  set Φ₂ : M → WithLp 2 (({i // φ₂.weight i = 1} → ℝ) × ({i // ¬φ₂.weight i = 1} → ℝ)) :=
    fun w ↦ φ₂.splitCoord (φ₂.coord (φ₂.toChart w)) with hΦ₂
  set N := fun a ↦ hX.flow T (Φ₁i (toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1} a))
    with hN
  set a₀ : WithLp 2 (EuclideanSpace ℝ {i // φ₁.weight i = 1} ×
    EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}) :=
    WithLp.toLp 2 (0, WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd)
  have h₀ : toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1} a₀ =
      φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂)) := toSup_toLp_zero hy₂fst
  have hN0 : N a₀ = y₃ := by
    simp only [hN, h₀, hΦ₁i, hT,
      φ₁.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart hy₂φ]
  -- `N` and its reading in `φ₂` are continuous at the broken exit point.
  have hNc : ContinuousAt N a₀ := by
    have htgt : φ₁.coord.symm (φ₁.splitCoord.symm
        (toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1} a₀)) ∈ φ₁.toChart.target := by
      rw [h₀]
      simpa using φ₁.toChart.map_source hy₂φ
    exact (hX.contMDiff_flow_apply T).continuous.continuousAt.comp
      ((φ₁.continuousAt_toChart_symm_coord_symm_splitCoord_symm htgt).comp
        (toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1}).continuous.continuousAt)
  have hΨc : ContinuousAt (fun a ↦ Φ₂ (N a)) a₀ := by
    have hΦ₂c : ContinuousAt Φ₂ (N a₀) := by
      rw [hN0]
      exact φ₂.continuousAt_splitCoord_coord_toChart hy₃φ
    exact hΦ₂c.comp hNc
  have hy₃fst : (Φ₂ (N a₀)).fst ≠ 0 := by
    rw [hN0]
    exact norm_ne_zero_iff.1 (hy₃δ.trans_ne hδ.ne')
  have hτc : ContinuousAt (fun a ↦ splitEntryTime δ (Φ₂ (N a))) a₀ := by
    simp only [splitEntryTime_def]
    exact (((WithLp.continuous_fst 2 _ _).norm.continuousAt.comp hΨc).div_const δ).log
      (div_pos (norm_pos_iff.2 hy₃fst) hδ).ne'
  have hτ0 : splitEntryTime δ (Φ₂ (N a₀)) = 0 := by
    rw [hN0]
    exact splitEntryTime_eq_zero hy₃δ
  have hlog : 0 < Real.log 2 / 2 := by positivity
  refine ⟨{a | ‖(toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1} a).fst‖ ≤ ε ∧
    N a ∈ φ₂.toChart.source ∧
    ‖(Φ₂ (N a)).fst‖ < 2 * δ ∧ ‖(Φ₂ (N a)).snd‖ < δ ∧
    |splitEntryTime δ (Φ₂ (N a))| ≤ Real.log 2 / 2}, ?_, ?_⟩
  · have hfst : ∀ᶠ a in 𝓝 a₀,
        ‖(toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1} a).fst‖ ≤ ε := by
      refine ((WithLp.continuous_fst 2 _ _).norm.comp
        (toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1}).continuous).continuousAt
        |>.eventually (Iic_mem_nhds ?_)
      simp only [Function.comp_apply, h₀, hy₂fst, norm_zero, hε]
    have hsrc : ∀ᶠ a in 𝓝 a₀, N a ∈ φ₂.toChart.source :=
      hNc.eventually (by rw [hN0]; exact φ₂.toChart.open_source.mem_nhds hy₃φ)
    have h₁ : ∀ᶠ a in 𝓝 a₀, ‖(Φ₂ (N a)).fst‖ < 2 * δ :=
      ((WithLp.continuous_fst 2 _ _).norm.continuousAt.comp hΨc).eventually
        (Iio_mem_nhds (by simp only [Function.comp_apply, hN0, hΦ₂, hy₃δ]; linarith))
    have h₂ : ∀ᶠ a in 𝓝 a₀, ‖(Φ₂ (N a)).snd‖ < δ :=
      ((WithLp.continuous_snd 2 _ _).norm.continuousAt.comp hΨc).eventually
        (Iio_mem_nhds (by simp only [Function.comp_apply, hN0, hΦ₂, hy₃snd, norm_zero, hδ]))
    have h₃ : ∀ᶠ a in 𝓝 a₀, |splitEntryTime δ (Φ₂ (N a))| ≤ Real.log 2 / 2 :=
      (continuous_abs.continuousAt.comp hτc).eventually
        (Iic_mem_nhds (by simp only [Function.comp_apply, hτ0, abs_zero, hlog]))
    filter_upwards [hfst, hsrc, h₁, h₂, h₃] with a ha₁ ha₂ ha₃ ha₄ ha₅
    exact ⟨ha₁, ha₂, ha₃, ha₄, ha₅⟩
  rintro a ⟨ha₁, haφ, ha₂, ha₃, ha₄⟩ a' ⟨ha₁', haφ', ha₂', ha₃', ha₄'⟩ hεa hεa' heq
  -- The points of `a` and `a'` on `M` lie on one orbit, at a short time apart.
  have he := hX.flow_splitEntryTime_of_norm_lt φ₂ hφ₂ hδ hδ₂ haφ ha₂ ha₃
  have he' := hX.flow_splitEntryTime_of_norm_lt φ₂ hφ₂ hδ hδ₂ haφ' ha₂' ha₃'
  set τ := splitEntryTime δ (Φ₂ (N a))
  set τ' := splitEntryTime δ (Φ₂ (N a'))
  have hflow : hX.flow τ (N a) = hX.flow τ' (N a') := by
    rw [he, he']
    exact congrArg (fun b ↦ φ₂.toChart.symm (φ₂.coord.symm (φ₂.splitCoord.symm b))) heq
  have hm : Φ₁i (toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1} a') =
      hX.flow (τ - τ') (Φ₁i (toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1} a)) := by
    have := congrArg (hX.flow (-(τ' + T))) hflow
    simp only [hN, ← Flow.map_add] at this
    have h₁ : -(τ' + T) + (τ' + T) = 0 := neg_add_cancel _
    have h₂ : -(τ' + T) + (τ + T) = τ - τ' := by ring
    rw [h₁, Flow.map_zero_apply, h₂] at this
    exact this.symm
  -- In the first box this is the split hyperbolic flow, which scales the expanding coordinate.
  have hsup : ‖(toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1} a).snd‖ ≤ ε := by
    rw [snd_toSup]
    simpa [hεa] using norm_le_norm_toLp (WithLp.ofLp a.snd)
  have ht : |τ - τ'| ≤ Real.log 2 :=
    (abs_sub _ _).trans (by linarith)
  have hm₂ := hX.flow_toChart_symm_splitCoord_symm_of_abs_le φ₁ hφ₁ hε₂ ha₁ hsup ht
  have hsup' : ‖(toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1} a').snd‖ ≤ ε := by
    rw [snd_toSup]
    simpa [hεa'] using norm_le_norm_toLp (WithLp.ofLp a'.snd)
  have key : toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1} a' =
      splitQuadraticFlow (τ - τ') (toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1} a) := by
    refine φ₁.injOn_toChart_symm_coord_symm_splitCoord_symm ?_ ?_ (hm.trans hm₂)
    · exact MorseChart.coord_symm_splitCoord_symm_mem_target_of_norm_le hε₂ (by linarith)
        (by linarith)
    · obtain ⟨h₁, h₂⟩ := norm_splitQuadraticFlow_le_two_mul ha₁ hsup ht
      exact MorseChart.coord_symm_splitCoord_symm_mem_target_of_norm_le hε₂ h₁ h₂
  -- The expanding coordinates have the same norm, so the time is zero.
  have hsnd : a'.snd = Real.exp (τ - τ') • a.snd := by
    have := congrArg (·.snd) key
    simp only [snd_toSup, splitQuadraticFlow_apply] at this
    exact WithLp.ofLp_injective 2 (by simpa using this)
  have hexp : Real.exp (τ - τ') = 1 := by
    have := congrArg norm hsnd
    rw [norm_smul, hεa, hεa', Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
    nlinarith
  rw [(Real.exp_eq_one_iff _).1 hexp, Flow.map_zero_apply] at key
  exact ((toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1}).injective key).symm

/-- **The entrance trace of an unstable manifold, with Euclidean norms.** Let `y₁` be a point of a
trajectory from `p` to `q₁`, `ind p = ind q₁ + 1`, near which the stable manifold of `q₁` is the
stable plane of a Morse chart `φ₁`, with Euclidean norm `ε` of its contracting split coordinate.
Read with Euclidean norms on the two factors of the split coordinates, the entrance points into the
box of radius `ε` of the model orbits of the points of `W^u(p) ∩ {f = f y₁}` near `y₁` form, near
the broken entrance point, a Lipschitz graph `y ↦ (g y, y)` in the entrance face. -/
private theorem exists_entranceGraph (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {p q₁ : M}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q₁ + 1)
    (φ₁ : MorseChart E f q₁) {ε : ℝ} (hε : 0 < ε) {y₁ : M}
    (hy₁ : y₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q₁) (hy₁φ : y₁ ∈ φ₁.toChart.source)
    (hloc₁ : ∀ᶠ w in 𝓝 y₁, w ∈ hX.flow.stableSet q₁ →
      (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).snd = 0)
    (hy₁ε : ‖(WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₁))).fst :
      EuclideanSpace ℝ {i // φ₁.weight i = 1})‖ = ε) {U : Set M} (hU : U ∈ 𝓝 y₁) :
    ∃ s₀ > 0, ∃ (K : ℝ≥0) (g : EuclideanSpace ℝ {i // ¬φ₁.weight i = 1} →
        EuclideanSpace ℝ {i // φ₁.weight i = 1}),
      LipschitzOnWith K g (closedBall 0 s₀) ∧
      g 0 = WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₁))).fst ∧
      ∀ y ∈ closedBall 0 s₀, ‖g y‖ = ε ∧ ∃ w ∈ U, w ∈ hX.flow.unstableSet p ∧ f w = f y₁ ∧
        splitQuadraticFlow (splitEntryTime ε (WithLp.toLp 2
            (WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).fst,
              WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).snd)))
          (WithLp.toLp 2 (WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).fst,
            WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).snd)) =
          WithLp.toLp 2 (g y, y) := by
  obtain ⟨F, ι, ψ', hι0, hι, hιs, hψ, hψinv, -⟩ :=
    h.exists_unstableSet_level_param hf hind φ₁ hy₁ hy₁φ hloc₁
  set S := (toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1}).symm with hS
  -- The level cut read with Euclidean norms.
  have hψE : HasStrictFDerivAt (fun z ↦ S (φ₁.splitCoord (φ₁.coord (φ₁.toChart (ι z)))))
      (S.toContinuousLinearMap ∘L ψ') 0 := S.hasStrictFDerivAt.comp (0 : F) hψ
  have hψE' : (WithLp.sndL 2 ℝ _ _ ∘L S.toContinuousLinearMap ∘L ψ').IsInvertible := by
    have : WithLp.sndL 2 ℝ _ _ ∘L S.toContinuousLinearMap ∘L ψ' =
        (EuclideanSpace.equiv {i // ¬φ₁.weight i = 1} ℝ).symm.toContinuousLinearMap ∘L
          (WithLp.sndL 2 ℝ _ _ ∘L ψ') := by
      ext1 z
      rfl
    rw [this]
    exact ContinuousLinearMap.isInvertible_equiv.comp hψinv
  have hψ₀ : S (φ₁.splitCoord (φ₁.coord (φ₁.toChart (ι 0)))) = WithLp.toLp 2
      (WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₁))).fst, 0) := by
    rw [hι0, hS, toSup_symm_apply, hloc₁.self_of_nhds hy₁.2]
    rfl
  -- Parameters near `0` give points of the level cut in `U`.
  have hU₁ : {z | ι z ∈ U ∧ ι z ∈ hX.flow.unstableSet p ∧ f (ι z) = f y₁} ∈ 𝓝 (0 : F) := by
    filter_upwards [hι.eventually (by rw [hι0]; exact hU), hιs] with z hz₁ hz₂
    exact ⟨hz₁, hz₂⟩
  obtain ⟨s₀, hs₀, K, g, hg, hg₀, hpts, -⟩ :=
    exists_splitQuadraticFlow_splitEntryTime_eq_graph hψE hψE' hψ₀ hy₁ε hε hU₁
  refine ⟨s₀, hs₀, K, g, hg, hg₀, fun y hy ↦ ?_⟩
  obtain ⟨hgy, z, ⟨hzU, hzu, hzf⟩, hz⟩ := hpts y hy
  exact ⟨hgy, ι z, hzU, hzu, hzf, hz⟩

/-- **The exit trace of a stable manifold, as a family of discs.** For a point `y₄` of a trajectory
from `q₂` to `q₃`, `ind q₂ = ind q₃ + m + 1`, near which the unstable manifold of `q₂` is the
unstable plane of a Morse chart `φ₂`, the level cut `W^s(q₃) ∩ {f = f y₄}` is a disc through `y₄`
with a parameter `d` in `ℝᵐ` whose slices are transverse to the unstable plane, and the parameter of
a point of the cut near `y₄` is determined by its model orbit. -/
private theorem exists_exitDisc (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {q₂ q₃ : M}
    {m : ℕ} (hind : manifoldMorseIndex 𝓘(ℝ, E) f q₂ = manifoldMorseIndex 𝓘(ℝ, E) f q₃ + m + 1)
    (φ₂ : MorseChart E f q₂) {y₄ : M} (hy₄ : y₄ ∈ hX.flow.unstableSet q₂ ∩ hX.flow.stableSet q₃)
    (hy₄φ : y₄ ∈ φ₂.toChart.source)
    (hloc₄ : ∀ᶠ w in 𝓝 y₄, w ∈ hX.flow.unstableSet q₂ →
      (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).fst = 0)
    {V : Set M} (hV : V ∈ 𝓝 y₄) :
    ∃ (G : Submodule ℝ E) (ι : G → M)
      (χ' : G →L[ℝ] WithLp 2 (({i // φ₂.weight i = 1} → ℝ) × ({i // ¬φ₂.weight i = 1} → ℝ)))
      (d : G →L[ℝ] EuclideanSpace ℝ (Fin m)) (V' : Set G),
      HasStrictFDerivAt (fun z ↦ φ₂.splitCoord (φ₂.coord (φ₂.toChart (ι z)))) χ' 0 ∧
      (d.prod (WithLp.fstL 2 ℝ _ _ ∘L χ')).IsInvertible ∧
      φ₂.splitCoord (φ₂.coord (φ₂.toChart (ι 0))) =
        WithLp.toLp 2 (0, (φ₂.splitCoord (φ₂.coord (φ₂.toChart y₄))).snd) ∧
      V' ∈ 𝓝 0 ∧ (∀ z ∈ V', ι z ∈ V ∧ ι z ∈ hX.flow.stableSet q₃ ∧ f (ι z) = f y₄) ∧
      (∀ z ∈ V', ∀ z' ∈ V', ∀ t t' : ℝ,
        splitQuadraticFlow t (φ₂.splitCoord (φ₂.coord (φ₂.toChart (ι z)))) =
          splitQuadraticFlow t' (φ₂.splitCoord (φ₂.coord (φ₂.toChart (ι z')))) → z = z') ∧
      ∀ V'' ∈ 𝓝 (0 : G), ∀ᶠ w in 𝓝 y₄, w ∈ hX.flow.stableSet q₃ → f w = f y₄ →
        ∃ z ∈ V'', ι z = w := by
  obtain ⟨G, ι, χ', hι0, hι, hιs, hχ, hχs, hdim, hinj, hexh⟩ :=
    h.exists_stableSet_level_param_of_ne hf (by rintro rfl; omega) φ₂ hy₄ hy₄φ hloc₄
  obtain ⟨d, hd⟩ := ContinuousLinearMap.exists_isInvertible_prod_of_surjective
    (F := EuclideanSpace ℝ (Fin m)) hχs
    (by have := φ₂.finrank_fst_splitCoord_add_manifoldMorseIndex
        rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨V', hV'0, hV', hχV⟩ := φ₂.exists_mem_nhds_eq_of_splitQuadraticFlow_eq hι
    (hι0 ▸ hy₄φ) (hι0 ▸ hιs) hinj (hι0 ▸ hV)
  refine ⟨G, ι, χ', d, V', hχ, hd, ?_, hV'0, fun z hz ↦ ?_, hχV, hexh⟩
  · rw [hι0]
    exact WithLp.ofLp_injective 2 (Prod.ext (by simpa using hloc₄.self_of_nhds hy₄.1) (by simp))
  · obtain ⟨h₁, h₂, h₃⟩ := hV' z hz
    exact ⟨h₁, h₂, hι0 ▸ h₃⟩

/-- **Gluing a twice-broken trajectory through two Morse boxes.** Let `p`, `q₁`, `q₂`, `q₃` be
critical points of a Morse function with `ind p = ind q₁ + 1 = ind q₂ + 2` and
`ind q₂ = ind q₃ + m + 1`, for a Morse–Smale adapted pseudo-gradient `X` that is linear in Morse
charts `φ₁` at `q₁` and `φ₂` at `q₂`. Consider a broken trajectory from `p` to `q₃` through `q₁` and
`q₂`: it enters the first box at a point `y₁` of `W^u(p) ∩ W^s(q₁)`, leaves it at a point `y₂` of
`W^u(q₁) ∩ W^s(q₂)`, which the flow carries at time `T` to the point `y₃` where it enters the second
box, and leaves the second box at a point `y₄` of `W^u(q₂) ∩ W^s(q₃)`. The first box is read with
Euclidean norms on the two factors of the split coordinates of `φ₁`, of radius `ε`, and the second
with the sup norms of `φ₂`, of radius `δ`.

The theorem provides the entrance trace `y ↦ (g y, y)` of `W^u(p)` in the first box, and maps `g₂`
and `k` describing the entrance and exit faces of the second box, such that, writing `P(r, v)` for
the split coordinates in `φ₂` of the point carried by the flow at time `T` from the point
`(r g(r v), v)` of the first box, and `E(r, v)` for the entrance point into the second box of its
model orbit:

* the closure of the union over `(r, t)` in a closed ball of `ℝ × ℝᵐ` of the arcs
  `splitGluingPairs δ r₀ (g₂ (r, ·)) (k (t, ·))` is homeomorphic to `[0, r₀]` times this ball, the
  broken pairs sitting at gluing parameter `0`;
* the entrance points of the broken pairs and of the arcs of the member `(r, t)` are points
  `E(r, v)` with `v` on the Euclidean sphere of radius `ε`, in a prescribed neighbourhood `O` of the
  exit direction of `y₂`, and their exit points are those of points of `W^s(q₃) ∩ {f = f y₄}` in a
  prescribed neighbourhood `V` of `y₄`;
* conversely, for `(r, v)` near `(0, w₀)`, `w₀` the exit direction of `y₂`, with `‖v‖ = ε`, and
  `w ∈ W^s(q₃) ∩ {f = f y₄}` near `y₄`, if the passage map of the second box joins `E(r, v)` to the
  exit point of `w`, then this pair lies on the arc of a member `(r, t)`.

For `0 < r` the point `(r g(r v), v)` lies on the model orbit entering the first box at
`(g(r v), r v)`, on the trace of `W^u(p)`, and for `r = 0` it is the point `(0, v)` of the unstable
plane of `q₁`. So the two gluing parameters, `r` at the first break and the second-box parameter at
the second, give the local model of the corner of the compactified space of trajectories from `p`
to `q₃` at a trajectory broken at `q₁` and `q₂`, with a codimension-two stratum when `m = 0`. -/
theorem IsMorseSmale.exists_homeomorph_closure_biUnion_splitGluingPairs_corner
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {p q₁ q₂ q₃ y₁ y₂ y₃ y₄ : M} {m : ℕ}
    (hpq₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q₁ + 1)
    (hq₁q₂ : manifoldMorseIndex 𝓘(ℝ, E) f q₁ = manifoldMorseIndex 𝓘(ℝ, E) f q₂ + 1)
    (hq₂q₃ : manifoldMorseIndex 𝓘(ℝ, E) f q₂ = manifoldMorseIndex 𝓘(ℝ, E) f q₃ + m + 1)
    (φ₁ : MorseChart E f q₁) (φ₂ : MorseChart E f q₂)
    (hφ₁ : ∀ y ∈ φ₁.toChart.source, φ₁.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁.toChart y (X y)) =
      fun i ↦ -(φ₁.weight i * φ₁.coord (φ₁.toChart y) i))
    (hφ₂ : ∀ y ∈ φ₂.toChart.source, φ₂.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₂.toChart y (X y)) =
      fun i ↦ -(φ₂.weight i * φ₂.coord (φ₂.toChart y) i))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ₁.coord.symm z ∈ φ₁.toChart.target)
    (hδ₂ : ∀ z, ‖z‖ ≤ 2 * δ → φ₂.coord.symm z ∈ φ₂.toChart.target)
    (hy₁ : y₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q₁) (hy₁φ : y₁ ∈ φ₁.toChart.source)
    (hloc₁ : ∀ᶠ w in 𝓝 y₁, w ∈ hX.flow.stableSet q₁ →
      (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).snd = 0)
    (hy₁ε : ‖(WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₁))).fst :
      EuclideanSpace ℝ {i // φ₁.weight i = 1})‖ = ε)
    (hy₂ : y₂ ∈ hX.flow.unstableSet q₁ ∩ hX.flow.stableSet q₂) (hy₂φ : y₂ ∈ φ₁.toChart.source)
    (hloc₂ : ∀ᶠ w in 𝓝 y₂, w ∈ hX.flow.unstableSet q₁ →
      (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).fst = 0)
    (hy₂ε : ‖(WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd :
      EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})‖ = ε)
    {T : ℝ} (hT : hX.flow T y₂ = y₃) (hy₃φ : y₃ ∈ φ₂.toChart.source)
    (hloc₃ : ∀ᶠ w in 𝓝 y₃, w ∈ hX.flow.stableSet q₂ →
      (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).snd = 0)
    (hy₃δ : ‖(φ₂.splitCoord (φ₂.coord (φ₂.toChart y₃))).fst‖ = δ)
    (hy₄ : y₄ ∈ hX.flow.unstableSet q₂ ∩ hX.flow.stableSet q₃) (hy₄φ : y₄ ∈ φ₂.toChart.source)
    (hloc₄ : ∀ᶠ w in 𝓝 y₄, w ∈ hX.flow.unstableSet q₂ →
      (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).fst = 0)
    (hy₄δ : ‖(φ₂.splitCoord (φ₂.coord (φ₂.toChart y₄))).snd‖ = δ)
    {U V : Set M} {O : Set (EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})} (hU : U ∈ 𝓝 y₁)
    (hO : O ∈ 𝓝 (WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd))
    (hV : V ∈ 𝓝 y₄) :
    ∃ (r₀ ρ s₀ : ℝ) (hr₀ : 0 < r₀) (_ : 0 < ρ) (_ : 0 < s₀)
      (g : EuclideanSpace ℝ {i // ¬φ₁.weight i = 1} → EuclideanSpace ℝ {i // φ₁.weight i = 1})
      (g₂ : ℝ × ({i // ¬φ₂.weight i = 1} → ℝ) → {i // φ₂.weight i = 1} → ℝ)
      (k : EuclideanSpace ℝ (Fin m) × ({i // φ₂.weight i = 1} → ℝ) → {i // ¬φ₂.weight i = 1} → ℝ),
      g 0 = WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₁))).fst ∧
      g₂ 0 = (φ₂.splitCoord (φ₂.coord (φ₂.toChart y₃))).fst ∧
      k 0 = (φ₂.splitCoord (φ₂.coord (φ₂.toChart y₄))).snd ∧
      (∀ y, ‖y‖ ≤ s₀ → ‖g y‖ = ε ∧ ∃ w ∈ U, w ∈ hX.flow.unstableSet p ∧ f w = f y₁ ∧
        splitQuadraticFlow (splitEntryTime ε (WithLp.toLp 2
            (WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).fst,
              WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).snd)))
          (WithLp.toLp 2 (WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).fst,
            WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).snd)) =
          WithLp.toLp 2 (g y, y)) ∧
      (∃ e : (Icc 0 r₀ ×ˢ closedBall (0 : ℝ × EuclideanSpace ℝ (Fin m)) ρ :
          Set (ℝ × (ℝ × EuclideanSpace ℝ (Fin m)))) ≃ₜ
          closure (⋃ q ∈ closedBall (0 : ℝ × EuclideanSpace ℝ (Fin m)) ρ,
            splitGluingPairs δ r₀ (fun y ↦ g₂ (q.1, y)) (fun x ↦ k (q.2, x))),
        (∀ w, (e.symm w : ℝ × (ℝ × EuclideanSpace ℝ (Fin m))).1 = ‖w.val.1.snd‖ / δ) ∧
        (∀ q : (Icc 0 r₀ ×ˢ closedBall (0 : ℝ × EuclideanSpace ℝ (Fin m)) ρ :
            Set (ℝ × (ℝ × EuclideanSpace ℝ (Fin m)))),
          0 < (q : ℝ × (ℝ × EuclideanSpace ℝ (Fin m))).1 → (e q).val ∈ splitGluingPairs δ r₀
            (fun y ↦ g₂ ((q : ℝ × (ℝ × EuclideanSpace ℝ (Fin m))).2.1, y))
            (fun x ↦ k ((q : ℝ × (ℝ × EuclideanSpace ℝ (Fin m))).2.2, x))) ∧
        ∀ q (hq : q ∈ closedBall (0 : ℝ × EuclideanSpace ℝ (Fin m)) ρ),
          (e ⟨(0, q), left_mem_Icc.2 hr₀.le, hq⟩).val =
            (WithLp.toLp 2 (g₂ (q.1, 0), 0), WithLp.toLp 2 (0, k (q.2, 0)))) ∧
      closure (⋃ q ∈ closedBall (0 : ℝ × EuclideanSpace ℝ (Fin m)) ρ,
          splitGluingPairs δ r₀ (fun y ↦ g₂ (q.1, y)) (fun x ↦ k (q.2, x))) =
        (⋃ q ∈ closedBall (0 : ℝ × EuclideanSpace ℝ (Fin m)) ρ,
          splitGluingPairs δ r₀ (fun y ↦ g₂ (q.1, y)) (fun x ↦ k (q.2, x))) ∪
        (fun q ↦ (WithLp.toLp 2 (g₂ (q.1, 0), 0), WithLp.toLp 2 (0, k (q.2, 0)))) ''
          closedBall (0 : ℝ × EuclideanSpace ℝ (Fin m)) ρ ∧
      (∀ q ∈ closedBall (0 : ℝ × EuclideanSpace ℝ (Fin m)) ρ,
        (∃ v ∈ O, ‖v‖ = ε ∧
          splitQuadraticFlow (splitEntryTime δ
            (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
              (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (WithLp.toLp 2
                (WithLp.ofLp (q.1 • g (q.1 • v)), WithLp.ofLp v))))))))))
            (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
              (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (WithLp.toLp 2
                (WithLp.ofLp (q.1 • g (q.1 • v)), WithLp.ofLp v))))))))) =
            WithLp.toLp 2 (g₂ (q.1, 0), 0)) ∧
        ∃ w ∈ V, w ∈ hX.flow.stableSet q₃ ∧ f w = f y₄ ∧
          splitQuadraticFlow (splitExitTime δ (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))))
            (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))) = WithLp.toLp 2 (0, k (q.2, 0))) ∧
      (∀ q ∈ closedBall (0 : ℝ × EuclideanSpace ℝ (Fin m)) ρ,
        ∀ a ∈ splitGluingPairs δ r₀ (fun y ↦ g₂ (q.1, y)) (fun x ↦ k (q.2, x)),
        (∃ v ∈ O, ‖v‖ = ε ∧ splitQuadraticFlow (splitEntryTime δ
          (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
            (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (WithLp.toLp 2
              (WithLp.ofLp (q.1 • g (q.1 • v)), WithLp.ofLp v))))))))))
          (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
            (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (WithLp.toLp 2
              (WithLp.ofLp (q.1 • g (q.1 • v)), WithLp.ofLp v))))))))) = a.1) ∧
        ∃ w ∈ V, w ∈ hX.flow.stableSet q₃ ∧ f w = f y₄ ∧
          splitQuadraticFlow (splitExitTime δ (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))))
            (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))) = a.2) ∧
      ∀ᶠ x : (ℝ × EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}) × M in
        𝓝 ((0, WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd), y₄),
        ‖x.1.2‖ = ε → x.2 ∈ hX.flow.stableSet q₃ → f x.2 = f y₄ →
        (splitQuadraticFlow (splitEntryTime δ
          (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
            (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (WithLp.toLp 2
              (WithLp.ofLp (x.1.1 • g (x.1.1 • x.1.2)), WithLp.ofLp x.1.2))))))))))
          (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
            (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (WithLp.toLp 2
              (WithLp.ofLp (x.1.1 • g (x.1.1 • x.1.2)), WithLp.ofLp x.1.2)))))))))).snd ≠ 0 →
        splitPassage δ (splitQuadraticFlow (splitEntryTime δ
          (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
            (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (WithLp.toLp 2
              (WithLp.ofLp (x.1.1 • g (x.1.1 • x.1.2)), WithLp.ofLp x.1.2))))))))))
          (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
            (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (WithLp.toLp 2
              (WithLp.ofLp (x.1.1 • g (x.1.1 • x.1.2)), WithLp.ofLp x.1.2)))))))))) =
          splitQuadraticFlow (splitExitTime δ (φ₂.splitCoord (φ₂.coord (φ₂.toChart x.2))))
            (φ₂.splitCoord (φ₂.coord (φ₂.toChart x.2))) →
        ∃ t, (x.1.1, t) ∈ closedBall (0 : ℝ × EuclideanSpace ℝ (Fin m)) ρ ∧
          (splitQuadraticFlow (splitEntryTime δ
            (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
              (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (WithLp.toLp 2
                (WithLp.ofLp (x.1.1 • g (x.1.1 • x.1.2)), WithLp.ofLp x.1.2))))))))))
            (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
              (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (WithLp.toLp 2
                (WithLp.ofLp (x.1.1 • g (x.1.1 • x.1.2)), WithLp.ofLp x.1.2))))))))),
            splitQuadraticFlow (splitExitTime δ (φ₂.splitCoord (φ₂.coord (φ₂.toChart x.2))))
              (φ₂.splitCoord (φ₂.coord (φ₂.toChart x.2)))) ∈
            splitGluingPairs δ r₀ (fun y ↦ g₂ (x.1.1, y)) (fun x' ↦ k (t, x')) := by
  -- Outline: build the four inputs of the two-box model, apply
  -- `TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`, and translate its
  -- conclusions from parameters of the discs to points of the sphere and of the level cut.
  have hy₂fst : (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).fst = 0 := hloc₂.self_of_nhds hy₂.1
  have hy₃ : y₃ ∈ hX.flow.unstableSet q₁ ∩ hX.flow.stableSet q₂ :=
    hT ▸ hX.flow.isInvariant_unstableSet_inter_stableSet q₁ q₂ T hy₂
  have hy₃snd : (φ₂.splitCoord (φ₂.coord (φ₂.toChart y₃))).snd = 0 := hloc₃.self_of_nhds hy₃.2
  -- The inputs of the model gluing: the entrance trace of `W^u(p)`, the exit directions from the
  -- first box, the injectivity of the reading in the second box, and the exit trace of `W^s(q₃)`.
  obtain ⟨s₀, hs₀, K, g, hg, hg₀, hgpts⟩ :=
    exists_entranceGraph h hf hpq₁ φ₁ hε hy₁ hy₁φ hloc₁ hy₁ε hU
  obtain ⟨F, σ, σ', hσ, hσ0, hσε, hinv, hcov⟩ :=
    exists_exitDirection h hf hq₁q₂ φ₁ φ₂ hφ₁ hε hε₂ hy₂ hy₂φ hloc₂ hy₂ε hT hy₃φ hloc₃
  obtain ⟨A, hA, hΨA⟩ := exists_mem_nhds_eq_of_splitEntryTime_eq (hX := hX) φ₁ φ₂ hφ₁ hφ₂ hε hδ
    hε₂ hδ₂ hy₂φ hy₂fst hT hy₃φ hy₃snd hy₃δ
  obtain ⟨G, ι, χ', d, V', hχ, hd, hχ₀, hV'0, hV', hχinj, hexh⟩ :=
    exists_exitDisc h hf hq₂q₃ φ₂ hy₄ hy₄φ hloc₄ hV
  -- The flow from the first box to the second.
  set Ψ := fun a ↦ φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T (φ₁.toChart.symm
    (φ₁.coord.symm (φ₁.splitCoord.symm (toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1}
      a))))))) with hΨdef
  have h₀ : toSup {i // φ₁.weight i = 1} {i // ¬φ₁.weight i = 1} (WithLp.toLp 2 (0, σ 0)) =
      φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂)) := by
    rw [hσ0]
    exact toSup_toLp_zero hy₂fst
  have hΨ : HasStrictFDerivAt Ψ (fderiv ℝ Ψ (WithLp.toLp 2 (0, σ 0))) (WithLp.toLp 2 (0, σ 0)) :=
    hX.hasStrictFDerivAt_flow_toSup φ₁ φ₂ hy₂φ (by rw [hT]; exact hy₃φ) h₀
  have hΨ₀ : Ψ (WithLp.toLp 2 (0, σ 0)) =
      WithLp.toLp 2 ((φ₂.splitCoord (φ₂.coord (φ₂.toChart y₃))).fst, 0) := by
    simp only [hΨdef, h₀, φ₁.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart hy₂φ,
      hT]
    exact WithLp.ofLp_injective 2 (Prod.ext rfl (by simpa using hy₃snd))
  have hUc : {q : ℝ × F | σ q.2 ∈ O ∧ ‖σ q.2‖ = ε} ∈ 𝓝 (0 : ℝ × F) := by
    have hσc : ContinuousAt (fun q : ℝ × F ↦ σ q.2) 0 :=
      hσ.continuousAt.comp_of_eq continuousAt_snd rfl
    have h₁ : ∀ᶠ q : ℝ × F in 𝓝 0, σ q.2 ∈ O :=
      hσc.eventually (p := (· ∈ O)) (by beta_reduce; rw [Prod.snd_zero, hσ0]; exact hO)
    have h₂ : ∀ᶠ q : ℝ × F in 𝓝 0, ‖σ q.2‖ = ε :=
      (continuous_snd.tendsto' (0 : ℝ × F) 0 rfl).eventually hσε
    exact h₁.and h₂
  have hχV : ∀ z ∈ V', ∀ z' ∈ V',
      splitQuadraticFlow (splitExitTime δ (φ₂.splitCoord (φ₂.coord (φ₂.toChart (ι z)))))
          (φ₂.splitCoord (φ₂.coord (φ₂.toChart (ι z)))) =
        splitQuadraticFlow (splitExitTime δ (φ₂.splitCoord (φ₂.coord (φ₂.toChart (ι z')))))
          (φ₂.splitCoord (φ₂.coord (φ₂.toChart (ι z')))) → d z = d z' :=
    fun z hz z' hz' heq ↦ by rw [hχinj z hz z' hz' _ _ heq]
  obtain ⟨r₀, ρ, hr₀, hρ, g₂, k, hg₂, hk, he, hcl, hbroken, hpairs, hev⟩ :=
    TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_corner hg (closedBall_mem_nhds 0 hs₀)
      (fun y hy ↦ (hgpts y hy).1) hε hσ hσε hΨ hinv hΨ₀ hy₃δ (hσ0 ▸ hA) hΨA hχ
      d.hasStrictFDerivAt hd hχ₀ (map_zero d) hy₄δ hδ hUc hV'0 hχV
  refine ⟨r₀, ρ, s₀, hr₀, hρ, hs₀, g, g₂, k, hg₀, hg₂, hk,
    fun y hy ↦ hgpts y (mem_closedBall_zero_iff.2 hy), he, hcl, fun q hq ↦ ?_,
    fun q hq a ha ↦ ?_, ?_⟩
  · obtain ⟨⟨h', ⟨hh'O, hh'ε⟩, hh'e⟩, z, hz, -, hze⟩ := hbroken q hq
    obtain ⟨hzV, hzs, hzf⟩ := hV' z hz
    exact ⟨⟨σ h', hh'O, hh'ε, hh'e⟩, ι z, hzV, hzs, hzf, hze⟩
  · obtain ⟨⟨h', ⟨hh'O, hh'ε⟩, hh'e⟩, z, hz, -, hze⟩ := hpairs q hq a ha
    obtain ⟨hzV, hzs, hzf⟩ := hV' z hz
    exact ⟨⟨σ h', hh'O, hh'ε, hh'e⟩, ι z, hzV, hzs, hzf, hze⟩
  · -- Points of the sphere near `w₀` and of the level cut near `y₄` come from small parameters.
    obtain ⟨B, hB, C, hC, hBC⟩ := mem_nhds_prod_iff.1 hev
    obtain ⟨B₁, hB₁, B₂, hB₂, hB₁₂⟩ := mem_nhds_prod_iff.1 hB
    have hB₁' : ∀ᶠ r : ℝ in 𝓝 0, r ∈ B₁ := hB₁
    filter_upwards [(hB₁'.prodMk_nhds (hcov B₂ hB₂)).prodMk_nhds (hexh C hC)] with
      x ⟨⟨hr, hv⟩, hw⟩ hxε hxs hxf hne hpass
    obtain ⟨h', hh'B, hσh'⟩ := hv hxε
    obtain ⟨z, hzC, hιz⟩ := hw hxs hxf
    obtain ⟨hball, hgood⟩ := hBC (mk_mem_prod (hB₁₂ (mk_mem_prod hr hh'B)) hzC)
    simp only [hΨdef, toSup_toLp, hσh', hιz] at hball hgood
    exact ⟨d z, hball, hgood hne hpass⟩

end IsAdaptedPseudoGradient

end TauCeti
