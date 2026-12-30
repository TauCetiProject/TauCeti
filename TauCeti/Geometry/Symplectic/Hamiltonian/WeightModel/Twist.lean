/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.Gradient
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.Calculus.ContDiff.Even.Smooth
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Calculus.Hadamard.Basic
import TauCeti.Topology.Algebra.Module.AddSMul

/-!
# Moment twists of the weight model

On `ℂ^ι = EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`, with the standard symplectic form `ω`, the
rotation torus acts by `weightRotation θ` and has moment map the half squared radii
`s(q, p) = ((q_i² + p_i²) / 2)_i` (`TauCeti.halfSqRadii`), up to sign and a choice of weights. This
is the local model of a symplectic toric manifold near a fixed point. This file describes the
smooth maps of `ℂ^ι` which commute with every rotation, preserve `s` and preserve `ω`: near every
point they are *moment twists by gradients*

`Ψ x = weightRotation (k (s x)) x`, with `k = ∇F` for a smooth function `F` of `s`

(`TauCeti.exists_hasFDerivAt_eq_weightRotation_halfSqRadii`). Over the interior of the moment
polytope of a symplectic toric manifold, where the action is free, the analogous statement is
`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_hasFDerivAt_eventually_eq_momentTwist`; the
point here is that it also holds at the points with vanishing coordinates, whose stabilizers are
nontrivial. This is the form in which automorphisms of a toric manifold near a fixed point are
read in a weight chart (`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelChart`), as needed
to compare local isomorphisms of toric manifolds over neighbourhoods of the vertices of their
moment polytopes.

**Rotations by angles depending on the radii.** For a map `θ : ℝ^ι → ℝ^ι` differentiable at `s x`,
the map `Ψ y = weightRotation (θ (s y)) y` pulls `ω` back at `x` to

`ω(v, w) + dθ(ds w) ⬝ ds v - dθ(ds v) ⬝ ds w`

(`TauCeti.stdSymplecticForm_fderiv_weightRotation_halfSqRadii`). So `Ψ` is symplectic exactly
where `dθ` is symmetric on the image of `ds`, for instance when `θ` is a gradient
(`TauCeti.stdSymplecticForm_fderiv_weightRotation_halfSqRadii_of_hasFDerivAt`).

**Smooth invariant functions.** A smooth function on `ℂ^ι` invariant under all rotations is a
smooth function of `s` (`TauCeti.exists_contDiff_eq_comp_halfSqRadii`), and the same holds near any
value of `s` for a function given only on the preimage of an open set
(`TauCeti.exists_contDiff_eventually_eq_comp_halfSqRadii`). This is Schwarz's theorem for the
standard torus, `ContDiff.exists_contDiff_apply_norm_sq_eq`, read in the real coordinates of the
weight model.

**The classification.** Let `Φ` be smooth, equivariant, `s`-preserving and symplectic over an open
set `W` of values of `s`. Writing `z_i = q_i + i p_i`, each product `z_i(Φ x) conj z_i(x)` is a
smooth invariant function, hence a smooth function `G_i(s x)`. It vanishes where `z_i(x) = 0`, so
Hadamard division by the coordinate `c_i` on the closed orthant
(`ContDiff.exists_eventually_eq_smul_of_eventually_eq_zero`) gives `G_i(c) = c_i H_i(c)` with
`H_i` smooth, and `|H_i| = 2` since `Φ` preserves `|z_i|`. A smooth local phase
(`TauCeti.exists_eventually_contDiffAt_eq_norm_mul_exp_ofReal_mul_I`) writes `H_i = 2 e^{i θ_i}`
with `θ_i` smooth, and then `Φ x = weightRotation (θ (s x)) x`, also where `z_i(x) = 0`. By the
pullback formula `dθ` is symmetric at the points where every coordinate is nonzero, so by
continuity on the whole closed orthant near `s x₀`. The derivative of `θ` is thus only known to
be symmetric on a closed region, not on an open set, and the Poincaré lemma relative to a
star-convex subset
(`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_dotProduct_comm_of_subset`)
gives a function `F`, smooth on a ball, with gradient `θ` on its part in the orthant. The gradient
of `F` is then a smooth map `k` on the ball which agrees with `θ` on the orthant, where the values
of `s` lie.

**In moment-map coordinates.** For weights `α_i ∈ 𝔱*` such that `ξ ↦ (α_i(ξ))_i` maps `𝔱` onto
`ℝ^ι`, the moment map of the action of `𝔱` is `μ = weightMomentMap α = -Σ_i s_i α_i`, and the
covectors `b_j` dual to `α` read `s` off `μ`. So the classification applies to maps defined over
the preimage of an open set of `𝔱*`, which commute with the action of `𝔱` and preserve `μ`: near
every point `Φ x = weightRotation (α (k (μ x))) x` with `k : 𝔱* → 𝔱` the gradient of a smooth
function (`TauCeti.exists_hasFDerivAt_eq_weightRotation_weightMomentMap`). The preimages under `μ`
of the neighbourhoods of `0 ∈ 𝔱*` are small near `0 ∈ ℂ^ι`
(`TauCeti.exists_isOpen_preimage_weightMomentMap_subset`), so this applies near the origin of a
weight chart.

## Main results

* `TauCeti.fderiv_weightRotation_comp_apply`: the derivative of the rotation of a map into `ℂ^ι` by
  varying angles.
* `TauCeti.stdSymplecticForm_fderiv_weightRotation_comp`: the pullback of `ω` by the rotation of a
  map into `ℂ^ι` by varying angles.
* `TauCeti.stdSymplecticForm_fderiv_weightRotation_halfSqRadii`: the pullback of `ω` by a rotation
  by angles depending on the radii.
* `TauCeti.stdSymplecticForm_fderiv_weightRotation_halfSqRadii_of_hasFDerivAt`: rotations by
  gradients of functions of the radii are symplectic.
* `TauCeti.exists_contDiff_eq_comp_halfSqRadii`: invariant smooth functions are smooth functions
  of the half squared radii.
* `TauCeti.exists_contDiffAt_eventually_eq_weightRotation_halfSqRadii`: equivariant smooth maps
  preserving the half squared radii are, near every point, rotations by smooth angles.
* `TauCeti.exists_hasFDerivAt_eq_weightRotation_halfSqRadii`: equivariant symplectomorphisms
  preserving the half squared radii are, near every point, rotations by gradients.
* `TauCeti.exists_hasFDerivAt_eq_weightRotation_weightMomentMap`: the same in the coordinates of
  the moment map of linearly independent weights.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230 (automorphisms of the local models
  of toric manifolds as twists by gradients of smooth functions).
* G. W. Schwarz, *Smooth functions invariant under the action of a compact Lie group*, Topology
  14 (1975), 63–68.
-/

public section

noncomputable section

open Real Set Filter Topology
open ContinuousLinearMap (proj)
open scoped ContDiff

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-! ### Rotations by angles depending on the radii -/

section Twist

variable {θ : (ι → ℝ) → ι → ℝ} {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}

/-- The map `y ↦ weightRotation (θ (halfSqRadii y)) y`, rotating each point by angles depending on
its half squared radii, is differentiable at `x` when `θ` is differentiable at the half squared
radii of `x`. -/
theorem differentiableAt_weightRotation_halfSqRadii (hθ : DifferentiableAt ℝ θ (halfSqRadii x)) :
    DifferentiableAt ℝ (fun y ↦ weightRotation (θ (halfSqRadii y)) y) x :=
  (contDiff_weightRotation (n := 1).differentiable one_ne_zero _).comp x
    ((hθ.comp x (contDiff_halfSqRadii.differentiable one_ne_zero x)).prodMk differentiableAt_id)

/-- The derivative of a rotation with varying angles: for `f : E → ℂ^ι` and `θ : E → ℝ^ι`
differentiable at `e`, the derivative of `y ↦ weightRotation (θ y) (f y)` sends `v` to the rotation
of `df v` plus the infinitesimal rotation, at the rotated point, by the variation `dθ v` of the
angles. -/
theorem fderiv_weightRotation_comp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : E → ι → ℝ} {f : E → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} {e : E}
    (hθ : DifferentiableAt ℝ θ e) (hf : DifferentiableAt ℝ f e) (v : E) :
    fderiv ℝ (fun y ↦ weightRotation (θ y) (f y)) e v =
      weightRotation (θ e) (fderiv ℝ f e v) +
        weightGenerator (fderiv ℝ θ e v) (weightRotation (θ e) (f e)) := by
  have hR := (contDiff_weightRotation (ι := ι) (n := 1).differentiable one_ne_zero
    (θ e, f e)).hasFDerivAt
  have h := (HasFDerivAt.comp (f := fun y ↦ (θ y, f y)) e hR
    (hθ.hasFDerivAt.prodMk hf.hasFDerivAt)).fderiv
  simp only [Function.comp_def] at h
  simp only [h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderiv_weightRotation_apply]

/-- The derivative of the rotation `y ↦ weightRotation (θ (halfSqRadii y)) y` by angles depending
on the half squared radii `s`: it sends `v` to the rotated vector plus the infinitesimal rotation,
at the rotated point, by the variation `dθ (ds v)` of the angles. -/
theorem fderiv_weightRotation_halfSqRadii_apply (hθ : DifferentiableAt ℝ θ (halfSqRadii x))
    (v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    fderiv ℝ (fun y ↦ weightRotation (θ (halfSqRadii y)) y) x v =
      weightRotation (θ (halfSqRadii x)) v +
        weightGenerator (fderiv ℝ θ (halfSqRadii x) (fderiv ℝ halfSqRadii x v))
          (weightRotation (θ (halfSqRadii x)) x) := by
  have hs := contDiff_halfSqRadii (ι := ι) (n := 1).differentiable one_ne_zero x
  have h := fderiv_weightRotation_comp_apply (hθ.comp x hs) differentiableAt_id v
  simpa only [fderiv_comp x hθ hs, id_eq, fderiv_id, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, Function.comp_apply] using h

/-- **The pullback of the standard form by a rotation with varying angles.** Let `f : E → ℂ^ι` and
`θ : E → ℝ^ι` be differentiable at `e`. For the half squared radii `s`, the map
`Ψ y = weightRotation (θ y) (f y)` satisfies

`ω(dΨ v, dΨ w) = ω(df v, df w) + dθ(w) ⬝ d(s ∘ f)(v) - dθ(v) ⬝ d(s ∘ f)(w)`

at `e`. -/
theorem stdSymplecticForm_fderiv_weightRotation_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {θ : E → ι → ℝ} {f : E → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} {e : E}
    (hθ : DifferentiableAt ℝ θ e) (hf : DifferentiableAt ℝ f e) (v w : E) :
    stdSymplecticForm (fderiv ℝ (fun y ↦ weightRotation (θ y) (f y)) e v)
        (fderiv ℝ (fun y ↦ weightRotation (θ y) (f y)) e w) =
      stdSymplecticForm (fderiv ℝ f e v) (fderiv ℝ f e w) +
        (fderiv ℝ θ e w ⬝ᵥ fderiv ℝ (fun y ↦ halfSqRadii (f y)) e v -
          fderiv ℝ θ e v ⬝ᵥ fderiv ℝ (fun y ↦ halfSqRadii (f y)) e w) := by
  have hs := ((contDiff_halfSqRadii (ι := ι) (n := 1).differentiable one_ne_zero
    (f e)).hasFDerivAt.comp e hf.hasFDerivAt).fderiv
  simp only [Function.comp_def] at hs
  simp only [fderiv_weightRotation_comp_apply hθ hf, hs, ContinuousLinearMap.comp_apply]
  set a := fderiv ℝ θ e v
  set b := fderiv ℝ θ e w
  set t := θ e
  set x := f e
  set v' := fderiv ℝ f e v
  set w' := fderiv ℝ f e w
  simp only [stdSymplecticForm_euclideanSpace_apply, dotProduct, fderiv_halfSqRadii_apply,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, weightRotation_apply_fst,
    weightRotation_apply_snd, weightGenerator_apply_fst, weightGenerator_apply_snd]
  linear_combination (v'.1 i * w'.2 i - v'.2 i * w'.1 i +
    b i * (x.1 i * v'.1 i + x.2 i * v'.2 i) -
      a i * (x.1 i * w'.1 i + x.2 i * w'.2 i)) * sin_sq_add_cos_sq (t i)

/-- **The pullback of the standard form by a rotation depending on the radii.** For the half
squared radii `s` and angles `θ` differentiable at `s x`, the map
`Ψ y = weightRotation (θ (s y)) y` pulls the standard symplectic form back to

`ω(v, w) + dθ(ds w) ⬝ ds v - dθ(ds v) ⬝ ds w`

at `x`. So `Ψ` is symplectic at `x` exactly when `dθ` is symmetric on the image of `ds`. -/
theorem stdSymplecticForm_fderiv_weightRotation_halfSqRadii
    (hθ : DifferentiableAt ℝ θ (halfSqRadii x)) (v w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    stdSymplecticForm (fderiv ℝ (fun y ↦ weightRotation (θ (halfSqRadii y)) y) x v)
        (fderiv ℝ (fun y ↦ weightRotation (θ (halfSqRadii y)) y) x w) =
      stdSymplecticForm v w +
        (fderiv ℝ θ (halfSqRadii x) (fderiv ℝ halfSqRadii x w) ⬝ᵥ fderiv ℝ halfSqRadii x v -
          fderiv ℝ θ (halfSqRadii x) (fderiv ℝ halfSqRadii x v) ⬝ᵥ fderiv ℝ halfSqRadii x w) := by
  have hs := contDiff_halfSqRadii (ι := ι) (n := 1).differentiable one_ne_zero x
  have h := stdSymplecticForm_fderiv_weightRotation_comp (hθ.comp x hs) differentiableAt_id v w
  simpa only [fderiv_comp x hθ hs, id_eq, fderiv_id, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, Function.comp_apply] using h

/-- **Rotations by gradients of functions of the radii are symplectic.** If `k` is differentiable
at the half squared radii `s x` of `x` and is the gradient of a function `F` near `s x`, then
`y ↦ weightRotation (k (s y)) y` preserves the standard symplectic form at `x`. -/
theorem stdSymplecticForm_fderiv_weightRotation_halfSqRadii_of_hasFDerivAt
    {k : (ι → ℝ) → ι → ℝ} {F : (ι → ℝ) → ℝ} (hk : DifferentiableAt ℝ k (halfSqRadii x))
    (hF : ∀ᶠ c in 𝓝 (halfSqRadii x), HasFDerivAt F (∑ j, k c j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) c)
    (v w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    stdSymplecticForm (fderiv ℝ (fun y ↦ weightRotation (k (halfSqRadii y)) y) x v)
        (fderiv ℝ (fun y ↦ weightRotation (k (halfSqRadii y)) y) x w) =
      stdSymplecticForm v w := by
  rw [stdSymplecticForm_fderiv_weightRotation_halfSqRadii hk,
    fderiv_dotProduct_comm_of_eventually_hasFDerivAt hk hF, sub_self, add_zero]

end Twist

/-! ### Smooth invariant functions on the weight model -/

section Invariant

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Schwarz's theorem for the weight model.** A smooth function on `ℂ^ι` invariant under all
rotations `weightRotation θ` is a smooth function of the half squared radii. -/
theorem exists_contDiff_eq_comp_halfSqRadii {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → F}
    (hf : ContDiff ℝ ∞ f) (hinv : ∀ θ x, f (weightRotation θ x) = f x) :
    ∃ g : (ι → ℝ) → F, ContDiff ℝ ∞ g ∧ ∀ x, f x = g (halfSqRadii x) := by
  -- Read `f` in the complex coordinates `z_i = q_i + i p_i`.
  set f' : Unit × (ι → ℂ) → F := fun p ↦ f (complexEuclideanEquivRealProd ι (WithLp.toLp 2 p.2))
  have hf' : ContDiff ℝ ∞ f' := hf.comp ((complexEuclideanEquivRealProd ι).contDiff.comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℂ)).symm.contDiff.comp contDiff_snd))
  -- The torus `ι → Circle` acts on the complex coordinates by the rotations by `arg (c i)`.
  have hinv' : ∀ p (c : ι → Circle) z, f' (p, c • z) = f' (p, z) := by
    intro p c z
    have hc : complexEuclideanEquivRealProd ι (WithLp.toLp 2 (c • z)) =
        weightRotation (fun i ↦ Complex.arg (c i))
          (complexEuclideanEquivRealProd ι (WithLp.toLp 2 z)) := by
      refine ((complexEuclideanEquivRealProd ι).symm.injective (PiLp.ext fun i ↦ ?_)).symm
      rw [← complexCoordCLM_apply, complexCoordCLM_weightRotation, complexCoordCLM_apply,
        ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
      simp [← Circle.coe_exp, Circle.smul_def]
    simp only [f', hc, hinv]
  obtain ⟨G, hG, hGf⟩ := hf'.exists_contDiff_apply_norm_sq_eq hinv'
  refine ⟨fun c ↦ G ((), fun i ↦ 2 * c i), hG.comp (contDiff_const.prodMk
    (contDiff_pi.2 fun i ↦ by fun_prop)), fun x ↦ ?_⟩
  -- `‖z_i‖² = 2 s_i`.
  have h := hGf () ((complexEuclideanEquivRealProd ι).symm x).ofLp
  simp only [f', WithLp.toLp_ofLp, ContinuousLinearEquiv.apply_symm_apply] at h
  rw [← h]
  simp_rw [← norm_complexEuclideanEquivRealProd_symm_apply_sq]

/-- **Schwarz's theorem for the weight model, near a value of the radii.** Let `f` be smooth and
invariant under the rotations on the preimage under the half squared radii of an open set `W`.
Then near each point `c₀` of `W` there is a smooth function `g` on `ℝ^ι` with `f x = g (s x)`
for every `x` whose half squared radii `s x` lie near `c₀`. -/
theorem exists_contDiff_eventually_eq_comp_halfSqRadii {W : Set (ι → ℝ)} (hW : IsOpen W)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → F} (hf : ContDiffOn ℝ ∞ f (halfSqRadii ⁻¹' W))
    (hinv : ∀ θ, ∀ x ∈ halfSqRadii ⁻¹' W, f (weightRotation θ x) = f x) {c₀ : ι → ℝ}
    (hc₀ : c₀ ∈ W) :
    ∃ g : (ι → ℝ) → F, ContDiff ℝ ∞ g ∧
      ∀ᶠ c in 𝓝 c₀, ∀ x, halfSqRadii x = c → f x = g c := by
  -- Cut `f` off by a bump function of the radii supported in `W`.
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW c₀ hc₀
  let ψ : ContDiffBump c₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hψW : tsupport ψ ⊆ W := by
    rw [ψ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by simp only [ψ]; linarith)).trans hεW
  have hψ0 : ∀ c ∉ W, ψ c = 0 := fun c hc ↦ image_eq_zero_of_notMem_tsupport (mt (hψW ·) hc)
  set f' := fun x ↦ ψ (halfSqRadii x) • f x
  have hf' : ContDiff ℝ ∞ f' := by
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hx : halfSqRadii x ∈ W
    · exact (ψ.contDiff.comp contDiff_halfSqRadii).contDiffAt.smul
        (hf.contDiffAt ((hW.preimage continuous_halfSqRadii).mem_nhds hx))
    · -- Off the preimage of `W` the cut-off function vanishes near `x`.
      have hx' : halfSqRadii x ∉ tsupport ψ := mt (hψW ·) hx
      refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_halfSqRadii.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hx')] with y hy
      simp [f', image_eq_zero_of_notMem_tsupport hy]
  have hinv' : ∀ θ x, f' (weightRotation θ x) = f' x := by
    intro θ x
    by_cases hx : halfSqRadii x ∈ W
    · simp only [f', halfSqRadii_weightRotation, hinv θ x hx]
    · simp [f', hψ0 _ hx]
  obtain ⟨g, hg, hfg⟩ := exists_contDiff_eq_comp_halfSqRadii hf' hinv'
  refine ⟨g, hg, ?_⟩
  filter_upwards [Metric.ball_mem_nhds c₀ (by positivity : 0 < ε / 4)] with c hc x hxc
  rw [← hxc, ← hfg x]
  simp only [f', ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hxc ▸ hc)), one_smul]

end Invariant

/-! ### Automorphisms of the weight model are rotations by gradients -/

section Classification

open ComplexConjugate

variable {W : Set (ι → ℝ)}
  {Φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}

/-- For an equivariant smooth map, the products `z_i(Φ x) conj z_i(x)` are
`c_i` times smooth functions `H_i` of the half squared radii `c = s x` near `c₀`. -/
private theorem exists_eventually_complexCoordCLM_mul_conj_eq (hW : IsOpen W)
    (hΦ : ContDiffOn ℝ ∞ Φ (halfSqRadii ⁻¹' W))
    (hrot : ∀ θ, ∀ x ∈ halfSqRadii ⁻¹' W, Φ (weightRotation θ x) = weightRotation θ (Φ x))
    {c₀ : ι → ℝ} (hc₀ : c₀ ∈ W) :
    ∃ H : ι → (ι → ℝ) → ℂ, (∀ i, ∀ᶠ c in 𝓝 c₀, ContDiffAt ℝ ∞ (H i) c) ∧
      ∀ᶠ c in 𝓝 c₀, ∀ x, halfSqRadii x = c →
        ∀ i, complexCoordCLM i (Φ x) * conj (complexCoordCLM i x) = c i * H i c := by
  set f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ι → ℂ :=
    fun x i ↦ complexCoordCLM i (Φ x) * conj (complexCoordCLM i x)
  have hf : ContDiffOn ℝ ∞ f (halfSqRadii ⁻¹' W) := contDiffOn_pi.2 fun i ↦
    ((complexCoordCLM i).contDiff.comp_contDiffOn hΦ).mul
      (Complex.conjCLE.contDiff.comp (complexCoordCLM i).contDiff).contDiffOn
  -- `f` is invariant, since the rotations multiply both factors by the same unit.
  have hinv : ∀ θ, ∀ x ∈ halfSqRadii ⁻¹' W, f (weightRotation θ x) = f x := by
    intro θ x hx
    funext i
    have hu : Complex.exp (θ i * Complex.I) * conj (Complex.exp (θ i * Complex.I)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
      simp
    simp only [f, hrot θ x hx, complexCoordCLM_weightRotation, map_mul]
    linear_combination complexCoordCLM i (Φ x) * conj (complexCoordCLM i x) * hu
  obtain ⟨G, hG, hfG⟩ := exists_contDiff_eventually_eq_comp_halfSqRadii hW hf hinv hc₀
  -- Each coordinate of `G` vanishes on the face `c i = 0` of the orthant.
  have hvan (i : ι) : ∀ᶠ c in 𝓝 c₀, 0 ≤ c → c i = 0 → G c i = 0 := by
    filter_upwards [hfG] with c hc hc0 hci
    obtain ⟨x, rfl⟩ : c ∈ range halfSqRadii := range_halfSqRadii (ι := ι) ▸ hc0
    rw [← hc x rfl]
    simp only [f, complexCoordCLM_apply,
      (complexEuclideanEquivRealProd_symm_apply_eq_zero_iff x i).2 hci, map_zero, mul_zero]
  choose H hH hGH using fun i ↦ ContDiff.exists_eventually_eq_smul_of_eventually_eq_zero
    (k := ⊤) (by simpa using (contDiff_pi.1 hG) i) i (hvan i)
  refine ⟨H, hH, ?_⟩
  filter_upwards [hfG, eventually_all.2 hGH] with c hc hcH x hxc i
  have h := funext_iff.1 (hc x hxc) i
  simp only [f] at h
  rw [h, hcH i (hxc ▸ halfSqRadii_nonneg x), Complex.real_smul]

omit [Fintype ι] in
/-- If `Φ` preserves the radii, the factors `H_i` in the product formula have modulus `2` at points
of the orthant near `c₀` with `c_i > 0`. Continuity of the modulus at `c₀` extends the identity to
`c₀` itself. -/
private theorem norm_eq_two_of_complexCoordCLM_mul_conj_eq {c₀ : ι → ℝ} (hc₀0 : 0 ≤ c₀)
    (hW : W ∈ 𝓝 c₀) (hrad : ∀ x ∈ halfSqRadii ⁻¹' W, halfSqRadii (Φ x) = halfSqRadii x)
    {H : ι → (ι → ℝ) → ℂ} (hΦH : ∀ᶠ c in 𝓝 c₀, ∀ x, halfSqRadii x = c →
      ∀ i, complexCoordCLM i (Φ x) * conj (complexCoordCLM i x) = c i * H i c)
    (i : ι) (hH : ContinuousAt (fun c ↦ ‖H i c‖) c₀) :
    (∀ᶠ c in 𝓝 c₀, 0 ≤ c → 0 < c i → ‖H i c‖ = 2) ∧ ‖H i c₀‖ = 2 := by
  classical
  have hnorm : ∀ᶠ c in 𝓝 c₀, 0 ≤ c → 0 < c i → ‖H i c‖ = 2 := by
    filter_upwards [hΦH, hW] with c hc hcW hc0 hci
    obtain ⟨x, rfl⟩ : c ∈ range halfSqRadii := range_halfSqRadii (ι := ι) ▸ hc0
    -- `‖z_i(Φ x)‖ = ‖z_i(x)‖`, so the left side has norm `‖z_i(x)‖² = 2 c_i`.
    have hn : ‖complexCoordCLM i (Φ x)‖ = ‖complexCoordCLM i x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      simp only [complexCoordCLM_apply, norm_complexEuclideanEquivRealProd_symm_apply_sq,
        hrad x hcW]
    have h := congrArg norm (hc x rfl i)
    rw [norm_mul, norm_mul, Complex.norm_conj, hn, ← sq, complexCoordCLM_apply,
      norm_complexEuclideanEquivRealProd_symm_apply_sq, Complex.norm_real,
      Real.norm_of_nonneg hci.le] at h
    exact mul_left_cancel₀ hci.ne' (h.symm.trans (mul_comm _ _))
  refine ⟨hnorm, ?_⟩
  -- At `c₀`, approach along `c₀ + t eᵢ` with `t > 0`.
  refine eq_of_continuousAt_of_add_smul (R := ℝ) (P := fun c : ι → ℝ ↦ 0 ≤ c ∧ 0 < c i)
    (d := Pi.single i 1) hH
    (hnorm.mono fun c hc h ↦ hc h.1 h.2) fun t ht0 ↦
      ⟨fun j ↦ ?_, by simpa using add_pos_of_nonneg_of_pos (hc₀0 i) ht0⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa using add_nonneg (hc₀0 j) ht0.le
  · simpa [hj] using hc₀0 j

/-- **Equivariant maps preserving the radii are rotations by smooth angles.** Let `W ⊆ ℝ^ι` be
open and let `Φ` be a smooth map, on the points of `ℂ^ι` whose half squared radii `s x` lie in
`W`, which commutes with all rotations `weightRotation θ` and preserves the half squared radii.
Then near every such point `x₀` there are angles `θ`, smooth near `s x₀`, such that
`Φ x = weightRotation (θ (s x)) x` whenever `s x` is near `s x₀`. This holds also at the points
with vanishing coordinates, and needs no symplectic hypothesis. -/
theorem exists_contDiffAt_eventually_eq_weightRotation_halfSqRadii (hW : IsOpen W)
    (hΦ : ContDiffOn ℝ ∞ Φ (halfSqRadii ⁻¹' W))
    (hrot : ∀ θ, ∀ x ∈ halfSqRadii ⁻¹' W, Φ (weightRotation θ x) = weightRotation θ (Φ x))
    (hrad : ∀ x ∈ halfSqRadii ⁻¹' W, halfSqRadii (Φ x) = halfSqRadii x)
    {x₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ halfSqRadii ⁻¹' W) :
    ∃ θ : (ι → ℝ) → ι → ℝ, (∀ᶠ c in 𝓝 (halfSqRadii x₀), ContDiffAt ℝ ∞ θ c) ∧
      ∀ᶠ c in 𝓝 (halfSqRadii x₀), ∀ x, halfSqRadii x = c → Φ x = weightRotation (θ c) x := by
  have hc₀ : halfSqRadii x₀ ∈ W := hx₀
  have hc₀0 := halfSqRadii_nonneg x₀
  obtain ⟨H, hH, hΦH⟩ := exists_eventually_complexCoordCLM_mul_conj_eq hW hΦ hrot hc₀
  have hn (i : ι) := norm_eq_two_of_complexCoordCLM_mul_conj_eq hc₀0 (hW.mem_nhds hc₀) hrad hΦH i
    (hH i).self_of_nhds.continuousAt.norm
  -- `H_i = 2 exp (i θ_i)` near `s x₀` on the orthant, for smooth angles `θ_i`.
  choose t ht htH using fun i ↦ exists_eventually_contDiffAt_eq_norm_mul_exp_ofReal_mul_I (hH i)
    (norm_ne_zero_iff.1 (by rw [(hn i).2]; norm_num))
  refine ⟨fun c i ↦ t i c, (eventually_all.2 ht).mono fun c hc ↦ contDiffAt_pi.2 hc, ?_⟩
  filter_upwards [hΦH, hW.mem_nhds hc₀, eventually_all.2 htH, eventually_all.2 fun i ↦ (hn i).1]
    with c hc hcW hct hcn x hxc
  refine (complexEuclideanEquivRealProd ι).symm.injective (PiLp.ext fun i ↦ ?_)
  simp only [← complexCoordCLM_apply, complexCoordCLM_weightRotation]
  have hx : complexCoordCLM i x = 0 ↔ c i = 0 := by
    rw [complexCoordCLM_apply, complexEuclideanEquivRealProd_symm_apply_eq_zero_iff, hxc]
  by_cases hci : c i = 0
  · -- Both complex coordinates vanish on this face of the orthant.
    rw [hx.mpr hci, mul_zero, complexCoordCLM_apply,
      complexEuclideanEquivRealProd_symm_apply_eq_zero_iff,
      hrad x (by rw [Set.mem_preimage, hxc]; exact hcW), hxc, hci]
  · -- Otherwise cancel `conj z_i(x)` in `z_i(Φ x) conj z_i(x) = c_i H_i(c) = 2 c_i exp (i θ_i)`.
    have hc0 : 0 ≤ c := hxc ▸ halfSqRadii_nonneg x
    have h := hc x hxc i
    rw [hct i, hcn i hc0 (lt_of_le_of_ne' (hc0 i) hci)] at h
    have hcz : complexCoordCLM i x * conj (complexCoordCLM i x) = ((2 * c i : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, complexCoordCLM_apply,
        norm_complexEuclideanEquivRealProd_symm_apply_sq, hxc]
    refine mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 (hx.not.mpr hci)) ?_
    rw [h, mul_assoc, hcz]
    push_cast
    ring

/-- If `Φ` is the rotation by smooth angles `θ (s x)` at the points `x` whose half squared radii
`s x` lie in an open set `V`, and is symplectic there, then `dθ` is symmetric at every point of
`V` in the closed orthant. -/
private theorem fderiv_dotProduct_comm_of_eq_weightRotation {V : Set (ι → ℝ)} (hV : IsOpen V)
    {θ : (ι → ℝ) → ι → ℝ} (hθ : ContDiffOn ℝ ∞ θ V)
    (heq : ∀ x, halfSqRadii x ∈ V → Φ x = weightRotation (θ (halfSqRadii x)) x)
    (hsympl : ∀ x, halfSqRadii x ∈ V → ∀ v w,
      stdSymplecticForm (fderiv ℝ Φ x v) (fderiv ℝ Φ x w) = stdSymplecticForm v w)
    {c : ι → ℝ} (hc : c ∈ V) (hc0 : 0 ≤ c) (β β' : ι → ℝ) :
    fderiv ℝ θ c β ⬝ᵥ β' = fderiv ℝ θ c β' ⬝ᵥ β := by
  -- At points with all radii positive, `ds` is onto and the pullback formula applies.
  have hpos : ∀ c ∈ V, (∀ i, 0 < c i) → fderiv ℝ θ c β ⬝ᵥ β' = fderiv ℝ θ c β' ⬝ᵥ β := by
    intro c hc hcp
    obtain ⟨x, rfl⟩ : c ∈ range halfSqRadii :=
      range_halfSqRadii (ι := ι) ▸ fun i ↦ (hcp i).le
    have hθd : DifferentiableAt ℝ θ (halfSqRadii x) :=
      (hθ.contDiffAt (hV.mem_nhds hc)).differentiableAt (by simp)
    have hloc : Φ =ᶠ[𝓝 x] fun y ↦ weightRotation (θ (halfSqRadii y)) y :=
      Filter.mem_of_superset ((hV.preimage continuous_halfSqRadii).mem_nhds hc) fun y hy ↦ heq y hy
    -- A tangent vector `v γ` with `ds (v γ) = γ`.
    set v : (ι → ℝ) → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι := fun γ ↦
      (WithLp.toLp 2 fun j ↦ γ j * x.1 j / (2 * halfSqRadii x j),
        WithLp.toLp 2 fun j ↦ γ j * x.2 j / (2 * halfSqRadii x j))
    have hv : ∀ γ, fderiv ℝ halfSqRadii x (v γ) = γ := by
      intro γ
      ext j
      have hr : x.1 j ^ 2 + x.2 j ^ 2 = 2 * halfSqRadii x j := by rw [halfSqRadii_apply]; ring
      have hj : 2 * halfSqRadii x j ≠ 0 := (mul_pos two_pos (hcp j)).ne'
      simp only [fderiv_halfSqRadii_apply, v]
      calc _ = γ j * (x.1 j ^ 2 + x.2 j ^ 2) / (2 * halfSqRadii x j) := by ring
        _ = γ j := by rw [hr, mul_div_assoc, div_self hj, mul_one]
    have h := hsympl x hc (v β') (v β)
    rw [hloc.fderiv_eq, stdSymplecticForm_fderiv_weightRotation_halfSqRadii hθd, hv, hv] at h
    linarith
  -- In general, approach `c` along `c + t (1, …, 1)` with `t > 0`, by continuity of `dθ`.
  have hcont : ContinuousAt (fun c' ↦ fderiv ℝ θ c' β ⬝ᵥ β' - fderiv ℝ θ c' β' ⬝ᵥ β) c := by
    have h := (hθ.continuousOn_fderiv_of_isOpen hV (by simp)).continuousAt (hV.mem_nhds hc)
    have h1 (γ γ' : ι → ℝ) : ContinuousAt (fun c' ↦ fderiv ℝ θ c' γ ⬝ᵥ γ') c :=
      (continuous_id.dotProduct continuous_const).continuousAt.comp
        (h.clm_apply continuousAt_const)
    exact (h1 β β').sub (h1 β' β)
  have h := eq_of_continuousAt_of_add_smul (R := ℝ) (P := fun c' : ι → ℝ ↦ ∀ i, 0 < c' i) (d := 1)
    (a := 0) hcont ?_ fun t ht0 i ↦ by simpa using add_pos_of_nonneg_of_pos (hc0 i) ht0
  · exact sub_eq_zero.1 h
  filter_upwards [hV.mem_nhds hc] with c' hc' hcp
  exact sub_eq_zero.2 (hpos c' hc' hcp)

/-- **Equivariant symplectomorphisms of the weight model are rotations by gradients.** Let
`W ⊆ ℝ^ι` be open and let `Φ` be a smooth map, on the points of `ℂ^ι` whose half squared radii
`s x` lie in `W`, which commutes with all rotations `weightRotation θ`, preserves the half squared
radii and preserves the standard symplectic form. Then near every such point `x₀` there is a
smooth function `F` of the half squared radii such that `Φ` rotates each point `x` by the
gradient `k = ∇F` at `s x`: there are a convex open neighbourhood `V ⊆ W` of `s x₀` and a smooth
map `k` on `V`, the gradient of `F` on `V`, with `Φ x = weightRotation (k (s x)) x` whenever
`s x ∈ V`. This holds at every point, including the points with vanishing coordinates, whose
stabilizers are nontrivial. Conversely every such rotation by a gradient is symplectic
(`TauCeti.stdSymplecticForm_fderiv_weightRotation_halfSqRadii_of_hasFDerivAt`). -/
theorem exists_hasFDerivAt_eq_weightRotation_halfSqRadii (hW : IsOpen W)
    (hΦ : ContDiffOn ℝ ∞ Φ (halfSqRadii ⁻¹' W))
    (hrot : ∀ θ, ∀ x ∈ halfSqRadii ⁻¹' W, Φ (weightRotation θ x) = weightRotation θ (Φ x))
    (hrad : ∀ x ∈ halfSqRadii ⁻¹' W, halfSqRadii (Φ x) = halfSqRadii x)
    (hsympl : ∀ x ∈ halfSqRadii ⁻¹' W, ∀ v w,
      stdSymplecticForm (fderiv ℝ Φ x v) (fderiv ℝ Φ x w) = stdSymplecticForm v w)
    {x₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ halfSqRadii ⁻¹' W) :
    ∃ (V : Set (ι → ℝ)) (k : (ι → ℝ) → ι → ℝ) (F : (ι → ℝ) → ℝ), IsOpen V ∧ Convex ℝ V ∧
      halfSqRadii x₀ ∈ V ∧ V ⊆ W ∧ ContDiffOn ℝ ∞ k V ∧ ContDiffOn ℝ ∞ F V ∧
      (∀ c ∈ V, HasFDerivAt F (∑ j, k c j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) c) ∧
      ∀ x, halfSqRadii x ∈ V → Φ x = weightRotation (k (halfSqRadii x)) x := by
  classical
  obtain ⟨θ, hθ, hΦθ⟩ :=
    exists_contDiffAt_eventually_eq_weightRotation_halfSqRadii hW hΦ hrot hrad hx₀
  -- A ball `V` around `s x₀` in `W` on which `θ` is smooth and `Φ` is the rotation by `θ`.
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hθ.and hΦθ).and (hW.mem_nhds hx₀))
  have hθV : ContDiffOn ℝ ∞ θ (Metric.ball (halfSqRadii x₀) ρ) :=
    fun c hc ↦ (hball c hc).1.1.contDiffWithinAt
  have heq : ∀ x, halfSqRadii x ∈ Metric.ball (halfSqRadii x₀) ρ →
      Φ x = weightRotation (θ (halfSqRadii x)) x := fun x hx ↦ (hball _ hx).1.2 x rfl
  -- On the part of `V` in the orthant, `θ` is the gradient of a function `S` smooth on `V`.
  obtain ⟨S, hS, hSθ⟩ :=
    StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_dotProduct_comm_of_subset
      ((convex_ball (halfSqRadii x₀) ρ).starConvex (Metric.mem_ball_self hρ))
      Metric.isOpen_ball (((convex_ball _ ρ).inter (convex_Ici 0)).starConvex
        ⟨Metric.mem_ball_self hρ, halfSqRadii_nonneg x₀⟩) inter_subset_left le_top hθV
      fun c hc ↦ fderiv_dotProduct_comm_of_eq_weightRotation Metric.isOpen_ball hθV heq
      (fun x hx ↦ hsympl x (hball _ hx).2) hc.1 hc.2
  -- The gradient `k` of `S` agrees with `θ` on the orthant.
  have hSd : ∀ c ∈ Metric.ball (halfSqRadii x₀) ρ, DifferentiableAt ℝ S c := fun c hc ↦
    (hS.differentiableOn (by simp) c hc).differentiableAt (Metric.isOpen_ball.mem_nhds hc)
  refine ⟨Metric.ball (halfSqRadii x₀) ρ, fun c j ↦ fderiv ℝ S c (Pi.single j 1), S,
    Metric.isOpen_ball, convex_ball _ ρ, Metric.mem_ball_self hρ, fun c hc ↦ (hball c hc).2,
    contDiffOn_pi.2 fun j ↦ (hS.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply
      contDiffOn_const, hS, fun c hc ↦ ?_, fun x hx ↦ ?_⟩
  · convert (hSd c hc).hasFDerivAt using 1
    exact sum_apply_single_smul_proj _
  · rw [heq x hx]
    congr 2
    funext j
    simp [(hSθ _ ⟨hx, halfSqRadii_nonneg x⟩).fderiv, Pi.single_apply]

end Classification

/-! ### The classification in moment-map coordinates -/

section MomentCoordinates

variable {𝔱 : Type*} [NormedAddCommGroup 𝔱] [NormedSpace ℝ 𝔱] {α : ι → StrongDual ℝ 𝔱}
  {U : Set (StrongDual ℝ 𝔱)}
  {Φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}

/-- **Automorphisms of the weight model are rotations by gradients, in moment-map coordinates.**
Let the weights `α_i ∈ 𝔱*` be linearly independent, in the form that `ξ ↦ (α_i(ξ))_i` maps `𝔱`
onto `ℝ^ι`, and let `μ = weightMomentMap α` be the moment map of the action of `𝔱` on `ℂ^ι`. Let
`Φ` be a smooth map, on the points of `ℂ^ι` whose moment value lies in an open set `U ⊆ 𝔱*`, which
commutes with the action of every `ξ ∈ 𝔱`, preserves `μ` and preserves the standard symplectic
form. Then near every such point `x₀` there are an open set `V ∋ μ x₀` and a smooth function `F`
on `V` with differential `dF_c = (b ↦ b (k c))` for a smooth `k : 𝔱* → 𝔱`, such that

`Φ x = weightRotation (α (k (μ x))) x` whenever `μ x ∈ V`,

that is, `Φ` moves `x` by the action of `k (μ x) = ∇F (μ x)`. -/
theorem exists_hasFDerivAt_eq_weightRotation_weightMomentMap
    (hα : Function.Surjective (LinearMap.pi fun j ↦ (α j : 𝔱 →ₗ[ℝ] ℝ))) (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ ∞ Φ (weightMomentMap α ⁻¹' U))
    (hrot : ∀ ξ, ∀ x ∈ weightMomentMap α ⁻¹' U,
      Φ (weightRotation (fun j ↦ α j ξ) x) = weightRotation (fun j ↦ α j ξ) (Φ x))
    (hμ : ∀ x ∈ weightMomentMap α ⁻¹' U, weightMomentMap α (Φ x) = weightMomentMap α x)
    (hsympl : ∀ x ∈ weightMomentMap α ⁻¹' U, ∀ v w,
      stdSymplecticForm (fderiv ℝ Φ x v) (fderiv ℝ Φ x w) = stdSymplecticForm v w)
    {x₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ weightMomentMap α ⁻¹' U) :
    ∃ (V : Set (StrongDual ℝ 𝔱)) (k : StrongDual ℝ 𝔱 → 𝔱) (F : StrongDual ℝ 𝔱 → ℝ), IsOpen V ∧
      weightMomentMap α x₀ ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ k V ∧ ContDiffOn ℝ ∞ F V ∧
      (∀ c ∈ V, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ 𝔱 (k c)) c) ∧
      ∀ x, weightMomentMap α x ∈ V →
        Φ x = weightRotation (fun j ↦ α j (k (weightMomentMap α x))) x := by
  classical
  -- A family `b` dual to the weights, `α_i (b_j) = δ_ij`.
  choose b hb using fun j ↦ hα (Pi.single j 1)
  have hαbi (i j : ι) : α j (b i) = (Pi.single i (1 : ℝ) : ι → ℝ) j := by
    simpa using congrFun (hb i) j
  have hαb (v : ι → ℝ) (j : ι) : α j (∑ i, v i • b i) = v j := by
    simp [hαbi, Pi.single_apply]
  -- The coordinates `c ↦ (-c (b_j))_j` read the half squared radii off the moment map.
  let T : StrongDual ℝ 𝔱 →L[ℝ] ι → ℝ :=
    ContinuousLinearMap.pi fun j ↦ -ContinuousLinearMap.apply ℝ ℝ (b j)
  have hT (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
      T (weightMomentMap α x) = halfSqRadii x := by
    ext j
    simp [T, weightMomentMap_def, halfSqRadii_apply, hαbi, Pi.single_apply]
    ring
  -- The preimage of `U` is the set of points whose half squared radii lie in an open set.
  have hpre : weightMomentMap α ⁻¹' U =
      halfSqRadii ⁻¹' (⇑(Fintype.linearCombination ℝ (-α)) ⁻¹' U) := by
    rw [weightMomentMap_eq_linearCombination_comp_halfSqRadii, Set.preimage_comp]
  have hx₀U : weightMomentMap α x₀ ∈ U := Set.mem_preimage.1 hx₀
  rw [hpre] at hΦ hrot hμ hsympl hx₀
  obtain ⟨V₀, k₀, F₀, hV₀, -, hx₀V₀, -, hk₀, hF₀s, hF₀, hΦk₀⟩ :=
    exists_hasFDerivAt_eq_weightRotation_halfSqRadii
      (hU.preimage (Fintype.linearCombination ℝ (-α)).continuous_of_finiteDimensional) hΦ
      (fun θ x hx ↦ by simpa only [hαb] using hrot (∑ i, θ i • b i) x hx)
      (fun x hx ↦ by rw [← hT, ← hT, hμ x hx]) hsympl hx₀
  -- Transport `k₀` and `F₀` to `𝔱*` along the coordinates `T`.
  set k : StrongDual ℝ 𝔱 → 𝔱 := fun c ↦ ∑ j, k₀ (T c) j • b j with hk
  have hkd : ∀ c ∈ T ⁻¹' V₀, HasFDerivAt (fun c ↦ -F₀ (T c))
      (NormedSpace.inclusionInDoubleDual ℝ 𝔱 (k c)) c := fun c hc ↦ by
    refine ((hF₀ (T c) hc).comp c T.hasFDerivAt).neg.congr_fderiv (ContinuousLinearMap.ext
      fun b' ↦ ?_)
    simp [T, hk, map_sum, mul_comm]
  have hkc : ContDiffOn ℝ ∞ k (T ⁻¹' V₀) := ContDiffOn.sum fun j _ ↦
    ((contDiffOn_pi.1 hk₀ j).comp T.contDiff.contDiffOn fun _ hc ↦ hc).smul contDiffOn_const
  refine ⟨T ⁻¹' V₀ ∩ U, k, fun c ↦ -F₀ (T c), ?_, ?_,
    Set.inter_subset_right, hkc.mono fun _ hc ↦ hc.1, ?_, fun c hc ↦ hkd c hc.1,
    fun x hx ↦ ?_⟩
  · exact (hV₀.preimage T.continuous).inter hU
  · exact ⟨by rw [Set.mem_preimage, hT]; exact hx₀V₀, hx₀U⟩
  · exact (hF₀s.comp T.contDiff.contDiffOn fun _ (hc : _ ∈ T ⁻¹' V₀ ∩ U) ↦ hc.1).neg
  · rw [hΦk₀ x (by rw [← hT]; exact hx.1)]
    congr 2
    funext j
    rw [hk, hαb, hT]

end MomentCoordinates

end TauCeti
