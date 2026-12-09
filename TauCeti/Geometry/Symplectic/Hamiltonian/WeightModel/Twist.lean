/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.Gradient
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Calculus.ContDiff.Even.Smooth
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Calculus.Hadamard.Basic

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

## Main results

* `TauCeti.stdSymplecticForm_fderiv_weightRotation_halfSqRadii`: the pullback of `ω` by a rotation
  by angles depending on the radii.
* `TauCeti.stdSymplecticForm_fderiv_weightRotation_halfSqRadii_of_hasFDerivAt`: rotations by
  gradients of functions of the radii are symplectic.
* `TauCeti.exists_contDiff_eq_comp_halfSqRadii`: invariant smooth functions are smooth functions
  of the half squared radii.
* `TauCeti.exists_hasFDerivAt_eq_weightRotation_halfSqRadii`: equivariant symplectomorphisms
  preserving the half squared radii are, near every point, rotations by gradients.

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
  have hg : HasFDerivAt (fun y ↦ (θ (halfSqRadii y), y))
      (((fderiv ℝ θ (halfSqRadii x)).comp (fderiv ℝ halfSqRadii x)).prod
        (ContinuousLinearMap.id ℝ _)) x :=
    (hθ.hasFDerivAt.comp x hs.hasFDerivAt).prodMk (hasFDerivAt_id x)
  have hR := (contDiff_weightRotation (ι := ι) (n := 1).differentiable one_ne_zero
    (θ (halfSqRadii x), x)).hasFDerivAt
  rw [show (fun y ↦ weightRotation (θ (halfSqRadii y)) y) =
      (fun p : (ι → ℝ) × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦ weightRotation p.1 p.2) ∘
        fun y ↦ (θ (halfSqRadii y), y) from rfl,
    (HasFDerivAt.comp (f := fun y ↦ (θ (halfSqRadii y), y)) x hR hg).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderiv_weightRotation_apply]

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
  rw [fderiv_weightRotation_halfSqRadii_apply hθ, fderiv_weightRotation_halfSqRadii_apply hθ]
  set a := fderiv ℝ θ (halfSqRadii x) (fderiv ℝ halfSqRadii x v)
  set b := fderiv ℝ θ (halfSqRadii x) (fderiv ℝ halfSqRadii x w)
  set t := θ (halfSqRadii x)
  simp only [stdSymplecticForm_euclideanSpace_apply, dotProduct, fderiv_halfSqRadii_apply,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, weightRotation_apply_fst,
    weightRotation_apply_snd, weightGenerator_apply_fst, weightGenerator_apply_snd]
  linear_combination (v.1 i * w.2 i - v.2 i * w.1 i + b i * (x.1 i * v.1 i + x.2 i * v.2 i) -
    a i * (x.1 i * w.1 i + x.2 i * w.2 i)) * sin_sq_add_cos_sq (t i)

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
  -- The restriction of `f` to the real points `(q, 0)` only depends on the absolute values `|qᵢ|`.
  set h : ℝ × (ι → ℝ) → F := fun p ↦ f (WithLp.toLp 2 p.2, 0)
  have hh : ContDiff ℝ ∞ h := hf.comp
    (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.contDiff.comp contDiff_snd).prodMk
      contDiff_const)
  have habs : ∀ p x y, (∀ i, |x i| = |y i|) → h (p, x) = h (p, y) := by
    intro p x y hxy
    obtain ⟨θ, hθ⟩ := (exists_weightRotation_apply_eq_iff (WithLp.toLp 2 x, 0)
      (WithLp.toLp 2 y, 0)).2 fun j ↦ by
        have hj := congrArg (· ^ 2) (hxy j)
        simp only [sq_abs] at hj
        simp [hj]
    simp only [h, ← hθ, hinv]
  obtain ⟨G, hG, hGh⟩ := hh.exists_contDiff_apply_pi_sq_eq habs
  refine ⟨fun c ↦ G (0, fun i ↦ 2 * c i), hG.comp (contDiff_const.prodMk
    (contDiff_pi.2 fun i ↦ by fun_prop)), fun x ↦ ?_⟩
  -- Rotate `x` to the real point whose coordinates are the radii `√(qᵢ² + pᵢ²)`.
  obtain ⟨θ, hθ⟩ := (exists_weightRotation_apply_eq_iff x
    (WithLp.toLp 2 fun i ↦ √(x.1 i ^ 2 + x.2 i ^ 2), 0)).2 fun j ↦ by
      simp [sq_sqrt (add_nonneg (sq_nonneg (x.1 j)) (sq_nonneg (x.2 j)))]
  rw [← hinv θ x, hθ]
  convert (hGh 0 fun i ↦ √(x.1 i ^ 2 + x.2 i ^ 2)).symm using 3
  ext i
  rw [halfSqRadii_apply, sq_sqrt (add_nonneg (sq_nonneg (x.1 i)) (sq_nonneg (x.2 i)))]
  ring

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

/-- The complex coordinate `z_i = q_i + i p_i` of a point of `ℂ^ι`, as a real linear map. -/
private def coordC (i : ι) : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] ℂ :=
  ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).comp
    (complexEuclideanEquivRealProd ι).symm.toContinuousLinearMap

private theorem coordC_apply (i : ι) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    coordC i x = (complexEuclideanEquivRealProd ι).symm x i :=
  (rfl)

private theorem norm_coordC_sq (i : ι) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ‖coordC i x‖ ^ 2 = 2 * halfSqRadii x i := by
  rw [coordC_apply, complexEuclideanEquivRealProd_symm_apply, Complex.sq_norm,
    Complex.normSq_add_mul_I, halfSqRadii_apply]
  ring

private theorem coordC_weightRotation (i : ι) (θ : ι → ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    coordC i (weightRotation θ x) = Complex.exp (θ i * Complex.I) * coordC i x := by
  rw [coordC_apply, coordC_apply, complexEuclideanEquivRealProd_symm_weightRotation_apply,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- For an equivariant smooth map preserving the radii, the products `z_i(Φ x) conj z_i(x)` are
`c_i` times smooth functions `H_i` of the half squared radii `c = s x` near `c₀`. -/
private theorem exists_eventually_coordC_mul_conj_eq (hW : IsOpen W)
    (hΦ : ContDiffOn ℝ ∞ Φ (halfSqRadii ⁻¹' W))
    (hrot : ∀ θ, ∀ x ∈ halfSqRadii ⁻¹' W, Φ (weightRotation θ x) = weightRotation θ (Φ x))
    {c₀ : ι → ℝ} (hc₀ : c₀ ∈ W) (hc₀0 : 0 ≤ c₀) :
    ∃ H : ι → (ι → ℝ) → ℂ, (∀ i, ∀ᶠ c in 𝓝 c₀, ContDiffAt ℝ ∞ (H i) c) ∧
      ∀ᶠ c in 𝓝 c₀, ∀ x, halfSqRadii x = c →
        ∀ i, coordC i (Φ x) * conj (coordC i x) = c i * H i c := by
  set f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ι → ℂ :=
    fun x i ↦ coordC i (Φ x) * conj (coordC i x)
  have hf : ContDiffOn ℝ ∞ f (halfSqRadii ⁻¹' W) := contDiffOn_pi.2 fun i ↦
    ((coordC i).contDiff.comp_contDiffOn hΦ).mul
      (Complex.conjCLE.contDiff.comp (coordC i).contDiff).contDiffOn
  -- `f` is invariant, since the rotations multiply both factors by the same unit.
  have hinv : ∀ θ, ∀ x ∈ halfSqRadii ⁻¹' W, f (weightRotation θ x) = f x := by
    intro θ x hx
    funext i
    have hu : Complex.exp (θ i * Complex.I) * conj (Complex.exp (θ i * Complex.I)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
      simp
    simp only [f, hrot θ x hx, coordC_weightRotation, map_mul]
    linear_combination coordC i (Φ x) * conj (coordC i x) * hu
  obtain ⟨G, hG, hfG⟩ := exists_contDiff_eventually_eq_comp_halfSqRadii hW hf hinv hc₀
  -- Each coordinate of `G` vanishes on the face `c i = 0` of the orthant.
  have hvan (i : ι) : ∀ᶠ c in 𝓝 c₀, 0 ≤ c → c i = 0 → G c i = 0 := by
    filter_upwards [hfG] with c hc hc0 hci
    obtain ⟨x, rfl⟩ : c ∈ range halfSqRadii := range_halfSqRadii (ι := ι) ▸ hc0
    have hx : coordC i x = 0 := by
      have h2 := norm_coordC_sq i x
      rw [hci, mul_zero] at h2
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
    rw [← hc x rfl]
    simp [f, hx]
  choose H hH hGH using fun i ↦ ContDiff.exists_eventually_eq_smul_of_eventually_eq_zero
    (k := ⊤) (by simpa using (contDiff_pi.1 hG) i) hc₀0 i (hvan i)
  refine ⟨H, hH, ?_⟩
  filter_upwards [hfG, eventually_all.2 hGH] with c hc hcH x hxc i
  have h := funext_iff.1 (hc x hxc) i
  simp only [f] at h
  rw [h, hcH i (hxc ▸ halfSqRadii_nonneg x), Complex.real_smul]

/-- The smooth functions `H_i` of `exists_eventually_coordC_mul_conj_eq` have modulus `2` at the
points of the orthant near `c₀` with `c_i > 0`, and hence at `c₀` itself. -/
private theorem norm_eq_two_of_coordC_mul_conj_eq (hW : IsOpen W)
    (hrad : ∀ x ∈ halfSqRadii ⁻¹' W, halfSqRadii (Φ x) = halfSqRadii x) {c₀ : ι → ℝ}
    (hc₀ : c₀ ∈ W) (hc₀0 : 0 ≤ c₀) {H : ι → (ι → ℝ) → ℂ}
    (hH : ∀ i, ∀ᶠ c in 𝓝 c₀, ContDiffAt ℝ ∞ (H i) c)
    (hΦH : ∀ᶠ c in 𝓝 c₀, ∀ x, halfSqRadii x = c →
      ∀ i, coordC i (Φ x) * conj (coordC i x) = c i * H i c) (i : ι) :
    (∀ᶠ c in 𝓝 c₀, 0 ≤ c → 0 < c i → ‖H i c‖ = 2) ∧ ‖H i c₀‖ = 2 := by
  classical
  have hnorm : ∀ᶠ c in 𝓝 c₀, 0 ≤ c → 0 < c i → ‖H i c‖ = 2 := by
    filter_upwards [hΦH, hW.mem_nhds hc₀] with c hc hcW hc0 hci
    obtain ⟨x, rfl⟩ : c ∈ range halfSqRadii := range_halfSqRadii (ι := ι) ▸ hc0
    -- `‖z_i(Φ x)‖ = ‖z_i(x)‖`, so the left side has norm `‖z_i(x)‖² = 2 c_i`.
    have hn : ‖coordC i (Φ x)‖ = ‖coordC i x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [norm_coordC_sq, norm_coordC_sq, hrad x hcW]
    have h := congrArg norm (hc x rfl i)
    rw [norm_mul, norm_mul, Complex.norm_conj, hn, ← sq, norm_coordC_sq, Complex.norm_real,
      Real.norm_of_nonneg hci.le] at h
    nlinarith
  refine ⟨hnorm, ?_⟩
  -- At `c₀`, approach along `c₀ + t eᵢ` with `t > 0`.
  set γ : ℝ → ι → ℝ := fun t ↦ c₀ + t • Pi.single i 1
  have hγ : Tendsto γ (𝓝[>] 0) (𝓝 c₀) := by
    have h : Continuous γ := by fun_prop
    simpa [γ] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖H i (γ t)‖ = 2 := by
    filter_upwards [hγ.eventually hnorm, self_mem_nhdsWithin] with t ht ht0
    refine ht (fun j ↦ ?_) ?_
    · rcases eq_or_ne j i with rfl | hj
      · simpa [γ] using add_nonneg (hc₀0 j) (le_of_lt ht0)
      · simpa [γ, hj] using hc₀0 j
    · simpa [γ] using add_pos_of_nonneg_of_pos (hc₀0 i) ht0
  exact tendsto_nhds_unique
    ((hH i).self_of_nhds.continuousAt.norm.tendsto.comp hγ)
    (tendsto_const_nhds.congr' (hev.mono fun t ht ↦ ht.symm))

/-- Near `c₀`, an equivariant smooth map preserving the radii rotates each point `x` whose half
squared radii `c = s x` lie near `c₀` by angles `θ c` depending smoothly on `c`. -/
private theorem exists_eventually_eq_weightRotation (hW : IsOpen W)
    (hΦ : ContDiffOn ℝ ∞ Φ (halfSqRadii ⁻¹' W))
    (hrot : ∀ θ, ∀ x ∈ halfSqRadii ⁻¹' W, Φ (weightRotation θ x) = weightRotation θ (Φ x))
    (hrad : ∀ x ∈ halfSqRadii ⁻¹' W, halfSqRadii (Φ x) = halfSqRadii x) {c₀ : ι → ℝ}
    (hc₀ : c₀ ∈ W) (hc₀0 : 0 ≤ c₀) :
    ∃ θ : (ι → ℝ) → ι → ℝ, (∀ᶠ c in 𝓝 c₀, ContDiffAt ℝ ∞ θ c) ∧
      ∀ᶠ c in 𝓝 c₀, ∀ x, halfSqRadii x = c → Φ x = weightRotation (θ c) x := by
  obtain ⟨H, hH, hΦH⟩ := exists_eventually_coordC_mul_conj_eq hW hΦ hrot hc₀ hc₀0
  have hn (i : ι) := norm_eq_two_of_coordC_mul_conj_eq hW hrad hc₀ hc₀0 hH hΦH i
  -- `H_i = 2 exp (i θ_i)` near `c₀` on the orthant, for smooth angles `θ_i`.
  choose t ht htH using fun i ↦ exists_eventually_contDiffAt_eq_norm_mul_exp_ofReal_mul_I (hH i)
    (norm_ne_zero_iff.1 (by rw [(hn i).2]; norm_num))
  refine ⟨fun c i ↦ t i c, (eventually_all.2 ht).mono fun c hc ↦ contDiffAt_pi.2 hc, ?_⟩
  filter_upwards [hΦH, hW.mem_nhds hc₀, eventually_all.2 htH, eventually_all.2 fun i ↦ (hn i).1]
    with c hc hcW hct hcn x hxc
  refine (complexEuclideanEquivRealProd ι).symm.injective (PiLp.ext fun i ↦ ?_)
  simp only [← coordC_apply, coordC_weightRotation]
  by_cases hxi : coordC i x = 0
  · -- Then `s_i x = 0`, so also `z_i(Φ x) = 0`.
    have h0 : halfSqRadii x i = 0 := by
      have h2 := norm_coordC_sq i x
      rw [hxi, norm_zero] at h2
      linarith
    have hΦi : coordC i (Φ x) = 0 := by
      have h2 := norm_coordC_sq i (Φ x)
      rw [hrad x (by rw [Set.mem_preimage, hxc]; exact hcW), h0, mul_zero] at h2
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
    rw [hxi, hΦi, mul_zero]
  · -- Otherwise cancel `conj z_i(x)` in `z_i(Φ x) conj z_i(x) = c_i H_i(c) = 2 c_i exp (i θ_i)`.
    have hci : 0 < c i := by
      have h2 := norm_coordC_sq i x
      have : 0 < ‖coordC i x‖ ^ 2 := by positivity
      rw [← hxc]
      linarith
    have h := hc x hxc i
    rw [hct i, hcn i (hxc ▸ halfSqRadii_nonneg x) hci] at h
    have hcz : coordC i x * conj (coordC i x) = ((2 * c i : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_coordC_sq, hxc]
    refine mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 hxi) ?_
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
  set γ : ℝ → ι → ℝ := fun t ↦ c + t • (1 : ι → ℝ)
  have hγ : Tendsto γ (𝓝[>] 0) (𝓝 c) := by
    have h : Continuous γ := by fun_prop
    simpa [γ] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcont : ContinuousAt (fun c' ↦ fderiv ℝ θ c' β ⬝ᵥ β' - fderiv ℝ θ c' β' ⬝ᵥ β) c := by
    have h := (hθ.continuousOn_fderiv_of_isOpen hV (by simp)).continuousAt (hV.mem_nhds hc)
    have hd : Continuous fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 ⬝ᵥ p.2 :=
      continuous_fst.dotProduct continuous_snd
    have h1 (γ γ' : ι → ℝ) : ContinuousAt (fun c' ↦ fderiv ℝ θ c' γ ⬝ᵥ γ') c := by
      have h' := hd.continuousAt.comp (x := c) (g := fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 ⬝ᵥ p.2)
        ((((ContinuousLinearMap.apply ℝ (ι → ℝ) γ).continuous.continuousAt).comp h).prodMk
          (continuousAt_const (y := γ')))
      exact h'
    exact (h1 β β').sub (h1 β' β)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      fderiv ℝ θ (γ t) β ⬝ᵥ β' - fderiv ℝ θ (γ t) β' ⬝ᵥ β = 0 := by
    filter_upwards [hγ.eventually (hV.mem_nhds hc), self_mem_nhdsWithin] with t ht ht0
    exact sub_eq_zero.2 (hpos _ ht fun i ↦ by simpa [γ] using add_pos_of_nonneg_of_pos (hc0 i) ht0)
  exact sub_eq_zero.1 (tendsto_nhds_unique (hcont.tendsto.comp hγ)
    (tendsto_const_nhds.congr' (hev.mono fun t ht ↦ ht.symm)))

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
      halfSqRadii x₀ ∈ V ∧ V ⊆ W ∧ ContDiffOn ℝ ∞ k V ∧
      (∀ c ∈ V, HasFDerivAt F (∑ j, k c j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) c) ∧
      ∀ x, halfSqRadii x ∈ V → Φ x = weightRotation (k (halfSqRadii x)) x := by
  classical
  obtain ⟨θ, hθ, hΦθ⟩ :=
    exists_eventually_eq_weightRotation hW hΦ hrot hrad hx₀ (halfSqRadii_nonneg x₀)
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
      contDiffOn_const, fun c hc ↦ ?_, fun x hx ↦ ?_⟩
  · convert (hSd c hc).hasFDerivAt using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    conv_rhs => rw [← Finset.univ_sum_single v]
    simp only [_root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul]
    congr 1
    ext j
    by_cases hj : j = i <;> simp [hj]
  · rw [heq x hx]
    congr 2
    funext j
    simp [(hSθ _ ⟨hx, halfSqRadii_nonneg x⟩).fderiv, Pi.single_apply]

end Classification

end TauCeti
