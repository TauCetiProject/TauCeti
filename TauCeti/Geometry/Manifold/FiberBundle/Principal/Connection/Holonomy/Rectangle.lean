/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.Basic
public import TauCeti.Geometry.Manifold.ContMDiff.Curve.Rectangle
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.VanishingOnAxes
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Lie.Evolution.Log
import TauCeti.Geometry.Lie.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.Velocity
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.ExtDeriv
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Family
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Prescribed
import TauCeti.Topology.Compactness.Compact

/-!
# Curvature as infinitesimal holonomy

Let `A` be a connection form on a smooth principal `G`-bundle `P → B` whose structure group `G` is a
finite-dimensional Lie group, with curvature `F_A (v, w) = dA (v, w) + [A v, A w]`
(`TauCeti.gaugeCurvature`). Let `c : ℝ → ℝ → B` be a smooth map of the plane, `p` a point over
`c 0 0`, and `v`, `w` the horizontal vectors at `p` over the partial derivatives of `c` at the
origin. This file proves that the holonomy of `A` around the small rectangle with corners `(0, 0)`
and `(s, t)`, read through `c` (`TauCeti.rectangleLoop`), is

`hol = exp (-s t F_A (v, w) + r)`, with `‖r‖ ≤ C |s t| (|s| + |t|)`

(`TauCeti.PrincipalBundle.IsConnectionForm.exists_holonomy_rectangleLoop_eq_mulInvariantExp`).

The base may be infinite-dimensional; finite dimension of `G` is used for the local logarithm. The
result is stated for a smooth family of maps `c z` and points `p z`, indexed by a Banach space, and
the constant `C` is uniform for `z` in a compact set. For a square of side `δ` the error is `O(δ³)`.
The sign is that of the conventions used here: transport along the loop is `p ↦ p · hol`, and the
loop runs first in the direction `v` and then in the direction `w`.

Consequently the curvature vanishes at `p` on `v` and `w` as soon as arbitrarily small squares have
trivial holonomy. If the base and the structure group are modelled without boundary, a connection
all of whose small squares have trivial holonomy is flat
(`TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_eq_zero_of_holonomy_rectangleLoop`).

## The proof

Let `σ (s, t)` be the transport of `p` along the first two edges of the rectangle, from `c 0 0` to
`c s 0` and then to `c s t`. It is smooth in `(s, t)` and in parameters
(`TauCeti.PrincipalBundle.IsConnectionForm.contMDiffOn_horizontalLift_param`), and it is horizontal
in the direction `t` everywhere and in the direction `s` for `t = 0`. The transport along the two
other edges is `σ (s, t) · E`, where `E` is the right evolution from time `0` to time `s` of the
curve `a_t (u) = -A (∂ₛ σ (u, t))` in the Lie algebra, so the holonomy is exactly `E⁻¹`. The
logarithm of `E` vanishes for `s = 0` and for `t = 0`, and its mixed partial derivative at the
origin is `∂ₜ a_t (0) = -∂ₜ (A (∂ₛ σ))`, which is `dA (∂ₛ σ, ∂ₜ σ) = F_A (v, w)` since
`A (∂ₜ σ) = 0`. The expansion is then that of a function vanishing on both axes
(`ContDiffAt.exists_norm_sub_smul_deriv_deriv_le`). No local trivialization is chosen.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_twoEdgePath`: transport along two edges
  of a rectangle is transport along the first edge and then along the second one.
* `TauCeti.PrincipalBundle.IsConnectionForm.exists_holonomy_rectangleLoop_eq_mulInvariantExp`: the
  expansion of the holonomy around small rectangles, uniformly on compact sets of parameters.
* `TauCeti.PrincipalBundle.IsConnectionForm.exists_holonomy_rectangleLoop_self_eq`: the expansion
  for the squares of side `δ` of one map of the plane, with an error `O(δ³)`.
* `IsConnectionForm.gaugeCurvature_apply_eq_zero_of_frequently_holonomy_eq_one`: the curvature
  vanishes on the directions of squares which have trivial holonomy for arbitrarily small sides.
* `TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_eq_zero_of_holonomy_rectangleLoop`:
  trivial holonomy around small squares forces zero curvature, for boundaryless models of the base
  and of the structure group.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §§3–5 and §8 (parallel displacement, holonomy groups, curvature, and the holonomy
  theorem).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §11 (principal connections, their curvature and parallel transport).
-/

public section

noncomputable section

open Bundle Filter Function Manifold Metric MulOpposite Set
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti

namespace PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

section Base

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]

/-- A `C²` map of the plane is `C²` along smooth curves. -/
private theorem contMDiff_two_comp_curve {c : ℝ → ℝ → B}
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB 2 fun y : ℝ × ℝ ↦ c y.1 y.2) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContMDiff 𝓘(ℝ, ℝ) IB 2 fun u ↦ c (f u) (g u) :=
  hc.comp ((hf.prodMk hg).contMDiff.of_le (by norm_cast))

/-- A `C²` map of the plane is `C²` along the horizontal line at height `t`. -/
private theorem contMDiff_two_fst {c : ℝ → ℝ → B}
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB 2 fun y : ℝ × ℝ ↦ c y.1 y.2) (t : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) IB 2 fun u ↦ c u t :=
  contMDiff_two_comp_curve hc contDiff_id contDiff_const

/-- A `C²` map of the plane is `C²` along the vertical line at `s`. -/
private theorem contMDiff_two_snd {c : ℝ → ℝ → B}
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB 2 fun y : ℝ × ℝ ↦ c y.1 y.2) (s : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) IB 2 (c s) :=
  contMDiff_two_comp_curve hc contDiff_const contDiff_id

end Base

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

/-! ### Transport along two edges -/

/-- The transport of `p` along `u ↦ c u 0` from `0` to `s` and then along `c s` from `0` to `t`. -/
private def cornerLift (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (c : ℝ → ℝ → B) (p : ManifoldTotalSpace G P) (s t : ℝ) : ManifoldTotalSpace G P :=
  horizontalLift A (c s) 0 (horizontalLift A (fun u ↦ c u 0) 0 p s) t

/-- The coefficient `-A (∂ₛ σ (u, t))` of the group equation for the transport along the edge at
height `t`, relative to the curve `u ↦ σ (u, t)` of transports along two edges. -/
private def cornerCoeff (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (c : ℝ → ℝ → B) (p : ManifoldTotalSpace G P) (t u : ℝ) : EG :=
  -A.val (cornerLift A c p u t)
    ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) (fun u ↦ cornerLift A c p u t) u 1]

section Corner

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {c : ℝ → ℝ → B}
  {p : ManifoldTotalSpace G P}

variable (A c p) in
/-- For `t = 0` the transport along two edges is the transport along the first one. -/
private theorem cornerLift_zero_right (s : ℝ) :
    cornerLift A c p s 0 = horizontalLift A (fun u ↦ c u 0) 0 p s :=
  horizontalLift_self A (c s) 0 _

variable (A c p) in
/-- For `s = 0` the transport along two edges is the transport along the second one. -/
private theorem cornerLift_zero_left (t : ℝ) :
    cornerLift A c p 0 t = horizontalLift A (c 0) 0 p t := by
  rw [cornerLift, horizontalLift_self]

variable (A c p) in
/-- The coefficient vanishes on the edge at height `0`, whose transport is horizontal. -/
private theorem cornerCoeff_zero : cornerCoeff A c p 0 = fun _ ↦ 0 := by
  funext u
  have hmem := mem_horizontalDistribution.1
    ((isHorizontalMap_horizontalLift A (fun u ↦ c u 0) 0 p).mfderiv_mem u 1)
  rw [← funext (cornerLift_zero_right A c p)] at hmem
  rw [cornerCoeff]
  exact neg_eq_zero.2 hmem

/-- The form on the velocity `∂ₛ σ` is the negative of the coefficient. -/
private theorem apply_mfderiv_cornerLift_fst (t u : ℝ) :
    A.val (cornerLift A c p u t)
      ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) (fun u ↦ cornerLift A c p u t) u 1] =
      -cornerCoeff A c p t u := by
  rw [cornerCoeff, neg_neg]

/-- The form vanishes on the velocity `∂ₜ σ`, as the transport along the second edge is
horizontal. -/
private theorem apply_mfderiv_cornerLift_snd (s t : ℝ) :
    A.val (cornerLift A c p s t) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) (cornerLift A c p s) t 1] = 0 := by
  have h : cornerLift A c p s = horizontalLift A (c s) 0 (horizontalLift A (fun u ↦ c u 0) 0 p s) :=
    funext fun t ↦ by rw [cornerLift]
  rw [h]
  exact mem_horizontalDistribution.1 ((isHorizontalMap_horizontalLift A (c s) 0 _).mfderiv_mem t 1)

/-! The next two lemmas restate the formulas for `Manifold.curveVelocity`, the derivative in the
direction `1`. Here and below the directions `(1, 0)` and `(0, 1)` of the plane are used as tangent
vectors, as `TangentSpace 𝓘(ℝ, ℝ × ℝ) y` is by definition `ℝ × ℝ`. Since `rw` does not see through
this definition, equations between such derivatives are composed with `Eq.trans`. -/

/-- The velocity of `u ↦ σ (u, b)` is the partial derivative of `σ` in the first direction. -/
private theorem mfderiv_cornerLift_fst
    (hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (IB.prod IG) ∞ fun y : ℝ × ℝ ↦ cornerLift A c p y.1 y.2)
    (a b : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) (fun u ↦ cornerLift A c p u b) a 1 =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (IB.prod IG) (fun y : ℝ × ℝ ↦ cornerLift A c p y.1 y.2) (a, b) (1, 0) :=
  Manifold.curveVelocity_apply.symm.trans (Manifold.curveVelocity_eq_mfderiv_fst
    (f := cornerLift A c p) ((hσ (a, b)).mdifferentiableAt (by simp)))

/-- The velocity of `u ↦ σ (a, u)` is the partial derivative of `σ` in the second direction. -/
private theorem mfderiv_cornerLift_snd
    (hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (IB.prod IG) ∞ fun y : ℝ × ℝ ↦ cornerLift A c p y.1 y.2)
    (a b : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) (cornerLift A c p a) b 1 =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (IB.prod IG) (fun y : ℝ × ℝ ↦ cornerLift A c p y.1 y.2) (a, b) (0, 1) :=
  Manifold.curveVelocity_apply.symm.trans (Manifold.curveVelocity_eq_mfderiv_snd
    (f := cornerLift A c p) ((hσ (a, b)).mdifferentiableAt (by simp)))

/-- The exterior derivative of `A` on the partial derivatives of `σ` at the origin is the derivative
in `t` of the coefficient `-A (∂ₛ σ)`, since `A (∂ₜ σ)` vanishes everywhere. -/
private theorem deriv_cornerCoeff_eq_mextDeriv
    (hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (IB.prod IG) ∞ fun y : ℝ × ℝ ↦ cornerLift A c p y.1 y.2)
    (ha : ContDiff ℝ ∞ fun y : ℝ × ℝ ↦ cornerCoeff A c p y.1 y.2) :
    deriv (fun t ↦ cornerCoeff A c p t 0) 0 = mextDeriv A.val (cornerLift A c p 0 0)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) (IB.prod IG) (fun y : ℝ × ℝ ↦ cornerLift A c p y.1 y.2) (0, 0) (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) (IB.prod IG) (fun y : ℝ × ℝ ↦ cornerLift A c p y.1 y.2) (0, 0)
          (0, 1)] := by
  set σ : ℝ × ℝ → ManifoldTotalSpace G P := fun y ↦ cornerLift A c p y.1 y.2
  -- `A (∂ₜ σ) = 0`.
  have hAt : (fun y : ℝ × ℝ ↦ A.val (σ y) ![mfderiv 𝓘(ℝ, ℝ × ℝ) (IB.prod IG) σ y (0, 1)]) =
      fun _ ↦ 0 := by
    funext y
    have h := apply_mfderiv_cornerLift_snd (A := A) (c := c) (p := p) y.1 y.2
    rw [mfderiv_cornerLift_snd hσ] at h
    exact h
  -- `A (∂ₛ σ) = -a`, where `a` is the coefficient.
  have hAs : (fun y : ℝ × ℝ ↦ A.val (σ y) ![mfderiv 𝓘(ℝ, ℝ × ℝ) (IB.prod IG) σ y (1, 0)]) =
      fun y ↦ -cornerCoeff A c p y.2 y.1 := by
    funext y
    have h := apply_mfderiv_cornerLift_fst (A := A) (c := c) (p := p) y.2 y.1
    rw [mfderiv_cornerLift_fst hσ] at h
    exact h
  -- The exterior derivative is `∂ₛ (A (∂ₜ σ)) - ∂ₜ (A (∂ₛ σ))`.
  have hd := hσ.mextDeriv_apply_mfderiv_pair A (0, 0) (1, 0) (0, 1)
  rw [hAt, hAs] at hd
  -- This difference is `∂ₜ a`. It is computed apart from `hd`, where the directions `(1, 0)` and
  -- `(0, 1)` are also used as tangent vectors, which blocks `rw`.
  have hdiff : fderiv ℝ (fun _ : ℝ × ℝ ↦ (0 : EG)) (0, 0) (1, 0) -
      fderiv ℝ (fun y : ℝ × ℝ ↦ -cornerCoeff A c p y.2 y.1) (0, 0) (0, 1) =
        fderiv ℝ (fun y : ℝ × ℝ ↦ cornerCoeff A c p y.2 y.1) (0, 0) (0, 1) := by
    rw [fderiv_const_apply, zero_apply, zero_sub, fderiv_fun_neg, neg_apply, neg_neg]
  -- The partial derivative `∂ₜ a` is the derivative along the slice `s = 0`.
  have ha' : Differentiable ℝ fun y : ℝ × ℝ ↦ cornerCoeff A c p y.2 y.1 :=
    (ha.comp (contDiff_snd.prodMk contDiff_fst)).differentiable (by simp)
  have hslice := hasDerivAt_slice_right (u := fun y : ℝ × ℝ ↦ cornerCoeff A c p y.2 y.1)
    (ha' (0, 0))
  exact hslice.deriv.trans (hd.trans hdiff).symm

end Corner

namespace IsConnectionForm

variable [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

section TwoEdges

variable [CompleteSpace EG] {c : ℝ → ℝ → B} {p : ManifoldTotalSpace G P}

/-- The transport along two edges lies over the opposite corner. -/
private theorem proj_cornerLift (hA : IsConnectionForm A)
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB 2 fun y : ℝ × ℝ ↦ c y.1 y.2) (hp : proj G P p = c 0 0)
    (s t : ℝ) : proj G P (cornerLift A c p s t) = c s t :=
  hA.proj_horizontalLift (contMDiff_two_snd hc s)
    (hA.proj_horizontalLift (contMDiff_two_fst hc 0) hp s) t

/-- Transport along an edge run with a smooth transition. -/
private theorem horizontalLift_smoothTransition_mul (hA : IsConnectionForm A) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (t : ℝ) :
    horizontalLift A (fun τ ↦ γ (Real.smoothTransition τ * t)) 0 p 1 =
      horizontalLift A γ 0 p t := by
  have hγt : (γ ∘ fun τ ↦ 0 + Real.smoothTransition τ * (t - 0)) =
      fun τ ↦ γ (Real.smoothTransition τ * t) :=
    funext fun τ ↦ by simp only [comp_apply, zero_add, sub_zero]
  rw [← hγt]
  exact hA.horizontalLift_comp_smoothTransition hγ t

/-- **Transport along two edges of a rectangle.** Let `c` be a `C²` map of the plane into the base
and `p` a point over `c 0 0`. The transport of `p` along the path `twoEdgePath c s t` is its
transport along `u ↦ c u 0` from time `0` to time `s`, followed by the transport along `u ↦ c s u`
from time `0` to time `t`. -/
theorem horizontalLift_twoEdgePath (hA : IsConnectionForm A)
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB 2 fun y : ℝ × ℝ ↦ c y.1 y.2) (hp : proj G P p = c 0 0)
    (s t : ℝ) : horizontalLift A (twoEdgePath c s t) 0 p 1 =
      horizontalLift A (c s) 0 (horizontalLift A (fun u ↦ c u 0) 0 p s) t := by
  have hρ (a : ℝ) : ContDiff ℝ ∞ fun τ ↦ Real.smoothTransition τ * a :=
    Real.smoothTransition.contDiff.mul contDiff_const
  have h := hA.horizontalLift_curveConcat (p₀ := p) (b := c s 0)
    (γ₁ := fun τ ↦ c (Real.smoothTransition τ * s) 0)
    (γ₂ := fun τ ↦ c s (Real.smoothTransition τ * t))
    (contMDiff_two_comp_curve hc (hρ s) contDiff_const)
    (contMDiff_two_comp_curve hc contDiff_const (hρ t))
    (fun u hu ↦ by simp only [Real.smoothTransition.one_of_one_le hu, one_mul])
    (fun u hu ↦ by simp only [Real.smoothTransition.zero_of_nonpos hu, zero_mul])
    (by simp only [Real.smoothTransition.zero_of_nonpos le_rfl, zero_mul, hp])
  have h₁ : horizontalLift A (fun τ ↦ c (Real.smoothTransition τ * s) 0) 0 p 1 =
      horizontalLift A (fun u ↦ c u 0) 0 p s :=
    hA.horizontalLift_smoothTransition_mul (contMDiff_two_fst hc 0) s
  rw [h₁, hA.horizontalLift_smoothTransition_mul (contMDiff_two_snd hc s) t] at h
  rw [twoEdgePath_def, curveConcatIcc_def]
  exact h

end TwoEdges

variable [FiniteDimensional ℝ EG]

section Single

variable {c : ℝ → ℝ → B} {p : ManifoldTotalSpace G P}

/-- **The holonomy around a rectangle**, exactly: it is the inverse of the right evolution, along
the edge at height `t`, of the coefficient `u ↦ -A (∂ₛ σ (u, t))`. -/
private theorem holonomy_rectangleLoop_eq_inv (hA : IsConnectionForm A)
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB ∞ fun y : ℝ × ℝ ↦ c y.1 y.2) (hp : proj G P p = c 0 0)
    (s t : ℝ) (hσ : ContMDiff 𝓘(ℝ, ℝ) (IB.prod IG) 1 fun u ↦ cornerLift A c p u t)
    (ha : ContDiff ℝ 1 (cornerCoeff A c p t)) :
    holonomy A (rectangleLoop c s t) 0 1 p =
      (rightEvolution IG G (cornerCoeff A c p t) 0 s)⁻¹ := by
  have hc' : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB ∞ fun y : ℝ × ℝ ↦ (fun b a ↦ c a b) y.1 y.2 :=
    hc.comp (contDiff_snd.prodMk contDiff_fst).contMDiff
  have hc₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB 2 fun y : ℝ × ℝ ↦ c y.1 y.2 := hc.of_le (by norm_cast)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 (twoEdgePath c s t) :=
    (ContMDiff.twoEdgePath (n := ⊤) hc s t).of_le (by norm_cast)
  have hγ' : ContMDiff 𝓘(ℝ, ℝ) IB 2 (twoEdgePath (fun b a ↦ c a b) t s) :=
    (ContMDiff.twoEdgePath (n := ⊤) (c := fun b a ↦ c a b) hc' t s).of_le (by norm_cast)
  -- Transport along the left edge and then the top edge.
  have htop : cornerLift A (fun b a ↦ c a b) p t s =
      op (rightEvolution IG G (cornerCoeff A c p t) 0 s) • cornerLift A c p s t := by
    have h : horizontalLift A (fun u ↦ c u t) 0 (op (1 : G) • cornerLift A c p 0 t) s =
        op (rightEvolution IG G (cornerCoeff A c p t) 0 s * 1) • cornerLift A c p s t :=
      congrFun (hA.horizontalLift_op_smul_eq_op_rightEvolution_smul (γ := fun u ↦ c u t)
        (σ := fun u ↦ cornerLift A c p u t) (hσ.mdifferentiable one_ne_zero)
        (fun u ↦ hA.proj_cornerLift hc₂ hp u t) ha (fun _ ↦ by rw [cornerCoeff]) 0 1) s
    have hswap : cornerLift A (fun b a ↦ c a b) p t s =
        horizontalLift A (fun u ↦ c u t) 0 (horizontalLift A (c 0) 0 p t) s := by rw [cornerLift]
    rw [hswap, ← cornerLift_zero_left]
    rwa [op_one, one_smul, mul_one] at h
  have h₁ : horizontalLift A (twoEdgePath c s t) 0 p 1 = cornerLift A c p s t := by
    rw [cornerLift, hA.horizontalLift_twoEdgePath hc₂ hp s t]
  have h₂ : horizontalLift A (twoEdgePath (fun b a ↦ c a b) t s) 0 p 1 =
      cornerLift A (fun b a ↦ c a b) p t s := by
    rw [cornerLift, hA.horizontalLift_twoEdgePath (c := fun b a ↦ c a b)
      (hc'.of_le (by norm_cast)) hp t s]
  have key := hA.horizontalLift_eq_op_holonomy_curveConcat_smul (x₀ := p) hγ hγ' (b := c s t)
    (twoEdgePath_zero c s t) (fun _ hτ ↦ twoEdgePath_of_one_le c s t hτ)
    (twoEdgePath_zero (fun b a ↦ c a b) t s)
    (fun _ hτ ↦ twoEdgePath_of_one_le (fun b a ↦ c a b) t s hτ)
  rw [← rectangleLoop_def c s t, h₁, h₂, htop, smul_smul, ← op_mul] at key
  have hone : rightEvolution IG G (cornerCoeff A c p t) 0 s *
      holonomy A (rectangleLoop c s t) 0 1 p = 1 :=
    op_smul_eq_op_smul_iff.1 (key.symm.trans (by rw [op_one, one_smul]))
  exact eq_inv_of_mul_eq_one_right hone

/-- **The curvature at the corner.** The derivative in `t` of the coefficient `-A (∂ₛ σ)` at the
origin is the curvature on the horizontal lifts of the partial derivatives of `c`. -/
private theorem deriv_cornerCoeff_zero (hA : IsConnectionForm A) (β : EG →L[ℝ] EG →L[ℝ] EG)
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB ∞ fun y : ℝ × ℝ ↦ c y.1 y.2) (hp : proj G P p = c 0 0)
    {v w : TangentSpace (IB.prod IG) p} (hv : v ∈ horizontalDistribution A p)
    (hw : w ∈ horizontalDistribution A p)
    (hcv : mfderiv 𝓘(ℝ, ℝ) IB (fun u ↦ c u 0) 0 1 = mfderiv (IB.prod IG) IB (proj G P) p v)
    (hcw : mfderiv 𝓘(ℝ, ℝ) IB (c 0) 0 1 = mfderiv (IB.prod IG) IB (proj G P) p w)
    (hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (IB.prod IG) ∞ fun y : ℝ × ℝ ↦ cornerLift A c p y.1 y.2)
    (ha : ContDiff ℝ ∞ fun y : ℝ × ℝ ↦ cornerCoeff A c p y.1 y.2) :
    deriv (fun t ↦ cornerCoeff A c p t 0) 0 = (gaugeCurvature β A).val p ![v, w] := by
  have hc₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB 2 fun y : ℝ × ℝ ↦ c y.1 y.2 := hc.of_le (by norm_cast)
  -- At the origin the partial derivatives of `σ` are `v` and `w`.
  have hσ₀ : cornerLift A c p 0 0 = p := by
    rw [cornerLift_zero_right, horizontalLift_self]
  have hv' : mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) (fun u ↦ cornerLift A c p u 0) 0 1 = v := by
    rw [funext (cornerLift_zero_right A c p)]
    exact hA.mfderiv_horizontalLift_self_apply_one
      (hA.proj_horizontalLift (contMDiff_two_fst hc₂ 0) hp) hv hcv
  have hw' : mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) (cornerLift A c p 0) 0 1 = w := by
    rw [funext (cornerLift_zero_left A c p)]
    exact hA.mfderiv_horizontalLift_self_apply_one
      (hA.proj_horizontalLift (contMDiff_two_snd hc₂ 0) hp) hw hcw
  -- The points `σ (0, 0)` and `p` are only propositionally equal, so tangent vectors at them are
  -- compared in the model space `EB × EG`.
  rw [gaugeCurvature_val_eq_mextDeriv_of_apply_eq_zero β A (mem_horizontalDistribution.1 hv) w]
  refine (deriv_cornerCoeff_eq_mextDeriv hσ ha).trans
    ((mextDeriv A.val).apply_congr hσ₀ fun i ↦ ?_)
  fin_cases i
  · exact (mfderiv_cornerLift_fst hσ 0 0).symm.trans hv'
  · exact (mfderiv_cornerLift_snd hσ 0 0).symm.trans hw'

end Single

/-! ### The expansion -/

section Family

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {c : F → ℝ → ℝ → B} {p : F → ManifoldTotalSpace G P}

omit [CompleteSpace F] [IsManifold IB ∞ B] in
/-- Every member of a smooth family of maps of the plane is smooth. -/
private theorem contMDiff_member
    (hc : ContMDiff 𝓘(ℝ, F × ℝ × ℝ) IB ∞ fun x : F × ℝ × ℝ ↦ c x.1 x.2.1 x.2.2) (z : F) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) IB ∞ fun y : ℝ × ℝ ↦ c z y.1 y.2 :=
  hc.comp ((contDiff_const (c := z)).prodMk contDiff_id).contMDiff

/-- The transport along two edges is smooth in the rectangle and in parameters. -/
private theorem contMDiff_cornerLift (hA : IsConnectionForm A)
    (hc : ContMDiff 𝓘(ℝ, F × ℝ × ℝ) IB ∞ fun x : F × ℝ × ℝ ↦ c x.1 x.2.1 x.2.2)
    (hp : ContMDiff 𝓘(ℝ, F) (IB.prod IG) ∞ p) (hpc : ∀ z, proj G P (p z) = c z 0 0) :
    ContMDiff 𝓘(ℝ, (F × ℝ) × ℝ) (IB.prod IG) ∞
      fun x : (F × ℝ) × ℝ ↦ cornerLift A (c x.1.1) (p x.1.1) x.2 x.1.2 := by
  -- Transport along the first edge, with parameter `z`.
  have h₁ : ContMDiff 𝓘(ℝ, F × ℝ) IB ∞ fun y : F × ℝ ↦ c y.1 y.2 0 :=
    hc.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contMDiff
  have hle : ((⊤ : ℕ∞) : ℕ∞ω) + 1 ≤ ∞ := by exact_mod_cast le_top
  have hS := hA.contMDiffOn_horizontalLift_param (n := ⊤) le_top (Γ := fun z u ↦ c z u 0) (s := 0)
    (S := p) isOpen_univ (h₁.of_le hle).contMDiffOn hp.contMDiffOn fun z _ ↦ hpc z
  rw [univ_prod_univ, contMDiffOn_univ] at hS
  -- Transport along the second edge, with parameters `z` and `s`.
  have h₂ : ContMDiff 𝓘(ℝ, (F × ℝ) × ℝ) IB ∞ fun x : (F × ℝ) × ℝ ↦ c x.1.1 x.1.2 x.2 :=
    hc.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contMDiff
  have hL := hA.contMDiffOn_horizontalLift_param (n := ⊤) le_top (F := F × ℝ)
    (Γ := fun y u ↦ c y.1 y.2 u) (s := 0)
    (S := fun y ↦ horizontalLift A (fun u ↦ c y.1 u 0) 0 (p y.1) y.2)
    isOpen_univ (h₂.of_le hle).contMDiffOn hS.contMDiffOn fun y _ ↦
      hA.proj_horizontalLift (contMDiff_two_fst ((contMDiff_member hc y.1).of_le (by norm_cast)) 0)
        (hpc y.1) y.2
  rw [univ_prod_univ, contMDiffOn_univ] at hL
  have hπ : ContDiff ℝ ∞ fun x : (F × ℝ) × ℝ ↦ ((x.1.1, x.2), x.1.2) :=
    ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk
      (contDiff_snd.comp contDiff_fst)
  simp only [cornerLift]
  exact hL.comp hπ.contMDiff

/-- The coefficient of the group equation is smooth in the rectangle and in parameters. -/
private theorem contDiff_cornerCoeff (hA : IsConnectionForm A)
    (hc : ContMDiff 𝓘(ℝ, F × ℝ × ℝ) IB ∞ fun x : F × ℝ × ℝ ↦ c x.1 x.2.1 x.2.2)
    (hp : ContMDiff 𝓘(ℝ, F) (IB.prod IG) ∞ p) (hpc : ∀ z, proj G P (p z) = c z 0 0) :
    ContDiff ℝ ∞ fun x : (F × ℝ) × ℝ ↦ cornerCoeff A (c x.1.1) (p x.1.1) x.1.2 x.2 := by
  have hle : ((⊤ : ℕ∞) : ℕ∞ω) + 1 ≤ ∞ := by exact_mod_cast le_top
  have h := (A.contDiffOn_apply_mfderiv_param (n := ⊤) isOpen_univ
    ((hA.contMDiff_cornerLift hc hp hpc).of_le hle).contMDiffOn).neg
  simp only [cornerCoeff]
  exact contDiffOn_univ.1 h

/-- The right evolution which gives the holonomy is smooth in the rectangle and in parameters. -/
private theorem contMDiff_rightEvolution_cornerCoeff (hA : IsConnectionForm A)
    (hc : ContMDiff 𝓘(ℝ, F × ℝ × ℝ) IB ∞ fun x : F × ℝ × ℝ ↦ c x.1 x.2.1 x.2.2)
    (hp : ContMDiff 𝓘(ℝ, F) (IB.prod IG) ∞ p) (hpc : ∀ z, proj G P (p z) = c z 0 0) :
    ContMDiff 𝓘(ℝ, F × ℝ × ℝ) IG ∞ fun x : F × ℝ × ℝ ↦
      rightEvolution IG G (cornerCoeff A (c x.1) (p x.1) x.2.2) 0 x.2.1 := by
  have : ContMDiffMul IG (((⊤ : ℕ∞) : ℕ∞ω) + 1) G :=
    ContMDiffMul.of_le (n := ∞) (by exact_mod_cast le_top)
  have h := contMDiff_rightEvolution_param (I := IG) (G := G) (J := 𝓘(ℝ, F × ℝ)) (n := ⊤)
    (a := fun y : F × ℝ ↦ cornerCoeff A (c y.1) (p y.1) y.2) le_top
    ((hA.contDiff_cornerCoeff hc hp hpc).contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd))
  have hzt : ContDiff ℝ ∞ fun x : F × ℝ × ℝ ↦ (x.1, x.2.2) :=
    contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hs : ContDiff ℝ ∞ fun x : F × ℝ × ℝ ↦ x.2.1 := contDiff_fst.comp contDiff_snd
  exact h.comp (hzt.contMDiff.prodMk (contMDiff_const.prodMk hs.contMDiff))

variable [T2Space G]

/-- The local logarithm of the right evolution of the coefficient. It is read in the model space
`EG`, which `GroupLieAlgebra IG G` is by definition, since the coefficient, the curvature and the
error term are elements of `EG`. -/
private def cornerLog (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (c : ℝ → ℝ → B) (p : ManifoldTotalSpace G P) (s t : ℝ) : EG :=
  show EG from mulInvariantLog (I := IG) (G := G) (rightEvolution IG G (cornerCoeff A c p t) 0 s)

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The logarithm vanishes for `t = 0`, where the coefficient does. -/
private theorem cornerLog_zero_right (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (c : ℝ → ℝ → B) (p : ManifoldTotalSpace G P) (s : ℝ) : cornerLog A c p s 0 = 0 := by
  rw [cornerLog, cornerCoeff_zero]
  -- The zero of `EG` is that of `GroupLieAlgebra IG G`, see `cornerLog`.
  have hone : rightEvolution IG G (fun _ ↦ (0 : EG)) 0 s = 1 := by
    have h := rightEvolution_const (I := IG) (G := G) (0 : GroupLieAlgebra IG G) 0 s
    rw [smul_zero, mulInvariantExp_zero] at h
    exact h
  rw [hone]
  exact mulInvariantLog_one

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The logarithm vanishes for `s = 0`, where the evolution starts. -/
private theorem cornerLog_zero_left (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (c : ℝ → ℝ → B) (p : ManifoldTotalSpace G P) (t : ℝ) : cornerLog A c p 0 t = 0 := by
  rw [cornerLog, rightEvolution_self]
  -- The zero of `EG` is that of `GroupLieAlgebra IG G`, see `cornerLog`.
  exact mulInvariantLog_one

/-- **The logarithm to second order.** The logarithm of the right evolution is `s t F_A (v, w)`, up
to an error at most `C |s t| (|s| + |t|)`, uniformly near a parameter `z₀`. -/
private theorem exists_norm_cornerLog_sub_le (hA : IsConnectionForm A)
    (β : EG →L[ℝ] EG →L[ℝ] EG)
    (hc : ContMDiff 𝓘(ℝ, F × ℝ × ℝ) IB ∞ fun x : F × ℝ × ℝ ↦ c x.1 x.2.1 x.2.2)
    (hp : ContMDiff 𝓘(ℝ, F) (IB.prod IG) ∞ p) (hpc : ∀ z, proj G P (p z) = c z 0 0) (z₀ : F) :
    ∃ C : ℝ, ∀ᶠ x : F × ℝ × ℝ in 𝓝 (z₀, 0, 0),
      ∀ ⦃v w : TangentSpace (IB.prod IG) (p x.1)⦄, v ∈ horizontalDistribution A (p x.1) →
        w ∈ horizontalDistribution A (p x.1) →
        mfderiv 𝓘(ℝ, ℝ) IB (fun u ↦ c x.1 u 0) 0 1 = mfderiv (IB.prod IG) IB (proj G P) (p x.1) v →
        mfderiv 𝓘(ℝ, ℝ) IB (c x.1 0) 0 1 = mfderiv (IB.prod IG) IB (proj G P) (p x.1) w →
        ‖cornerLog A (c x.1) (p x.1) x.2.1 x.2.2 -
          (x.2.1 * x.2.2) • (gaugeCurvature β A).val (p x.1) ![v, w]‖ ≤
        C * (|x.2.1 * x.2.2| * (|x.2.1| + |x.2.2|)) := by
  have hE := hA.contMDiff_rightEvolution_cornerCoeff hc hp hpc
  have ha (z : F) : ContDiff ℝ ∞ fun y : ℝ × ℝ ↦ cornerCoeff A (c z) (p z) y.1 y.2 :=
    (hA.contDiff_cornerCoeff hc hp hpc).comp
      (((contDiff_const (c := z)).prodMk contDiff_fst).prodMk contDiff_snd)
  have hσ (z : F) : ContMDiff 𝓘(ℝ, ℝ × ℝ) (IB.prod IG) ∞
      fun y : ℝ × ℝ ↦ cornerLift A (c z) (p z) y.1 y.2 :=
    (hA.contMDiff_cornerLift hc hp hpc).comp
      (((contDiff_const (c := z)).prodMk contDiff_snd).prodMk contDiff_fst).contMDiff
  -- The logarithm is smooth near `(z₀, 0, 0)`, where the evolution is `1`. As in `cornerLog`, its
  -- values in `GroupLieAlgebra IG G` are read in the model space `EG`, which it is by definition.
  have hlog : ContMDiffAt IG 𝓘(ℝ, EG) ∞
      (fun g : G ↦ (show EG from mulInvariantLog (I := IG) (G := G) g))
      (rightEvolution IG G (cornerCoeff A (c z₀) (p z₀) 0) 0 0) := by
    rw [rightEvolution_self]
    exact contMDiffAt_mulInvariantLog_one
  have hf : ContDiffAt ℝ 3
      (fun x : F × ℝ × ℝ ↦ cornerLog A (c x.1) (p x.1) x.2.1 x.2.2) (z₀, 0, 0) := by
    unfold cornerLog
    exact (contMDiffAt_iff_contDiffAt.1
      (hlog.comp (z₀, (0 : ℝ), (0 : ℝ)) (hE (z₀, 0, 0)))).of_le (by norm_cast)
  obtain ⟨C, hC⟩ := hf.exists_norm_sub_smul_deriv_deriv_le
    (Eventually.of_forall fun x ↦ cornerLog_zero_right A (c x.1) (p x.1) x.2.1)
    (Eventually.of_forall fun x ↦ cornerLog_zero_left A (c x.1) (p x.1) x.2.2)
  -- Its mixed partial derivative at the origin is the curvature.
  have hmixed (z : F) {v w : TangentSpace (IB.prod IG) (p z)}
      (hv : v ∈ horizontalDistribution A (p z)) (hw : w ∈ horizontalDistribution A (p z))
      (hcv : mfderiv 𝓘(ℝ, ℝ) IB (fun u ↦ c z u 0) 0 1 =
        mfderiv (IB.prod IG) IB (proj G P) (p z) v)
      (hcw : mfderiv 𝓘(ℝ, ℝ) IB (c z 0) 0 1 = mfderiv (IB.prod IG) IB (proj G P) (p z) w) :
      deriv (fun t ↦ deriv (fun s ↦ cornerLog A (c z) (p z) s t) 0) 0 =
        (gaugeCurvature β A).val (p z) ![v, w] := by
    have hat (t : ℝ) : ContDiff ℝ 1 (cornerCoeff A (c z) (p z) t) :=
      ((ha z).comp ((contDiff_const (c := t)).prodMk contDiff_id)).of_le (by norm_cast)
    have h : (fun t ↦ deriv (fun s ↦ cornerLog A (c z) (p z) s t) 0) =
        fun t ↦ cornerCoeff A (c z) (p z) t 0 := by
      funext t
      unfold cornerLog
      exact ((hat t).contDiffAt.hasDerivAt_mulInvariantLog_rightEvolution (I := IG) (G := G)).deriv
    rw [h]
    exact hA.deriv_cornerCoeff_zero β (contMDiff_member hc z) (hpc z) hv hw hcv hcw (hσ z) (ha z)
  refine ⟨C, hC.mono fun x hx v w hv hw hcv hcw ↦ ?_⟩
  dsimp only at hx
  rwa [hmixed x.1 hv hw hcv hcw] at hx

/-- The expansion of the holonomy around small rectangles, near one parameter `z₀`. -/
private theorem exists_eventually_holonomy_rectangleLoop_eq (hA : IsConnectionForm A)
    (β : EG →L[ℝ] EG →L[ℝ] EG)
    (hc : ContMDiff 𝓘(ℝ, F × ℝ × ℝ) IB ∞ fun x : F × ℝ × ℝ ↦ c x.1 x.2.1 x.2.2)
    (hp : ContMDiff 𝓘(ℝ, F) (IB.prod IG) ∞ p) (hpc : ∀ z, proj G P (p z) = c z 0 0) (z₀ : F) :
    ∃ C : ℝ, ∀ᶠ x : F × ℝ × ℝ in 𝓝 (z₀, 0, 0),
      ∀ ⦃v w : TangentSpace (IB.prod IG) (p x.1)⦄, v ∈ horizontalDistribution A (p x.1) →
        w ∈ horizontalDistribution A (p x.1) →
        mfderiv 𝓘(ℝ, ℝ) IB (fun u ↦ c x.1 u 0) 0 1 = mfderiv (IB.prod IG) IB (proj G P) (p x.1) v →
        mfderiv 𝓘(ℝ, ℝ) IB (c x.1 0) 0 1 = mfderiv (IB.prod IG) IB (proj G P) (p x.1) w →
        ∃ r : EG, ‖r‖ ≤ C * (|x.2.1 * x.2.2| * (|x.2.1| + |x.2.2|)) ∧
          holonomy A (rectangleLoop (c x.1) x.2.1 x.2.2) 0 1 (p x.1) =
            mulInvariantExp (I := IG) (G := G) ((-(x.2.1 * x.2.2) •
              (gaugeCurvature β A).val (p x.1) ![v, w] + r : EG) : GroupLieAlgebra IG G) := by
  obtain ⟨C, hC⟩ := hA.exists_norm_cornerLog_sub_le β hc hp hpc z₀
  -- Near `(z₀, 0, 0)` the evolution is the exponential of its logarithm.
  have hexp : ∀ᶠ x : F × ℝ × ℝ in 𝓝 (z₀, 0, 0),
      mulInvariantExp (I := IG) (G := G) (mulInvariantLog (I := IG) (G := G)
        (rightEvolution IG G (cornerCoeff A (c x.1) (p x.1) x.2.2) 0 x.2.1)) =
      rightEvolution IG G (cornerCoeff A (c x.1) (p x.1) x.2.2) 0 x.2.1 := by
    have hE := (hA.contMDiff_rightEvolution_cornerCoeff hc hp hpc).continuous.tendsto
      (z₀, (0 : ℝ), (0 : ℝ))
    dsimp only at hE
    rw [rightEvolution_self] at hE
    exact hE.eventually (eventually_mulInvariantExp_log (I := IG) (G := G))
  refine ⟨C, ?_⟩
  filter_upwards [hC, hexp] with x hx hxe v w hv hw hcv hcw
  replace hx := hx hv hw hcv hcw
  set K : EG := (gaugeCurvature β A).val (p x.1) ![v, w]
  have ha : ContDiff ℝ 1 (cornerCoeff A (c x.1) (p x.1) x.2.2) :=
    ((hA.contDiff_cornerCoeff hc hp hpc).comp
      ((contDiff_const (c := (x.1, x.2.2))).prodMk contDiff_id)).of_le (by norm_cast)
  have hσ : ContMDiff 𝓘(ℝ, ℝ) (IB.prod IG) 1
      fun u ↦ cornerLift A (c x.1) (p x.1) u x.2.2 :=
    ((hA.contMDiff_cornerLift hc hp hpc).comp
      ((contDiff_const (c := (x.1, x.2.2))).prodMk contDiff_id).contMDiff).of_le (by norm_cast)
  have he : -cornerLog A (c x.1) (p x.1) x.2.1 x.2.2 = -(x.2.1 * x.2.2) • K +
      -(cornerLog A (c x.1) (p x.1) x.2.1 x.2.2 - (x.2.1 * x.2.2) • K) := by
    rw [neg_smul]
    abel
  refine ⟨-(cornerLog A (c x.1) (p x.1) x.2.1 x.2.2 - (x.2.1 * x.2.2) • K),
    by rwa [norm_neg], ?_⟩
  -- `GroupLieAlgebra IG G` is by definition the model space `EG`. The argument of the exponential
  -- is the negative of the logarithm, which `cornerLog` reads in `EG`, where `he` is stated.
  rw [hA.holonomy_rectangleLoop_eq_inv (contMDiff_member hc x.1) (hpc x.1) _ _ hσ ha, ← hxe,
    ← mulInvariantExp_neg]
  exact congrArg (fun a : EG ↦ mulInvariantExp (I := IG) (G := G) (a : GroupLieAlgebra IG G)) he

/-- **Curvature as infinitesimal holonomy.** Let `c z`, for `z` in a Banach space, be a
smooth family of maps of the plane into the base of a principal bundle with finite-dimensional
structure group, and `p z` a smooth family of points over `c z 0 0`. For `z` in a compact set `K`
let `v`, `w` be the horizontal vectors at `p z` over the partial derivatives of `c z` at the origin.
Then the holonomy based at `p z` around the rectangle with sides `s` and `t`, read through `c z`, is
`exp (-s t F_A (v, w) + r)` with `‖r‖ ≤ C |s t| (|s| + |t|)`, for `|s|, |t| < ε`. The constants `C`
and `ε` do not depend on `z ∈ K`. The bilinear map `β` is the bracket used to form the curvature; it
does not matter here which one, as `A` vanishes on `v`. -/
theorem exists_holonomy_rectangleLoop_eq_mulInvariantExp (hA : IsConnectionForm A)
    (β : EG →L[ℝ] EG →L[ℝ] EG)
    (hc : ContMDiff 𝓘(ℝ, F × ℝ × ℝ) IB ∞ fun x : F × ℝ × ℝ ↦ c x.1 x.2.1 x.2.2)
    (hp : ContMDiff 𝓘(ℝ, F) (IB.prod IG) ∞ p) (hpc : ∀ z, proj G P (p z) = c z 0 0) {K : Set F}
    (hK : IsCompact K) :
    ∃ C : ℝ, ∃ ε > 0, ∀ z ∈ K,
      ∀ ⦃v w : TangentSpace (IB.prod IG) (p z)⦄, v ∈ horizontalDistribution A (p z) →
        w ∈ horizontalDistribution A (p z) →
        mfderiv 𝓘(ℝ, ℝ) IB (fun u ↦ c z u 0) 0 1 = mfderiv (IB.prod IG) IB (proj G P) (p z) v →
        mfderiv 𝓘(ℝ, ℝ) IB (c z 0) 0 1 = mfderiv (IB.prod IG) IB (proj G P) (p z) w →
        ∀ s t : ℝ, |s| < ε → |t| < ε → ∃ r : EG,
          ‖r‖ ≤ C * (|s * t| * (|s| + |t|)) ∧
            holonomy A (rectangleLoop (c z) s t) 0 1 (p z) =
              mulInvariantExp (I := IG) (G := G) ((-(s * t) •
                (gaugeCurvature β A).val (p z) ![v, w] + r : EG) : GroupLieAlgebra IG G) := by
  -- The local statement with constants `a = (C, ε)`; it is weaker for larger `C` and smaller `ε`.
  let Q : ℝ × (Ioi (0 : ℝ))ᵒᵈ → F → Prop := fun a z ↦
    ∀ ⦃v w : TangentSpace (IB.prod IG) (p z)⦄, v ∈ horizontalDistribution A (p z) →
      w ∈ horizontalDistribution A (p z) →
      mfderiv 𝓘(ℝ, ℝ) IB (fun u ↦ c z u 0) 0 1 = mfderiv (IB.prod IG) IB (proj G P) (p z) v →
      mfderiv 𝓘(ℝ, ℝ) IB (c z 0) 0 1 = mfderiv (IB.prod IG) IB (proj G P) (p z) w →
      ∀ s t : ℝ, |s| < (OrderDual.ofDual a.2).val → |t| < (OrderDual.ofDual a.2).val → ∃ r : EG,
        ‖r‖ ≤ a.1 * (|s * t| * (|s| + |t|)) ∧
          holonomy A (rectangleLoop (c z) s t) 0 1 (p z) =
            mulInvariantExp (I := IG) (G := G) ((-(s * t) •
              (gaugeCurvature β A).val (p z) ![v, w] + r : EG) : GroupLieAlgebra IG G)
  have : IsDirectedOrder (ℝ × (Ioi (0 : ℝ))ᵒᵈ) :=
    ⟨fun a b ↦ ⟨(max a.1 b.1, max a.2 b.2), ⟨le_max_left _ _, le_max_left _ _⟩,
      ⟨le_max_right _ _, le_max_right _ _⟩⟩⟩
  obtain ⟨⟨C, ε⟩, h⟩ : ∃ a, ∀ z ∈ K, Q a z := by
    refine hK.exists_forall_of_forall_exists_eventually (r := (· ≤ ·)) ?_ fun z₀ _ ↦ ?_
    · rintro ⟨C, ε⟩ ⟨C', ε'⟩ ⟨hC, hε⟩ z h v w hv hw hcv hcw s t hs ht
      obtain ⟨r, hr, hhol⟩ := h hv hw hcv hcw s t (hs.trans_le hε) (ht.trans_le hε)
      exact ⟨r, hr.trans (mul_le_mul_of_nonneg_right hC (by positivity)), hhol⟩
    · obtain ⟨C, hC⟩ := hA.exists_eventually_holonomy_rectangleLoop_eq β hc hp hpc z₀
      obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 hC
      refine ⟨(C, OrderDual.toDual ⟨ε, hε⟩), eventually_of_mem
        (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z₀ hε)) fun z hz v w hv hw hcv hcw s t hs ht ↦
          h (z, s, t) ?_ hv hw hcv hcw⟩
      simpa only [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] using ⟨hz, hs, ht⟩
  exact ⟨C, (OrderDual.ofDual ε).val, (OrderDual.ofDual ε).property, h⟩

end Family

/-! ### Small squares -/

section Square

variable {c : ℝ → ℝ → B} {p : ManifoldTotalSpace G P} {v w : TangentSpace (IB.prod IG) p}

/-- **The holonomy around small squares.** Let `c` be a smooth map of the plane into the base of a
principal bundle with finite-dimensional structure group, `p` a point over `c 0 0`, and `v`, `w` the
horizontal vectors at `p` over the partial derivatives of `c` at the origin. The holonomy based at
`p` around the square of side `δ`, read through `c`, is `exp (-δ² F_A (v, w) + r)` with
`‖r‖ ≤ C |δ|³` for small `δ`. -/
theorem exists_holonomy_rectangleLoop_self_eq [T2Space G] (hA : IsConnectionForm A)
    (β : EG →L[ℝ] EG →L[ℝ] EG)
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB ∞ fun y : ℝ × ℝ ↦ c y.1 y.2) (hp : proj G P p = c 0 0)
    (hv : v ∈ horizontalDistribution A p) (hw : w ∈ horizontalDistribution A p)
    (hcv : mfderiv 𝓘(ℝ, ℝ) IB (fun u ↦ c u 0) 0 1 = mfderiv (IB.prod IG) IB (proj G P) p v)
    (hcw : mfderiv 𝓘(ℝ, ℝ) IB (c 0) 0 1 = mfderiv (IB.prod IG) IB (proj G P) p w) :
    ∃ C : ℝ, ∀ᶠ δ in 𝓝 (0 : ℝ), ∃ r : EG, ‖r‖ ≤ C * |δ| ^ 3 ∧
      holonomy A (rectangleLoop c δ δ) 0 1 p =
        mulInvariantExp (I := IG) (G := G)
          ((-δ ^ 2 • (gaugeCurvature β A).val p ![v, w] + r : EG) : GroupLieAlgebra IG G) := by
  -- The constant family, with parameters in `ℝ`.
  have hc' : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IB ∞ fun x : ℝ × ℝ × ℝ ↦ c x.2.1 x.2.2 :=
    hc.comp (contDiff_snd (E := ℝ) (F := ℝ × ℝ)).contMDiff
  obtain ⟨C, ε, hε, h⟩ := hA.exists_holonomy_rectangleLoop_eq_mulInvariantExp (F := ℝ)
    (c := fun _ ↦ c) (p := fun _ ↦ p) β hc' contMDiff_const (fun _ ↦ hp)
    (isCompact_singleton (x := (0 : ℝ)))
  refine ⟨2 * C, (Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun δ hδ ↦ ?_⟩)⟩
  have hδ' : |δ| < ε := by simpa only [mem_ball, Real.dist_eq, sub_zero] using hδ
  obtain ⟨r, hr, hhol⟩ := h 0 (mem_singleton _) hv hw hcv hcw δ δ hδ' hδ'
  refine ⟨r, hr.trans_eq ?_, ?_⟩
  · rw [abs_mul]
    ring
  · rw [sq]
    exact hhol

/-- **Trivial holonomy around small squares kills the curvature.** Let the structure group be
finite-dimensional. If the squares of side `δ`, read through a smooth map `c` of the plane, have
trivial holonomy for arbitrarily small `δ ≠ 0`, then the curvature vanishes on the horizontal
vectors over the partial derivatives of `c` at the origin. -/
theorem gaugeCurvature_apply_eq_zero_of_frequently_holonomy_eq_one (hA : IsConnectionForm A)
    (β : EG →L[ℝ] EG →L[ℝ] EG)
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB ∞ fun y : ℝ × ℝ ↦ c y.1 y.2) (hp : proj G P p = c 0 0)
    (hv : v ∈ horizontalDistribution A p) (hw : w ∈ horizontalDistribution A p)
    (hcv : mfderiv 𝓘(ℝ, ℝ) IB (fun u ↦ c u 0) 0 1 = mfderiv (IB.prod IG) IB (proj G P) p v)
    (hcw : mfderiv 𝓘(ℝ, ℝ) IB (c 0) 0 1 = mfderiv (IB.prod IG) IB (proj G P) p w)
    (hhol : ∃ᶠ δ in 𝓝[≠] (0 : ℝ), holonomy A (rectangleLoop c δ δ) 0 1 p = 1) :
    (gaugeCurvature β A).val p ![v, w] = 0 := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  set K : EG := (gaugeCurvature β A).val p ![v, w]
  by_contra hK
  have hK' : 0 < ‖K‖ := norm_pos_iff.2 hK
  obtain ⟨C, hC⟩ := hA.exists_holonomy_rectangleLoop_self_eq β hc hp hv hw hcv hcw
  obtain ⟨U, hU, hinj⟩ := exists_injOn_mulInvariantExp_modelSpace (I := IG) (G := G)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  -- For small `δ` the argument of the exponential is in `U`, and the error is less than `δ² ‖K‖`.
  have hsmall : Tendsto (fun δ : ℝ ↦ δ ^ 2 * ‖K‖ + C * |δ| ^ 3) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hlt : Tendsto (fun δ : ℝ ↦ C * |δ|) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hev := ((hC.and ((hsmall.eventually_lt_const hρ).and (hlt.eventually_lt_const hK'))
    ).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and eventually_mem_nhdsWithin
  obtain ⟨δ, hδ, ⟨⟨r, hr, hexp⟩, hδρ, hδK⟩, hδ₀⟩ := (hhol.and_eventually hev).exists
  have hδ₀' : δ ≠ 0 := hδ₀
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ₀'
  have hnorm : ‖-δ ^ 2 • K‖ = δ ^ 2 * ‖K‖ := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hδ2.le]
  have hmem : -δ ^ 2 • K + r ∈ U := hρU <| mem_ball_zero_iff.2 <|
    ((norm_add_le _ _).trans (add_le_add hnorm.le hr)).trans_lt hδρ
  -- `hinj` is about the exponential on `EG`, which `GroupLieAlgebra IG G` is by definition.
  have hone : mulInvariantExp (I := IG) (G := G) ((-δ ^ 2 • K + r : EG) : GroupLieAlgebra IG G) =
      mulInvariantExp (I := IG) (G := G) (0 : GroupLieAlgebra IG G) := by
    rw [← hexp, hδ, mulInvariantExp_zero]
  have hzero : -δ ^ 2 • K + r = 0 := hinj hmem (mem_of_mem_nhds hU) hone
  have hKr : δ ^ 2 * ‖K‖ ≤ δ ^ 2 * (C * |δ|) := by
    rw [← hnorm, eq_neg_of_add_eq_zero_left hzero, norm_neg]
    refine hr.trans_eq ?_
    rw [← sq_abs δ]
    ring
  exact absurd (le_of_mul_le_mul_left hKr hδ2) (not_le.2 hδK)

/-- **Trivial holonomy around small squares forces zero curvature.** Let the structure group be
finite-dimensional, and let the base and the structure group be modelled without boundary. Suppose
that for every smooth map `c` of the plane into the base and every point `p` over `c 0 0`, the
squares of side `δ`, read through `c`, have trivial holonomy based at `p` for arbitrarily small
`δ ≠ 0`. Then the connection `A` is flat: its curvature, formed with the bracket `β` of the Lie
algebra, vanishes. -/
theorem gaugeCurvature_eq_zero_of_holonomy_rectangleLoop [IB.Boundaryless] [IG.Boundaryless]
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A)
    (hhol : ∀ c : ℝ → ℝ → B, ContMDiff 𝓘(ℝ, ℝ × ℝ) IB ∞ (fun y : ℝ × ℝ ↦ c y.1 y.2) →
      ∀ p : ManifoldTotalSpace G P, proj G P p = c 0 0 →
        ∃ᶠ δ in 𝓝[≠] (0 : ℝ), holonomy A (rectangleLoop c δ δ) 0 1 p = 1) :
    gaugeCurvature β A = 0 := by
  -- It is enough to evaluate the curvature on horizontal vectors.
  have hhor (x : ManifoldTotalSpace G P) (v w : TangentSpace (IB.prod IG) x)
      (hv : v ∈ horizontalDistribution A x) (hw : w ∈ horizontalDistribution A x) :
      (gaugeCurvature β A).val x ![v, w] = 0 := by
    -- A smooth map of the plane whose partial derivatives at the origin are `dπ v` and `dπ w`.
    let L : ℝ × ℝ →L[ℝ] TangentSpace IB (proj G P x) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (mfderiv (IB.prod IG) IB (proj G P) x v) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (mfderiv (IB.prod IG) IB (proj G P) x w)
    have hL₁ : L (1, 0) = mfderiv (IB.prod IG) IB (proj G P) x v := by simp [L]
    have hL₂ : L (0, 1) = mfderiv (IB.prod IG) IB (proj G P) x w := by simp [L]
    obtain ⟨f, hf₀, hf, hfL⟩ := Manifold.exists_contMDiff_mfderiv_eq (n := ⊤) (I := IB)
      (proj G P x) BoundarylessManifold.isInteriorPoint L
    have hfd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) IB f (0, 0) :=
      (hf (0, 0)).mdifferentiableAt (by simp)
    -- The velocities of `f` along the axes are its partial derivatives, which are `L (1, 0)` and
    -- `L (0, 1)`. The points `f (0, 0)` and `proj G P x` are only propositionally equal, so tangent
    -- vectors at them are compared in the model space `EB`, which both tangent spaces are by
    -- definition. Hence the equations are composed with `Eq.trans` and not by `rw`.
    have h₁ : mfderiv 𝓘(ℝ, ℝ) IB (fun u ↦ f (u, 0)) 0 1 =
        mfderiv (IB.prod IG) IB (proj G P) x v :=
      (Manifold.curveVelocity_apply.symm.trans
        (Manifold.curveVelocity_eq_mfderiv_fst (f := fun a b ↦ f (a, b)) hfd)).trans
        ((hfL (1, 0)).trans hL₁)
    have h₂ : mfderiv 𝓘(ℝ, ℝ) IB (fun u ↦ f (0, u)) 0 1 =
        mfderiv (IB.prod IG) IB (proj G P) x w :=
      (Manifold.curveVelocity_apply.symm.trans
        (Manifold.curveVelocity_eq_mfderiv_snd (f := fun a b ↦ f (a, b)) hfd)).trans
        ((hfL (0, 1)).trans hL₂)
    exact hA.gaugeCurvature_apply_eq_zero_of_frequently_holonomy_eq_one β
      (c := fun a b ↦ f (a, b)) hf hf₀.symm hv hw h₁ h₂ (hhol (fun a b ↦ f (a, b)) hf x hf₀.symm)
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_zero]
  -- Subtracting their vertical parts makes `v` and `w` horizontal and does not change the
  -- curvature. The vertical parts are given by the values of `A`, which are in `EG`, as elements of
  -- `GroupLieAlgebra IG G`, which is `EG` by definition.
  let ξ : GroupLieAlgebra IG G := A.val x ![v]
  let ζ : GroupLieAlgebra IG G := A.val x ![w]
  have h : (gaugeCurvature β A).val x ![v - rightFundamentalVectorField (IB.prod IG) ξ x,
      w - rightFundamentalVectorField (IB.prod IG) ζ x] = 0 := hhor x _ _
    (mem_horizontalDistribution.2 (hA.apply_sub_rightFundamentalVectorField_eq_zero x v))
    (mem_horizontalDistribution.2 (hA.apply_sub_rightFundamentalVectorField_eq_zero x w))
  rwa [gaugeCurvature_apply_sub_rightFundamentalVectorField_right hβ hA,
    gaugeCurvature_apply_sub_rightFundamentalVectorField hβ hA] at h

end Square

end IsConnectionForm

end PrincipalBundle

end TauCeti
