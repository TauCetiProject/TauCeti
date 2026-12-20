/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Submanifold
public import TauCeti.Geometry.Manifold.Projectivization.MarkedLine.Orientation
import TauCeti.Geometry.Manifold.AnalyticSubmanifold.Transport
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# The evaluation of the pointed line incidence manifold

The pointed line incidence correspondence `TauCeti.ComplexProjectiveSpace.pointedLineIncidence n L`
of `CPⁿ⁺¹` is a compact complex submanifold of `Gr(2, n + 2) × (CPⁿ⁺¹)ᴸ`
(`TauCeti.ComplexProjectiveSpace.isMAnalyticSubmanifold_pointedLineIncidence`), so
`TauCeti.IsMAnalyticSubmanifold.exists_isSmoothEmbedding` gives it a complex manifold structure for
which the inclusion is an analytic embedding. For three labels, this file studies its evaluation
`TauCeti.ComplexProjectiveSpace.pointedLineEval` at the three points, read in
`ℙⁿ⁺¹ = ℙ ℂ (Fin (n + 2) → ℂ)` through the biholomorphism
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`. For every manifold structure on the
incidence correspondence whose inclusion is a `C^r` embedding with `r ≠ 0`, it proves that the
evaluation meets `H × {p} × {q}` transversally at the marked line, and that the intersection has
dimension zero there when the structure has complex dimension `2 n + 3`. That the marked line is
the only point over `H × {p} × {q}` is
`TauCeti.ComplexProjectiveSpace.existsUnique_mem_pointedLineIncidence`, not proved here.

* **The stratum of three-pointed lines is smooth.** The map
  `TauCeti.ComplexProjectiveSpace.markedLinePoint` from the space of three-pointed lines
  `TauCeti.markedLineSpace ℂ (n + 1)`, an open subset of `ℙ²ⁿ⁺³`, to `Gr(2, n + 2) × (CPⁿ⁺¹)³` is
  analytic (`TauCeti.ComplexProjectiveSpace.contMDiffOn_markedLinePoint`, stated for any extension
  of it to `ℙ²ⁿ⁺³`): near a point `[A]` the plane `range A` is the span of the columns of
  homogeneous coordinates of `[A]` normalized in an affine chart, and the three points are the
  evaluation `TauCeti.markedLineEval`. Through a `C^r` embedding, the inclusion of the stratum is
  `C^r` into the incidence manifold; the proofs use this only for the chain rule.
* **The evaluation factors the evaluation of marked lines.** On the stratum, the evaluation of the
  incidence manifold is the evaluation of marked lines
  (`TauCeti.ComplexProjectiveSpace.pointedLineEval_markedLinePoint`). By the chain rule, the
  derivative of `TauCeti.markedLineEval` at `[A]` factors through the derivative of
  `TauCeti.ComplexProjectiveSpace.pointedLineEval` at the point of `[A]`.
* **Transversality.** Let `H = ℙ(ker φ)` be a hyperplane and `p = [v]`, `q = [w]` two distinct
  points off `H`. The incidence correspondence has exactly one point over `H × {p} × {q}`, the line
  through `p` and `q` marked at its point `h` on `H`
  (`TauCeti.ComplexProjectiveSpace.existsUnique_mem_pointedLineIncidence`), and it lies on the
  stratum. Since the evaluation of marked lines is transverse to `H × {p} × {q}` there
  (`TauCeti.range_mfderiv_markedLineEval_sup_eq_top`), so is the evaluation of the incidence
  manifold: the range of its derivative and `T_h H × 0 × 0` span the tangent space of
  `ℙⁿ⁺¹ × ℙⁿ⁺¹ × ℙⁿ⁺¹` (`TauCeti.ComplexProjectiveSpace.range_mfderiv_pointedLineEval_sup_eq_top`).
* **The intersection point is isolated.** When the incidence manifold has complex dimension
  `2 n + 3`, the dimension of the stratum, the derivative of the inclusion of the stratum is
  injective, because its composite with the derivative of the evaluation is injective
  (`TauCeti.comap_mfderiv_markedLineEval_eq_bot`), hence bijective. So only the zero tangent vector
  is sent into `T_h H × 0 × 0`
  (`TauCeti.ComplexProjectiveSpace.comap_mfderiv_pointedLineEval_eq_bot`):
  the preimage of `H × {p} × {q}` is the transverse intersection of dimension zero at that point.

Both statements also hold with `T_h H` the range of the derivative of an embedding
`Projectivization.map f` of `ℙᵐ` onto `H`
(`TauCeti.ComplexProjectiveSpace.range_mfderiv_pointedLineEval_sup_range_mfderiv_map_eq_top`,
`TauCeti.ComplexProjectiveSpace.comap_mfderiv_pointedLineEval_range_mfderiv_map_eq_bot`), the
tangent space of `H` as a submanifold. These are the transversality and dimension statements of the
count of lines through two points meeting a hyperplane, read on the compact incidence manifold
rather than on its open stratum.

* **The sign.** For the fixed atlas of the incidence correspondence
  (`TauCeti.ComplexProjectiveSpace.instChartedSpacePointedLineIncidence`), the derivative of the
  evaluation at the marked line followed by the projection onto the normal space
  `(T_h ℙⁿ⁺¹ ⧸ T_h H) × T_p ℙⁿ⁺¹ × T_q ℙⁿ⁺¹` of `H × {p} × {q}` is an isomorphism
  (`TauCeti.ComplexProjectiveSpace.pointedLineEvalNormalEquiv`). It is complex-linear, so it
  carries the complex orientation of the compact manifold at the marked line to the product of the
  complex orientations of the three normal factors
  (`LinearEquiv.map_complexOrientation_eq_prod_prod`): the intersection point counts with sign
  `+1`.

## Main results

* `TauCeti.ComplexProjectiveSpace.contMDiffOn_markedLinePoint`: the point of a three-pointed line
  in `Gr(2, n + 2) × (CPⁿ⁺¹)³` depends analytically on the line.
* `TauCeti.ComplexProjectiveSpace.contMDiff_pointedLineEval`,
  `TauCeti.ComplexProjectiveSpace.pointedLineEval_markedLinePoint`: the evaluation of the incidence
  manifold is smooth, and on the stratum it is the evaluation of marked lines.
* `TauCeti.ComplexProjectiveSpace.range_mfderiv_pointedLineEval_sup_eq_top`,
  `TauCeti.ComplexProjectiveSpace.comap_mfderiv_pointedLineEval_eq_bot`: the evaluation meets
  `H × {p} × {q}` transversally, and for a structure of complex dimension `2 n + 3` in a point of
  dimension zero.
* `exists_isSmoothEmbedding_and_range_mfderiv_pointedLineEval_sup_eq_top_and_comap_eq_bot`, in
  the namespace `TauCeti.ComplexProjectiveSpace`: the incidence correspondence has a complex
  manifold structure of dimension `2 n + 3` with analytically embedded inclusion, and for it the
  evaluation meets `H × {p} × {q}` transversally in a point of dimension zero.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2 (1997), 45–96, §10 (the count of
  lines through two points meeting a hyperplane).
-/

public section

noncomputable section

open Function Module Set Topology Projectivization Manifold
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-! ### The stratum of three-pointed lines is smooth -/

/-- **The point of a three-pointed line depends analytically on the line.** Any map `g` from
`ℙ²ⁿ⁺³` to `Gr(2, n + 2) × (CPⁿ⁺¹)³` which agrees with
`TauCeti.ComplexProjectiveSpace.markedLinePoint` on the space of three-pointed lines is `C^r` there,
for every `r`, including the analytic order `ω`. -/
theorem contMDiffOn_markedLinePoint
    {g : ℙ ℂ (Fin (2 * (n + 1) + 1 + 1) → ℂ) →
      finiteGrassmannian ℂ 2 (n + 2) × (Fin 3 → ComplexProjectiveSpace (n + 1))}
    (hg : ∀ y (hy : y ∈ markedLineSpace ℂ (n + 1)), g y = markedLinePoint ⟨y, hy⟩) (r : ℕ∞ω) :
    ContMDiffOn 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ)
      ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
        (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) r g
      (markedLineSpace ℂ (n + 1)) := by
  intro x hx
  have hU : markedLineSpace ℂ (n + 1) ∈ 𝓝 x := isOpen_markedLineSpace.mem_nhds hx
  refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.prodMk ?_ ?_)
  · -- Near `x`, the plane is the span of the columns of normalized homogeneous coordinates.
    obtain ⟨F, hF, hFx⟩ := exists_contMDiffAt_eventually_eq_mk (f := id) (x := x)
      (contMDiffAt_id (n := r))
    refine finiteGrassmannian.contMDiffAt_of_eventually_eq_frameSpan
      (F := fun y i j ↦ F y (markedLineIndexEquiv (n + 1) (i, j))) ?_ ?_
    · have hG : ContDiff ℂ r fun (u : Fin (2 * (n + 1) + 1 + 1) → ℂ) (i : Fin 2)
          (j : Fin (n + 1 + 1)) ↦ u (markedLineIndexEquiv (n + 1) (i, j)) := by
        fun_prop
      exact hG.contMDiff.contMDiffAt.comp x hF
    · filter_upwards [hFx, hU] with y ⟨hy0, hyF⟩ hy
      have hy' : Projectivization.mk ℂ (F y) hy0 ∈ markedLineSpace ℂ (n + 1) := hyF ▸ hy
      have hA := (mk_mem_markedLineSpace_iff hy0).1 hy'
      have hframe : (fun i j ↦ F y (markedLineIndexEquiv (n + 1) (i, j))) =
          (finiteFullRankFrame.ofInjective _ hA).val := by
        ext i j
        simp
      have hli : LinearIndependent ℂ fun i j ↦ F y (markedLineIndexEquiv (n + 1) (i, j)) :=
        hframe ▸ (finiteFullRankFrame.ofInjective _ hA).property
      refine ⟨hli, ?_⟩
      have hfr : (⟨_, hli⟩ : finiteFullRankFrame ℂ 2 (n + 2)) =
          finiteFullRankFrame.ofInjective _ hA := Subtype.ext hframe
      have hxy : (⟨y, hy⟩ : markedLineSpace ℂ (n + 1)) = ⟨_, hy'⟩ := Subtype.ext hyF
      rw [hfr, hg y hy, markedLinePoint_fst, hxy]
      exact Subtype.ext ((coe_markedLinePlane_mk hy0 hy').trans
        (finiteGrassmannian.coe_frameSpan_ofInjective hA).symm)
  · -- The three points are the evaluation of marked lines, read in `CPⁿ⁺¹`.
    have hev := (contMDiffOn_markedLineEval (𝕜 := ℂ) (n := n + 1) r).contMDiffAt hU
    have he := contMDiff_homeomorphProjectivization_symm (n := n + 1) r
    refine contMDiffAt_pi_iff.2 fun i ↦ ?_
    have hgi : (fun y ↦ (g y).2 i) =ᶠ[𝓝 x] fun y ↦ (homeomorphProjectivization (n + 1)).symm
        (![(markedLineEval ℂ (n + 1) y).1, (markedLineEval ℂ (n + 1) y).2.1,
          (markedLineEval ℂ (n + 1) y).2.2] i) := by
      filter_upwards [hU] with y hy
      rw [hg y hy, Homeomorph.eq_symm_apply]
      exact congrFun (homeomorphProjectivization_comp_markedLinePoint_snd ⟨y, hy⟩) i
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hgi
    fin_cases i
    · exact he.contMDiffAt.comp x (contMDiffAt_fst.comp x hev)
    · exact he.contMDiffAt.comp x (contMDiffAt_fst.comp x (contMDiffAt_snd.comp x hev))
    · exact he.contMDiffAt.comp x (contMDiffAt_snd.comp x (contMDiffAt_snd.comp x hev))

/-! ### The evaluation of the incidence correspondence -/

/-- **The evaluation of the pointed line incidence correspondence** at its three points, read in
`ℙⁿ⁺¹ = ℙ ℂ (Fin (n + 2) → ℂ)` through `TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`,
the model in which `TauCeti.markedLineEval` evaluates three-pointed lines. -/
def pointedLineEval (x : pointedLineIncidence n (Fin 3)) :
    ℙ ℂ (Fin (n + 1 + 1) → ℂ) × ℙ ℂ (Fin (n + 1 + 1) → ℂ) × ℙ ℂ (Fin (n + 1 + 1) → ℂ) :=
  (homeomorphProjectivization (n + 1) (x.val.2 0), homeomorphProjectivization (n + 1) (x.val.2 1),
    homeomorphProjectivization (n + 1) (x.val.2 2))

/-- The evaluation of a point of the incidence correspondence is its three points, read in `ℙⁿ⁺¹`.
-/
theorem pointedLineEval_apply (x : pointedLineIncidence n (Fin 3)) :
    pointedLineEval x =
      (homeomorphProjectivization (n + 1) (x.val.2 0),
        homeomorphProjectivization (n + 1) (x.val.2 1),
        homeomorphProjectivization (n + 1) (x.val.2 2)) :=
  (rfl)

/-- **On the stratum of three-pointed lines, the evaluation of the incidence correspondence is the
evaluation of marked lines.** -/
@[simp]
theorem pointedLineEval_markedLinePoint (x : markedLineSpace ℂ (n + 1)) :
    pointedLineEval ⟨markedLinePoint x, markedLinePoint_mem_pointedLineIncidence x⟩ =
      markedLineEval ℂ (n + 1) x := by
  simp [pointedLineEval_apply]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} [ChartedSpace H (pointedLineIncidence n (Fin 3))] {r : ℕ∞ω}

/-- **The evaluation of the incidence manifold is smooth**: for a manifold structure on the
incidence correspondence whose inclusion into `Gr(2, n + 2) × (CPⁿ⁺¹)³` is `C^r`, the evaluation
is `C^r`. -/
theorem contMDiff_pointedLineEval
    (hs : ContMDiff I ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) r
      (Subtype.val : pointedLineIncidence n (Fin 3) → _)) :
    ContMDiff I ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod
      ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) r (pointedLineEval (n := n)) := by
  have he := contMDiff_homeomorphProjectivization (n := n + 1) r
  have hp (i : Fin 3) : ContMDiff I 𝓘(ℂ, Fin (n + 1) → ℂ) r
      fun x : pointedLineIncidence n (Fin 3) ↦ homeomorphProjectivization (n + 1) (x.val.2 i) :=
    he.comp (contMDiff_apply.comp (contMDiff_snd.comp hs))
  exact (hp 0).prodMk ((hp 1).prodMk (hp 2))

/-- The derivative of the evaluation of marked lines at a three-pointed line `y` factors through
the derivative of the evaluation of the incidence manifold at the point of `y`: it is that
derivative after the derivative `L` of an extension of the inclusion of the stratum. -/
private theorem exists_mfderiv_pointedLineEval_comp_eq
    (hs : IsSmoothEmbedding I ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) r
      (Subtype.val : pointedLineIncidence n (Fin 3) → _)) (hr : r ≠ 0)
    {y : ℙ ℂ (Fin (2 * (n + 1) + 1 + 1) → ℂ)} (hy : y ∈ markedLineSpace ℂ (n + 1)) :
    ∃ L : (Fin (2 * (n + 1) + 1) → ℂ) →L[ℂ] E, ∀ X,
      mfderiv I ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod
        ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) (pointedLineEval (n := n))
        ⟨markedLinePoint ⟨y, hy⟩, markedLinePoint_mem_pointedLineIncidence _⟩ (L X) =
      mfderiv 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ) ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod
        ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) (markedLineEval ℂ (n + 1)) y X := by
  classical
  -- Extend the inclusion of the stratum to all of `ℙ²ⁿ⁺³`.
  set g : ℙ ℂ (Fin (2 * (n + 1) + 1 + 1) → ℂ) → pointedLineIncidence n (Fin 3) := fun z ↦
    if hz : z ∈ markedLineSpace ℂ (n + 1) then
      ⟨markedLinePoint ⟨z, hz⟩, markedLinePoint_mem_pointedLineIncidence _⟩
    else ⟨markedLinePoint ⟨y, hy⟩, markedLinePoint_mem_pointedLineIncidence _⟩ with hg_def
  have hgy : g y = ⟨markedLinePoint ⟨y, hy⟩, markedLinePoint_mem_pointedLineIncidence _⟩ := by
    simp [hg_def, hy]
  have hU : markedLineSpace ℂ (n + 1) ∈ 𝓝 y := isOpen_markedLineSpace.mem_nhds hy
  have hg : MDifferentiableAt 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ) I g y := by
    refine (hs.contMDiffAt_iff_comp.2 ?_).mdifferentiableAt hr
    exact (contMDiffOn_markedLinePoint (g := Subtype.val ∘ g)
      (fun z hz ↦ by simp [hg_def, hz]) r).contMDiffAt hU
  have hev := ((contMDiff_pointedLineEval hs.contMDiff).contMDiffAt
    (x := ⟨markedLinePoint ⟨y, hy⟩, markedLinePoint_mem_pointedLineIncidence _⟩)).mdifferentiableAt
    hr
  have hcomp : pointedLineEval ∘ g =ᶠ[𝓝 y] markedLineEval ℂ (n + 1) := by
    filter_upwards [hU] with z hz
    simp [hg_def, hz]
  refine ⟨mfderiv 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ) I g y, fun X ↦ ?_⟩
  rw [← hgy] at hev
  have h1 := mfderiv_comp_apply y hev hg X
  rw [hcomp.mfderiv_eq] at h1
  rw [← hgy]
  -- `tangentSpaceCast` is the identity of the model space.
  exact h1.symm

variable {φ : Dual ℂ (Fin (n + 1 + 1) → ℂ)} {v w : Fin (n + 1 + 1) → ℂ}

/-- **The evaluation of the incidence manifold is transverse to `H × {p} × {q}`.** Give the pointed
line incidence correspondence a manifold structure whose inclusion into `Gr(2, n + 2) × (CPⁿ⁺¹)³`
is a `C^r` embedding, `r ≠ 0`. Let `[v₀]` be the line through `[v]` and `[w]` marked at its point
`h` on `H = ℙ(ker φ)`, for `v` and `w` linearly independent and off `ker φ`. At its point in the
incidence correspondence, the range of the derivative of the evaluation and the tangent space
`T_h H × 0 × 0` of `H × {[v]} × {[w]}` span the tangent space of `ℙⁿ⁺¹ × ℙⁿ⁺¹ × ℙⁿ⁺¹`. Here
`T_h H` is the image of `ker φ` under the derivative of the projection at a representative of `h`,
as in `TauCeti.range_mfderiv_markedLineEval_sup_eq_top`. -/
theorem range_mfderiv_pointedLineEval_sup_eq_top
    (hs : IsSmoothEmbedding I ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) r
      (Subtype.val : pointedLineIncidence n (Fin 3) → _)) (hr : r ≠ 0)
    (hvw : LinearIndependent ℂ ![v, w]) (hv : φ v ≠ 0) (hw : φ w ≠ 0)
    {v₀ : Fin (2 * (n + 1) + 1 + 1) → ℂ} (hv₀ : v₀ ≠ 0)
    (h₀ : markedLineCoords ℂ (n + 1) v₀ = markedLine φ v w) :
    LinearMap.range (mfderiv I ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod
        ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) (pointedLineEval (n := n))
        ⟨markedLinePoint ⟨_, mk_mem_markedLineSpace_of_eq_markedLine hvw hv hw hv₀ h₀⟩,
          markedLinePoint_mem_pointedLineIncidence _⟩).toLinearMap ⊔
        ((LinearMap.ker φ).map (mfderivMk (markedLine φ v w (Pi.single 1 1))).toLinearMap).prod
          ⊥ = ⊤ := by
  obtain ⟨L, hL⟩ := exists_mfderiv_pointedLineEval_comp_eq hs hr
    (mk_mem_markedLineSpace_of_eq_markedLine hvw hv hw hv₀ h₀)
  -- The range of the derivative of the evaluation contains that of the evaluation of marked lines.
  refine eq_top_iff.2 ((range_mfderiv_markedLineEval_sup_eq_top hvw hv hw hv₀ h₀).ge.trans
    (sup_le_sup_right ?_ _))
  rintro _ ⟨X, rfl⟩
  exact ⟨L X, hL X⟩

/-- **The intersection point of the evaluation of the incidence manifold with `H × {p} × {q}` is
isolated.** In the setting of
`TauCeti.ComplexProjectiveSpace.range_mfderiv_pointedLineEval_sup_eq_top`, for a manifold
structure of complex dimension `2 n + 3`, only the zero tangent vector at the point of the marked
line is sent by the derivative of the evaluation into `T_h H × 0 × 0`. Together with the
transversality, the evaluation meets `H × {[v]} × {[w]}` transversally there, in a point of
dimension zero. -/
theorem comap_mfderiv_pointedLineEval_eq_bot [FiniteDimensional ℂ E]
    (hE : finrank ℂ E = 2 * n + 3)
    (hs : IsSmoothEmbedding I ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) r
      (Subtype.val : pointedLineIncidence n (Fin 3) → _)) (hr : r ≠ 0)
    (hvw : LinearIndependent ℂ ![v, w]) (hv : φ v ≠ 0) (hw : φ w ≠ 0)
    {v₀ : Fin (2 * (n + 1) + 1 + 1) → ℂ} (hv₀ : v₀ ≠ 0)
    (h₀ : markedLineCoords ℂ (n + 1) v₀ = markedLine φ v w) :
    (((LinearMap.ker φ).map (mfderivMk (markedLine φ v w (Pi.single 1 1))).toLinearMap).prod
        ⊥).comap (mfderiv I ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod
        ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) (pointedLineEval (n := n))
        ⟨markedLinePoint ⟨_, mk_mem_markedLineSpace_of_eq_markedLine hvw hv hw hv₀ h₀⟩,
          markedLinePoint_mem_pointedLineIncidence _⟩).toLinearMap = ⊥ := by
  obtain ⟨L, hL⟩ := exists_mfderiv_pointedLineEval_comp_eq hs hr
    (mk_mem_markedLineSpace_of_eq_markedLine hvw hv hw hv₀ h₀)
  have hbot := comap_mfderiv_markedLineEval_eq_bot hvw hv hw hv₀ h₀
  set M := mfderiv I ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod
    ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) (pointedLineEval (n := n))
      ⟨markedLinePoint ⟨_, mk_mem_markedLineSpace_of_eq_markedLine hvw hv hw hv₀ h₀⟩,
        markedLinePoint_mem_pointedLineIncidence _⟩
  -- A tangent vector of the stratum whose image under `L` is sent into `T_h H × 0 × 0` vanishes.
  have hzero (Y : Fin (2 * (n + 1) + 1) → ℂ) (hY : M (L Y) ∈
      ((LinearMap.ker φ).map (mfderivMk (markedLine φ v w (Pi.single 1 1))).toLinearMap).prod
        ⊥) : Y = 0 := by
    rw [hL] at hY
    exact (Submodule.eq_bot_iff _).1 hbot Y
      (Submodule.mem_comap.2 (by rwa [ContinuousLinearMap.coe_coe]))
  -- So the derivative `L` of the inclusion of the stratum is injective, hence bijective.
  have hinj : Injective L := (injective_iff_map_eq_zero L).2 fun Y hY ↦
    hzero Y (by rw [show M (L Y) = 0 by rw [hY]; exact M.map_zero]; exact Submodule.zero_mem _)
  have hsurj : Surjective L := by
    rw [← ContinuousLinearMap.coe_coe] at hinj ⊢
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj
    rw [Module.finrank_fin_fun, hE]
    ring
  rw [eq_bot_iff]
  intro X hX
  obtain ⟨Y, rfl⟩ := hsurj X
  rw [hzero Y hX, map_zero]
  exact Submodule.zero_mem _

/-- **The compact incidence manifold and its transverse evaluation.** The pointed line incidence
correspondence carries a complex manifold structure of dimension `2 n + 3` whose inclusion into
`Gr(2, n + 2) × (CPⁿ⁺¹)³` is an analytic embedding, and for it the evaluation meets
`H × {[v]} × {[w]}` transversally at the point of the line through `[v]` and `[w]` marked at its
point on `H = ℙ(ker φ)`, in a point of dimension zero. -/
theorem exists_isSmoothEmbedding_and_range_mfderiv_pointedLineEval_sup_eq_top_and_comap_eq_bot
    (hvw : LinearIndependent ℂ ![v, w]) (hv : φ v ≠ 0) (hw : φ w ≠ 0)
    {v₀ : Fin (2 * (n + 1) + 1 + 1) → ℂ} (hv₀ : v₀ ≠ 0)
    (h₀ : markedLineCoords ℂ (n + 1) v₀ = markedLine φ v w) :
    ∃ C : ChartedSpace (Fin (2 * n + 3) → ℂ) (pointedLineIncidence n (Fin 3)), letI := C
      IsManifold 𝓘(ℂ, Fin (2 * n + 3) → ℂ) ω (pointedLineIncidence n (Fin 3)) ∧
      IsSmoothEmbedding 𝓘(ℂ, Fin (2 * n + 3) → ℂ) ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
        (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) ω
        (Subtype.val : pointedLineIncidence n (Fin 3) → _) ∧
      LinearMap.range (mfderiv 𝓘(ℂ, Fin (2 * n + 3) → ℂ) ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod
          ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) (pointedLineEval (n := n))
          ⟨markedLinePoint ⟨_, mk_mem_markedLineSpace_of_eq_markedLine hvw hv hw hv₀ h₀⟩,
            markedLinePoint_mem_pointedLineIncidence _⟩).toLinearMap ⊔
          ((LinearMap.ker φ).map (mfderivMk (markedLine φ v w (Pi.single 1 1))).toLinearMap).prod
            ⊥ = ⊤ ∧
      (((LinearMap.ker φ).map (mfderivMk (markedLine φ v w (Pi.single 1 1))).toLinearMap).prod
          ⊥).comap (mfderiv 𝓘(ℂ, Fin (2 * n + 3) → ℂ) ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod
          ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) (pointedLineEval (n := n))
          ⟨markedLinePoint ⟨_, mk_mem_markedLineSpace_of_eq_markedLine hvw hv hw hv₀ h₀⟩,
            markedLinePoint_mem_pointedLineIncidence _⟩).toLinearMap = ⊥ := by
  have hsub := isMAnalyticSubmanifold_pointedLineIncidence (n := n) (L := Fin 3)
    (ContinuousLinearEquiv.ofFinrankEq (F := Fin (finrank ℂ
      ((Fin 2 → Fin (n + 2 - 2) → ℂ) × (Fin 3 → Fin (n + 1) → ℂ))) → ℂ) (by simp))
  rw [Fintype.card_fin 3] at hsub
  obtain ⟨C, hC, hemb⟩ := hsub.exists_isSmoothEmbedding
  exact ⟨C, hC, hemb, range_mfderiv_pointedLineEval_sup_eq_top hemb (by simp) hvw hv hw hv₀ h₀,
    comap_mfderiv_pointedLineEval_eq_bot (by simp) hemb (by simp) hvw hv hw hv₀ h₀⟩

/-! ### Transversality to the embedded hyperplane -/

variable {m : ℕ} {f : (Fin (m + 1) → ℂ) →ₗ[ℂ] Fin (n + 1 + 1) → ℂ} {x : ℙ ℂ (Fin (m + 1) → ℂ)}

/-- **The evaluation of the incidence manifold is transverse to the embedded `H × {p} × {q}`.** In
the setting of `TauCeti.ComplexProjectiveSpace.range_mfderiv_pointedLineEval_sup_eq_top`, let
`Projectivization.map f` embed `ℙᵐ` onto the hyperplane `H = ℙ(ker φ)`, for `f` injective with
range `ker φ`, and let `x` be sent to the point `h` of the marked line on `H`. Then the range of the
derivative of the evaluation at the point of the marked line and the tangent space
`T_x ℙᵐ × 0 × 0` of `H × {[v]} × {[w]}`, embedded by the derivative of `Projectivization.map f`,
span the tangent space of `ℙⁿ⁺¹ × ℙⁿ⁺¹ × ℙⁿ⁺¹`. -/
theorem range_mfderiv_pointedLineEval_sup_range_mfderiv_map_eq_top
    (hs : IsSmoothEmbedding I ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) r
      (Subtype.val : pointedLineIncidence n (Fin 3) → _)) (hr : r ≠ 0)
    (hvw : LinearIndependent ℂ ![v, w]) (hv : φ v ≠ 0) (hw : φ w ≠ 0)
    {v₀ : Fin (2 * (n + 1) + 1 + 1) → ℂ} (hv₀ : v₀ ≠ 0)
    (h₀ : markedLineCoords ℂ (n + 1) v₀ = markedLine φ v w) (hf : Injective f)
    (hfφ : LinearMap.range f = LinearMap.ker φ)
    (hx : map f hf x = (markedLineEval ℂ (n + 1) (Projectivization.mk ℂ v₀ hv₀)).1) :
    LinearMap.range (mfderiv I ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod
        ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) (pointedLineEval (n := n))
        ⟨markedLinePoint ⟨_, mk_mem_markedLineSpace_of_eq_markedLine hvw hv hw hv₀ h₀⟩,
          markedLinePoint_mem_pointedLineIncidence _⟩).toLinearMap ⊔
        (LinearMap.range
          (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) (map f hf) x).toLinearMap).prod ⊥ =
      ⊤ := by
  rw [range_mfderiv_map_eq_map_mfderivMk_markedLine hvw hv hw hv₀ h₀ hf hfφ hx]
  exact range_mfderiv_pointedLineEval_sup_eq_top hs hr hvw hv hw hv₀ h₀

/-- **The evaluation of the incidence manifold meets the embedded `H × {p} × {q}` in an isolated
point.** In the setting of
`TauCeti.ComplexProjectiveSpace.range_mfderiv_pointedLineEval_sup_range_mfderiv_map_eq_top`, for a
manifold structure of complex dimension `2 n + 3`, only the zero tangent vector at the point of the
marked line is sent by the derivative of the evaluation into the tangent space of
`H × {[v]} × {[w]}`. -/
theorem comap_mfderiv_pointedLineEval_range_mfderiv_map_eq_bot [FiniteDimensional ℂ E]
    (hE : finrank ℂ E = 2 * n + 3)
    (hs : IsSmoothEmbedding I ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) r
      (Subtype.val : pointedLineIncidence n (Fin 3) → _)) (hr : r ≠ 0)
    (hvw : LinearIndependent ℂ ![v, w]) (hv : φ v ≠ 0) (hw : φ w ≠ 0)
    {v₀ : Fin (2 * (n + 1) + 1 + 1) → ℂ} (hv₀ : v₀ ≠ 0)
    (h₀ : markedLineCoords ℂ (n + 1) v₀ = markedLine φ v w) (hf : Injective f)
    (hfφ : LinearMap.range f = LinearMap.ker φ)
    (hx : map f hf x = (markedLineEval ℂ (n + 1) (Projectivization.mk ℂ v₀ hv₀)).1) :
    ((LinearMap.range
        (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) (map f hf) x).toLinearMap).prod ⊥).comap
        (mfderiv I ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod
        ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) (pointedLineEval (n := n))
        ⟨markedLinePoint ⟨_, mk_mem_markedLineSpace_of_eq_markedLine hvw hv hw hv₀ h₀⟩,
          markedLinePoint_mem_pointedLineIncidence _⟩).toLinearMap = ⊥ := by
  rw [range_mfderiv_map_eq_map_mfderivMk_markedLine hvw hv hw hv₀ h₀ hf hfφ hx]
  exact comap_mfderiv_pointedLineEval_eq_bot hE hs hr hvw hv hw hv₀ h₀

/-! ### The sign of the intersection point -/

/-- **The normal derivative of the evaluation of the compact manifold of pointed lines.** For the
fixed atlas `TauCeti.ComplexProjectiveSpace.instChartedSpacePointedLineIncidence`, at the point of
the line through `[v]` and `[w]` marked at its point `h` on `H = ℙ(ker φ)`, the derivative of the
evaluation followed by the projection onto the normal space
`(T_h ℙⁿ⁺¹ ⧸ T_h H) × T_p ℙⁿ⁺¹ × T_q ℙⁿ⁺¹` of `H × {[v]} × {[w]}` is an isomorphism from the
tangent space of the compact manifold
(`TauCeti.ComplexProjectiveSpace.pointedLineEvalNormalEquiv_apply`). Here `T_h H` is the image of
`ker φ` under the derivative of the projection at a representative of `h`, as in
`TauCeti.ComplexProjectiveSpace.range_mfderiv_pointedLineEval_sup_eq_top`. -/
def pointedLineEvalNormalEquiv
    (hvw : LinearIndependent ℂ ![v, w]) (hv : φ v ≠ 0) (hw : φ w ≠ 0)
    {v₀ : Fin (2 * (n + 1) + 1 + 1) → ℂ} (hv₀ : v₀ ≠ 0)
    (h₀ : markedLineCoords ℂ (n + 1) v₀ = markedLine φ v w) :
    (Fin (2 * n + Fintype.card (Fin 3)) → ℂ) ≃ₗ[ℂ]
      ((Fin (n + 1) → ℂ) ⧸
        (LinearMap.ker φ).map (mfderivMk (markedLine φ v w (Pi.single 1 1))).toLinearMap) ×
        (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) :=
  -- The tangent spaces are their model spaces, so the derivative of the evaluation is read as a
  -- linear map between the model spaces. The kernel is elaborated last (`by exact`), so that it is
  -- stated on the model spaces too.
  LinearMap.prodQuotientEquivOfSupEqTopOfComapEqBot _
    (ContinuousLinearMap.toLinearMap (R := ℂ) (S := ℂ)
      (M := Fin (2 * n + Fintype.card (Fin 3)) → ℂ)
      (M₂ := (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ))
      (mfderiv 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ) ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod
        ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) (pointedLineEval (n := n))
        ⟨markedLinePoint ⟨_, mk_mem_markedLineSpace_of_eq_markedLine hvw hv hw hv₀ h₀⟩,
          markedLinePoint_mem_pointedLineIncidence _⟩))
    (range_mfderiv_pointedLineEval_sup_eq_top
      (isSmoothEmbedding_subtypeVal_pointedLineIncidence n (Fin 3) ω) (by simp) hvw hv hw hv₀ h₀)
    (by exact comap_mfderiv_pointedLineEval_eq_bot (by simp)
          (isSmoothEmbedding_subtypeVal_pointedLineIncidence n (Fin 3) ω) (by simp) hvw hv hw hv₀
          h₀)

/-- The normal derivative of the evaluation sends a tangent vector `X` at the marked line to the
class of the first component of the derivative of the evaluation along `X`, and to its other two
components. -/
@[simp]
theorem pointedLineEvalNormalEquiv_apply
    (hvw : LinearIndependent ℂ ![v, w]) (hv : φ v ≠ 0) (hw : φ w ≠ 0)
    {v₀ : Fin (2 * (n + 1) + 1 + 1) → ℂ} (hv₀ : v₀ ≠ 0)
    (h₀ : markedLineCoords ℂ (n + 1) v₀ = markedLine φ v w)
    (X : Fin (2 * n + Fintype.card (Fin 3)) → ℂ) :
    pointedLineEvalNormalEquiv hvw hv hw hv₀ h₀ X =
      (Submodule.Quotient.mk (mfderiv 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ)
        ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod 𝓘(ℂ, Fin (n + 1) → ℂ)))
        (pointedLineEval (n := n))
        ⟨markedLinePoint ⟨_, mk_mem_markedLineSpace_of_eq_markedLine hvw hv hw hv₀ h₀⟩,
          markedLinePoint_mem_pointedLineIncidence _⟩ X).1,
        (mfderiv 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ)
        ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod 𝓘(ℂ, Fin (n + 1) → ℂ)))
        (pointedLineEval (n := n))
        ⟨markedLinePoint ⟨_, mk_mem_markedLineSpace_of_eq_markedLine hvw hv hw hv₀ h₀⟩,
          markedLinePoint_mem_pointedLineIncidence _⟩ X).2) := by
  -- The tangent spaces of the derivative are its model spaces only up to unfolding, so the
  -- computation rule is applied up to definitional unfolding.
  exact LinearMap.prodQuotientEquivOfSupEqTopOfComapEqBot_apply _ _ _ _ X

/-- **In the compact manifold of pointed lines, the line through two points meets `H × {p} × {q}`
with sign `+1`.** For the fixed atlas
`TauCeti.ComplexProjectiveSpace.instChartedSpacePointedLineIncidence`, at the point of the line
through `[v]` and `[w]` marked at its point on `H = ℙ(ker φ)`, the normal derivative of the
evaluation carries the canonical orientation of the complex manifold to the ordered product of the
canonical orientations of the three normal factors `T_h ℙⁿ⁺¹ ⧸ T_h H`, `T_p ℙⁿ⁺¹` and
`T_q ℙⁿ⁺¹`, with no sign. -/
theorem map_orientationAt_complexManifoldOrientation_pointedLineEvalNormalEquiv
    (hvw : LinearIndependent ℂ ![v, w]) (hv : φ v ≠ 0) (hw : φ w ≠ 0)
    {v₀ : Fin (2 * (n + 1) + 1 + 1) → ℂ} (hv₀ : v₀ ≠ 0)
    (h₀ : markedLineCoords ℂ (n + 1) v₀ = markedLine φ v w) :
    Orientation.map _ ((pointedLineEvalNormalEquiv hvw hv hw hv₀ h₀).restrictScalars ℝ)
        ((complexManifoldOrientation (Fin (2 * n + Fintype.card (Fin 3)) → ℂ)
          (pointedLineIncidence n (Fin 3))).orientationAt
          ⟨markedLinePoint ⟨_, mk_mem_markedLineSpace_of_eq_markedLine hvw hv hw hv₀ h₀⟩,
            markedLinePoint_mem_pointedLineIncidence _⟩) =
      Orientation.reindex ℝ _
        (finCongr (by rw [(pointedLineEvalNormalEquiv hvw hv hw hv₀ h₀).finrank_eq,
          finrank_prod, finrank_prod]; ring))
        ((complexOrientation _).prod
          ((complexOrientation (Fin (n + 1) → ℂ)).prod (complexOrientation (Fin (n + 1) → ℂ))
            finrank_real_eq_two_mul_finrank_complex finrank_real_eq_two_mul_finrank_complex)
          finrank_real_eq_two_mul_finrank_complex
          (by rw [finrank_prod, finrank_real_eq_two_mul_finrank_complex])) := by
  rw [orientationAt_complexManifoldOrientation_eq_complexOrientation]
  exact (pointedLineEvalNormalEquiv hvw hv hw hv₀ h₀).map_complexOrientation_eq_prod_prod

end TauCeti.ComplexProjectiveSpace
