/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.PointedIncidence
public import TauCeti.Geometry.Manifold.Instances.Grassmannian
public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import TauCeti.Geometry.Manifold.Projectivization.MarkedLine.Evaluation
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Transverse evaluation of the pointed line incidence manifold

The pointed line incidence correspondence `TauCeti.ComplexProjectiveSpace.pointedLineIncidence n
(Fin 3)` of `CPⁿ⁺¹` consists of the pairs `(W, x)` of a plane `W` of `ℂⁿ⁺²` and three points `x 0`,
`x 1`, `x 2` of the line `ℙ(W)`. It is a compact complex submanifold of
`Gr(2, n + 2) × (CPⁿ⁺¹)³` of dimension `2 n + 3`
(`TauCeti.ComplexProjectiveSpace.isMAnalyticSubmanifold_pointedLineIncidence`), so
`TauCeti.IsMAnalyticSubmanifold.exists_isSmoothEmbedding` gives it a complex manifold structure for
which the inclusion is an analytic embedding. This file proves that its evaluation at the three
points (`TauCeti.ComplexProjectiveSpace.pointedLineIncidenceEval`) is transverse to
`H × {p} × {q}`, for a hyperplane `H = ℙ(ker φ)` and two distinct points `p`, `q` off `H`, at the
one point `y` that it sends there
(`TauCeti.ComplexProjectiveSpace.existsUnique_mem_pointedLineIncidence`): the line through `p` and
`q`, marked at its point on `H`.

* **Transversality.** The range of the derivative of the evaluation at `y` and the tangent space
  of `H × {p} × {q}` span the tangent space of `ℙⁿ⁺¹ × ℙⁿ⁺¹ × ℙⁿ⁺¹`
  (`TauCeti.ComplexProjectiveSpace.range_mfderiv_pointedLineIncidenceEval_sup_eq_top`).
* **Isolation.** Only the zero tangent vector at `y` is sent into the tangent space of
  `H × {p} × {q}`
  (`TauCeti.ComplexProjectiveSpace.comap_mfderiv_pointedLineIncidenceEval_eq_bot`).

In these two statements the tangent space of `H` is the image of `ker φ` under the derivative of the
projection. Both are also given with the range of the derivative of an embedding
`Projectivization.map f` of `ℙᵐ` onto `H`, the tangent space of `H` as a submanifold
(`range_mfderiv_pointedLineIncidenceEval_sup_range_mfderiv_map_eq_top`,
`comap_mfderiv_pointedLineIncidenceEval_range_mfderiv_map_eq_bot`), which is the same space
(`TauCeti.range_mfderiv_map_eq_map_mfderivMk_markedLine`).

Both hold for every manifold structure on the correspondence whose inclusion into
`Gr(2, n + 2) × (CPⁿ⁺¹)³` is a `C^k` embedding, `k ≥ 1`, the second when the structure has the
dimension `2 n + 3` of the correspondence. Together with the uniqueness of `y`, they say that the
evaluation meets `H × {p} × {q}` transversally in exactly one point, the geometric input of the
three-point count `⟨x, xⁿ⁺¹, xⁿ⁺¹⟩_L = 1` of the hyperplane class `x` in the line class `L`.

The point `y` is the point of a three-pointed line
(`TauCeti.ComplexProjectiveSpace.markedLinePoint`), and the three-pointed lines form the open
subset `TauCeti.markedLineSpace ℂ (n + 1)` of `ℙ²ⁿ⁺³`, on which the evaluation is
`TauCeti.markedLineEval`. The map from that open subset to the correspondence is analytic into
`Gr(2, n + 2) × (CPⁿ⁺¹)³` (`contMDiffAt_of_eventually_eq_markedLinePoint`,
`contMDiffOn_markedLinePoint`): the plane of a line is
spanned by the two columns of its homogeneous coordinates
(`TauCeti.finiteGrassmannian.contMDiffAt_of_eventually_eq_frameSpan`), and its points are the
evaluation. Through the embedding it is differentiable into the correspondence
(`mdifferentiableAt_of_eventually_eq_markedLinePoint`), so by the chain rule the derivative of
`TauCeti.markedLineEval` factors through the derivative of the evaluation of the correspondence
(`mfderiv_pointedLineIncidenceEval_mfderiv_of_eventually_eq_markedLinePoint`). The transversality
of `TauCeti.markedLineEval` (`TauCeti.range_mfderiv_markedLineEval_sup_eq_top`) then passes to the
correspondence. Its isolation (`TauCeti.comap_mfderiv_markedLineEval_eq_bot`) makes the derivative
of the map from the open subset injective, hence bijective between tangent spaces of the same
dimension (`bijective_mfderiv_of_eventually_eq_markedLinePoint`), and so passes as well.

## Main results

* `TauCeti.ComplexProjectiveSpace.contMDiffAt_of_eventually_eq_markedLinePoint`,
  `TauCeti.ComplexProjectiveSpace.contMDiffOn_markedLinePoint`,
  `TauCeti.ComplexProjectiveSpace.mdifferentiableAt_of_eventually_eq_markedLinePoint`: the point of
  a three-pointed line in the correspondence is analytic, also on the whole space of three-pointed
  lines, and differentiable for an embedded manifold structure.
* `mfderiv_pointedLineIncidenceEval_mfderiv_of_eventually_eq_markedLinePoint`,
  `TauCeti.ComplexProjectiveSpace.bijective_mfderiv_of_eventually_eq_markedLinePoint`: its
  derivative followed by that of the evaluation is the derivative of `TauCeti.markedLineEval`, and
  it is bijective where the latter is injective.
* `TauCeti.ComplexProjectiveSpace.contMDiff_pointedLineIncidenceEvalAt`,
  `TauCeti.ComplexProjectiveSpace.contMDiff_pointedLineIncidenceEval`: the evaluations at one point
  and at the three points are `C^k`.
* `TauCeti.ComplexProjectiveSpace.mfderiv_pointedLineIncidenceEval_apply`: the derivative of the
  evaluation at the three points is the family of the derivatives of the evaluations at each.
* `TauCeti.ComplexProjectiveSpace.range_mfderiv_pointedLineIncidenceEval_sup_eq_top`,
  `range_mfderiv_pointedLineIncidenceEval_sup_range_mfderiv_map_eq_top`: it is transverse to
  `H × {p} × {q}`.
* `TauCeti.ComplexProjectiveSpace.comap_mfderiv_pointedLineIncidenceEval_eq_bot`,
  `comap_mfderiv_pointedLineIncidenceEval_range_mfderiv_map_eq_bot`: it meets `H × {p} × {q}` in
  an isolated point.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2, AMS (1997), 45–96, §10 (the
  lines through two points meeting a hyperplane in the quantum cohomology of projective space).
-/

public section

open Function Set Topology Projectivization Module
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

section Point

/-- **The point of a three-pointed line is analytic**, read in `Gr(2, n + 2) × (CPⁿ⁺¹)³`: a map
from `ℙ²ⁿ⁺³` which near a three-pointed line `x₀` is the point
`TauCeti.ComplexProjectiveSpace.markedLinePoint` of the incidence correspondence is `C^r` at `x₀`.
The plane of a line is spanned by the two columns of its homogeneous coordinates, and its points
are the evaluation `TauCeti.markedLineEval`. -/
theorem contMDiffAt_of_eventually_eq_markedLinePoint
    {g : ℙ ℂ (Fin (2 * (n + 1) + 1 + 1) → ℂ) →
      finiteGrassmannian ℂ 2 (n + 2) × (Fin 3 → ComplexProjectiveSpace (n + 1))}
    {x₀ : markedLineSpace ℂ (n + 1)}
    (hg : ∀ᶠ y in 𝓝 x₀.val, ∃ hy : y ∈ markedLineSpace ℂ (n + 1), g y = markedLinePoint ⟨y, hy⟩)
    (r : ℕ∞ω) :
    ContMDiffAt 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ)
      ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
        (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) r g x₀ := by
  have hU : markedLineSpace ℂ (n + 1) ∈ 𝓝 x₀.val := isOpen_markedLineSpace.mem_nhds x₀.property
  -- Local analytic homogeneous coordinates of the points near `x₀`.
  obtain ⟨L, hL, hLx⟩ := exists_contMDiffAt_eventually_eq_mk (f := id) (x := x₀.val) (r := r)
    contMDiffAt_id
  refine ContMDiffAt.prodMk ?_ (contMDiffAt_pi_iff.2 fun i ↦ ?_)
  · -- The plane is spanned by the two columns of the homogeneous coordinates.
    refine finiteGrassmannian.contMDiffAt_of_eventually_eq_frameSpan
      (F := fun y i ↦ markedLineCoords ℂ (n + 1) (L y) (Pi.single i 1)) ?_ ?_
    · have hc : ContDiff ℂ r fun v : Fin (2 * (n + 1) + 1 + 1) → ℂ ↦
          fun (i : Fin 2) (j : Fin (n + 2)) ↦ markedLineCoords ℂ (n + 1) v (Pi.single i 1) j := by
        simp only [markedLineCoords_single]
        fun_prop
      exact hc.contMDiff.contMDiffAt.comp _ hL
    · filter_upwards [hg, hLx] with y ⟨hy, hgy⟩ ⟨hLy, hyL⟩
      have hy' : Projectivization.mk ℂ (L y) hLy ∈ markedLineSpace ℂ (n + 1) := hyL ▸ hy
      have hinj := (mk_mem_markedLineSpace_iff hLy).1 hy'
      have hF : (fun i ↦ markedLineCoords ℂ (n + 1) (L y) (Pi.single i 1)) =
          (finiteFullRankFrame.ofInjective _ hinj).val :=
        funext fun i ↦ (finiteFullRankFrame.coe_ofInjective_apply hinj i).symm
      refine ⟨hF ▸ (finiteFullRankFrame.ofInjective _ hinj).property, Subtype.ext ?_⟩
      have hxy : (⟨y, hy⟩ : markedLineSpace ℂ (n + 1)) = ⟨_, hy'⟩ := Subtype.ext hyL
      simp only [hgy, markedLinePoint_fst, hxy, coe_markedLinePlane_mk hLy hy']
      rw [← finiteGrassmannian.coe_frameSpan_ofInjective hinj]
      congr 2
      exact Subtype.ext hF.symm
  · -- The points are the evaluation at the marked points, read in `CPⁿ⁺¹`.
    have hev := (contMDiffOn_markedLineEval (𝕜 := ℂ) (n := n + 1) r).contMDiffAt hU
    have he := contMDiff_homeomorphProjectivization_symm (n := n + 1) r
    have hpt : (fun y ↦ (g y).2 i) =ᶠ[𝓝 x₀.val]
        fun y ↦ (homeomorphProjectivization (n + 1)).symm (![(markedLineEval ℂ (n + 1) y).1,
          (markedLineEval ℂ (n + 1) y).2.1, (markedLineEval ℂ (n + 1) y).2.2] i) := by
      filter_upwards [hg] with y ⟨hy, hgy⟩
      rw [hgy, Homeomorph.eq_symm_apply]
      fin_cases i <;> simp
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hpt
    fin_cases i
    · exact (he _).comp _ (contMDiffAt_fst.comp _ hev)
    · exact (he _).comp _ (contMDiffAt_fst.comp _ (contMDiffAt_snd.comp _ hev))
    · exact (he _).comp _ (contMDiffAt_snd.comp _ (contMDiffAt_snd.comp _ hev))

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
      (markedLineSpace ℂ (n + 1)) := fun x hx ↦
  (contMDiffAt_of_eventually_eq_markedLinePoint (x₀ := ⟨x, hx⟩) (by
    filter_upwards [isOpen_markedLineSpace.mem_nhds hx] with y hy using ⟨hy, hg y hy⟩)
      r).contMDiffWithinAt

open scoped Classical in
/-- The point of the incidence correspondence of a three-pointed line, extended to all of
`ℙ²ⁿ⁺³` by the point of `x₀` off the open space of three-pointed lines. -/
private noncomputable def markedLinePointExt (x₀ : markedLineSpace ℂ (n + 1))
    (x : ℙ ℂ (Fin (2 * (n + 1) + 1 + 1) → ℂ)) : pointedLineIncidence n (Fin 3) :=
  if h : x ∈ markedLineSpace ℂ (n + 1) then
    ⟨markedLinePoint ⟨x, h⟩, markedLinePoint_mem_pointedLineIncidence _⟩
  else ⟨markedLinePoint x₀, markedLinePoint_mem_pointedLineIncidence _⟩

private theorem markedLinePointExt_of_mem (x₀ : markedLineSpace ℂ (n + 1))
    {x : ℙ ℂ (Fin (2 * (n + 1) + 1 + 1) → ℂ)} (hx : x ∈ markedLineSpace ℂ (n + 1)) :
    (markedLinePointExt x₀ x : finiteGrassmannian ℂ 2 (n + 2) ×
      (Fin 3 → ComplexProjectiveSpace (n + 1))) = markedLinePoint ⟨x, hx⟩ := by
  simp [markedLinePointExt, hx]

private theorem markedLinePointExt_self (x₀ : markedLineSpace ℂ (n + 1)) :
    markedLinePointExt x₀ x₀ =
      ⟨markedLinePoint x₀, markedLinePoint_mem_pointedLineIncidence _⟩ :=
  Subtype.ext (markedLinePointExt_of_mem x₀ x₀.property)

private theorem eventually_markedLinePointExt (x₀ : markedLineSpace ℂ (n + 1)) :
    ∀ᶠ y in 𝓝 x₀.val, ∃ hy : y ∈ markedLineSpace ℂ (n + 1),
      (markedLinePointExt x₀ y : finiteGrassmannian ℂ 2 (n + 2) ×
        (Fin 3 → ComplexProjectiveSpace (n + 1))) = markedLinePoint ⟨y, hy⟩ := by
  filter_upwards [isOpen_markedLineSpace.mem_nhds x₀.property] with y hy
  exact ⟨hy, markedLinePointExt_of_mem x₀ hy⟩

end Point

/-! ### The evaluation of the incidence correspondence -/

section Evaluation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} {k : ℕ∞ω}

/-- **The evaluation at a marked point is smooth**: for a manifold structure on the incidence
correspondence whose inclusion into `Gr(2, n + 2) × (CPⁿ⁺¹)ᴸ` is `C^k`, the evaluation at the point
labelled `l` is `C^k`. -/
theorem contMDiff_pointedLineIncidenceEvalAt {L : Type*} [Fintype L]
    [ChartedSpace H (pointedLineIncidence n L)]
    (hι : ContMDiff I ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
      (ModelWithCorners.pi fun _ : L ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) k
      (Subtype.val : pointedLineIncidence n L → _)) (l : L) :
    ContMDiff I 𝓘(ℂ, Fin (n + 1) → ℂ) k (pointedLineIncidenceEvalAt (n := n) l) :=
  ((contMDiff_homeomorphProjectivization (n := n + 1) k).comp
    ((contMDiff_apply (i := l)).comp (contMDiff_snd.comp hι))).congr
      (pointedLineIncidenceEvalAt_apply l)

variable [ChartedSpace H (pointedLineIncidence n (Fin 3))]

/-- For a `C^k` manifold structure on the incidence correspondence with `C^k` inclusion into
`Gr(2, n + 2) × (CPⁿ⁺¹)³`, its evaluation is `C^k`. -/
theorem contMDiff_pointedLineIncidenceEval
    (hι : ContMDiff I ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) k
      (Subtype.val : pointedLineIncidence n (Fin 3) → _)) :
    ContMDiff I (𝓘(ℂ, Fin (n + 1) → ℂ).prod (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) k
      (pointedLineIncidenceEval n) :=
  ((contMDiff_pointedLineIncidenceEvalAt hι 0).prodMk
    ((contMDiff_pointedLineIncidenceEvalAt hι 1).prodMk
      (contMDiff_pointedLineIncidenceEvalAt hι 2))).congr pointedLineIncidenceEval_apply

/-- The derivative of the evaluation at the three points is the family of the derivatives of the
evaluations at each of them. -/
theorem mfderiv_pointedLineIncidenceEval_apply
    (hι : ContMDiff I ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) k
      (Subtype.val : pointedLineIncidence n (Fin 3) → _)) (hk : k ≠ 0)
    (y : pointedLineIncidence n (Fin 3)) (v : TangentSpace I y) :
    mfderiv I ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod
        ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) (pointedLineIncidenceEval n) y v =
      (mfderiv I 𝓘(ℂ, Fin (n + 1) → ℂ) (pointedLineIncidenceEvalAt 0) y v,
        mfderiv I 𝓘(ℂ, Fin (n + 1) → ℂ) (pointedLineIncidenceEvalAt 1) y v,
        mfderiv I 𝓘(ℂ, Fin (n + 1) → ℂ) (pointedLineIncidenceEvalAt 2) y v) := by
  have hd (l : Fin 3) := (contMDiff_pointedLineIncidenceEvalAt hι l y).mdifferentiableAt hk
  rw [funext (pointedLineIncidenceEval_apply (n := n))]
  exact ((hd 0).mfderiv_prodMk_apply ((hd 1).prodMk (hd 2)) v).trans
    (congrArg _ ((hd 1).mfderiv_prodMk_apply (hd 2) v))

variable {g : ℙ ℂ (Fin (2 * (n + 1) + 1 + 1) → ℂ) → pointedLineIncidence n (Fin 3)}
  {x₀ : markedLineSpace ℂ (n + 1)}

/-- For a manifold structure on the incidence correspondence whose inclusion into
`Gr(2, n + 2) × (CPⁿ⁺¹)³` is a `C^k` embedding, `k ≥ 1`, a map from `ℙ²ⁿ⁺³` into the
correspondence which near a three-pointed line `x₀` is its point
`TauCeti.ComplexProjectiveSpace.markedLinePoint` is differentiable at `x₀`. -/
theorem mdifferentiableAt_of_eventually_eq_markedLinePoint
    (hι : Manifold.IsSmoothEmbedding I ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) k
      (Subtype.val : pointedLineIncidence n (Fin 3) → _)) (hk : k ≠ 0)
    (hg : ∀ᶠ y in 𝓝 x₀.val, ∃ hy : y ∈ markedLineSpace ℂ (n + 1),
      (g y : finiteGrassmannian ℂ 2 (n + 2) × (Fin 3 → ComplexProjectiveSpace (n + 1))) =
        markedLinePoint ⟨y, hy⟩) :
    MDifferentiableAt 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ) I g x₀ :=
  (hι.mdifferentiableAt_iff_comp hk).2
    ((contMDiffAt_of_eventually_eq_markedLinePoint (g := Subtype.val ∘ g) hg 1).mdifferentiableAt
      one_ne_zero)

/-- **The derivative of `TauCeti.markedLineEval` factors through the evaluation of the incidence
correspondence.** In the setting of
`TauCeti.ComplexProjectiveSpace.mdifferentiableAt_of_eventually_eq_markedLinePoint`, the derivative
of `TauCeti.markedLineEval` at the three-pointed line `x₀` is the derivative at `x₀` of the map `g`
into the correspondence followed by the derivative of the evaluation at `g x₀`. -/
theorem mfderiv_pointedLineIncidenceEval_mfderiv_of_eventually_eq_markedLinePoint
    (hι : Manifold.IsSmoothEmbedding I ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) k
      (Subtype.val : pointedLineIncidence n (Fin 3) → _)) (hk : k ≠ 0)
    (hg : ∀ᶠ y in 𝓝 x₀.val, ∃ hy : y ∈ markedLineSpace ℂ (n + 1),
      (g y : finiteGrassmannian ℂ 2 (n + 2) × (Fin 3 → ComplexProjectiveSpace (n + 1))) =
        markedLinePoint ⟨y, hy⟩)
    (X : TangentSpace 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ) x₀.val) :
    mfderiv I (𝓘(ℂ, Fin (n + 1) → ℂ).prod (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ)))
        (pointedLineIncidenceEval n) (g x₀) (mfderiv 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ) I g x₀ X) =
      mfderiv 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ) (𝓘(ℂ, Fin (n + 1) → ℂ).prod
        (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) (markedLineEval ℂ (n + 1)) x₀ X := by
  have hcomp : pointedLineIncidenceEval n ∘ g =ᶠ[𝓝 x₀.val] markedLineEval ℂ (n + 1) := by
    filter_upwards [hg] with y ⟨hy, hgy⟩
    have : g y = ⟨markedLinePoint ⟨y, hy⟩, markedLinePoint_mem_pointedLineIncidence _⟩ :=
      Subtype.ext hgy
    rw [comp_apply, this, pointedLineIncidenceEval_markedLinePoint]
  have h := congrArg (fun L ↦ L X) (hcomp.mfderiv_eq (I := 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ))
    (I' := 𝓘(ℂ, Fin (n + 1) → ℂ).prod (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))))
  rw [mfderiv_comp _ ((contMDiff_pointedLineIncidenceEval hι.contMDiff _).mdifferentiableAt hk)
    (mdifferentiableAt_of_eventually_eq_markedLinePoint hι hk hg)] at h
  exact h

/-- **The map from the three-pointed lines to the incidence manifold is a local isomorphism of
tangent spaces.** In the setting of
`TauCeti.ComplexProjectiveSpace.mdifferentiableAt_of_eventually_eq_markedLinePoint`, for a manifold
structure modelled on a space of complex dimension `2 n + 3`, the dimension of the correspondence,
the derivative of `g` at a three-pointed line `x₀` where the derivative of `TauCeti.markedLineEval`
is injective is bijective. -/
theorem bijective_mfderiv_of_eventually_eq_markedLinePoint
    (hι : Manifold.IsSmoothEmbedding I ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) k
      (Subtype.val : pointedLineIncidence n (Fin 3) → _)) (hk : k ≠ 0)
    (hE : finrank ℂ E = 2 * n + 3)
    (hg : ∀ᶠ y in 𝓝 x₀.val, ∃ hy : y ∈ markedLineSpace ℂ (n + 1),
      (g y : finiteGrassmannian ℂ 2 (n + 2) × (Fin 3 → ComplexProjectiveSpace (n + 1))) =
        markedLinePoint ⟨y, hy⟩)
    (hinj : Injective (mfderiv 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ) (𝓘(ℂ, Fin (n + 1) → ℂ).prod
      (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) (markedLineEval ℂ (n + 1)) x₀)) :
    Bijective (mfderiv 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ) I g x₀) := by
  have hA : Injective (mfderiv 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ) I g x₀) := fun X Y h ↦ hinj <| by
    rw [← mfderiv_pointedLineIncidenceEval_mfderiv_of_eventually_eq_markedLinePoint hι hk hg,
      ← mfderiv_pointedLineIncidenceEval_mfderiv_of_eventually_eq_markedLinePoint hι hk hg, h]
  have hfin : 0 < finrank ℂ (TangentSpace I (g x₀)) := by
    rw [finrank_tangentSpace, hE]
    omega
  have := Module.finite_of_finrank_pos hfin
  refine ⟨hA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ) I g x₀).toLinearMap) ?_).1 hA⟩
  rw [finrank_tangentSpace, finrank_tangentSpace, hE, Module.finrank_fin_fun]
  ring

variable {φ : Dual ℂ (Fin (n + 2) → ℂ)}

section Representatives

variable {v w : Fin (n + 2) → ℂ}

/-- **The evaluation of the incidence manifold is transverse to `H × {p} × {q}`.** Give the pointed
line incidence correspondence a manifold structure whose inclusion into `Gr(2, n + 2) × (CPⁿ⁺¹)³`
is a `C^k` embedding, `k ≥ 1`. Let `[v₀]` be the line through `[v]` and `[w]` marked at its point
`h` on `H = ℙ(ker φ)`, for `v` and `w` linearly independent and off `ker φ`. At its point in the
incidence correspondence, the range of the derivative of the evaluation and the tangent space
`T_h H × 0 × 0` of `H × {[v]} × {[w]}` span the tangent space of `ℙⁿ⁺¹ × ℙⁿ⁺¹ × ℙⁿ⁺¹`. Here
`T_h H` is the image of `ker φ` under the derivative of the projection at a representative of `h`,
as in `TauCeti.range_mfderiv_markedLineEval_sup_eq_top`. -/
theorem range_mfderiv_pointedLineIncidenceEval_sup_eq_top
    (hι : Manifold.IsSmoothEmbedding I ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) k
      (Subtype.val : pointedLineIncidence n (Fin 3) → _)) (hk : k ≠ 0)
    (hvw : LinearIndependent ℂ ![v, w]) (hv : φ v ≠ 0) (hw : φ w ≠ 0)
    {v₀ : Fin (2 * (n + 1) + 1 + 1) → ℂ} (hv₀ : v₀ ≠ 0)
    (h₀ : markedLineCoords ℂ (n + 1) v₀ = markedLine φ v w) :
    LinearMap.range (mfderiv I ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod
        ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) (pointedLineIncidenceEval n)
        ⟨markedLinePoint ⟨_, mk_mem_markedLineSpace_of_eq_markedLine hvw hv hw hv₀ h₀⟩,
          markedLinePoint_mem_pointedLineIncidence _⟩).toLinearMap ⊔
        ((LinearMap.ker φ).map (mfderivMk (markedLine φ v w (Pi.single 1 1))).toLinearMap).prod
          ⊥ = ⊤ := by
  have hDA := mfderiv_pointedLineIncidenceEval_mfderiv_of_eventually_eq_markedLinePoint hι hk
    (eventually_markedLinePointExt
      ⟨_, mk_mem_markedLineSpace_of_eq_markedLine hvw hv hw hv₀ h₀⟩)
  rw [← markedLinePointExt_self]
  -- The range of the derivative of the evaluation contains that of the evaluation of marked lines.
  refine top_le_iff.1 ((range_mfderiv_markedLineEval_sup_eq_top hvw hv hw hv₀ h₀).ge.trans
    (sup_le_sup_right ?_ _))
  rintro _ ⟨X, rfl⟩
  exact ⟨_, hDA X⟩

/-- **The intersection point of the evaluation of the incidence manifold with `H × {p} × {q}` is
isolated.** In the setting of
`TauCeti.ComplexProjectiveSpace.range_mfderiv_pointedLineIncidenceEval_sup_eq_top`, for a manifold
structure of complex dimension `2 n + 3`, only the zero tangent vector at the point of the marked
line is sent by the derivative of the evaluation into `T_h H × 0 × 0`. Together with the
transversality, the evaluation meets `H × {[v]} × {[w]}` transversally there, in a point of
dimension zero. -/
theorem comap_mfderiv_pointedLineIncidenceEval_eq_bot (hE : finrank ℂ E = 2 * n + 3)
    (hι : Manifold.IsSmoothEmbedding I ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) k
      (Subtype.val : pointedLineIncidence n (Fin 3) → _)) (hk : k ≠ 0)
    (hvw : LinearIndependent ℂ ![v, w]) (hv : φ v ≠ 0) (hw : φ w ≠ 0)
    {v₀ : Fin (2 * (n + 1) + 1 + 1) → ℂ} (hv₀ : v₀ ≠ 0)
    (h₀ : markedLineCoords ℂ (n + 1) v₀ = markedLine φ v w) :
    (((LinearMap.ker φ).map (mfderivMk (markedLine φ v w (Pi.single 1 1))).toLinearMap).prod
        ⊥).comap (mfderiv I ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod
        ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) (pointedLineIncidenceEval n)
        ⟨markedLinePoint ⟨_, mk_mem_markedLineSpace_of_eq_markedLine hvw hv hw hv₀ h₀⟩,
          markedLinePoint_mem_pointedLineIncidence _⟩).toLinearMap = ⊥ := by
  have hx₀ := mk_mem_markedLineSpace_of_eq_markedLine hvw hv hw hv₀ h₀
  have hDA := mfderiv_pointedLineIncidenceEval_mfderiv_of_eventually_eq_markedLinePoint hι hk
    (eventually_markedLinePointExt ⟨_, hx₀⟩)
  have hD := comap_mfderiv_markedLineEval_eq_bot hvw hv hw hv₀ h₀
  -- The derivative of the evaluation of marked lines is injective, so the derivative `A` of the
  -- map into the correspondence is onto, and the comap along `A` of the goal is `hD`.
  obtain ⟨-, hA⟩ := bijective_mfderiv_of_eventually_eq_markedLinePoint hι hk hE
    (eventually_markedLinePointExt ⟨_, hx₀⟩)
    (LinearMap.ker_eq_bot.1 (eq_bot_iff.2 (hD ▸ LinearMap.ker_le_comap _)))
  rw [← markedLinePointExt_self]
  refine eq_bot_iff.2 fun X hX ↦ ?_
  obtain ⟨Y, rfl⟩ := hA X
  have hY : Y ∈ (⊥ : Submodule ℂ _) := by
    rw [← hD]
    refine Submodule.mem_comap.2 ?_
    rw [ContinuousLinearMap.coe_coe, ← hDA]
    exact hX
  rw [(Submodule.mem_bot ℂ).1 hY, map_zero]
  exact zero_mem _

end Representatives

variable {p q : ℙ ℂ (Fin (n + 2) → ℂ)} {m : ℕ}
  {f : (Fin (m + 1) → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ} {x : ℙ ℂ (Fin (m + 1) → ℂ)}

/-- The setup shared by the transversality and isolation theorems: the point `y` of the
correspondence sent into `H × {p} × {q}` is the point of the three-pointed line `mk ℂ v₀ hv₀` with
coordinates `markedLine φ p.rep q.rep`, and `x` is sent to its first marked point. -/
private theorem exists_eq_markedLinePoint (hpq : p ≠ q)
    (hp : p ∉ (LinearMap.ker φ).projectivization) (hq : q ∉ (LinearMap.ker φ).projectivization)
    {y : pointedLineIncidence n (Fin 3)}
    (hy : pointedLineIncidenceEval n y ∈
      ((LinearMap.ker φ).projectivization : Set _) ×ˢ {p} ×ˢ {q})
    (hf : Injective f) (hx : map f hf x = (pointedLineIncidenceEval n y).1) :
    ∃ (v₀ : Fin (2 * (n + 1) + 1 + 1) → ℂ) (hv₀ : v₀ ≠ 0)
      (_ : markedLineCoords ℂ (n + 1) v₀ = markedLine φ p.rep q.rep)
      (hx₀ : Projectivization.mk ℂ v₀ hv₀ ∈ markedLineSpace ℂ (n + 1)),
      y = ⟨markedLinePoint ⟨_, hx₀⟩, markedLinePoint_mem_pointedLineIncidence _⟩ ∧
        map f hf x = (markedLineEval ℂ (n + 1) (Projectivization.mk ℂ v₀ hv₀)).1 := by
  simp only [pointedLineIncidenceEval_apply, pointedLineIncidenceEvalAt_apply] at hy
  obtain ⟨v₀, hv₀, h₀, hx₀, hy₀⟩ := exists_eq_markedLinePoint_of_mem_pointedLineIncidence hpq hp hq
    y.property hy.1 hy.2.1 hy.2.2
  obtain rfl : y = ⟨markedLinePoint ⟨_, hx₀⟩, markedLinePoint_mem_pointedLineIncidence _⟩ :=
    Subtype.ext hy₀
  rw [pointedLineIncidenceEval_apply, pointedLineIncidenceEvalAt_apply] at hx
  exact ⟨v₀, hv₀, h₀, hx₀, rfl, by simpa using hx⟩

/-- **The evaluation of the incidence manifold is transverse to `H × {p} × {q}`.** Let
`H = ℙ(ker φ)` be a hyperplane, `p ≠ q` two points off `H`, and `y` the point of the pointed line
incidence correspondence which the evaluation sends into `H × {p} × {q}`
(`TauCeti.ComplexProjectiveSpace.existsUnique_mem_pointedLineIncidence`). Give the correspondence
any manifold structure for which its inclusion into `Gr(2, n + 2) × (CPⁿ⁺¹)³` is a `C^k` embedding,
`k ≥ 1`, such as the complex manifold structure of
`TauCeti.ComplexProjectiveSpace.isMAnalyticSubmanifold_pointedLineIncidence`. Then the range of the
derivative of the evaluation at `y` and the tangent space of `H × {p} × {q}` span the tangent space
of `ℙⁿ⁺¹ × ℙⁿ⁺¹ × ℙⁿ⁺¹`. The tangent space of `H` is the range of the derivative of
`Projectivization.map f`, an embedding of `ℙᵐ` onto `H` for `f` injective with range `ker φ`, at a
point `x` sent to the first point of `y`. -/
theorem range_mfderiv_pointedLineIncidenceEval_sup_range_mfderiv_map_eq_top
    (hι : Manifold.IsSmoothEmbedding I ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) k
      (Subtype.val : pointedLineIncidence n (Fin 3) → _)) (hk : k ≠ 0) (hpq : p ≠ q)
    (hp : p ∉ (LinearMap.ker φ).projectivization) (hq : q ∉ (LinearMap.ker φ).projectivization)
    {y : pointedLineIncidence n (Fin 3)}
    (hy : pointedLineIncidenceEval n y ∈
      ((LinearMap.ker φ).projectivization : Set _) ×ˢ {p} ×ˢ {q})
    (hf : Injective f) (hfφ : LinearMap.range f = LinearMap.ker φ)
    (hx : map f hf x = (pointedLineIncidenceEval n y).1) :
    LinearMap.range (mfderiv I (𝓘(ℂ, Fin (n + 1) → ℂ).prod
        (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) (pointedLineIncidenceEval n)
        y).toLinearMap ⊔
      (LinearMap.range
        (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) (map f hf) x).toLinearMap).prod ⊥ = ⊤ := by
  obtain ⟨v₀, hv₀, h₀, hx₀, rfl, hx'⟩ := exists_eq_markedLinePoint hpq hp hq hy hf hx
  rw [Submodule.mem_projectivization_iff_rep_mem, LinearMap.mem_ker] at hp hq
  rw [range_mfderiv_map_eq_map_mfderivMk_markedLine (linearIndependent_pair_iff_ne.2 hpq) hp hq hv₀
    h₀ hf hfφ hx']
  exact range_mfderiv_pointedLineIncidenceEval_sup_eq_top hι hk
    (linearIndependent_pair_iff_ne.2 hpq) hp hq hv₀ h₀

/-- **The evaluation of the incidence manifold meets `H × {p} × {q}` in an isolated point.** In the
setting of `range_mfderiv_pointedLineIncidenceEval_sup_range_mfderiv_map_eq_top`, for a manifold
structure modelled on a space of complex dimension `2 n + 3`, the dimension of the correspondence,
only the zero tangent vector at `y` is sent by the derivative of the evaluation into the tangent
space of `H × {p} × {q}`. -/
theorem comap_mfderiv_pointedLineIncidenceEval_range_mfderiv_map_eq_bot
    (hι : Manifold.IsSmoothEmbedding I ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) k
      (Subtype.val : pointedLineIncidence n (Fin 3) → _)) (hk : k ≠ 0)
    (hE : finrank ℂ E = 2 * n + 3) (hpq : p ≠ q)
    (hp : p ∉ (LinearMap.ker φ).projectivization) (hq : q ∉ (LinearMap.ker φ).projectivization)
    {y : pointedLineIncidence n (Fin 3)}
    (hy : pointedLineIncidenceEval n y ∈
      ((LinearMap.ker φ).projectivization : Set _) ×ˢ {p} ×ˢ {q})
    (hf : Injective f) (hfφ : LinearMap.range f = LinearMap.ker φ)
    (hx : map f hf x = (pointedLineIncidenceEval n y).1) :
    ((LinearMap.range
        (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) (map f hf) x).toLinearMap).prod ⊥).comap
      (mfderiv I (𝓘(ℂ, Fin (n + 1) → ℂ).prod
        (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) (pointedLineIncidenceEval n)
        y).toLinearMap = ⊥ := by
  obtain ⟨v₀, hv₀, h₀, hx₀, rfl, hx'⟩ := exists_eq_markedLinePoint hpq hp hq hy hf hx
  rw [Submodule.mem_projectivization_iff_rep_mem, LinearMap.mem_ker] at hp hq
  rw [range_mfderiv_map_eq_map_mfderivMk_markedLine (linearIndependent_pair_iff_ne.2 hpq) hp hq hv₀
    h₀ hf hfφ hx']
  exact comap_mfderiv_pointedLineIncidenceEval_eq_bot hE hι hk
    (linearIndependent_pair_iff_ne.2 hpq) hp hq hv₀ h₀

end Evaluation

end TauCeti.ComplexProjectiveSpace
