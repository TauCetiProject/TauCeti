/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Submanifold
public import TauCeti.Geometry.Manifold.Projectivization.MarkedLine.Orientation
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization

/-!
# The evaluation of the compact manifold of pointed lines

The pointed line incidence correspondence of `CPⁿ⁺¹` with three labels,
`TauCeti.ComplexProjectiveSpace.pointedLineIncidence n (Fin 3)`, the pairs of a line and three
points on it, is a compact complex manifold of dimension `2 n + 3`
(`TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Submanifold`). Every
three-pointed genus-zero stable map in the class `L` of a line gives a point of it, and the points
whose three points are pairwise distinct form a dense open subset, identified with the space of
three-pointed lines `TauCeti.markedLineSpace ℂ (n + 1)` of `ℙ²ⁿ⁺³`
(`TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.PointedIncidence`). This file
studies its evaluation at the three points
(`TauCeti.ComplexProjectiveSpace.pointedLineEval`), with values in `ℙⁿ⁺¹ × ℙⁿ⁺¹ × ℙⁿ⁺¹` through
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`, and proves that it meets
`H × {p} × {q}`, for a hyperplane `H = ℙ(ker φ)` and two distinct points `p`, `q` off `H`,
transversally in a single point with sign `+1` for the complex orientations. These are the
local statements behind the three-point count `⟨x, xⁿ, xⁿ⟩_L = 1` of the hyperplane class `x` in
the class of a line, which enters the quantum relation `x^(n+2) = q^L` of `CPⁿ⁺¹`.

* **The evaluation.** It is analytic
  (`TauCeti.ComplexProjectiveSpace.contMDiff_pointedLineEval`) and restricts on three-pointed lines
  to their evaluation at the marked points
  (`TauCeti.ComplexProjectiveSpace.pointedLineEval_markedLinePoint`). It sends exactly one point
  into `H × {p} × {q}`
  (`TauCeti.ComplexProjectiveSpace.existsUnique_pointedLineEval_mem`): the line through `p` and
  `q` marked at its point `h` on `H`.
* **Three-pointed lines are analytic points.** Near a three-pointed line `[A]`, its point in the
  compact manifold depends analytically on `[A] ∈ ℙ²ⁿ⁺³`. Its plane is the span of the columns of
  local `C^ω` homogeneous coordinates of `[A]`, analytic by
  `TauCeti.finiteGrassmannian.contMDiffAt_of_eventually_eq_frameSpan`, and its three points are
  the evaluation of marked lines `TauCeti.markedLineEval`. Since the inclusion of the compact
  manifold into `Gr(2, n + 2) × (CPⁿ⁺¹)³` is an analytic embedding, these give analyticity into the
  compact manifold (`TauCeti.ComplexProjectiveSpace.contMDiffOn_markedLineLift`). The chain rule
  then factors the derivative of the evaluation of marked lines through the derivative of the
  evaluation of the compact manifold
  (`TauCeti.ComplexProjectiveSpace.mfderiv_pointedLineEval_comp_mfderiv_markedLineLift`).
* **Transversality.** So the range of the derivative of the evaluation contains that of the
  evaluation of marked lines, which with `T_h H × 0 × 0` spans the tangent space of
  `ℙⁿ⁺¹ × ℙⁿ⁺¹ × ℙⁿ⁺¹` (`TauCeti.range_mfderiv_markedLineEval_sup_eq_top`): the evaluation of the
  compact manifold is transverse to `H × {p} × {q}`
  (`TauCeti.ComplexProjectiveSpace.range_mfderiv_pointedLineEval_sup_eq_top`). The normal space
  `(T_h ℙⁿ⁺¹ ⧸ T_h H) × T_p ℙⁿ⁺¹ × T_q ℙⁿ⁺¹` has the dimension `2 n + 3` of the compact manifold,
  so only the zero tangent vector is sent into `T_h H × 0 × 0`
  (`TauCeti.ComplexProjectiveSpace.comap_mfderiv_pointedLineEval_eq_bot`), and the derivative
  followed by the projection onto the normal space is an isomorphism
  (`TauCeti.ComplexProjectiveSpace.pointedLineEvalNormalEquiv`).
* **The sign.** This isomorphism is complex-linear, so it carries the complex orientation of the
  compact manifold at the intersection point to the product of the complex orientations of the
  three normal factors (`LinearEquiv.map_complexOrientation_eq_prod_prod`): the
  intersection point counts with sign `+1`
  (`map_orientationAt_complexManifoldOrientation_pointedLineEvalNormalEquiv` in the namespace
  `TauCeti.ComplexProjectiveSpace`).

As in `TauCeti.Geometry.Manifold.Projectivization.MarkedLine.Evaluation`, the tangent space
`T_h H` is the image of `ker φ` under the derivative of the projection at the representative
`markedLine φ p.rep q.rep (Pi.single 1 1)` of `h`.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.pointedLineEval`: the evaluation of pointed lines at their three
  points.
* `TauCeti.ComplexProjectiveSpace.markedLineLift`: the inclusion of three-pointed lines into the
  compact manifold, extended to all of `ℙ²ⁿ⁺³`.
* `TauCeti.ComplexProjectiveSpace.pointedLineEvalNormalEquiv`: the isomorphism, induced by the
  derivative of the evaluation, from the tangent space at the point over `H × {p} × {q}` onto the
  normal space of `H × {p} × {q}`.

## Main results

* `TauCeti.ComplexProjectiveSpace.contMDiff_pointedLineEval`: the evaluation is analytic.
* `TauCeti.ComplexProjectiveSpace.existsUnique_pointedLineEval_mem`: it sends exactly one point
  into `H × {p} × {q}`.
* `TauCeti.ComplexProjectiveSpace.contMDiffOn_markedLineLift`: three-pointed lines are analytic
  points of the compact manifold.
* `TauCeti.ComplexProjectiveSpace.range_mfderiv_pointedLineEval_sup_eq_top`,
  `TauCeti.ComplexProjectiveSpace.comap_mfderiv_pointedLineEval_eq_bot`: it is transverse to
  `H × {p} × {q}` there.
* `map_orientationAt_complexManifoldOrientation_pointedLineEvalNormalEquiv` (in the namespace
  `TauCeti.ComplexProjectiveSpace`): the intersection point has sign `+1`.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2, AMS (1997), 45–96, §10 (the
  count of lines through two points meeting a hyperplane in the quantum cohomology of `ℙⁿ`).
-/

public section

open Function Module Projectivization Set Submodule
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-! ### The evaluation -/

variable (n) in
/-- **The evaluation of pointed lines** of `CPⁿ⁺¹` at their three points, read in the
projectivization `ℙ ℂ (Fin (n + 2) → ℂ)` through
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`. -/
noncomputable def pointedLineEval (x : pointedLineIncidence n (Fin 3)) :
    ℙ ℂ (Fin (n + 1 + 1) → ℂ) × ℙ ℂ (Fin (n + 1 + 1) → ℂ) × ℙ ℂ (Fin (n + 1 + 1) → ℂ) :=
  (homeomorphProjectivization (n + 1) (x.val.2 0), homeomorphProjectivization (n + 1) (x.val.2 1),
    homeomorphProjectivization (n + 1) (x.val.2 2))

theorem pointedLineEval_apply (x : pointedLineIncidence n (Fin 3)) :
    pointedLineEval n x =
      (homeomorphProjectivization (n + 1) (x.val.2 0),
        homeomorphProjectivization (n + 1) (x.val.2 1),
        homeomorphProjectivization (n + 1) (x.val.2 2)) :=
  (rfl)

/-- The evaluation of the point of a three-pointed line is its evaluation at the marked points. -/
@[simp]
theorem pointedLineEval_markedLinePoint (x : markedLineSpace ℂ (n + 1)) :
    pointedLineEval n ⟨markedLinePoint x, markedLinePoint_mem_pointedLineIncidence x⟩ =
      markedLineEval ℂ (n + 1) x := by
  simp [pointedLineEval_apply]

variable (n) in
/-- **The evaluation of pointed lines is analytic**: it is `C^r` for every `r`. -/
theorem contMDiff_pointedLineEval (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ)
      (𝓘(ℂ, Fin (n + 1) → ℂ).prod (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) r
      (pointedLineEval n) := by
  have hval := (isSmoothEmbedding_subtypeVal_pointedLineIncidence n (Fin 3) r).contMDiff
  have hpt (i : Fin 3) : ContMDiff 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ)
      𝓘(ℂ, Fin (n + 1) → ℂ) r
      fun x : pointedLineIncidence n (Fin 3) ↦ homeomorphProjectivization (n + 1) (x.val.2 i) :=
    (contMDiff_homeomorphProjectivization (n := n + 1) r).comp
      ((contMDiff_apply (i := i)).comp (contMDiff_snd.comp hval))
  exact (hpt 0).prodMk ((hpt 1).prodMk (hpt 2))

/-- **The evaluation of the compact manifold of pointed lines meets `H × {p} × {q}` in exactly one
point.** For a hyperplane `H = ℙ(ker φ)` and two distinct points `p`, `q` off `H`, exactly one
pointed line has its points in `H`, at `p` and at `q`: the line through `p` and `q`, marked at its
point on `H` (`TauCeti.ComplexProjectiveSpace.existsUnique_mem_pointedLineIncidence`). -/
theorem existsUnique_pointedLineEval_mem {φ : Dual ℂ (Fin (n + 1 + 1) → ℂ)}
    {p q : ℙ ℂ (Fin (n + 1 + 1) → ℂ)} (hpq : p ≠ q) (hp : p ∉ (LinearMap.ker φ).projectivization)
    (hq : q ∉ (LinearMap.ker φ).projectivization) :
    ∃! x : pointedLineIncidence n (Fin 3),
      pointedLineEval n x ∈ ((LinearMap.ker φ).projectivization : Set _) ×ˢ {p} ×ˢ {q} := by
  obtain ⟨y, ⟨hy, h₀, h₁, h₂⟩, huniq⟩ := existsUnique_mem_pointedLineIncidence (n := n) hpq hp hq
  refine ⟨⟨y, hy⟩, ⟨h₀, h₁, h₂⟩, fun x ⟨hx₀, hx₁, hx₂⟩ ↦ Subtype.ext ?_⟩
  exact huniq x.val ⟨x.property, hx₀, hx₁, hx₂⟩

/-! ### Three-pointed lines in the compact manifold -/

/-- There are three-pointed lines: the linear map `ℂ² → ℂⁿ⁺²` onto the first two coordinates is
injective. -/
private theorem nonempty_markedLineSpace : (markedLineSpace ℂ (n + 1)).Nonempty := by
  set A := Fintype.linearCombination ℂ fun i : Fin 2 ↦
    Pi.basisFun ℂ (Fin (n + 2)) (Fin.castLE (by omega) i)
  have hA : Injective A :=
    ((Pi.basisFun ℂ (Fin (n + 2))).linearIndependent.comp _
      (Fin.castLE_injective _)).fintypeLinearCombination_injective
  have hv : (markedLineCoords ℂ (n + 1)).symm A ≠ 0 :=
    (LinearEquiv.map_ne_zero_iff _).2 (LinearMap.ne_zero_of_injective hA)
  exact ⟨_, (mk_mem_markedLineSpace_iff hv).2 (by rwa [LinearEquiv.apply_symm_apply])⟩

open scoped Classical in
variable (n) in
/-- **A point of `ℙ²ⁿ⁺³` read in the compact manifold of pointed lines.** A three-pointed line goes
to its point `TauCeti.ComplexProjectiveSpace.markedLinePoint`
(`TauCeti.ComplexProjectiveSpace.markedLineLift_of_mem`). This extends the inclusion of
three-pointed lines to all of `ℙ²ⁿ⁺³`, as `TauCeti.markedLineEval` is defined on all of it; its
value at the other points is unspecified. -/
noncomputable def markedLineLift (x : ℙ ℂ (Fin (2 * (n + 1) + 1 + 1) → ℂ)) :
    pointedLineIncidence n (Fin 3) :=
  ⟨markedLinePoint (if h : x ∈ markedLineSpace ℂ (n + 1) then ⟨x, h⟩
    else ⟨_, nonempty_markedLineSpace.some_mem⟩), markedLinePoint_mem_pointedLineIncidence _⟩

/-- On three-pointed lines, `TauCeti.ComplexProjectiveSpace.markedLineLift` is the point of the
line in the compact manifold of pointed lines. -/
theorem markedLineLift_of_mem {x : ℙ ℂ (Fin (2 * (n + 1) + 1 + 1) → ℂ)}
    (h : x ∈ markedLineSpace ℂ (n + 1)) :
    markedLineLift n x = ⟨markedLinePoint ⟨x, h⟩, markedLinePoint_mem_pointedLineIncidence _⟩ := by
  simp only [markedLineLift, h, ↓reduceDIte]

/-- Near a three-pointed line, the plane of the line is the span of the columns of `C^r` local
homogeneous coordinates, so it depends analytically on the line. -/
private theorem contMDiffAt_markedLineLift_plane (r : ℕ∞ω)
    {x₀ : ℙ ℂ (Fin (2 * (n + 1) + 1 + 1) → ℂ)} (hx₀ : x₀ ∈ markedLineSpace ℂ (n + 1)) :
    ContMDiffAt 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ) 𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ) r
      (fun x ↦ (markedLineLift n x).val.1) x₀ := by
  obtain ⟨G, hG, hGx⟩ := exists_contMDiffAt_eventually_eq_mk (f := id) (x := x₀) (r := r)
    contMDiffAt_id
  -- The columns of the linear map with homogeneous coordinates `v` are blocks of `v`.
  have hL : ContDiff ℂ r fun v : Fin (2 * (n + 1) + 1 + 1) → ℂ ↦
      fun (i : Fin 2) (j : Fin (n + 2)) ↦ v (markedLineIndexEquiv (n + 1) (i, j)) :=
    contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ contDiff_apply ℂ (fun _ ↦ ℂ) _
  refine finiteGrassmannian.contMDiffAt_of_eventually_eq_frameSpan
    (F := fun x i ↦ markedLineCoords ℂ (n + 1) (G x) (Pi.single i 1))
    ((hL.contMDiff.contMDiffAt.comp x₀ hG).congr_of_eventuallyEq ?_) ?_
  · exact Filter.Eventually.of_forall fun x ↦ by ext i j; simp
  filter_upwards [isOpen_markedLineSpace.mem_nhds hx₀, hGx] with x hx ⟨hGx, hxG⟩
  have hxG' : x = Projectivization.mk ℂ (G x) hGx := hxG
  have hx' : Projectivization.mk ℂ (G x) hGx ∈ markedLineSpace ℂ (n + 1) := hxG' ▸ hx
  have hinj := (mk_mem_markedLineSpace_iff hGx).1 hx'
  have hF : (fun i ↦ markedLineCoords ℂ (n + 1) (G x) (Pi.single i 1)) =
      (finiteFullRankFrame.ofInjective _ hinj).val := by
    ext i : 1
    rw [finiteFullRankFrame.coe_ofInjective_apply]
  refine ⟨hF ▸ (finiteFullRankFrame.ofInjective _ hinj).property, Subtype.ext ?_⟩
  have hlift : markedLineLift n x = markedLineLift n (Projectivization.mk ℂ (G x) hGx) :=
    congrArg _ hxG'
  simp only [hF, hlift, markedLineLift_of_mem hx', markedLinePoint_fst]
  rw [coe_markedLinePlane_mk hGx hx', finiteGrassmannian.coe_frameSpan_ofInjective]

/-- Near a three-pointed line, its three points are its evaluation at the marked points, so they
depend analytically on the line. -/
private theorem contMDiffAt_markedLineLift_points (r : ℕ∞ω)
    {x₀ : ℙ ℂ (Fin (2 * (n + 1) + 1 + 1) → ℂ)} (hx₀ : x₀ ∈ markedLineSpace ℂ (n + 1)) (i : Fin 3) :
    ContMDiffAt 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) r
      (fun x ↦ (markedLineLift n x).val.2 i) x₀ := by
  have hev := (contMDiffOn_markedLineEval (𝕜 := ℂ) (n := n + 1) r).contMDiffAt
    (isOpen_markedLineSpace.mem_nhds hx₀)
  have hsymm {y} := (contMDiff_homeomorphProjectivization_symm (n := n + 1) r).contMDiffAt (x := y)
  refine ContMDiffAt.congr_of_eventuallyEq (f := fun x ↦ (homeomorphProjectivization (n + 1)).symm
    (![Prod.fst, fun y ↦ y.2.1, fun y ↦ y.2.2] i (markedLineEval ℂ (n + 1) x))) ?_ ?_
  · fin_cases i
    · exact hsymm.comp x₀ (contMDiffAt_fst.comp x₀ hev)
    · exact hsymm.comp x₀ (contMDiffAt_fst.comp x₀ (contMDiffAt_snd.comp x₀ hev))
    · exact hsymm.comp x₀ (contMDiffAt_snd.comp x₀ (contMDiffAt_snd.comp x₀ hev))
  filter_upwards [isOpen_markedLineSpace.mem_nhds hx₀] with x hx
  rw [markedLineLift_of_mem hx, eq_comm, Homeomorph.symm_apply_eq]
  fin_cases i <;> simp

/-- **Three-pointed lines are analytic points of the compact manifold.** Near a three-pointed line,
sending a point of `ℙ²ⁿ⁺³` to its point in the compact manifold of pointed lines is `C^r`. -/
theorem contMDiffAt_markedLineLift (r : ℕ∞ω)
    {x₀ : ℙ ℂ (Fin (2 * (n + 1) + 1 + 1) → ℂ)} (hx₀ : x₀ ∈ markedLineSpace ℂ (n + 1)) :
    ContMDiffAt 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ) 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ) r
      (markedLineLift n) x₀ := by
  rw [(isSmoothEmbedding_subtypeVal_pointedLineIncidence n (Fin 3) r).contMDiffAt_iff_comp,
    contMDiffAt_prod_iff]
  exact ⟨contMDiffAt_markedLineLift_plane r hx₀,
    contMDiffAt_pi_iff.2 (contMDiffAt_markedLineLift_points r hx₀)⟩

variable (n) in
/-- **The inclusion of three-pointed lines into the compact manifold of pointed lines is
analytic**: `TauCeti.ComplexProjectiveSpace.markedLineLift` is `C^r` on the space of three-pointed
lines, for every `r`. -/
theorem contMDiffOn_markedLineLift (r : ℕ∞ω) :
    ContMDiffOn 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ) 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ) r
      (markedLineLift n) (markedLineSpace ℂ (n + 1)) :=
  fun _ hx ↦ (contMDiffAt_markedLineLift r hx).contMDiffWithinAt

/-- **The chain rule at a three-pointed line.** The derivative of the evaluation of the compact
manifold, composed with the derivative of the inclusion of three-pointed lines, is the derivative
of the evaluation of three-pointed lines on `ℙ²ⁿ⁺³`. -/
theorem mfderiv_pointedLineEval_comp_mfderiv_markedLineLift
    {x₀ : ℙ ℂ (Fin (2 * (n + 1) + 1 + 1) → ℂ)} (hx₀ : x₀ ∈ markedLineSpace ℂ (n + 1)) :
    (mfderiv 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ)
        (𝓘(ℂ, Fin (n + 1) → ℂ).prod (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ)))
        (pointedLineEval n) (markedLineLift n x₀)).comp
      (mfderiv 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ) 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ)
        (markedLineLift n) x₀) =
      mfderiv 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ)
        (𝓘(ℂ, Fin (n + 1) → ℂ).prod (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ)))
        (markedLineEval ℂ (n + 1)) x₀ := by
  have hev : pointedLineEval n ∘ markedLineLift n =ᶠ[𝓝 x₀] markedLineEval ℂ (n + 1) := by
    filter_upwards [isOpen_markedLineSpace.mem_nhds hx₀] with x hx
    rw [comp_apply, markedLineLift_of_mem hx, pointedLineEval_markedLinePoint]
  exact ((((contMDiff_pointedLineEval n 1).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp x₀
    ((contMDiffAt_markedLineLift 1 hx₀).mdifferentiableAt one_ne_zero).hasMFDerivAt)
      |>.congr_of_eventuallyEq_abuse hev.symm).mfderiv.symm

/-! ### Transversality and sign -/

variable {φ : Dual ℂ (Fin (n + 1 + 1) → ℂ)} {p q : ℙ ℂ (Fin (n + 1 + 1) → ℂ)}

/-- The point of the compact manifold in the evaluation fibre over `H × {p} × {q}` is the point of
the three-pointed line through `p` and `q`, marked at its point on `H`. -/
private theorem exists_eq_markedLineLift (hpq : p ≠ q)
    (hp : p ∉ (LinearMap.ker φ).projectivization) (hq : q ∉ (LinearMap.ker φ).projectivization)
    {x : pointedLineIncidence n (Fin 3)}
    (hx : pointedLineEval n x ∈ ((LinearMap.ker φ).projectivization : Set _) ×ˢ {p} ×ˢ {q}) :
    ∃ (v₀ : Fin (2 * (n + 1) + 1 + 1) → ℂ) (hv₀ : v₀ ≠ 0),
      markedLineCoords ℂ (n + 1) v₀ = markedLine φ p.rep q.rep ∧
      Projectivization.mk ℂ v₀ hv₀ ∈ markedLineSpace ℂ (n + 1) ∧
        x = markedLineLift n (Projectivization.mk ℂ v₀ hv₀) := by
  have hv₀ : (markedLineCoords ℂ (n + 1)).symm (markedLine φ p.rep q.rep) ≠ 0 :=
    (LinearEquiv.map_ne_zero_iff _).2
      (LinearMap.ne_zero_of_injective (markedLine_rep_injective hpq hp hq))
  have hS := markedLineSpace_inter_preimage_markedLineEval hpq hp hq hv₀
    (LinearEquiv.apply_symm_apply _ _)
  obtain ⟨hx₀, hev₀⟩ := hS.ge (mem_singleton _)
  refine ⟨_, hv₀, LinearEquiv.apply_symm_apply _ _, hx₀,
    (existsUnique_pointedLineEval_mem hpq hp hq).unique hx ?_⟩
  rw [markedLineLift_of_mem hx₀, pointedLineEval_markedLinePoint]
  exact hev₀

/-- **The evaluation of the compact manifold of pointed lines is transverse to `H × {p} × {q}`.**
Let `H = ℙ(ker φ)` be a hyperplane of `CPⁿ⁺¹` and `p ≠ q` two points off `H`. At the point `x` of
the compact manifold of pointed lines that the evaluation sends to `H × {p} × {q}`, the range of
the derivative of the evaluation and the tangent space `T_h H × 0 × 0` span the tangent space of
`ℙⁿ⁺¹ × ℙⁿ⁺¹ × ℙⁿ⁺¹`. Here `h` is the point of the line through `p` and `q` on `H`, and `T_h H` is
the image of `ker φ` under the derivative of the projection at its representative. -/
theorem range_mfderiv_pointedLineEval_sup_eq_top (hpq : p ≠ q)
    (hp : p ∉ (LinearMap.ker φ).projectivization) (hq : q ∉ (LinearMap.ker φ).projectivization)
    {x : pointedLineIncidence n (Fin 3)}
    (hx : pointedLineEval n x ∈ ((LinearMap.ker φ).projectivization : Set _) ×ˢ {p} ×ˢ {q}) :
    LinearMap.range (mfderiv 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ)
        (𝓘(ℂ, Fin (n + 1) → ℂ).prod (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ)))
        (pointedLineEval n) x).toLinearMap ⊔
        ((LinearMap.ker φ).map
          (mfderivMk (markedLine φ p.rep q.rep (Pi.single 1 1))).toLinearMap).prod ⊥ = ⊤ := by
  obtain ⟨v₀, hv₀, h₀, hx₀, hxeq⟩ := exists_eq_markedLineLift hpq hp hq hx
  rw [hxeq]
  rw [mem_projectivization_iff_rep_mem, LinearMap.mem_ker] at hp hq
  refine top_le_iff.1 ((range_mfderiv_markedLineEval_sup_eq_top
    (linearIndependent_pair_iff_ne.2 hpq) hp hq hv₀ h₀).ge.trans (sup_le_sup_right ?_ _))
  rintro _ ⟨X, rfl⟩
  exact ⟨_, DFunLike.congr_fun (mfderiv_pointedLineEval_comp_mfderiv_markedLineLift hx₀) X⟩

/-- **The derivative of the evaluation of the compact manifold meets `T_h H × 0 × 0` only in
zero.** At the point `x` of the compact manifold of pointed lines that the evaluation sends to
`H × {p} × {q}`, the only tangent vector sent into `T_h H × 0 × 0` is zero. Together with
`TauCeti.ComplexProjectiveSpace.range_mfderiv_pointedLineEval_sup_eq_top`, the evaluation meets
`H × {p} × {q}` transversally at `x`, in a point of dimension zero. -/
theorem comap_mfderiv_pointedLineEval_eq_bot (hpq : p ≠ q)
    (hp : p ∉ (LinearMap.ker φ).projectivization) (hq : q ∉ (LinearMap.ker φ).projectivization)
    {x : pointedLineIncidence n (Fin 3)}
    (hx : pointedLineEval n x ∈ ((LinearMap.ker φ).projectivization : Set _) ×ˢ {p} ×ˢ {q}) :
    (((LinearMap.ker φ).map
        (mfderivMk (markedLine φ p.rep q.rep (Pi.single 1 1))).toLinearMap).prod ⊥).comap
        (mfderiv 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ)
          (𝓘(ℂ, Fin (n + 1) → ℂ).prod (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ)))
          (pointedLineEval n) x).toLinearMap = ⊥ := by
  obtain ⟨v₀, hv₀, h₀, -, -⟩ := exists_eq_markedLineLift hpq hp hq hx
  have hquot := (LinearMap.quotientComapProdBotEquivOfSupEqTop _
    (ContinuousLinearMap.toLinearMap (R := ℂ) (S := ℂ)
      (M := Fin (2 * n + Fintype.card (Fin 3)) → ℂ)
      (M₂ := (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ))
      (mfderiv 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ)
        (𝓘(ℂ, Fin (n + 1) → ℂ).prod (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ)))
        (pointedLineEval n) x))
    (range_mfderiv_pointedLineEval_sup_eq_top hpq hp hq hx)).finrank_eq
  rw [mem_projectivization_iff_rep_mem, LinearMap.mem_ker] at hp hq
  -- The normal space has the dimension `2 n + 3` of the space of marked lines, which is also the
  -- dimension of the compact manifold, so the quotient is by the zero subspace.
  have hnormal := (markedLineEvalNormalEquiv (linearIndependent_pair_iff_ne.2 hpq) hp hq hv₀
    h₀).finrank_eq
  have hsum := Submodule.finrank_quotient_add_finrank ((((LinearMap.ker φ).map
    (mfderivMk (markedLine φ p.rep q.rep (Pi.single 1 1))).toLinearMap).prod ⊥).comap
    (ContinuousLinearMap.toLinearMap (R := ℂ) (S := ℂ)
      (M := Fin (2 * n + Fintype.card (Fin 3)) → ℂ)
      (M₂ := (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ))
      (mfderiv 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ)
        (𝓘(ℂ, Fin (n + 1) → ℂ).prod (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ)))
        (pointedLineEval n) x)))
  rw [hquot, ← hnormal, finrank_fin_fun, finrank_fin_fun] at hsum
  have hbot (S : Submodule ℂ (Fin (2 * n + Fintype.card (Fin 3)) → ℂ))
      (hS : 2 * (n + 1) + 1 + finrank ℂ S = 2 * n + Fintype.card (Fin 3)) : S = ⊥ :=
    Submodule.finrank_eq_zero.1 (by simp only [Fintype.card_fin] at hS; omega)
  exact hbot _ hsum

/-- **The normal derivative of the evaluation of the compact manifold of pointed lines.** At the
point `x` of the compact manifold that the evaluation sends to `H × {p} × {q}`, for a hyperplane
`H = ℙ(ker φ)` and two distinct points `p`, `q` off `H`, the derivative of the evaluation followed
by the projection onto the normal space `(T_h ℙⁿ⁺¹ ⧸ T_h H) × T_p ℙⁿ⁺¹ × T_q ℙⁿ⁺¹` of
`H × {p} × {q}` is an isomorphism from the tangent space of the compact manifold at `x`
(`TauCeti.ComplexProjectiveSpace.pointedLineEvalNormalEquiv_apply`). Here `h` is the point of the
line through `p` and `q` on `H`, and `T_h H` is the image of `ker φ` under the derivative of the
projection at its representative. -/
noncomputable def pointedLineEvalNormalEquiv (hpq : p ≠ q)
    (hp : p ∉ (LinearMap.ker φ).projectivization) (hq : q ∉ (LinearMap.ker φ).projectivization)
    {x : pointedLineIncidence n (Fin 3)}
    (hx : pointedLineEval n x ∈ ((LinearMap.ker φ).projectivization : Set _) ×ˢ {p} ×ˢ {q}) :
    (Fin (2 * n + Fintype.card (Fin 3)) → ℂ) ≃ₗ[ℂ]
      ((Fin (n + 1) → ℂ) ⧸
        (LinearMap.ker φ).map (mfderivMk (markedLine φ p.rep q.rep (Pi.single 1 1))).toLinearMap) ×
        (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) :=
  -- The tangent spaces are their model spaces, so the derivative of the evaluation is read as a
  -- linear map between the model spaces. The kernel is elaborated last (`by exact`), so that it is
  -- stated on the model spaces too.
  LinearMap.prodQuotientEquivOfSupEqTopOfComapEqBot _
    (ContinuousLinearMap.toLinearMap (R := ℂ) (S := ℂ)
      (M := Fin (2 * n + Fintype.card (Fin 3)) → ℂ)
      (M₂ := (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ))
      (mfderiv 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ)
        (𝓘(ℂ, Fin (n + 1) → ℂ).prod (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ)))
        (pointedLineEval n) x))
    (range_mfderiv_pointedLineEval_sup_eq_top hpq hp hq hx)
    (by exact comap_mfderiv_pointedLineEval_eq_bot hpq hp hq hx)

/-- The normal derivative of the evaluation sends a tangent vector `X` at `x` to the class of the
first component of the derivative of the evaluation along `X`, and to its other two components. -/
@[simp]
theorem pointedLineEvalNormalEquiv_apply (hpq : p ≠ q)
    (hp : p ∉ (LinearMap.ker φ).projectivization) (hq : q ∉ (LinearMap.ker φ).projectivization)
    {x : pointedLineIncidence n (Fin 3)}
    (hx : pointedLineEval n x ∈ ((LinearMap.ker φ).projectivization : Set _) ×ˢ {p} ×ˢ {q})
    (X : Fin (2 * n + Fintype.card (Fin 3)) → ℂ) :
    pointedLineEvalNormalEquiv hpq hp hq hx X =
      (Submodule.Quotient.mk (mfderiv 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ)
        (𝓘(ℂ, Fin (n + 1) → ℂ).prod (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ)))
        (pointedLineEval n) x X).1,
        (mfderiv 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ)
        (𝓘(ℂ, Fin (n + 1) → ℂ).prod (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ)))
        (pointedLineEval n) x X).2) := by
  -- The tangent spaces of the derivative are its model spaces only up to unfolding, so the
  -- computation rule is applied up to definitional unfolding.
  exact LinearMap.prodQuotientEquivOfSupEqTopOfComapEqBot_apply _ _ _ _ X

/-- **In the compact manifold of pointed lines, the line through two points meets `H × {p} × {q}`
with sign `+1`.** At the point `x` of the compact manifold of pointed lines of `CPⁿ⁺¹` that the
evaluation sends to `H × {p} × {q}`, for a hyperplane `H = ℙ(ker φ)` and two distinct points `p`,
`q` off `H`, the normal derivative of the evaluation carries the canonical orientation of the
complex manifold at `x` to the ordered product of the canonical orientations of the three normal
factors `T_h ℙⁿ⁺¹ ⧸ T_h H`, `T_p ℙⁿ⁺¹` and `T_q ℙⁿ⁺¹`, with no sign. -/
theorem map_orientationAt_complexManifoldOrientation_pointedLineEvalNormalEquiv (hpq : p ≠ q)
    (hp : p ∉ (LinearMap.ker φ).projectivization) (hq : q ∉ (LinearMap.ker φ).projectivization)
    {x : pointedLineIncidence n (Fin 3)}
    (hx : pointedLineEval n x ∈ ((LinearMap.ker φ).projectivization : Set _) ×ˢ {p} ×ˢ {q}) :
    Orientation.map _ ((pointedLineEvalNormalEquiv hpq hp hq hx).restrictScalars ℝ)
        ((complexManifoldOrientation (Fin (2 * n + Fintype.card (Fin 3)) → ℂ)
          (pointedLineIncidence n (Fin 3))).orientationAt x) =
      Orientation.reindex ℝ _
        (finCongr (by rw [(pointedLineEvalNormalEquiv hpq hp hq hx).finrank_eq, finrank_prod,
          finrank_prod]; ring))
        ((complexOrientation _).prod
          ((complexOrientation (Fin (n + 1) → ℂ)).prod (complexOrientation (Fin (n + 1) → ℂ))
            finrank_real_eq_two_mul_finrank_complex finrank_real_eq_two_mul_finrank_complex)
          finrank_real_eq_two_mul_finrank_complex
          (by rw [finrank_prod, finrank_real_eq_two_mul_finrank_complex])) := by
  rw [orientationAt_complexManifoldOrientation_eq_complexOrientation]
  exact (pointedLineEvalNormalEquiv hpq hp hq hx).map_complexOrientation_eq_prod_prod

end TauCeti.ComplexProjectiveSpace
