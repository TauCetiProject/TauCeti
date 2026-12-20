/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.PointedIncidence
public import TauCeti.Geometry.Manifold.Instances.Grassmannian
public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization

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
  (`range_mfderiv_pointedLineIncidenceEval_sup_range_mfderiv_map_eq_top`).
* **Isolation.** Only the zero tangent vector at `y` is sent into the tangent space of
  `H × {p} × {q}`
  (`comap_mfderiv_pointedLineIncidenceEval_range_mfderiv_map_eq_bot`).

Both hold for every manifold structure on the correspondence whose inclusion into
`Gr(2, n + 2) × (CPⁿ⁺¹)³` is a `C^k` embedding, `k ≥ 1`, the second when the structure has the
dimension `2 n + 3` of the correspondence. Together with the uniqueness of `y`, they say that the
evaluation meets `H × {p} × {q}` transversally in exactly one point, the geometric input of the
three-point count `⟨x, xⁿ⁺¹, xⁿ⁺¹⟩_L = 1` of the hyperplane class `x` in the line class `L`.

The point `y` is the point of a three-pointed line
(`TauCeti.ComplexProjectiveSpace.markedLinePoint`), and the three-pointed lines form the open
subset `TauCeti.markedLineSpace ℂ (n + 1)` of `ℙ²ⁿ⁺³`, on which the evaluation is
`TauCeti.markedLineEval`. The map from that open subset to the correspondence is analytic into
`Gr(2, n + 2) × (CPⁿ⁺¹)³`: the plane of a line is spanned by the two columns of its homogeneous
coordinates (`TauCeti.finiteGrassmannian.contMDiffAt_of_eventually_eq_frameSpan`), and its points
are the evaluation. Through the embedding it is differentiable into the correspondence
(`Manifold.IsSmoothEmbedding.mdifferentiableAt_iff_comp`), so by the chain rule the derivative of
`TauCeti.markedLineEval` factors through the derivative of the evaluation of the correspondence.
The transversality of `TauCeti.markedLineEval`
(`TauCeti.range_mfderiv_markedLineEval_sup_range_mfderiv_map_eq_top`) then passes to the
correspondence. Its isolation (`TauCeti.comap_mfderiv_markedLineEval_range_mfderiv_map_eq_bot`)
makes the derivative of the map from the open subset injective, hence bijective between tangent
spaces of the same dimension, and so passes as well.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.pointedLineIncidenceEval`: the evaluation of the pointed line
  incidence correspondence at its three points.

## Main results

* `TauCeti.ComplexProjectiveSpace.contMDiff_pointedLineIncidenceEval`: the evaluation is `C^k`.
* `range_mfderiv_pointedLineIncidenceEval_sup_range_mfderiv_map_eq_top`: it is transverse to
  `H × {p} × {q}`.
* `comap_mfderiv_pointedLineIncidenceEval_range_mfderiv_map_eq_bot`: it meets `H × {p} × {q}` in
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

section Extension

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

/-- The extended point of a three-pointed line is analytic, read in `Gr(2, n + 2) × (CPⁿ⁺¹)³`, at
every point of the space of three-pointed lines. -/
private theorem contMDiffAt_val_markedLinePointExt (x₀ : markedLineSpace ℂ (n + 1)) (r : ℕ∞ω) :
    ContMDiffAt 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ)
      ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
        (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) r
      (Subtype.val ∘ markedLinePointExt x₀) x₀ := by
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
    · filter_upwards [hU, hLx] with y hy ⟨hLy, hyL⟩
      have hy' : Projectivization.mk ℂ (L y) hLy ∈ markedLineSpace ℂ (n + 1) := hyL ▸ hy
      have hinj := (mk_mem_markedLineSpace_iff hLy).1 hy'
      have hF : (fun i ↦ markedLineCoords ℂ (n + 1) (L y) (Pi.single i 1)) =
          (finiteFullRankFrame.ofInjective _ hinj).val :=
        funext fun i ↦ (finiteFullRankFrame.coe_ofInjective_apply hinj i).symm
      refine ⟨hF ▸ (finiteFullRankFrame.ofInjective _ hinj).property, Subtype.ext ?_⟩
      have hxy : (⟨y, hy⟩ : markedLineSpace ℂ (n + 1)) = ⟨_, hy'⟩ := Subtype.ext hyL
      simp only [markedLinePointExt_of_mem x₀ hy, markedLinePoint_fst, hxy,
        coe_markedLinePlane_mk hLy hy']
      rw [← finiteGrassmannian.coe_frameSpan_ofInjective hinj]
      congr 2
      exact Subtype.ext hF.symm
  · -- The points are the evaluation at the marked points, read in `CPⁿ⁺¹`.
    have hev := (contMDiffOn_markedLineEval (𝕜 := ℂ) (n := n + 1) r).contMDiffAt hU
    have he := contMDiff_homeomorphProjectivization_symm (n := n + 1) r
    have hpt : (fun y ↦ ((Subtype.val ∘ markedLinePointExt x₀) y).2 i) =ᶠ[𝓝 x₀.val]
        fun y ↦ (homeomorphProjectivization (n + 1)).symm (![(markedLineEval ℂ (n + 1) y).1,
          (markedLineEval ℂ (n + 1) y).2.1, (markedLineEval ℂ (n + 1) y).2.2] i) := by
      filter_upwards [hU] with y hy
      rw [comp_apply, markedLinePointExt_of_mem x₀ hy, Homeomorph.eq_symm_apply]
      fin_cases i <;> simp
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hpt
    fin_cases i
    · exact (he _).comp _ (contMDiffAt_fst.comp _ hev)
    · exact (he _).comp _ (contMDiffAt_fst.comp _ (contMDiffAt_snd.comp _ hev))
    · exact (he _).comp _ (contMDiffAt_snd.comp _ (contMDiffAt_snd.comp _ hev))

end Extension

/-! ### The evaluation of the incidence correspondence -/

section Evaluation

variable (n) in
/-- **The evaluation of the pointed line incidence correspondence** at its three points: a point
`(W, x)` goes to `(x 0, x 1, x 2)`, read in `ℙ ℂ (Fin (n + 2) → ℂ)` through the biholomorphism
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`
(`TauCeti.ComplexProjectiveSpace.diffeomorphProjectivization`). On the three-pointed lines it is
the evaluation `TauCeti.markedLineEval` at their marked points
(`TauCeti.ComplexProjectiveSpace.pointedLineIncidenceEval_markedLinePoint`). -/
noncomputable def pointedLineIncidenceEval (y : pointedLineIncidence n (Fin 3)) :
    ℙ ℂ (Fin (n + 2) → ℂ) × ℙ ℂ (Fin (n + 2) → ℂ) × ℙ ℂ (Fin (n + 2) → ℂ) :=
  (homeomorphProjectivization (n + 1) (y.val.2 0), homeomorphProjectivization (n + 1) (y.val.2 1),
    homeomorphProjectivization (n + 1) (y.val.2 2))

/-- The evaluation of a point `(W, x)` of the incidence correspondence is `(x 0, x 1, x 2)`. -/
theorem pointedLineIncidenceEval_apply (y : pointedLineIncidence n (Fin 3)) :
    pointedLineIncidenceEval n y =
      (homeomorphProjectivization (n + 1) (y.val.2 0),
        homeomorphProjectivization (n + 1) (y.val.2 1),
        homeomorphProjectivization (n + 1) (y.val.2 2)) :=
  (rfl)

/-- On a three-pointed line, the evaluation of the incidence correspondence is the evaluation at
its marked points. -/
@[simp]
theorem pointedLineIncidenceEval_markedLinePoint (x : markedLineSpace ℂ (n + 1)) :
    pointedLineIncidenceEval n ⟨markedLinePoint x, markedLinePoint_mem_pointedLineIncidence x⟩ =
      markedLineEval ℂ (n + 1) x := by
  simp [pointedLineIncidenceEval_apply]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} [ChartedSpace H (pointedLineIncidence n (Fin 3))] {k : ℕ∞ω}

/-- For a `C^k` manifold structure on the incidence correspondence with `C^k` inclusion into
`Gr(2, n + 2) × (CPⁿ⁺¹)³`, its evaluation is `C^k`. -/
theorem contMDiff_pointedLineIncidenceEval
    (hι : ContMDiff I ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) k
      (Subtype.val : pointedLineIncidence n (Fin 3) → _)) :
    ContMDiff I (𝓘(ℂ, Fin (n + 1) → ℂ).prod (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) k
      (pointedLineIncidenceEval n) := by
  have h (i : Fin 3) : ContMDiff I 𝓘(ℂ, Fin (n + 1) → ℂ) k
      fun y : pointedLineIncidence n (Fin 3) ↦ homeomorphProjectivization (n + 1) (y.val.2 i) :=
    (contMDiff_homeomorphProjectivization k).comp ((contMDiff_apply (i := i)).comp
      (contMDiff_snd.comp hι))
  exact (h 0).prodMk ((h 1).prodMk (h 2))

/-- At a three-pointed line `x₀`, the derivative of `TauCeti.markedLineEval` factors through the
derivative of the evaluation of the incidence correspondence, for any manifold structure on the
correspondence whose inclusion is a `C^k` embedding, `k ≥ 1`: the first factor is the derivative of
the map from the space of three-pointed lines to the correspondence. -/
private theorem exists_mfderiv_pointedLineIncidenceEval_comp_eq
    (hι : Manifold.IsSmoothEmbedding I ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) k
      (Subtype.val : pointedLineIncidence n (Fin 3) → _)) (hk : k ≠ 0)
    (x₀ : markedLineSpace ℂ (n + 1)) :
    ∃ A : TangentSpace 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ) x₀.val →L[ℂ]
        TangentSpace I (⟨markedLinePoint x₀, markedLinePoint_mem_pointedLineIncidence x₀⟩ :
          pointedLineIncidence n (Fin 3)),
      ∀ X, mfderiv I (𝓘(ℂ, Fin (n + 1) → ℂ).prod
          (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) (pointedLineIncidenceEval n)
          ⟨markedLinePoint x₀, markedLinePoint_mem_pointedLineIncidence x₀⟩ (A X) =
        mfderiv 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ) (𝓘(ℂ, Fin (n + 1) → ℂ).prod
          (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) (markedLineEval ℂ (n + 1)) x₀ X := by
  have hF : MDifferentiableAt 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ) I (markedLinePointExt x₀) x₀ :=
    (hι.mdifferentiableAt_iff_comp hk).2
      ((contMDiffAt_val_markedLinePointExt x₀ 1).mdifferentiableAt one_ne_zero)
  have hFx : markedLinePointExt x₀ x₀ =
      ⟨markedLinePoint x₀, markedLinePoint_mem_pointedLineIncidence x₀⟩ :=
    Subtype.ext (markedLinePointExt_of_mem x₀ x₀.property)
  have hev : MDifferentiableAt I (𝓘(ℂ, Fin (n + 1) → ℂ).prod
      (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) (pointedLineIncidenceEval n)
      (markedLinePointExt x₀ x₀) :=
    ((contMDiff_pointedLineIncidenceEval hι.contMDiff) _).mdifferentiableAt hk
  have hcomp : pointedLineIncidenceEval n ∘ markedLinePointExt x₀ =ᶠ[𝓝 x₀.val]
      markedLineEval ℂ (n + 1) := by
    filter_upwards [isOpen_markedLineSpace.mem_nhds x₀.property] with y hy
    have : markedLinePointExt x₀ y =
        ⟨markedLinePoint ⟨y, hy⟩, markedLinePoint_mem_pointedLineIncidence _⟩ :=
      Subtype.ext (markedLinePointExt_of_mem x₀ hy)
    rw [comp_apply, this, pointedLineIncidenceEval_markedLinePoint]
  refine ⟨mfderiv 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ) I (markedLinePointExt x₀) x₀, fun X ↦ ?_⟩
  have h := congrArg (fun L ↦ L X) (hcomp.mfderiv_eq (I := 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ))
    (I' := 𝓘(ℂ, Fin (n + 1) → ℂ).prod (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))))
  rw [mfderiv_comp _ hev hF] at h
  rw [← mfderiv_congr_point hFx]
  exact h

variable {φ : Dual ℂ (Fin (n + 2) → ℂ)} {p q : ℙ ℂ (Fin (n + 2) → ℂ)} {m : ℕ}
  {f : (Fin (m + 1) → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ} {x : ℙ ℂ (Fin (m + 1) → ℂ)}

/-- The point of the incidence correspondence which the evaluation sends into `H × {p} × {q}` is
the point of the line through `p` and `q` marked at its point on `H`. -/
private theorem exists_eq_markedLinePoint_of_pointedLineIncidenceEval_mem (hpq : p ≠ q)
    (hp : p ∉ (LinearMap.ker φ).projectivization) (hq : q ∉ (LinearMap.ker φ).projectivization)
    {y : pointedLineIncidence n (Fin 3)}
    (hy : pointedLineIncidenceEval n y ∈
      ((LinearMap.ker φ).projectivization : Set _) ×ˢ {p} ×ˢ {q}) :
    ∃ (v₀ : Fin (2 * (n + 1) + 1 + 1) → ℂ) (hv₀ : v₀ ≠ 0)
      (_ : markedLineCoords ℂ (n + 1) v₀ = markedLine φ p.rep q.rep)
      (hx₀ : Projectivization.mk ℂ v₀ hv₀ ∈ markedLineSpace ℂ (n + 1)),
      y = ⟨markedLinePoint ⟨_, hx₀⟩, markedLinePoint_mem_pointedLineIncidence _⟩ := by
  have hv₀ : (markedLineCoords ℂ (n + 1)).symm (markedLine φ p.rep q.rep) ≠ 0 :=
    (LinearEquiv.map_ne_zero_iff _).2
      (LinearMap.ne_zero_of_injective (markedLine_rep_injective hpq hp hq))
  have hS := markedLineSpace_inter_preimage_markedLineEval hpq hp hq hv₀
    (LinearEquiv.apply_symm_apply _ _)
  obtain ⟨hy₀, hy₁, hy₂⟩ := hy
  obtain ⟨x', hx', hxy⟩ := (pointedLineIncidence_inter_eq_image (n := n) hpq hp hq).le
    ⟨y.property, hy₀, hy₁, hy₂⟩
  have hx'₀ : x'.val = _ := mem_singleton_iff.1 (hS.le ⟨x'.property, hx'⟩)
  refine ⟨_, hv₀, LinearEquiv.apply_symm_apply _ _, hx'₀ ▸ x'.property, Subtype.ext ?_⟩
  rw [← hxy]
  exact congrArg markedLinePoint (Subtype.ext hx'₀)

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
  obtain ⟨v₀, hv₀, h₀, hx₀, rfl⟩ :=
    exists_eq_markedLinePoint_of_pointedLineIncidenceEval_mem hpq hp hq hy
  obtain ⟨A, hA⟩ := exists_mfderiv_pointedLineIncidenceEval_comp_eq hι hk ⟨_, hx₀⟩
  rw [Submodule.mem_projectivization_iff_rep_mem, LinearMap.mem_ker] at hp hq
  rw [pointedLineIncidenceEval_markedLinePoint] at hx
  refine top_le_iff.1 ((range_mfderiv_markedLineEval_sup_range_mfderiv_map_eq_top
    (linearIndependent_pair_iff_ne.2 hpq) hp hq hv₀ h₀ hf hfφ hx).ge.trans
    (sup_le_sup_right ?_ _))
  rintro _ ⟨X, rfl⟩
  exact ⟨A X, hA X⟩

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
  obtain ⟨v₀, hv₀, h₀, hx₀, rfl⟩ :=
    exists_eq_markedLinePoint_of_pointedLineIncidenceEval_mem hpq hp hq hy
  obtain ⟨A, hA⟩ := exists_mfderiv_pointedLineIncidenceEval_comp_eq hι hk ⟨_, hx₀⟩
  rw [Submodule.mem_projectivization_iff_rep_mem, LinearMap.mem_ker] at hp hq
  rw [pointedLineIncidenceEval_markedLinePoint] at hx
  have hD := comap_mfderiv_markedLineEval_range_mfderiv_map_eq_bot
    (linearIndependent_pair_iff_ne.2 hpq) hp hq hv₀ h₀ hf hfφ hx
  -- The derivative of the evaluation of marked lines is injective, so `A` is too, and by
  -- dimension `A` is onto.
  have hAinj : Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun X hX ↦ ?_
    have hmem : X ∈ ((LinearMap.range (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) (map f hf)
        x).toLinearMap).prod ⊥).comap (mfderiv 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ)
          (𝓘(ℂ, Fin (n + 1) → ℂ).prod (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ)))
          (markedLineEval ℂ (n + 1)) (Projectivization.mk ℂ v₀ hv₀)).toLinearMap := by
      refine Submodule.mem_comap.2 ?_
      rw [ContinuousLinearMap.coe_coe, ← hA X, hX, map_zero]
      exact zero_mem _
    rw [hD] at hmem
    exact (Submodule.mem_bot ℂ).1 hmem
  have hfin : 0 < finrank ℂ (TangentSpace I
      (⟨markedLinePoint ⟨_, hx₀⟩, markedLinePoint_mem_pointedLineIncidence _⟩ :
        pointedLineIncidence n (Fin 3))) := by
    rw [finrank_tangentSpace, hE]
    omega
  have := Module.finite_of_finrank_pos hfin
  have hAsurj : Surjective A := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap) ?_).1
      hAinj
    rw [finrank_tangentSpace, finrank_tangentSpace, hE, Module.finrank_fin_fun]
    ring
  rw [eq_bot_iff]
  rintro X hX
  obtain ⟨Y, rfl⟩ := hAsurj X
  have hY : Y ∈ ((LinearMap.range (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) (map f hf)
        x).toLinearMap).prod ⊥).comap (mfderiv 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ)
          (𝓘(ℂ, Fin (n + 1) → ℂ).prod (𝓘(ℂ, Fin (n + 1) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ)))
          (markedLineEval ℂ (n + 1)) (Projectivization.mk ℂ v₀ hv₀)).toLinearMap := by
    refine Submodule.mem_comap.2 ?_
    rw [ContinuousLinearMap.coe_coe, ← hA Y]
    exact hX
  rw [hD] at hY
  rw [(Submodule.mem_bot ℂ).1 hY, map_zero]
  exact zero_mem _

end Evaluation

end TauCeti.ComplexProjectiveSpace
