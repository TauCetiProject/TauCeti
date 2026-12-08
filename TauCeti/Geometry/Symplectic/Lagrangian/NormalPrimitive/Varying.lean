/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.Calculus.DifferentialForm.Gradient
public import TauCeti.Analysis.Normed.Module.InfDist
public import TauCeti.Geometry.Symplectic.Lagrangian.NormalPrimitive.Basic

/-!
# The normal primitive of a totally real subspace for a varying almost complex structure

Let `V = L ⊕ F` be a splitting of a real normed space into topological complements, with
projection `P` onto `L` along `F`, let `J : V → (V →L[ℝ] V)` be a field of endomorphisms and
`G : V → (V →L[ℝ] V →L[ℝ] ℝ)` a field of bilinear forms. The **normal primitive** is the covector
field

`β_x(ζ) = G(P x)(P (J(P x) (x - P x)), P ζ)`,

the pairing, for the form `G` at the foot `P x` of `x`, of `J ν` with the tangential part `P ζ`
of `ζ`, where `ν = x - P x` is the normal component of `x`. Along `L`, where `J(y)` swaps `L` and
`F` and squares to `-1`, this is `β_x(ζ) = -G(J⁻¹ ν, P ζ)`.

This is the primitive which McDuff and Salamon put on a tube `y + ν` around a totally real
submanifold `L`, read in coordinates where `L` is linear and the normal fibre at `y` is
`J(y) T_y L`: there `F` is the fibre direction, `G(y)` is the metric of `L` at `y`, and the
conditions that `J(y)` maps `L` into `F` and `F` into `L` hold along `L`. The constant model, with
`J` and `G` constant, is `TauCeti.IsMaximalTotallyReal.normalPrimitive`
(`TauCeti.Geometry.Symplectic.Lagrangian.NormalPrimitive.Basic`), with which the normal primitive
agrees for constant `J` and `G` and `F = J L`
(`Submodule.IsTopCompl.normalPrimitive_const_apply`); there `dβ` is a constant symplectic form
taming `J`. For a varying `J` the form `dβ` is no longer constant, and it tames `J`
only near `L`:

* **Vanishing along `L`.** `β_x = 0` for `x ∈ L`
  (`Submodule.IsTopCompl.normalPrimitive_of_mem`), and `β_x` vanishes on `F`
  (`Submodule.IsTopCompl.normalPrimitive_apply_of_mem_right`).
* **The distance bound.** `‖β_x‖ ≤ ‖G(P x)‖ ‖J(P x)‖ ‖P‖² ‖x - P x‖`
  (`Submodule.IsTopCompl.norm_normalPrimitive_le`), and `‖x - P x‖` is at most a constant times
  the distance from `x` to `L`
  (`Submodule.IsTopCompl.norm_projectionL_symm_apply_le_mul_infDist`, in
  `TauCeti.Analysis.Normed.Module.InfDist`).
  So if `J` and `G` are continuous on a compact set `K`, then `‖β_x‖ ≤ C dist(x, L)` whenever
  `P x ∈ K` (`Submodule.IsTopCompl.exists_forall_norm_normalPrimitive_le_mul_infDist`).
* **The derivative along `L`.** At `y ∈ L` the normal component vanishes, so only its own
  derivative survives: `dβ_y(v)(ζ) = G(y)(P (J(y) (v - P v)), P ζ)`
  (`Submodule.IsTopCompl.fderiv_normalPrimitive_apply_of_mem`), and the exterior derivative is
  `dβ_y(v, w) = G(y)(P (J(y) (v - P v)), P w) - G(y)(P (J(y) (w - P w)), P v)`
  (`Submodule.IsTopCompl.extDeriv_normalPrimitive_of_mem`).
* **Taming along `L`.** If `J(y)` maps `L` into `F` and `F` into `L`, `J(y)² = -1`, and `G(y)` is
  positive definite on `L`, then
  `dβ_y(v, J(y) v) = G(y)(J(y) ν, J(y) ν) + G(y)(P v, P v) > 0` for `v ≠ 0`, with `ν = v - P v`
  (`Submodule.IsTopCompl.extDeriv_normalPrimitive_apply_self_of_mem`,
  `Submodule.IsTopCompl.extDeriv_normalPrimitive_pos_of_mem`).
* **Taming near a compact core.** In finite dimension, if `J` and `G` are `C¹` near a compact
  subset `K` of `L` on which these conditions hold, then `dβ` tames `J` on a uniform
  neighbourhood of `K`: there is `δ > 0` with `dβ_x(v, J(x) v) > 0` for `v ≠ 0` whenever `x` lies
  within `δ` of `K` (`Submodule.IsTopCompl.exists_pos_forall_extDeriv_normalPrimitive_pos`). The
  proof is continuity of `dβ` and `J` and compactness of `K` times the unit sphere.

In the model `L = ℝ ⊆ ℂ = V`, `F = i ℝ`, `J = i` and `G` the Euclidean product, `β = -y dx`,
`dβ = dx ∧ dy` and `|β| = |y|` is the distance to `L`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52** (2012), Section 4.5 (the primitive on a tube around a totally
  real submanifold, in the removal of boundary singularities).
-/

public section

noncomputable section

open Set Metric Filter Topology

namespace Submodule.IsTopCompl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {L F : Submodule ℝ V}
  (h : L.IsTopCompl F) (J : V → V →L[ℝ] V) (G : V → V →L[ℝ] V →L[ℝ] ℝ)

/-- The **normal primitive** `β_x(ζ) = G(P x)(P (J(P x) (x - P x)), P ζ)` of the splitting
`V = L ⊕ F`, for a field `J` of endomorphisms and a field `G` of bilinear forms, where `P` is the
projection onto `L` along `F`. It vanishes along `L`, is bounded by the distance to `L`, and its
exterior derivative tames `J` near `L` when, along `L`, `J` swaps `L` and `F` and squares to `-1`
and `G` is positive definite on `L`. -/
def normalPrimitive (x : V) : V →L[ℝ] ℝ :=
  (G (L.projectionL F h x)
    (L.projectionL F h (J (L.projectionL F h x) (x - L.projectionL F h x)))).comp
    (L.projectionL F h)

/-- Evaluation of the normal primitive. -/
@[simp]
theorem normalPrimitive_apply (x ζ : V) :
    h.normalPrimitive J G x ζ =
      G (L.projectionL F h x)
        (L.projectionL F h (J (L.projectionL F h x) (x - L.projectionL F h x)))
        (L.projectionL F h ζ) :=
  (rfl)

/-- The normal primitive vanishes along `L`. -/
theorem normalPrimitive_of_mem {x : V} (hx : x ∈ L) : h.normalPrimitive J G x = 0 := by
  ext ζ
  simp [(projectionL_eq_self_iff h x).2 hx]

/-- The normal primitive vanishes on the normal directions `F`. -/
theorem normalPrimitive_apply_of_mem_right (x : V) {ζ : V} (hζ : ζ ∈ F) :
    h.normalPrimitive J G x ζ = 0 := by
  simp [projectionL_apply_eq_zero_of_mem_right h hζ]

/-- **The pointwise distance bound.** The normal primitive at `x` is bounded by the normal
component `x - P x` of `x`: `‖β_x‖ ≤ ‖G(P x)‖ ‖J(P x)‖ ‖P‖² ‖x - P x‖`. -/
theorem norm_normalPrimitive_le (x : V) :
    ‖h.normalPrimitive J G x‖ ≤
      ‖G (L.projectionL F h x)‖ * ‖J (L.projectionL F h x)‖ * ‖L.projectionL F h‖ ^ 2 *
        ‖x - L.projectionL F h x‖ := by
  set P := L.projectionL F h
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ζ ↦ ?_
  rw [normalPrimitive_apply]
  have h₁ : ‖P (J (P x) (x - P x))‖ ≤ ‖P‖ * (‖J (P x)‖ * ‖x - P x‖) :=
    (P.le_opNorm _).trans (by gcongr; exact (J (P x)).le_opNorm _)
  calc ‖G (P x) (P (J (P x) (x - P x))) (P ζ)‖
      ≤ ‖G (P x)‖ * ‖P (J (P x) (x - P x))‖ * ‖P ζ‖ := (G (P x)).le_opNorm₂ _ _
    _ ≤ ‖G (P x)‖ * (‖P‖ * (‖J (P x)‖ * ‖x - P x‖)) * (‖P‖ * ‖ζ‖) := by
      gcongr
      exact P.le_opNorm ζ
    _ = _ := by ring

/-- **The distance bound on a compact set.** If `J` and `G` are continuous on a compact set `K`,
then the normal primitive is bounded by a constant times the distance to `L` at every point whose
foot `P x` lies in `K`. -/
theorem exists_forall_norm_normalPrimitive_le_mul_infDist {K : Set V} (hK : IsCompact K)
    (hJ : ContinuousOn J K) (hG : ContinuousOn G K) :
    ∃ C, ∀ x, L.projectionL F h x ∈ K →
      ‖h.normalPrimitive J G x‖ ≤ C * infDist x (L : Set V) := by
  set P := L.projectionL F h
  obtain ⟨CJ, hCJ⟩ := hK.exists_bound_of_continuousOn hJ
  obtain ⟨CG, hCG⟩ := hK.exists_bound_of_continuousOn (f := G) hG
  refine ⟨CG * CJ * ‖P‖ ^ 2 * ‖F.projectionL L h.symm‖, fun x hx ↦ ?_⟩
  have hQ : x - P x = F.projectionL L h.symm x := (projectionL_eq_self_sub_projectionL h x).symm
  calc ‖h.normalPrimitive J G x‖ ≤ ‖G (P x)‖ * ‖J (P x)‖ * ‖P‖ ^ 2 * ‖x - P x‖ :=
        h.norm_normalPrimitive_le J G x
    _ ≤ CG * CJ * ‖P‖ ^ 2 * (‖F.projectionL L h.symm‖ * infDist x (L : Set V)) := by
      have hG0 : 0 ≤ CG := (norm_nonneg _).trans (hCG _ hx)
      have hGJ : ‖G (P x)‖ * ‖J (P x)‖ ≤ CG * CJ :=
        mul_le_mul (hCG _ hx) (hCJ _ hx) (norm_nonneg _) hG0
      rw [hQ]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hGJ (by positivity))
        (h.norm_projectionL_symm_apply_le_mul_infDist x) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hG0 ((norm_nonneg _).trans (hCJ _ hx))) (by positivity))
    _ = _ := by ring

variable {J G}

/-- The normal primitive is `C¹` wherever `J` and `G` are `C¹` at the foot `P x`. -/
theorem contDiffOn_normalPrimitive {W : Set V} {n : WithTop ℕ∞} (hJ : ContDiffOn ℝ n J W)
    (hG : ContDiffOn ℝ n G W) :
    ContDiffOn ℝ n (h.normalPrimitive J G) (L.projectionL F h ⁻¹' W) := by
  set P := L.projectionL F h
  have hP : ContDiffOn ℝ n (fun x ↦ P x) (P ⁻¹' W) := P.contDiff.contDiffOn
  have hJP : ContDiffOn ℝ n (fun x ↦ J (P x)) (P ⁻¹' W) := hJ.comp hP fun _ hx ↦ hx
  have hGP : ContDiffOn ℝ n (fun x ↦ G (P x)) (P ⁻¹' W) := hG.comp hP fun _ hx ↦ hx
  exact (hGP.clm_apply (P.contDiff.comp_contDiffOn
    (hJP.clm_apply (contDiffOn_id.sub hP)))).clm_comp contDiffOn_const

/-- The normal primitive is differentiable at `x` when `J` and `G` are differentiable at the foot
`P x` of `x`. -/
theorem differentiableAt_normalPrimitive {x : V}
    (hJ : DifferentiableAt ℝ J (L.projectionL F h x))
    (hG : DifferentiableAt ℝ G (L.projectionL F h x)) :
    DifferentiableAt ℝ (h.normalPrimitive J G) x := by
  set P := L.projectionL F h
  have hJP : DifferentiableAt ℝ (fun x ↦ J (P x)) x := hJ.comp x P.differentiableAt
  have hGP : DifferentiableAt ℝ (fun x ↦ G (P x)) x := hG.comp x P.differentiableAt
  exact (hGP.clm_apply (P.differentiableAt.comp x
    (hJP.clm_apply (differentiableAt_id.sub P.differentiableAt)))).clm_comp
    (differentiableAt_const _)

/-- **The derivative of the normal primitive along `L`.** At `y ∈ L` the normal component of the
base point vanishes, so the derivatives of `J` and `G` do not contribute:
`dβ_y(v)(ζ) = G(y)(P (J(y) (v - P v)), P ζ)`. -/
theorem fderiv_normalPrimitive_apply_of_mem {y : V} (hy : y ∈ L) (hJ : DifferentiableAt ℝ J y)
    (hG : DifferentiableAt ℝ G y) (v ζ : V) :
    fderiv ℝ (h.normalPrimitive J G) y v ζ =
      G y (L.projectionL F h (J y (v - L.projectionL F h v))) (L.projectionL F h ζ) := by
  set P := L.projectionL F h
  have hPy : P y = y := (projectionL_eq_self_iff h y).2 hy
  have hJ' : HasFDerivAt J (fderiv ℝ J y) (P y) := by
    rw [hPy]
    exact hJ.hasFDerivAt
  have hG' : HasFDerivAt G (fderiv ℝ G y) (P y) := by
    rw [hPy]
    exact hG.hasFDerivAt
  have hJP : HasFDerivAt (fun x ↦ J (P x)) ((fderiv ℝ J y).comp P) y := hJ'.comp y P.hasFDerivAt
  have hGP : HasFDerivAt (fun x ↦ G (P x)) ((fderiv ℝ G y).comp P) y := hG'.comp y P.hasFDerivAt
  have hb := P.hasFDerivAt.comp y (hJP.clm_apply ((hasFDerivAt_id y).sub P.hasFDerivAt))
  have hβ : HasFDerivAt (h.normalPrimitive J G) _ y :=
    (hGP.clm_apply hb).clm_comp (hasFDerivAt_const P y)
  have hPy' : L.projection F h.isCompl y = y := hPy
  rw [hβ.fderiv]
  simp [P, hPy']

variable (J G) in
/-- The normal primitive as a differential one-form, `x ↦ β_x`, so that its exterior derivative is
`extDeriv`. -/
def normalPrimitiveForm (x : V) : V [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (h.normalPrimitive J G x)

variable (J G) in
/-- Evaluation of the normal primitive as a differential one-form. -/
@[simp]
theorem normalPrimitiveForm_apply (x : V) (v : Fin 1 → V) :
    h.normalPrimitiveForm J G x v = h.normalPrimitive J G x (v 0) :=
  (rfl)

/-- The exterior derivative of the normal primitive is the alternation of its derivative:
`dβ_x(v, w) = dβ_x(v)(w) - dβ_x(w)(v)`. -/
theorem extDeriv_normalPrimitiveForm_apply {x : V}
    (hβ : DifferentiableAt ℝ (h.normalPrimitive J G) x) (v w : V) :
    extDeriv (h.normalPrimitiveForm J G) x ![v, w] =
      fderiv ℝ (h.normalPrimitive J G) x v w - fderiv ℝ (h.normalPrimitive J G) x w v :=
  TauCeti.extDeriv_ofSubsingletonLIE_apply_pair hβ v w

/-- **The exterior derivative of the normal primitive along `L`.** At `y ∈ L`,
`dβ_y(v, w) = G(y)(P (J(y) (v - P v)), P w) - G(y)(P (J(y) (w - P w)), P v)`. -/
theorem extDeriv_normalPrimitiveForm_of_mem {y : V} (hy : y ∈ L) (hJ : DifferentiableAt ℝ J y)
    (hG : DifferentiableAt ℝ G y) (v w : V) :
    extDeriv (h.normalPrimitiveForm J G) y ![v, w] =
      G y (L.projectionL F h (J y (v - L.projectionL F h v))) (L.projectionL F h w) -
        G y (L.projectionL F h (J y (w - L.projectionL F h w))) (L.projectionL F h v) := by
  have hPy : L.projectionL F h y = y := (projectionL_eq_self_iff h y).2 hy
  have hJ' : DifferentiableAt ℝ J (L.projectionL F h y) := by rwa [hPy]
  have hG' : DifferentiableAt ℝ G (L.projectionL F h y) := by rwa [hPy]
  rw [h.extDeriv_normalPrimitiveForm_apply (h.differentiableAt_normalPrimitive hJ' hG'),
    h.fderiv_normalPrimitive_apply_of_mem hy hJ hG, h.fderiv_normalPrimitive_apply_of_mem hy hJ hG]

/-- **The taming identity along `L`.** At `y ∈ L`, if `J(y)` maps `L` into `F` and `F` into `L`
and squares to `-1`, then `dβ_y(v, J(y) v) = G(y)(J(y) ν, J(y) ν) + G(y)(P v, P v)` for the normal
component `ν = v - P v` of `v`. -/
theorem extDeriv_normalPrimitiveForm_apply_self_of_mem {y : V} (hy : y ∈ L)
    (hJ : DifferentiableAt ℝ J y) (hG : DifferentiableAt ℝ G y)
    (hJL : ∀ a ∈ L, J y a ∈ F) (hJF : ∀ b ∈ F, J y b ∈ L) (hJJ : ∀ v, J y (J y v) = -v)
    (v : V) :
    extDeriv (h.normalPrimitiveForm J G) y ![v, J y v] =
      G y (J y (v - L.projectionL F h v)) (J y (v - L.projectionL F h v)) +
        G y (L.projectionL F h v) (L.projectionL F h v) := by
  set P := L.projectionL F h with hP
  -- `v = a + ν` with `a = P v ∈ L` and `ν = v - P v ∈ F`, and `J(y)` swaps the two summands.
  have ha : P v ∈ L := projectionL_apply_mem h v
  have hν : v - P v ∈ F := by
    rw [← projectionL_eq_self_sub_projectionL h v]
    exact projectionL_apply_mem h.symm v
  have hPJa : P (J y (P v)) = 0 := projectionL_apply_eq_zero_of_mem_right h (hJL _ ha)
  have hPJν : P (J y (v - P v)) = J y (v - P v) := (projectionL_eq_self_iff h _).2 (hJF _ hν)
  have hPJv : P (J y v) = J y (v - P v) := by
    conv_lhs => rw [← add_sub_cancel (P v) v]
    rw [map_add, map_add, hPJa, hPJν, zero_add]
  have hJv : J y v - P (J y v) = J y (P v) := by
    rw [hPJv, ← map_sub, sub_sub_cancel]
  have hPPv : P (P v) = P v := (projectionL_eq_self_iff h _).2 ha
  rw [h.extDeriv_normalPrimitiveForm_of_mem hy hJ hG, ← hP, hJv, hPJν, hPJv, hJJ, map_neg, hPPv,
    map_neg, neg_apply, sub_neg_eq_add]

/-- **`dβ` tames `J` along `L`.** At `y ∈ L`, if `J(y)` maps `L` into `F` and `F` into `L`,
squares to `-1`, and `G(y)` is positive definite on `L`, then `dβ_y(v, J(y) v) > 0` for `v ≠ 0`. -/
theorem extDeriv_normalPrimitiveForm_pos_of_mem {y : V} (hy : y ∈ L)
    (hJ : DifferentiableAt ℝ J y) (hG : DifferentiableAt ℝ G y)
    (hJL : ∀ a ∈ L, J y a ∈ F) (hJF : ∀ b ∈ F, J y b ∈ L) (hJJ : ∀ v, J y (J y v) = -v)
    (hGpos : ∀ a ∈ L, a ≠ 0 → 0 < G y a a) {v : V} (hv : v ≠ 0) :
    0 < extDeriv (h.normalPrimitiveForm J G) y ![v, J y v] := by
  set P := L.projectionL F h
  have hGnn (a : V) (ha : a ∈ L) : 0 ≤ G y a a := by
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · exact (hGpos a ha ha0).le
  have hν : v - P v ∈ F := by
    rw [← projectionL_eq_self_sub_projectionL h v]
    exact projectionL_apply_mem h.symm v
  have hJν : J y (v - P v) ∈ L := hJF _ hν
  rw [h.extDeriv_normalPrimitiveForm_apply_self_of_mem hy hJ hG hJL hJF hJJ]
  rcases eq_or_ne (P v) 0 with ha | ha
  · -- then `v = ν`, and `J(y) ν ≠ 0` since `J(y)` is injective
    have hJν0 : J y (v - P v) ≠ 0 := fun h0 ↦ hv <| by
      have hν0 := hJJ (v - P v)
      rwa [h0, map_zero, ha, sub_zero, zero_eq_neg] at hν0
    exact add_pos_of_pos_of_nonneg (hGpos _ hJν hJν0) (hGnn _ (projectionL_apply_mem h v))
  · exact add_pos_of_nonneg_of_pos (hGnn _ hJν) (hGpos _ (projectionL_apply_mem h v) ha)

/-- The taming expression `(x, v) ↦ dβ_x(v)(J(x) v) - dβ_x(J(x) v)(v)` is continuous on
`(W ∩ P⁻¹ W) × V` when `J` and `G` are `C¹` on the open set `W`. -/
private theorem continuousOn_fderiv_normalPrimitive_sub {W : Set V} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 1 J W) (hG : ContDiffOn ℝ 1 G W) :
    ContinuousOn (fun p : V × V ↦ fderiv ℝ (h.normalPrimitive J G) p.1 p.2 (J p.1 p.2) -
        fderiv ℝ (h.normalPrimitive J G) p.1 (J p.1 p.2) p.2)
      ((W ∩ L.projectionL F h ⁻¹' W) ×ˢ univ) := by
  set U := W ∩ L.projectionL F h ⁻¹' W
  have hd : ContinuousOn (fun p : V × V ↦ fderiv ℝ (h.normalPrimitive J G) p.1) (U ×ˢ univ) :=
    ((h.contDiffOn_normalPrimitive hJ hG).continuousOn_fderiv_of_isOpen
      (hW.preimage (L.projectionL F h).continuous) le_rfl).comp continuousOn_fst
      fun p (hp : p ∈ U ×ˢ univ) ↦ hp.1.2
  have hJv : ContinuousOn (fun p : V × V ↦ J p.1 p.2) (U ×ˢ univ) :=
    (hJ.continuousOn.comp continuousOn_fst fun p (hp : p ∈ U ×ˢ univ) ↦ hp.1.1).clm_apply
      continuousOn_snd
  exact ((hd.clm_apply continuousOn_snd).clm_apply hJv).sub
    ((hd.clm_apply hJv).clm_apply continuousOn_snd)

/-- **`dβ` tames `J` near a compact subset of `L`.** Let `J` and `G` be `C¹` on an open set `W`
containing a compact subset `K` of `L`, and suppose that at every point `y ∈ K`, `J(y)` maps `L`
into `F` and `F` into `L` and squares to `-1`, and `G(y)` is positive definite on `L`. Then there
is `δ > 0` such that `dβ_x(v, J(x) v) > 0` for every `x` within `δ` of `K` and every `v ≠ 0`. -/
theorem exists_pos_forall_extDeriv_normalPrimitiveForm_pos [FiniteDimensional ℝ V] {W K : Set V}
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 1 J W) (hG : ContDiffOn ℝ 1 G W) (hK : IsCompact K)
    (hKL : K ⊆ L) (hKW : K ⊆ W) (hJL : ∀ y ∈ K, ∀ a ∈ L, J y a ∈ F)
    (hJF : ∀ y ∈ K, ∀ b ∈ F, J y b ∈ L) (hJJ : ∀ y ∈ K, ∀ v, J y (J y v) = -v)
    (hGpos : ∀ y ∈ K, ∀ a ∈ L, a ≠ 0 → 0 < G y a a) :
    ∃ δ > 0, ∀ x ∈ thickening δ K, ∀ v ≠ 0,
      0 < extDeriv (h.normalPrimitiveForm J G) x ![v, J x v] := by
  set P := L.projectionL F h
  set β := h.normalPrimitive J G
  have hPW : IsOpen (P ⁻¹' W) := hW.preimage P.continuous
  have hβd {x : V} (hx : x ∈ P ⁻¹' W) : DifferentiableAt ℝ β x :=
    ((h.contDiffOn_normalPrimitive hJ hG).differentiableOn one_ne_zero x hx).differentiableAt
      (hPW.mem_nhds hx)
  -- The taming expression `Φ(x, v) = dβ_x(v, J(x) v)`, continuous on `(W ∩ P⁻¹ W) × V`.
  set U := W ∩ P ⁻¹' W
  set Φ : V × V → ℝ := fun p ↦ fderiv ℝ β p.1 p.2 (J p.1 p.2) - fderiv ℝ β p.1 (J p.1 p.2) p.2
  have hΦ : ContinuousOn Φ (U ×ˢ univ) := h.continuousOn_fderiv_normalPrimitive_sub hW hJ hG
  have hΦx {x : V} (hx : x ∈ U) (v : V) :
      extDeriv (h.normalPrimitiveForm J G) x ![v, J x v] = Φ (x, v) :=
    h.extDeriv_normalPrimitiveForm_apply (hβd hx.2) v (J x v)
  -- It is positive on `K` times the unit sphere, hence on a product neighbourhood of it.
  have hS : IsOpen (U ×ˢ univ ∩ Φ ⁻¹' Ioi 0) :=
    hΦ.isOpen_inter_preimage ((hW.inter hPW).prod isOpen_univ) isOpen_Ioi
  have hKU {y : V} (hy : y ∈ K) : y ∈ U := by
    have hPy : P y = y := (projectionL_eq_self_iff h y).2 (hKL hy)
    refine ⟨hKW hy, ?_⟩
    rw [mem_preimage, hPy]
    exact hKW hy
  have hsub : K ×ˢ sphere (0 : V) 1 ⊆ U ×ˢ univ ∩ Φ ⁻¹' Ioi 0 := by
    rintro ⟨y, v⟩ ⟨hy, hv⟩
    have hv0 : v ≠ 0 := ne_zero_of_mem_unit_sphere ⟨v, hv⟩
    refine ⟨⟨hKU hy, mem_univ _⟩, ?_⟩
    have hyW : y ∈ W := hKW hy
    rw [mem_preimage, ← hΦx (hKU hy)]
    exact h.extDeriv_normalPrimitiveForm_pos_of_mem (hKL hy)
      ((hJ.differentiableOn one_ne_zero y hyW).differentiableAt (hW.mem_nhds hyW))
      ((hG.differentiableOn one_ne_zero y hyW).differentiableAt (hW.mem_nhds hyW))
      (hJL y hy) (hJF y hy) (hJJ y hy) (hGpos y hy) hv0
  obtain ⟨u, s, hu, -, hKu, hs, hus⟩ :=
    generalized_tube_lemma hK (isCompact_sphere 0 1) hS hsub
  obtain ⟨δ, hδ, hδu⟩ := hK.exists_thickening_subset_open hu hKu
  refine ⟨δ, hδ, fun x hx v hv ↦ ?_⟩
  -- Rescale `v` to the unit sphere: `Φ(x, v) = ‖v‖² Φ(x, v / ‖v‖)`.
  have hv' : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  obtain ⟨⟨hxU, -⟩, hpos⟩ := hus (mk_mem_prod (hδu hx) (hs hv'))
  have hscale : Φ (x, v) = ‖v‖ ^ 2 * Φ (x, ‖v‖⁻¹ • v) := by
    have hvv : v = ‖v‖ • (‖v‖⁻¹ • v) := by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
    conv_lhs => rw [hvv]
    simp only [Φ, map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hΦx hxU, hscale]
  exact mul_pos (pow_pos (norm_pos_iff.2 hv) 2) hpos

/-- **The constant model.** For a constant almost complex structure `J₀`, with `L` maximal totally
real and `F = J₀ L`, and a constant bilinear form `g`, the normal primitive is the normal primitive
`TauCeti.IsMaximalTotallyReal.normalPrimitive` of the linear model. -/
theorem normalPrimitive_const_apply {J₀ : TauCeti.AlmostComplexStructure V}
    (hL : TauCeti.IsMaximalTotallyReal J₀.toLinearMap L) (h : L.IsTopCompl (L.map J₀.toLinearMap))
    {J₁ : V →L[ℝ] V} (hJ₁ : (J₁ : V →ₗ[ℝ] V) = J₀.toLinearMap) (g : V →L[ℝ] V →L[ℝ] ℝ)
    (x ζ : V) :
    h.normalPrimitive (fun _ ↦ J₁) (fun _ ↦ g) x ζ =
      hL.normalPrimitive (ContinuousLinearMap.toLinearMap₁₂ g) x ζ := by
  have hP (v : V) : L.projectionL (L.map J₀.toLinearMap) h v =
      L.projection (L.map J₀.toLinearMap) hL.isCompl v :=
    congr_fun (coe_projectionL h) v
  have hJ (v : V) : J₁ v = J₀ v := by simpa using LinearMap.congr_fun hJ₁ v
  -- `P (J₀ (P x)) = 0`, since `J₀ (P x) ∈ J₀ L`.
  have hPJP : L.projection (L.map J₀.toLinearMap) hL.isCompl
      (J₀ (L.projection (L.map J₀.toLinearMap) hL.isCompl x)) = 0 :=
    projection_apply_of_mem_right hL.isCompl (mem_map_of_mem (projection_apply_mem _ _))
  rw [normalPrimitive_apply, TauCeti.IsMaximalTotallyReal.normalPrimitive_apply, hP, hP, hP, hJ,
    TauCeti.AlmostComplexStructure.apply_sub, map_sub, hPJP, sub_zero,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]

end Submodule.IsTopCompl
