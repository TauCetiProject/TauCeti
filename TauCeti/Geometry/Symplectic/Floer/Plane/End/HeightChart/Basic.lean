/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import TauCeti.Analysis.Complex.RealChart
public import TauCeti.Geometry.Symplectic.Floer.Plane.Basic
public import TauCeti.Geometry.Symplectic.Floer.Pullback
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature

/-!
# The height chart of a PSS plane

The end lift `φ(s + i t) = exp (2π ε (s + i t))` of a PSS plane parametrises its end by the part
`ε s > 0` of the cylinder. The height chart `θ(r, t) = φ(ε r + i t)` parametrises it by the height
`r = ε s` and the angle `t`, in the real coordinates `ℝ × ℝ` of `ℂ`, so that for both planes the end
is `r → ∞`. This file defines `θ` and records its first properties. For the negative plane `θ`
reverses the orientation, but it keeps the angle, so that a perturbation which is `H(t) dt` in the
end coordinates pulls back along `θ` to `H(t) dt` for both planes. The end loops of a map `u` of the
plane are the loops of `u ∘ θ`.

## Main definitions

* `TauCeti.Floer.PSSPlane.heightChart`: the parametrisation `(r, t) ↦ φ(ε r + i t)` of the end by
  the height `r` and the angle `t`.
* `TauCeti.Floer.PSSPlane.heightReflection`: the linear map `(r, t) ↦ (ε r, t)`, after which the
  end lift in real coordinates is the height chart.
* `TauCeti.Floer.PSSPlane.endLoopMap`: the end loops of a map of the plane, as a map of the
  cylinder.

## Main results

* `TauCeti.Floer.PSSPlane.contDiff_heightChart`: the height chart is smooth.
* `TauCeti.Floer.PSSPlane.norm_symm_heightChart`: the point at height `r` has the norm
  `exp (2π r)`.
* `TauCeti.Floer.PSSPlane.tendsto_heightChart_atBot`: the height chart tends to the pole `0` as
  `r → -∞`, jointly with the angle.
* `TauCeti.Floer.PSSPlane.exists_isCompact_univ_subset_union_image_heightChart`: for every height
  `T` the plane is the union of a compact set and the part of the end of height more than `T`.
* `TauCeti.Floer.PSSPlane.perturbationPullback_heightChart_of_le`: the pullback along `θ` of a
  perturbation which is `H(t) dt` on the end.
* `TauCeti.Floer.PSSPlane.tendsto_endLoopMap_atBot`,
  `TauCeti.Floer.PSSPlane.tendsto_endLoopMap_atBot_of_continuous`: the end loops of a plane, or of
  a continuous family of planes, shrink to the image of the pole as the height tends to `-∞`.
* `TauCeti.Floer.PSSPlane.contMDiff_endLoopMap`: the end loops of a `C^n` map are `C^n`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
-/

public section

noncomputable section

open Filter Function Set Topology
open TauCeti.Complex (realChart realChart_mk contDiff_realChart)
open scoped Real

namespace TauCeti.Floer.PSSPlane

/-- The **height chart** of the end of a PSS plane: the parametrisation `(r, t) ↦ φ(ε r + i t)` of
the end by the height `r` and the angle `t`, in real coordinates, for the end lift `φ` and the sign
`ε` of the plane. For both planes `r → ∞` along the end. -/
def heightChart (p : PSSPlane) (ζ : ℝ × ℝ) : ℝ × ℝ :=
  realChart p.cylindricalEndLift (p.endSign * ζ.1, ζ.2)

theorem heightChart_apply (p : PSSPlane) (ζ : ℝ × ℝ) :
    p.heightChart ζ = realChart p.cylindricalEndLift (p.endSign * ζ.1, ζ.2) :=
  (rfl)

/-- The height chart at the height `ε s` is the end lift at the longitudinal coordinate `s`. -/
@[simp]
theorem heightChart_endSign_mul (p : PSSPlane) (s t : ℝ) :
    p.heightChart (p.endSign * s, t) = realChart p.cylindricalEndLift (s, t) := by
  rw [heightChart_apply, ← mul_assoc, endSign_mul_endSign, one_mul]

/-- The height chart is smooth. -/
theorem contDiff_heightChart (p : PSSPlane) {n : WithTop ℕ∞} : ContDiff ℝ n p.heightChart :=
  (contDiff_realChart p.contDiff_cylindricalEndLift).comp
    ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)

/-- The point at height `r` has the norm `exp (2π r)`. -/
theorem norm_symm_heightChart (p : PSSPlane) (ζ : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm (p.heightChart ζ)‖ = Real.exp (2 * π * ζ.1) := by
  rw [heightChart_apply, norm_symm_realChart_cylindricalEndLift, ← mul_assoc p.endSign,
    endSign_mul_endSign, one_mul]

/-- As the height `r` tends to `-∞`, the points `φ(ε r + i t)` of the height chart shrink to the
pole `0`, jointly with the angular coordinate. -/
theorem tendsto_heightChart_atBot (p : PSSPlane) (l : Filter ℝ) :
    Tendsto p.heightChart (atBot ×ˢ l) (𝓝 0) := by
  -- The norm of the point at height `r` is `exp (2π r)`, which tends to `0`.
  have hnorm : Tendsto (fun z ↦ Complex.equivRealProdCLM.symm (p.heightChart z))
      (atBot ×ˢ l) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simp only [norm_symm_heightChart]
    exact Real.tendsto_exp_atBot.comp
      ((tendsto_id.const_mul_atBot (by positivity)).comp tendsto_fst)
  have h := (Complex.equivRealProdCLM.continuous.tendsto 0).comp hnorm
  rw [map_zero] at h
  exact h.congr fun z ↦ Complex.equivRealProdCLM.apply_symm_apply _

/-- The linear map `(r, t) ↦ (ε r, t)`, which is the identity for the positive plane and reflects
the longitudinal coordinate for the negative plane. The height chart is the end lift after it. -/
def heightReflection (p : PSSPlane) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (p.endSign • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The reflection `TauCeti.Floer.PSSPlane.heightReflection` multiplies the first coordinate by
the sign of the plane. -/
@[simp]
theorem heightReflection_apply (p : PSSPlane) (v : ℝ × ℝ) :
    p.heightReflection v = (p.endSign * v.1, v.2) := by
  simp [heightReflection]

/-- The height chart is the end lift in real coordinates after the reflection
`TauCeti.Floer.PSSPlane.heightReflection`. -/
theorem heightChart_eq_comp_heightReflection (p : PSSPlane) :
    p.heightChart = realChart p.cylindricalEndLift ∘ p.heightReflection := by
  ext1 ζ
  rw [comp_apply, heightReflection_apply, heightChart_apply]

/-- For every height `T` the plane is the union of a compact set, the disc of radius `exp (2π T)`,
and the image under the height chart of the points of height more than `T` with angle in
`[0, 1)`. -/
theorem exists_isCompact_univ_subset_union_image_heightChart (p : PSSPlane) (T : ℝ) :
    ∃ A : Set (ℝ × ℝ), IsCompact A ∧ univ ⊆ A ∪ p.heightChart '' (Ioi T ×ˢ Ico 0 1) := by
  refine ⟨_, TauCeti.isCompact_setOf_norm_equivRealProdCLM_symm_le (Real.exp (2 * π * T)),
    fun z _ ↦ ?_⟩
  by_cases hz : ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * T)
  · exact Or.inl hz
  · obtain ⟨ζ, h1, h2, rfl⟩ := p.exists_realChart_cylindricalEndLift_eq (not_le.1 hz)
    exact Or.inr ⟨(p.endSign * ζ.1, ζ.2), ⟨h1, h2⟩, p.heightChart_endSign_mul _ _⟩

/-- **A perturbation that is `H(t) dt` far out on the end, in the height chart.** Let `K` be
`H(t) dt` on the part of the end of height at least `T₀`, for a period-one `H`. At a point `(r, t)`
with `r ≥ T₀`, the pullback of `K` along the height chart sends a tangent vector `v` to
`H(t) v₂`. -/
theorem perturbationPullback_heightChart_of_le {X : Type*} (p : PSSPlane)
    {K : ℂ → X → ℂ →L[ℝ] ℝ} {H : ℝ → X → ℝ} {T₀ : ℝ}
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) (v : ℝ × ℝ) (x : X) :
    perturbationPullback p.heightChart
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v ζ x =
      H ζ.2 x * v.2 := by
  have hR : T₀ ≤ p.endSign * (p.heightReflection ζ).1 := by
    rwa [heightReflection_apply, ← mul_assoc, endSign_mul_endSign, one_mul]
  have hd : fderiv ℝ p.heightChart ζ =
      (fderiv ℝ (realChart p.cylindricalEndLift) (p.heightReflection ζ)).comp
        p.heightReflection := by
    rw [heightChart_eq_comp_heightReflection]
    exact ((((contDiff_realChart (p.contDiff_cylindricalEndLift (n := 1))).differentiable
      one_ne_zero _).hasFDerivAt).comp ζ p.heightReflection.hasFDerivAt).fderiv
  have h := p.perturbationPullback_realChart_cylindricalEndLift_of_le hKH hH hR
    (p.heightReflection v) x
  simp only [perturbationPullback_apply, heightReflection_apply] at h hd ⊢
  simpa [hd, heightChart_apply, heightReflection_apply, mul_comm] using h

/-! ### The end loops of a map of the plane -/

section EndLoop

variable {X : Type*} [TopologicalSpace X] {u : ℝ × ℝ → X}

omit [TopologicalSpace X] in
/-- The **end loops of a map of the plane**: the map `(s, t) ↦ u(φ(ε s + i t))` of the cylinder
read through the end lift `φ` of the plane, in the real coordinates `ℝ × ℝ` of `ℂ`. Its loop at
height `s` is the loop `t ↦ u(φ(ε s + i t))` along the circle of radius `exp (2π s)`. This is
the composite of `u` with the height chart `TauCeti.Floer.PSSPlane.heightChart` of the plane. -/
def endLoopMap (p : PSSPlane) (u : ℝ × ℝ → X) : ℝ × ℝ → X :=
  u ∘ p.heightChart

omit [TopologicalSpace X] in
/-- The end loops of a map of the plane are its composite with the height chart. -/
theorem endLoopMap_eq_comp_heightChart (p : PSSPlane) (u : ℝ × ℝ → X) :
    p.endLoopMap u = u ∘ p.heightChart :=
  (rfl)

omit [TopologicalSpace X] in
@[simp]
theorem endLoopMap_apply (p : PSSPlane) (u : ℝ × ℝ → X) (z : ℝ × ℝ) :
    p.endLoopMap u z =
      u (Complex.equivRealProdCLM (p.cylindricalEndLift (↑(p.endSign * z.1) + ↑z.2 * Complex.I))) :=
  congrArg u ((p.heightChart_apply z).trans (realChart_mk _ _ _))

omit [TopologicalSpace X] in
/-- The end loops of a constant map of the plane are constant. -/
@[simp]
theorem endLoopMap_const (p : PSSPlane) (y : X) : p.endLoopMap (fun _ ↦ y) = fun _ ↦ y :=
  (rfl)

/-- The end loops of a continuous family of maps of the plane are continuous jointly in the
member, the height and the angle. -/
theorem continuous_endLoopMap_family (p : PSSPlane) {Λ : Type*} [TopologicalSpace Λ]
    {u : Λ → ℝ × ℝ → X} (hu : Continuous fun q : Λ × ℝ × ℝ ↦ u q.1 q.2) :
    Continuous fun q : Λ × ℝ × ℝ ↦ p.endLoopMap (u q.1) q.2 :=
  hu.comp (continuous_fst.prodMk
    ((p.contDiff_heightChart (n := 0)).continuous.comp continuous_snd))

/-- The end loops of a continuous map of the plane are continuous jointly in the height and the
angle. -/
theorem continuous_endLoopMap (p : PSSPlane) (hu : Continuous u) :
    Continuous (p.endLoopMap u) :=
  (p.continuous_endLoopMap_family (u := fun _ : Unit ↦ u) (hu.comp continuous_snd)).comp
    (Continuous.prodMk_right ())

omit [TopologicalSpace X] in
/-- The end loops of a map of the plane have period one in the angle, so they are loops on
`[0, 1]`. -/
theorem periodic_endLoopMap (p : PSSPlane) (u : ℝ × ℝ → X) (s : ℝ) :
    Function.Periodic (fun t ↦ p.endLoopMap u (s, t)) 1 := fun t ↦ by
  simpa only [endLoopMap_eq_comp_heightChart, Function.comp_apply, heightChart_apply] using
    p.periodic_comp_realChart_cylindricalEndLift u (p.endSign * s) t

/-- **The end loops of a plane shrink to the image of the pole.** As the height `s` tends to
`-∞`, the circles `φ(ε s + i t)` of the end lift shrink to `0`, so for a map `u` continuous at
`0` the end loops converge to `u(0)`, jointly with the angular coordinate. -/
theorem tendsto_endLoopMap_atBot (p : PSSPlane) (hu : ContinuousAt u 0) (l : Filter ℝ) :
    Tendsto (p.endLoopMap u) (atBot ×ˢ l) (𝓝 (u 0)) :=
  hu.tendsto.comp (p.tendsto_heightChart_atBot l)

/-- **The end loops of a continuous family of planes shrink to the images of the pole**, locally
uniformly in the member: for maps `u μ` of the plane, continuous jointly in the member and the
point at `(μ, 0)`, the end loops of `u ν` converge to `u μ (0)` as `ν → μ` and the height tends to
`-∞`. -/
theorem tendsto_endLoopMap_atBot_of_continuous (p : PSSPlane) {Λ : Type*} [TopologicalSpace Λ]
    {u : Λ → ℝ × ℝ → X} {μ : Λ} (hu : ContinuousAt (fun q : Λ × ℝ × ℝ ↦ u q.1 q.2) (μ, 0))
    (l : Filter ℝ) :
    Tendsto (fun q : Λ × ℝ × ℝ ↦ p.endLoopMap (u q.1) q.2) (𝓝 μ ×ˢ (atBot ×ˢ l))
      (𝓝 (u μ 0)) :=
  hu.tendsto.comp (tendsto_fst.prodMk_nhds ((p.tendsto_heightChart_atBot l).comp tendsto_snd))

end EndLoop

section Smooth

open scoped _root_.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}
  {u : ℝ × ℝ → M}

/-- The end loops of a `C^n` map of the plane into a manifold are `C^n` jointly in the height and
the angle. -/
theorem contMDiff_endLoopMap (p : PSSPlane) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n u) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I n (p.endLoopMap u) :=
  hu.comp p.contDiff_heightChart.contMDiff

end Smooth

end TauCeti.Floer.PSSPlane
