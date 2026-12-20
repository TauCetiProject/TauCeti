/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Interval
public import TauCeti.Geometry.Manifold.Instances.Icc.Product
public import TauCeti.Geometry.Manifold.Diffeomorph.Prod

/-!
# The product collar of a cylinder

For a boundaryless manifold `Y` of dimension `n`, the cylinder `Y × [0, 1]` with its half-space
atlas `ModelWithCorners.prodIccBandChartedSpace` is a manifold with boundary, whose boundary is
the two faces `Y × {0}` and `Y × {1}`. This file builds its *product collar*
`TauCeti.SmoothCollar.prodUnitInterval`, the smooth collar

`((y, 0), t) ↦ (y, t / 2)`, `((y, 1), t) ↦ (y, 1 - t / 2)`, for `t ∈ [0, 1)`,

which is the identity of `Y` times the interval collar `TauCeti.SmoothCollar.unitInterval` of
`[0, 1]`. Its image is the cylinder without its middle slice `Y × {1/2}`
(`TauCeti.SmoothCollar.range_prodUnitInterval`).

This is the collar in whose coordinates a cobordism in `Y × [0, 1]` is asked to be a product near
the two faces, and along which two cylinders are glued when they are stacked.
-/

public section

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothCollar

open _root_.TauCeti.EuclideanHalfSpace

attribute [local instance] intervalBoundaryChartedSpace

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) [J.Boundaryless] [FiniteDimensional ℝ E]
  (Y : Type*) [TopologicalSpace Y] [ChartedSpace H Y] {n : ℕ} (hn : Module.finrank ℝ E = n)
  (k : ℕ∞ω)

local notation "BI" => ModelWithCorners.boundary (I := 𝓡∂ (0 + 1)) (Icc (0 : ℝ) 1)
local notation "D" => normalIioOpens 1

/-- The underlying map of the product collar: the identity of `Y` times the interval collar,
`((y, z), t) ↦ (y, c(z, t))` for an endpoint `z` of `[0, 1]`. -/
private def prodUnitIntervalFun :
    letI := J.prodIccBandChartedSpace Y hn 0 1
    ↥((𝓡∂ (n + 1)).boundary (Y × Icc (0 : ℝ) 1)) × D → Y × Icc (0 : ℝ) 1 :=
  letI := J.prodIccBandChartedSpace Y hn 0 1
  fun p ↦ ((J.prodIccBandBoundaryDiffeomorphProd Y hn 0 1 (k := k) p.1).1,
    unitInterval k ((J.prodIccBandBoundaryDiffeomorphProd Y hn 0 1 (k := k) p.1).2, p.2))

/-- The product collar is the composite of the diffeomorphism `∂(Y × [0, 1]) ≅ Y × ∂[0, 1]`, the
reassociation of the product, the product of the identity with the interval collar, and the
identity diffeomorphism from the product atlas to the half-space atlas. -/
private theorem prodUnitIntervalFun_eq_comp :
    letI := J.prodIccBandChartedSpace Y hn 0 1
    prodUnitIntervalFun J Y hn k =
      (J.prodIccBandDiffeomorph Y hn 0 1 (k := k)).symm ∘
        Prod.map (Diffeomorph.refl J Y k) (unitInterval k) ∘
          Diffeomorph.prodAssocOfModels J (𝓡 0) (𝓡∂ 1) Y BI D k ∘
            (J.prodIccBandBoundaryDiffeomorphProd Y hn 0 1 (k := k)).prodCongr
              (Diffeomorph.refl (𝓡∂ 1) D k) := by
  let := J.prodIccBandChartedSpace Y hn 0 1
  funext p
  simp [prodUnitIntervalFun]

/-- The **product collar** of the cylinder `Y × [0, 1]`, in its half-space atlas: the identity of
`Y` times the interval collar of `[0, 1]`, that is `((y, 0), t) ↦ (y, t / 2)` on the lower face
and `((y, 1), t) ↦ (y, 1 - t / 2)` on the upper face, for `t ∈ [0, 1)`. -/
def prodUnitInterval :
    letI := J.prodIccBandChartedSpace Y hn 0 1
    SmoothCollar n k (Y × Icc (0 : ℝ) 1) :=
  letI := J.prodIccBandChartedSpace Y hn 0 1
  { toFun := prodUnitIntervalFun J Y hn k
    isLocalDiffeomorph' := by
      rw [prodUnitIntervalFun_eq_comp]
      exact fun p ↦ IsLocalDiffeomorphAt.comp
        (hf := IsLocalDiffeomorphAt.comp
          (hf := ((J.prodIccBandBoundaryDiffeomorphProd Y hn 0 1 (k := k)).prodCongr
            (Diffeomorph.refl (𝓡∂ 1) D k)).isLocalDiffeomorph p)
          (hg := (Diffeomorph.prodAssocOfModels J (𝓡 0) (𝓡∂ 1) Y BI D k).isLocalDiffeomorph _))
        (hg := IsLocalDiffeomorphAt.comp
          (hf := (Diffeomorph.refl J Y k).isLocalDiffeomorph.prodMap
            (unitInterval k).isLocalDiffeomorph _)
          (hg := (J.prodIccBandDiffeomorph Y hn 0 1 (k := k)).symm.isLocalDiffeomorph _))
    injective' := by
      rw [prodUnitIntervalFun_eq_comp]
      exact (J.prodIccBandDiffeomorph Y hn 0 1 (k := k)).symm.injective.comp
        ((injective_id.prodMap (unitInterval k).injective).comp
          ((Diffeomorph.prodAssocOfModels J (𝓡 0) (𝓡∂ 1) Y BI D k).injective.comp
            ((J.prodIccBandBoundaryDiffeomorphProd Y hn 0 1 (k := k)).prodCongr
              (Diffeomorph.refl (𝓡∂ 1) D k)).injective))
    apply_zero' := fun q ↦ Prod.ext (by simp [prodUnitIntervalFun])
      (Subtype.ext (by simp [prodUnitIntervalFun])) }

/-- The product collar in terms of the diffeomorphism `∂(Y × [0, 1]) ≅ Y × ∂[0, 1]`
(`ModelWithCorners.prodIccBandBoundaryDiffeomorphProd`) and the interval collar. -/
theorem prodUnitInterval_apply_eq :
    letI := J.prodIccBandChartedSpace Y hn 0 1
    ∀ p : ↥((𝓡∂ (n + 1)).boundary (Y × Icc (0 : ℝ) 1)) × D,
      prodUnitInterval J Y hn k p =
        ((J.prodIccBandBoundaryDiffeomorphProd Y hn 0 1 (k := k) p.1).1,
          unitInterval k ((J.prodIccBandBoundaryDiffeomorphProd Y hn 0 1 (k := k) p.1).2, p.2)) :=
  fun _ ↦ (rfl)

/-- The product collar does not move the `Y` coordinate. -/
@[simp]
theorem fst_prodUnitInterval_apply :
    letI := J.prodIccBandChartedSpace Y hn 0 1
    ∀ p : ↥((𝓡∂ (n + 1)).boundary (Y × Icc (0 : ℝ) 1)) × D,
      (prodUnitInterval J Y hn k p).1 = (p.1 : Y × Icc (0 : ℝ) 1).1 := by
  intro p
  simp [prodUnitInterval_apply_eq]

/-- The interval coordinate of the product collar is the interval collar
`(z, t) ↦ z + (1 - 2 z) t / 2` of the endpoint `z` of the face: `t / 2` on the lower face and
`1 - t / 2` on the upper face. -/
@[simp]
theorem coe_snd_prodUnitInterval_apply :
    letI := J.prodIccBandChartedSpace Y hn 0 1
    ∀ p : ↥((𝓡∂ (n + 1)).boundary (Y × Icc (0 : ℝ) 1)) × D,
      ((prodUnitInterval J Y hn k p).2 : ℝ) = ((p.1 : Y × Icc (0 : ℝ) 1).2 : ℝ) +
        (1 - 2 * ((p.1 : Y × Icc (0 : ℝ) 1).2 : ℝ)) * ((p.2 : EuclideanHalfSpace 1).val 0 / 2) := by
  intro p
  simp [prodUnitInterval_apply_eq, coe_unitInterval_apply]

/-- The image of the product collar of `Y × [0, 1]` is the cylinder without its middle slice
`Y × {1/2}`. -/
theorem range_prodUnitInterval :
    letI := J.prodIccBandChartedSpace Y hn 0 1
    range (prodUnitInterval J Y hn k) = {p : Y × Icc (0 : ℝ) 1 | (p.2 : ℝ) ≠ 1 / 2} := by
  let := J.prodIccBandChartedSpace Y hn 0 1
  let Ψ := J.prodIccBandBoundaryDiffeomorphProd Y hn 0 1 (k := k)
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    have h : (prodUnitInterval J Y hn k p).2 ∈ range (unitInterval k) :=
      ⟨_, (congrArg Prod.snd (prodUnitInterval_apply_eq J Y hn k p)).symm⟩
    rwa [range_unitInterval] at h
  · intro hx
    have hz : x.2 ∈ range (unitInterval k) := by
      rw [range_unitInterval]
      exact hx
    obtain ⟨⟨z, t⟩, hzt⟩ := hz
    refine ⟨(Ψ.symm (x.1, z), t), ?_⟩
    rw [prodUnitInterval_apply_eq, Ψ.apply_symm_apply, hzt]

end TauCeti.SmoothCollar
