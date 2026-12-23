/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Reduction
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Density of the complex points over a valuation ring

Let `O` be a valuation ring with fraction field `ℂ` and `A` a smooth, universally closed monoid
scheme over `Spec O`. Every `O`-point of `A` gives a `ℂ`-point, and the points of `A` at which
these `ℂ`-points lie are dense (`TauCeti.GroupScheme.dense_range_specMap_comp_left`).

The generic fibre `A ×_O ℂ` is locally of finite type over `ℂ`, so its closed points are dense
and are `ℂ`-points; its image is dense in `A`, since `A → Spec O` is open and the generic point
of `Spec O` is dense; and each `ℂ`-point of `A` over `O` extends to an `O`-point by the valuative
criterion (`TauCeti.GroupScheme.restrictIntegralPointsHom_surjective`).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace TauCeti.GroupScheme

/-- **Density of the complex points over a valuation ring.** Let `O` be a valuation ring with
fraction field `ℂ` and `A` a smooth, universally closed monoid scheme over `O`. Then the points of
`A` at which the `ℂ`-points of its `O`-points lie are dense. -/
theorem dense_range_specMap_comp_left {O : Type} [CommRing O] [IsDomain O] [ValuationRing O]
    [Algebra O ℂ] [IsFractionRing O ℂ] (A : Over (Spec (.of O))) [MonObj A] [Smooth A.hom]
    [UniversallyClosed A.hom] :
    Dense (Set.range fun P : 𝟙_ (Over (Spec (.of O))) ⟶ A ↦
      (Spec.map (CommRingCat.ofHom (algebraMap O ℂ)) ≫ P.left) (IsLocalRing.closedPoint ℂ)) := by
  set ψ := Spec.map (CommRingCat.ofHom (algebraMap O ℂ))
  -- `O → ℂ` is injective, so the generic point, the image of `Spec ℂ`, is dense in `Spec O`
  have hψ : Dense (Set.range ψ) :=
    (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (f := algebraMap O ℂ)).2 (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (IsFractionRing.injective O ℂ)]
      exact bot_le)
  -- `A → Spec O` is flat of finite presentation, hence open: the generic fibre is dense in `A`
  have hfst : Dense (Set.range (Limits.pullback.fst A.hom ψ)) := by
    rw [Scheme.Pullback.range_fst]
    exact hψ.preimage A.hom.isOpenMap
  have : JacobsonSpace ↥(Limits.pullback A.hom ψ) :=
    LocallyOfFiniteType.jacobsonSpace (Limits.pullback.snd A.hom ψ)
  have hcl : Dense (Limits.pullback.fst A.hom ψ '' closedPoints ↥(Limits.pullback A.hom ψ)) :=
    DenseRange.dense_image (f := Limits.pullback.fst A.hom ψ) hfst
      (Limits.pullback.fst A.hom ψ).continuous (dense_iff_closure_eq.2 closure_closedPoints)
  refine hcl.mono ?_
  rintro _ ⟨p, hp, rfl⟩
  -- a closed point of the generic fibre is a `ℂ`-point, which extends to an `O`-point
  let q := pointOfClosedPoint (Limits.pullback.snd A.hom ψ) p hp
  have hq : (q ≫ Limits.pullback.fst A.hom ψ) ≫ A.hom = (Over.mk ψ).hom := by
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc,
      show q ≫ Limits.pullback.snd A.hom ψ = 𝟙 _ from pointOfClosedPoint_comp _ _ _,
      Category.id_comp]
    rfl
  obtain ⟨P, hP⟩ := restrictIntegralPointsHom_surjective A ℂ
    (Over.homMk (q ≫ Limits.pullback.fst A.hom ψ) hq)
  refine ⟨P, ?_⟩
  have h := congrArg Over.Hom.left hP
  simp only [restrictIntegralPointsHom_apply_left, Over.homMk_left] at h
  beta_reduce
  rw [show ψ ≫ P.left = q ≫ Limits.pullback.fst A.hom ψ from h]
  exact congrArg (fun y ↦ Limits.pullback.fst A.hom ψ y) (pointOfClosedPoint_apply _ _ _ _)

end TauCeti.GroupScheme
