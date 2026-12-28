/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Manifold.Multivector.Bivector
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
public import TauCeti.Geometry.Manifold.Multivector.Splitting.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Multivector.Splitting.Step

/-!
# Examples of splitting charts

The two extreme cases of a splitting chart `(p, q, y)` of a bivector field, and a bivector field on
the plane whose rank is not constant.

* The zero bivector field has no canonical pairs: a splitting chart of it on a nonempty domain has
  an empty family `(p, q)`.
* On the symplectic plane there are no transverse coordinates: the global coordinates `(x, p)` are a
  splitting chart of `∂_x ∧ ∂_p` (`TauCeti.MultivectorField.isSplittingChart_planeCoordEquiv`).
* The bivector field `x ∂_x ∧ ∂_p` on the plane, which vanishes on the line `x = 0`, is
  `∂_p ∧ ∂_q` in suitable coordinates near every point off that line.
-/

public section

noncomputable section

open Manifold
open scoped ContDiff

namespace TauCeti.MultivectorField

/-! ### The zero bivector field -/

example {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) F (((ι → ℝ) × (ι → ℝ)) × F) ∞}
    {θ : MultivectorField 𝓘(ℝ, F) F 2} (h : IsSplittingChart 0 Φ θ) {x : F} (hx : x ∈ Φ.source) :
    IsEmpty ι := by
  by_contra hι
  rw [not_isEmpty_iff] at hι
  exact h.apply_ne_zero hx rfl

/-! ### The symplectic plane -/

/-- The coordinates `(x, p)` of the plane, as a pair of families indexed by `Unit`, with values in
the zero space as transverse coordinate. -/
def planeCoordEquiv : (ℝ × ℝ) ≃L[ℝ] ((Unit → ℝ) × (Unit → ℝ)) × (Fin 0 → ℝ) :=
  ((ContinuousLinearEquiv.funUnique Unit ℝ ℝ).symm.prodCongr
    (ContinuousLinearEquiv.funUnique Unit ℝ ℝ).symm).trans
      (ContinuousLinearEquiv.prodUnique ℝ _ (Fin 0 → ℝ)).symm

@[simp]
theorem planeCoordEquiv_apply (z : ℝ × ℝ) :
    planeCoordEquiv z = ((fun _ ↦ z.1, fun _ ↦ z.2), 0) := by
  ext i <;> first | rfl | exact i.elim0

/-- The coordinates `(x, p)` are a splitting chart of the bivector field `∂_x ∧ ∂_p` of the
symplectic plane, with one canonical pair and no transverse coordinates. -/
theorem isSplittingChart_planeCoordEquiv :
    IsSplittingChart planeBivector planeCoordEquiv.toPartialDiffeomorph 0 := by
  rw [isSplittingChart_iff]
  intro z _ α β
  let ℓ (γ : ((Unit → ℝ) × (Unit → ℝ)) × (Fin 0 → ℝ) →L[ℝ] ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
    γ.comp (planeCoordEquiv : ℝ × ℝ →L[ℝ] ((Unit → ℝ) × (Unit → ℝ)) × (Fin 0 → ℝ))
  have hℓ (γ : ((Unit → ℝ) × (Unit → ℝ)) × (Fin 0 → ℝ) →L[ℝ] ℝ) :
      γ.comp (mvfderiv 𝓘(ℝ, ℝ × ℝ) (planeCoordEquiv.toPartialDiffeomorph (n := ∞)) z) =
        mvfderiv 𝓘(ℝ, ℝ × ℝ) (.ofContDiff (ℓ γ) (ℓ γ).contDiff : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯) z := by
    rw [ContinuousLinearEquiv.coe_toPartialDiffeomorph, ContMDiffMap.coe_ofContDiff,
      mvfderiv_eq_fderiv, mvfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv,
      ContinuousLinearMap.fderiv]
    rfl
  rw [hℓ, hℓ, ← poissonBracket_apply, constWedge_poissonBracket_apply]
  have h1 : planeCoordEquiv (1, 0) = ((Pi.single () 1, 0), 0) :=
    Prod.ext (by ext i <;> simp) (Subsingleton.elim _ _)
  have h2 : planeCoordEquiv (0, 1) = ((0, Pi.single () 1), 0) :=
    Prod.ext (by ext i <;> simp) (Subsingleton.elim _ _)
  simp only [ℓ, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, h1, h2]
  simp
  ring

/-! ### A bivector field vanishing on a line -/

example {z : ℝ × ℝ} (hz : z.1 ≠ 0) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ((Unit → ℝ) × (Unit → ℝ)) × (Fin 0 → ℝ))
      (ℝ × ℝ) (((Unit → ℝ) × (Unit → ℝ)) × (Fin 0 → ℝ)) ∞,
      z ∈ Φ.source ∧ Φ z = 0 ∧ IsSplittingChart (planeX • planeBivector) Φ 0 := by
  refine exists_isSplittingChart_zero_of_finrank_eq_two BoundarylessManifold.isInteriorPoint ?_
    (by simp)
  intro h0
  -- At `z` the bracket of `x` and `p` is the first coordinate of `z`.
  have h : (planeX • planeBivector).poissonBracket planeX planeP z = z.1 := by
    rw [smul_poissonBracket, ContMDiffMap.coe_mul, Pi.mul_apply, constWedge_poissonBracket_apply]
    simp
  rw [poissonBracket_apply, h0] at h
  exact hz h.symm

end TauCeti.MultivectorField
