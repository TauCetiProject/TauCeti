/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Cotangent
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.ModelSpace
public import TauCeti.Geometry.Symplectic.Cotangent.InnerProduct

/-!
# Cotangent lifts of linear isomorphisms in global coordinates

A continuous linear equivalence `g : V ≃L[ℝ] W` of real normed spaces is a diffeomorphism
(`ContinuousLinearEquiv.toDiffeomorph`), so it has a cotangent lift `T*V → T*W`
(`Diffeomorph.cotangent`), `(x, p) ↦ (g x, p ∘ (dg_x)⁻¹)`. The cotangent bundle of a normed space
has the global coordinates `T*V ≃ V × V*` (`TauCeti.CotangentBundle.modelSpaceDiffeomorph`), and
in these coordinates the cotangent lift is the linear map

`(q, p) ↦ (g q, p ∘ g⁻¹)`

(`ContinuousLinearEquiv.cotangent`), since the differential of `g⁻¹` is `g⁻¹` at every point
(`ContinuousLinearEquiv.modelSpaceDiffeomorph_cotangent_toDiffeomorph`). As diffeomorphisms,
the cotangent lift of `g` is the linear cotangent lift conjugated by the global coordinates
(`ContinuousLinearEquiv.toDiffeomorph_cotangent`). So the linear results on the model
`V × V*`, such as the invariance of the Liouville form and of the canonical symplectic form under
`ContinuousLinearEquiv.cotangent`, are the coordinate form of the corresponding results on the
cotangent bundle.

Two families of linear isomorphisms have explicit lifts.

* **Dilations.** Multiplication by a unit `u` of `ℝ` lifts to `(q, p) ↦ (u q, u⁻¹ p)`
  (`ContinuousLinearEquiv.cotangent_smulLeft`,
  `ContinuousLinearEquiv.modelSpaceDiffeomorph_cotangent_toDiffeomorph_smulLeft`): covectors are
  rescaled by the inverse factor, so that the pairing `p(v)` of a covector with a tangent vector
  is preserved. On the line, in the coordinates `T*ℝ ≃ ℝ × ℝ`, `(q, p) ↦ (q, p 1)`
  (`TauCeti.CotangentBundle.lineDiffeomorph`), the lift of `x ↦ u x` is `(q, a) ↦ (u q, a / u)`
  (`ContinuousLinearEquiv.lineDiffeomorph_cotangent_toDiffeomorph_smulLeft`).
* **Isometries.** For finite-dimensional inner product spaces, identify the covector `p` with the
  vector `y` such that `p = ⟪y, ·⟫` (`TauCeti.cotangentInnerEquiv`). A linear isometry
  equivalence `R` then lifts to `(x, y) ↦ (R x, R y)`
  (`LinearIsometryEquiv.cotangent_cotangentInnerEquiv`,
  `LinearIsometryEquiv.cotangentInnerEquiv_symm_modelSpaceDiffeomorph_cotangent`): the lift of a
  rotation rotates position and momentum together.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 2.3 (cotangent lifts and their coordinate form).
-/

public section

noncomputable section

open Bundle TauCeti TauCeti.CotangentBundle
open scoped Manifold InnerProductSpace

namespace ContinuousLinearEquiv

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- **The cotangent lift of a linear isomorphism in global coordinates.** In the coordinates
`T*V ≃ V × V*` and `T*W ≃ W × W*`, the cotangent lift of a continuous linear equivalence
`g : V ≃L[ℝ] W` is the linear cotangent lift `(q, p) ↦ (g q, p ∘ g⁻¹)`. -/
theorem modelSpaceDiffeomorph_cotangent_toDiffeomorph (g : V ≃L[ℝ] W)
    (z : CotangentBundle 𝓘(ℝ, V) V) :
    modelSpaceDiffeomorph W (g.toDiffeomorph.cotangent z) =
      g.cotangent (modelSpaceDiffeomorph V z) := by
  refine Prod.ext ?_ (ContinuousLinearMap.ext fun w ↦ ?_)
  · rw [cotangent_apply_fst, fst_modelSpaceDiffeomorph, fst_modelSpaceDiffeomorph,
      Diffeomorph.proj_cotangent, coe_toDiffeomorph]
  · have hd : mfderiv 𝓘(ℝ, W) 𝓘(ℝ, V) g.toDiffeomorph.symm (g z.proj) w = g.symm w := by
      rw [← symm_toDiffeomorph, coe_toDiffeomorph, mfderiv_eq_fderiv, g.symm.fderiv]
      -- `g.symm` conjugated by the identifications `NormedSpace.fromTangentSpace` of the tangent
      -- spaces of the model spaces with the spaces themselves, which are identities.
      rfl
    rw [cotangent_apply_snd_apply, snd_modelSpaceDiffeomorph, snd_modelSpaceDiffeomorph]
    exact (Diffeomorph.cotangent_snd_apply _ z w).trans (congrArg z.snd hd)

/-- **The cotangent lift of a linear isomorphism is linear.** The cotangent lift of a continuous
linear equivalence `g : V ≃L[ℝ] W` is the linear cotangent lift `(q, p) ↦ (g q, p ∘ g⁻¹)`,
conjugated by the global coordinates `T*V ≃ V × V*` and `T*W ≃ W × W*`. -/
theorem toDiffeomorph_cotangent (g : V ≃L[ℝ] W) :
    g.toDiffeomorph.cotangent = (modelSpaceDiffeomorph V).trans
      (g.cotangent.toDiffeomorph.trans (modelSpaceDiffeomorph W).symm) :=
  Diffeomorph.ext fun z ↦ by
    rw [Diffeomorph.coe_trans, Diffeomorph.coe_trans, Function.comp_apply, Function.comp_apply,
      coe_toDiffeomorph, ← modelSpaceDiffeomorph_cotangent_toDiffeomorph,
      Diffeomorph.symm_apply_apply]

/-- **The linear cotangent lift of a dilation.** The linear cotangent lift of the dilation
`x ↦ u x` by a unit `u` of `ℝ` is `(q, p) ↦ (u q, u⁻¹ p)`: covectors are rescaled by the inverse
factor, so that the pairing `p(v)` of a covector with a vector is preserved. -/
theorem cotangent_smulLeft (u : ℝˣ) (x : V × StrongDual ℝ V) :
    (smulLeft u : V ≃L[ℝ] V).cotangent x = (u • x.1, u⁻¹ • x.2) := by
  refine Prod.ext ((cotangent_apply_fst _ x).trans (smulLeft_apply_apply u x.1))
    (ContinuousLinearMap.ext fun w ↦ ?_)
  have hs : (smulLeft u : V ≃L[ℝ] V).symm w = u⁻¹ • w := by
    rw [symm_apply_eq, smulLeft_apply_apply, smul_inv_smul]
  rw [cotangent_apply_snd_apply, hs, Units.smul_def]
  -- The action of the unit `u⁻¹` on covectors is that of the real number `↑u⁻¹`.
  exact _root_.map_smul x.2 ((u⁻¹ : ℝˣ) : ℝ) w

/-- **The cotangent lift of a dilation.** In the coordinates `T*V ≃ V × V*`, the cotangent lift of
the dilation `x ↦ u x` by a unit `u` of `ℝ` is `(q, p) ↦ (u q, u⁻¹ p)`. -/
theorem modelSpaceDiffeomorph_cotangent_toDiffeomorph_smulLeft (u : ℝˣ)
    (z : CotangentBundle 𝓘(ℝ, V) V) :
    modelSpaceDiffeomorph V ((smulLeft u : V ≃L[ℝ] V).toDiffeomorph.cotangent z) =
      (u • (modelSpaceDiffeomorph V z).1, u⁻¹ • (modelSpaceDiffeomorph V z).2) := by
  rw [modelSpaceDiffeomorph_cotangent_toDiffeomorph, cotangent_smulLeft]

/-- **The cotangent lift of a dilation of the line.** In the coordinates `T*ℝ ≃ ℝ × ℝ`,
`(q, p) ↦ (q, p 1)`, the cotangent lift of `x ↦ u x` for a unit `u` of `ℝ` is
`(q, a) ↦ (u q, a / u)`. -/
theorem lineDiffeomorph_cotangent_toDiffeomorph_smulLeft (u : ℝˣ)
    (z : CotangentBundle 𝓘(ℝ) ℝ) :
    lineDiffeomorph ℝ ((smulLeft u : ℝ ≃L[ℝ] ℝ).toDiffeomorph.cotangent z) =
      (u * (lineDiffeomorph ℝ z).1, (lineDiffeomorph ℝ z).2 / u) := by
  have h := modelSpaceDiffeomorph_cotangent_toDiffeomorph_smulLeft u z
  have h₁ : ((smulLeft u : ℝ ≃L[ℝ] ℝ).toDiffeomorph.cotangent z).proj = u * z.proj := by
    have h' := congrArg Prod.fst h
    rwa [fst_modelSpaceDiffeomorph, fst_modelSpaceDiffeomorph, Units.smul_def, smul_eq_mul] at h'
  have h₂ : ((smulLeft u : ℝ ≃L[ℝ] ℝ).toDiffeomorph.cotangent z).snd (1 : ℝ) =
      z.snd (1 : ℝ) / u := by
    have h' := congrArg (fun x : ℝ × (ℝ →L[ℝ] ℝ) ↦ x.2 1) h
    simp only [snd_modelSpaceDiffeomorph] at h'
    rw [div_eq_inv_mul, ← Units.val_inv_eq_inv_val]
    -- The action of the unit `u⁻¹` on covectors is that of the real number `↑u⁻¹`.
    exact h'.trans rfl
  rw [lineDiffeomorph_apply, lineDiffeomorph_apply]
  exact Prod.ext h₁ h₂

end ContinuousLinearEquiv

namespace LinearIsometryEquiv

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The linear cotangent lift of an isometry moves position and momentum together.** Identify
a covector `p` with the vector `y` such that `p = ⟪y, ·⟫` (`TauCeti.cotangentInnerEquiv`). Then the
linear cotangent lift `(q, p) ↦ (R q, p ∘ R⁻¹)` of a linear isometry equivalence `R` is
`(x, y) ↦ (R x, R y)`. -/
theorem cotangent_cotangentInnerEquiv (R : V ≃ₗᵢ[ℝ] W) (z : V × V) :
    R.toContinuousLinearEquiv.cotangent (cotangentInnerEquiv z) =
      cotangentInnerEquiv (Prod.map R R z) := by
  refine Prod.ext (by simp) (ContinuousLinearMap.ext fun w ↦ ?_)
  rw [ContinuousLinearEquiv.cotangent_apply_snd_apply, cotangentInnerEquiv_apply_snd_apply,
    cotangentInnerEquiv_apply_snd_apply, Prod.map_snd, ← R.inner_map_map]
  exact congrArg _ (R.toContinuousLinearEquiv.apply_symm_apply w)

/-- **The cotangent lift of an isometry rotates position and momentum together.** Read the
cotangent bundles of finite-dimensional inner product spaces in the coordinates `(x, y)`, with the
covector `p = ⟪y, ·⟫` at `x` (`TauCeti.CotangentBundle.modelSpaceDiffeomorph` followed by the
inverse of `TauCeti.cotangentInnerEquiv`). Then the cotangent lift of a linear isometry
equivalence `R` is `(x, y) ↦ (R x, R y)`. For a rotation of the plane, it is the same rotation of
both factors. -/
theorem cotangentInnerEquiv_symm_modelSpaceDiffeomorph_cotangent (R : V ≃ₗᵢ[ℝ] W)
    (z : CotangentBundle 𝓘(ℝ, V) V) :
    cotangentInnerEquiv.symm
        (modelSpaceDiffeomorph W (R.toContinuousLinearEquiv.toDiffeomorph.cotangent z)) =
      Prod.map R R (cotangentInnerEquiv.symm (modelSpaceDiffeomorph V z)) := by
  rw [ContinuousLinearEquiv.modelSpaceDiffeomorph_cotangent_toDiffeomorph,
    ContinuousLinearEquiv.symm_apply_eq, ← cotangent_cotangentInnerEquiv,
    ContinuousLinearEquiv.apply_symm_apply]

end LinearIsometryEquiv
