/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.StableHamiltonian
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-!
# The stable Hamiltonian structure `(ds, τ)` on `ℝ × M`

On `ℝ × M`, with real coordinate `s`, the pair `(ds, τ)` of the coordinate one-form and a closed
two-form `τ` on `M`, both pulled back along the projections, is a stable Hamiltonian structure
exactly when `τ` is nondegenerate at every point
(`TauCeti.SmoothForm.isStableHamiltonian_mpullback_fst_realLineCoordForm_iff`). This is the
closed-`λ` (Levi-flat) case: `ds` is closed, so the stability condition is empty. Its
characteristic vector field is `∂ₛ`
(`TauCeti.SmoothForm.characteristicVectorField_mpullback_fst_realLineCoordForm`).

Pointwise, the tangent space of `ℝ × M` is `ℝ × T_x M`, the covector `ds` is the first projection
and the pullback of `τ` is `τ` read on the second components, so these statements are the
manifold forms of `Module.Dual.isContact_fst_compl₁₂_snd_iff` and
`Module.Dual.reebVector_fst_compl₁₂_snd`.

This is the end datum of the cylinder `ℝ × (ℝ × Σ)` in cylindrical Heegaard Floer homology, where
`M = Σ` is a surface and `τ` an area form; see `TauCeti.Geometry.Contact.Symplectization.ProductEnd`
for the comparison with Lipshitz's conventions.

## Main declarations

* `TauCeti.SmoothForm.isContact_mpullback_fst_realLineCoordForm_iff`: `ds` is contact for `τ` at
  `(s, x)` exactly when `τ` is nondegenerate at `x`.
* `TauCeti.SmoothForm.isStableHamiltonian_mpullback_fst_realLineCoordForm_iff`: `(ds, τ)` is a
  stable Hamiltonian structure on `ℝ × M` exactly when `τ` is nondegenerate.
* `TauCeti.SmoothForm.characteristicVectorField_mpullback_fst_realLineCoordForm`: its
  characteristic vector field is `∂ₛ`.

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in
  symplectic field theory*, Geom. Topol. 7 (2003), 799–888, arXiv:math/0308183, §2.1
  (stable Hamiltonian structures).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The product end is contact at a point exactly where `τ` is nondegenerate.** At a point
`(s, x)` of `ℝ × M`, the coordinate one-form `ds` is contact for the pullback of a two-form `τ`
along the projection to `M` exactly when `τ` is nondegenerate at `x`. -/
theorem isContact_mpullback_fst_realLineCoordForm_iff (τ : SmoothForm I M ℝ 2) (p : ℝ × M) :
    Module.Dual.IsContact
        (degreeOneEquiv (mpullback Prod.fst contMDiff_fst realLineCoordForm :
          SmoothForm (𝓘(ℝ).prod I) (ℝ × M) ℝ 1) p :
          TangentSpace (𝓘(ℝ).prod I) p →ₗ[ℝ] ℝ)
        ((mpullback Prod.snd contMDiff_snd τ).bilinFormAt p) ↔
      (τ.bilinFormAt p.2).Nondegenerate := by
  -- Read through `T(ℝ × M) ≅ ℝ × TM`, `ds` is the first projection and the pullback of `τ` is `τ`
  -- on the second components.
  let L : TangentSpace (𝓘(ℝ).prod I) p ≃ₗ[ℝ] ℝ × TangentSpace I p.2 :=
    (Manifold.tangentSpaceProdEquiv p).toLinearEquiv.trans
      ((NormedSpace.fromTangentSpace p.1).toLinearEquiv.prodCongr (LinearEquiv.refl ℝ _))
  have ha : (degreeOneEquiv (mpullback Prod.fst contMDiff_fst realLineCoordForm :
      SmoothForm (𝓘(ℝ).prod I) (ℝ × M) ℝ 1) p : TangentSpace (𝓘(ℝ).prod I) p →ₗ[ℝ] ℝ) =
      LinearMap.fst ℝ ℝ (TangentSpace I p.2) ∘ₗ L.toLinearMap :=
    LinearMap.ext fun v ↦ by
      rw [degreeOneEquiv_coe_apply, mpullback_fst_realLineCoordForm_apply]
      simp only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        LinearEquiv.prodCongr_apply, LinearMap.fst_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
  have hB : (mpullback Prod.snd contMDiff_snd τ).bilinFormAt p =
      ((τ.bilinFormAt p.2).compl₁₂ (LinearMap.snd ℝ ℝ _) (LinearMap.snd ℝ ℝ _)).compl₁₂
        L.toLinearMap L.toLinearMap :=
    LinearMap.ext₂ fun v w ↦ by
      rw [bilinFormAt_apply, eval₂_mpullback_snd]
      simp only [L, LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        LinearEquiv.prodCongr_apply, LinearMap.snd_apply, LinearEquiv.refl_apply, bilinFormAt_apply,
        ContinuousLinearEquiv.coe_toLinearEquiv]
  rw [ha, hB, Module.Dual.isContact_comp_linearEquiv_compl₁₂_iff,
    Module.Dual.isContact_fst_compl₁₂_snd_iff]

/-- **The product end is a stable Hamiltonian structure.** For a closed two-form `τ` on `M`, the
coordinate one-form `ds` of `ℝ × M` and the pullback of `τ` along the projection to `M` form a
stable Hamiltonian structure exactly when `τ` is nondegenerate at every point. Since `ds` is
closed, this is the closed-`λ` (Levi-flat) case, in which the stability condition is empty. -/
theorem isStableHamiltonian_mpullback_fst_realLineCoordForm_iff {τ : SmoothForm I M ℝ 2}
    (hτ : τ.IsClosed) :
    (mpullback Prod.fst contMDiff_fst realLineCoordForm :
        SmoothForm (𝓘(ℝ).prod I) (ℝ × M) ℝ 1).IsStableHamiltonian
        (mpullback Prod.snd contMDiff_snd τ) ↔
      ∀ x, (τ.bilinFormAt x).Nondegenerate := by
  refine ⟨fun h x ↦ (isContact_mpullback_fst_realLineCoordForm_iff τ (0, x)).1 (h.isContact _),
    fun h ↦ ?_⟩
  exact isStableHamiltonian_of_isClosed (isClosed_realLineCoordForm.mpullback _ _)
    (hτ.mpullback _ _) fun p ↦ (isContact_mpullback_fst_realLineCoordForm_iff τ p).2 (h p.2)

/-- **The characteristic vector field of the product end is `∂ₛ`.** At a point `(s, x)` of
`ℝ × M` where `τ` is nondegenerate, the characteristic vector field of the coordinate one-form
`ds` and of the pullback of `τ` along the projection to `M` is the unit vector `∂ₛ` of the `ℝ`
factor. -/
theorem characteristicVectorField_mpullback_fst_realLineCoordForm [FiniteDimensional ℝ E]
    {τ : SmoothForm I M ℝ 2} {p : ℝ × M} (hτ : (τ.bilinFormAt p.2).Nondegenerate) :
    (mpullback Prod.fst contMDiff_fst realLineCoordForm :
        SmoothForm (𝓘(ℝ).prod I) (ℝ × M) ℝ 1).characteristicVectorField
        (mpullback Prod.snd contMDiff_snd τ) p =
      (Manifold.tangentSpaceProdEquiv p).symm ((NormedSpace.fromTangentSpace p.1).symm 1, 0) := by
  refine ((eq_characteristicVectorField_iff
    ((isContact_mpullback_fst_realLineCoordForm_iff τ p).2 hτ)).2 ⟨?_, fun w ↦ ?_⟩).symm
  · rw [mpullback_fst_realLineCoordForm_apply, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  · rw [mpullback_snd_apply]
    -- The first argument of `τ` is the `M`-component of `∂ₛ`, which is zero.
    exact (τ.val p.2).map_coord_zero 0
      (by simp only [Matrix.cons_val_zero, ContinuousLinearEquiv.apply_symm_apply])

end SmoothForm

end TauCeti
