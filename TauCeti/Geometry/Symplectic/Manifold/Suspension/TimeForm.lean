/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import TauCeti.Geometry.Manifold.DifferentialForm.MappingTorus
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.AlmostComplex

/-!
# The circle and time forms of a symplectic suspension

Let `φ` be a diffeomorphism of a locally compact Hausdorff smooth manifold `M`, let
`Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))` be its smooth mapping torus and let
`X_φ = (ℝ / ℤ)_s × Y_φ`. The manifold `X_φ` carries two closed one-forms:

* the circle form `ds`, the time form of the circle `ℝ / ℤ` pulled back along the first
  projection;
* the time form `dt`, the time form of the mapping torus
  (`TauCeti.SmoothMappingTorus.timeForm`) pulled back along the second projection.

In the coordinates `(s, t, x)` they send `a ∂_s + b ∂_t + v` to `a` and to `b`
(`TauCeti.SmoothMappingTorus.mpullback_fst_timeForm_apply_symm_tangentSpaceProdEquiv`,
`TauCeti.SmoothMappingTorus.mpullback_snd_timeForm_apply_symm_tangentSpaceProdEquiv`), so they
are linearly independent as soon as `M` is nonempty
(`TauCeti.SmoothMappingTorus.linearIndependent_mpullback_fst_timeForm_mpullback_snd_timeForm`).
These facts do not involve an almost complex structure and live with the suspension form.

Let `J` be a block almost complex structure on `X_φ`
(`TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure`), which in these coordinates acts
by `J(a ∂_s + b ∂_t + v) = -b ∂_s + a ∂_t + K v` for a vertical family `K`. The almost complex
structure on one-forms dual to `J` is `J₁ a = -a ∘ J`
(`TauCeti.SmoothAlmostComplexStructure.covectorComplexStructure`). Since `J` exchanges `∂_s` and
`∂_t` up to sign and preserves the vertical directions, on which both forms vanish, `J₁`
exchanges the two forms: `J₁ ds = dt` and `J₁ dt = -ds`. So `(ds, dt)` is the complex frame
`(ds, J₁ ds)` of the complex line spanned by `ds`, for every block structure `J`.

Taubes's complex orientation of the deformation operator `δ_ω = (δ₀ - J′ δ₀ J₁) / 2` orients its
kernel by such complex frames `(a₀, J₁ a₀, …)`
(`TauCeti.SeibergWitten.`
`isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul`). When the
circle and time forms lie in that kernel, the results here identify `(ds, dt)`, with `ds` first,
as a complex frame of the plane they span: this is the `H¹` frame `(ds, dt)` of the comparison
of the canonical homology orientation of `S¹ × Y_φ` with its product orientation.

## Main results

* `TauCeti.SmoothMappingTorus.`
  `covectorComplexStructure_suspensionAlmostComplexStructure_mpullback_fst_timeForm`:
  `J₁ ds = dt`.
* `TauCeti.SmoothMappingTorus.`
  `covectorComplexStructure_suspensionAlmostComplexStructure_mpullback_snd_timeForm`:
  `J₁ dt = -ds`.
* `TauCeti.SmoothMappingTorus.`
  `complexRealFrame_covectorComplexStructure_suspensionAlmostComplexStructure`: the complex frame
  of `ds` is `(ds, dt)`.

## References

* C. H. Taubes, *GR = SW: Counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609: the complex-linear deformation operator and the canonical homology orientation.
* Michael Hutchings and Michael Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (the symplectic suspension and its block almost
  complex structures).
-/

public section

open Bundle Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] (φ : M ≃ₘ⟮I, I⟯ M)

/-! ### `J₁ ds = dt` -/

variable [FiniteDimensional ℝ E]
  {K : ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2)}
  (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      p.2 (K p).toLinearMap.toContinuousLinearMap))
  (hs : ∀ p : (ℝ × ℝ) × M, K (p.1 + (1, 0), p.2) = K p)
  (ht : ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
    mfderiv I I φ.symm p.2 (K p v) = K (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v))

/-- `J₁ ds = dt` on the vector `a ∂_s + b ∂_t + v` at `([s], [t, x])`: both sides are `b`. -/
private theorem covectorComplexStructure_mpullback_fst_timeForm_apply_mk (s t : ℝ) (x : M) (a b : ℝ)
    (v : TangentSpace I x) :
    ((suspensionAlmostComplexStructure φ hK hs ht).covectorComplexStructure
        (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))).val
        ((s : UnitAddCircle), mk φ t x)
        ![(Manifold.tangentSpaceProdEquiv _).symm
          (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
            ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)))] =
      (SmoothForm.mpullback (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) Prod.snd contMDiff_snd (timeForm φ)).val
        ((s : UnitAddCircle), mk φ t x)
        ![(Manifold.tangentSpaceProdEquiv _).symm
          (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
            ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)))] := by
  rw [SmoothAlmostComplexStructure.covectorComplexStructure_apply_vec,
    suspensionAlmostComplexStructure_mk, mpullback_fst_timeForm_apply_symm_tangentSpaceProdEquiv,
    mpullback_snd_timeForm_apply_symm_tangentSpaceProdEquiv, neg_neg]

/-- **`J₁ ds = dt`.** For a block almost complex structure `J` on `(ℝ / ℤ) × Y_φ`, the dual
structure `J₁ a = -a ∘ J` on one-forms sends the circle form `ds` to the time form `dt`. Indeed
`J` sends `a ∂_s + b ∂_t + v` to `-b ∂_s + a ∂_t + K v`, on which `-ds` takes the value `b`. -/
@[simp]
theorem covectorComplexStructure_suspensionAlmostComplexStructure_mpullback_fst_timeForm :
    (suspensionAlmostComplexStructure φ hK hs ht).covectorComplexStructure
        (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1)) =
      SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ) := by
  refine SmoothForm.degreeOneEquiv.injective
    (ContMDiffSection.ext fun y ↦ ContinuousLinearMap.ext fun V ↦ ?_)
  rw [SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec]
  -- Write the point as `([s], [t, x])` and the vector as `a ∂_s + b ∂_t + v`.
  obtain ⟨θ, y⟩ := y
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ y
  obtain ⟨a, b, v, rfl⟩ := exists_eq_symm_tangentSpaceProdEquiv (φ := φ) (s : UnitAddCircle) t x V
  exact covectorComplexStructure_mpullback_fst_timeForm_apply_mk φ hK hs ht s t x a b v

/-- **`J₁ dt = -ds`.** For a block almost complex structure `J` on `(ℝ / ℤ) × Y_φ`, the dual
structure on one-forms sends the time form `dt` to minus the circle form `ds`, since
`J₁ dt = J₁ (J₁ ds) = -ds`. -/
@[simp]
theorem covectorComplexStructure_suspensionAlmostComplexStructure_mpullback_snd_timeForm :
    (suspensionAlmostComplexStructure φ hK hs ht).covectorComplexStructure
        (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) =
      -SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1) := by
  rw [← covectorComplexStructure_suspensionAlmostComplexStructure_mpullback_fst_timeForm φ hK hs ht,
    AlmostComplexStructure.apply_apply]

/-- **The complex frame of the circle form.** For a block almost complex structure `J` on
`(ℝ / ℤ) × Y_φ`, the frame `(ds, J₁ ds)` of the complex line spanned by the circle form is
`(ds, dt)`. -/
theorem complexRealFrame_covectorComplexStructure_suspensionAlmostComplexStructure :
    (suspensionAlmostComplexStructure φ hK hs ht).covectorComplexStructure.complexRealFrame
        ![SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1)] =
      ![SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1),
        SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)] := by
  funext k
  fin_cases k
  · exact AlmostComplexStructure.complexRealFrame_apply_two_mul _ _ (0 : Fin 1)
  · exact (AlmostComplexStructure.complexRealFrame_apply_two_mul_add_one _ _ (0 : Fin 1)).trans
      (covectorComplexStructure_suspensionAlmostComplexStructure_mpullback_fst_timeForm φ hK hs ht)

end TauCeti.SmoothMappingTorus
