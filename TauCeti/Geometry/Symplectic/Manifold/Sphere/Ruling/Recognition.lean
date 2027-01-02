/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Sphere.SplitFormClass
public import TauCeti.Geometry.Symplectic.Manifold.TransverseRulings
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Symplectic.Manifold.CurvePairing
import TauCeti.Geometry.Symplectic.Manifold.Rescale

/-!
# Recognizing `S² × S²` from two transverse rulings by pseudoholomorphic spheres

Let `Ω` be a closed two-form taming an almost complex structure `J` on a manifold `X`. Suppose that
`X` has two transverse rulings whose leaves are `J`-complex, one leaf of each being parametrized by
a pseudoholomorphic sphere, `u` and `v`. Then `(X, Ω)` is symplectomorphic to `S² × S²` with a split
form: for any two area forms `σ` and `τ` on the Riemann sphere with `∫ σ = ∫ u^* Ω` and
`∫ τ = ∫ v^* Ω` there is a diffeomorphism `G : S² × S² → X` with `G^* Ω = pr₁^* σ + pr₂^* τ`
(`TauCeti.IsTransverseRulingPair.exists_diffeomorph_mpullback_eq_prod`). For instance `X` is
`S² × S²` with the form `pr₁^*(a • ω_FS) + pr₂^*(b • ω_FS)`, where `a` and `b` are the areas of the
two seeds
(`TauCeti.IsTransverseRulingPair.exists_diffeomorph_mpullback_eq_prod_smul_fubiniStudyForm`).

The diffeomorphism `F : S² × S² → X` built by intersecting leaves
(`TauCeti.IsTransverseRulingPair.intersectionDiffeomorph`) restricts to `u` on the horizontal
sphere and to `v` on the vertical sphere through the point where the seeds meet. So the periods of
`F^* Ω` on these two spheres are `∫ u^* Ω` and `∫ v^* Ω`, and since the two periods determine the
de Rham class of a closed two-form on `S² × S²`, the forms `F^* Ω` and `pr₁^* σ + pr₂^* τ` are
cohomologous. Moser's argument along the segment between them
(`TauCeti.IsTransverseRulingPair.exists_mpullback_trans_intersectionDiffeomorph_eq_prod`) then
corrects `F` to `G`.

This is the last step in Gromov's recognition of the split symplectic forms on `S² × S²`. That the
pseudoholomorphic spheres in two homology classes form two transverse rulings with smooth leaf
spaces, which rests on compactness of the moduli spaces, automatic transversality and positivity of
intersections, is a hypothesis here. For `X = S² × S²` and the classes `[S² × pt]` and `[pt × S²]`
it is proved in `TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Smooth` when `J` is tamed by an
equal-area split form, both classes contain a `J`-holomorphic sphere, and all such spheres are
embedded.

## Main results

* `TauCeti.IsTransverseRulingPair.exists_diffeomorph_mpullback_eq_prod`: a tamed manifold with two
  transverse rulings by pseudoholomorphic curves, whose seeds are spheres, is a split `S² × S²`.
* `TauCeti.IsTransverseRulingPair.exists_diffeomorph_mpullback_eq_prod_smul_fubiniStudyForm`: the
  same with multiples of the Fubini–Study form as the split form.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985),
  307–347, §2.4.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 9.4.
-/

public section

noncomputable section

open Function Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.IsTransverseRulingPair

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {FA HA A : Type*} [NormedAddCommGroup FA] [NormedSpace ℝ FA] [TopologicalSpace HA]
  {JA : ModelWithCorners ℝ FA HA} [TopologicalSpace A] [ChartedSpace HA A]
  {FB HB B : Type*} [NormedAddCommGroup FB] [NormedSpace ℝ FB] [TopologicalSpace HB]
  {JB : ModelWithCorners ℝ FB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ FA] [FiniteDimensional ℝ FB]
  [IsManifold JA ∞ A] [IsManifold JB ∞ B] [BoundarylessManifold I X]
  {q : X → A} {p : X → B} {a : A} {b : B} {u v : OnePoint ℂ → X}
  {Ω : SmoothTwoForm I X} {J : SmoothAlmostComplexStructure I X}

/-- **Recognition of `S² × S²` from two transverse rulings.** Let `Ω` be a closed form taming `J` on
`X`, let the leaves of two transverse rulings be `J`-complex, and let the seeds `u` and `v` be
pseudoholomorphic spheres parametrizing one leaf of each ruling. If `σ` and `τ` are two-forms on
the Riemann sphere which tame its complex structure and whose integrals are the areas `∫ u^* Ω` and
`∫ v^* Ω` of the seeds, then there is a diffeomorphism `G : S² × S² → X` with
`G^* Ω = pr₁^* σ + pr₂^* τ`. -/
theorem exists_diffeomorph_mpullback_eq_prod (h : IsTransverseRulingPair I JA JB ∞ q p)
    (hu : IsLeafParametrization I JB 𝓘(ℝ, ℂ) ∞ p b u)
    (hv : IsLeafParametrization I JA 𝓘(ℝ, ℂ) ∞ q a v) (hΩc : Ω.IsClosed) (hΩ : Ω.Tames J)
    (hJp : J.HasComplexFibers JB p) (hJq : J.HasComplexFibers JA q)
    (huJ : IsPseudoholomorphic (.ofComplexManifold ℂ (OnePoint ℂ)) J u)
    (hvJ : IsPseudoholomorphic (.ofComplexManifold ℂ (OnePoint ℂ)) J v)
    {σ τ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hσ : σ.Tames (.ofComplexManifold ℂ (OnePoint ℂ)))
    (hτ : τ.Tames (.ofComplexManifold ℂ (OnePoint ℂ)))
    (huσ : integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (SmoothForm.mpullback u hu.contMDiff Ω).val =
      integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) σ.val)
    (hvτ : integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (SmoothForm.mpullback v hv.contMDiff Ω).val =
      integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) τ.val) :
    ∃ G : (OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), I⟯ X,
      SmoothForm.mpullback G G.contMDiff Ω = σ.prod τ := by
  -- The seeds meet, since every fibre of `q` meets every fibre of `p`.
  obtain ⟨z₀, w₀, h₀⟩ := h.exists_apply_eq_apply hu hv
  let F := h.intersectionDiffeomorph hu hv
  have hexact : SmoothForm.mpullback F F.contMDiff Ω - σ.prod τ ∈
      exactForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2 := by
    rw [sub_prod_mem_exactForms_iff_integralTopForm_mpullback_eq (z₀, w₀) (hΩc.mpullback _ _),
      SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback, ← huσ, ← hvτ]
    exact ⟨congrArg (fun φ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ) ↦ integralTopForm _ φ.val)
        (SmoothForm.mpullback_congr _ _
          (funext (h.intersectionDiffeomorph_eq_left hu hv (by simp) h₀)) Ω),
      congrArg (fun φ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ) ↦ integralTopForm _ φ.val)
        (SmoothForm.mpullback_congr _ _
          (funext (h.intersectionDiffeomorph_eq_right hu hv (by simp) h₀)) Ω)⟩
  rw [exactForms_succ] at hexact
  obtain ⟨α, hα⟩ := hexact
  obtain ⟨φ, hφ⟩ := h.exists_mpullback_trans_intersectionDiffeomorph_eq_prod hu hv
    Complex.finrank_real_complex Complex.finrank_real_complex hΩc hΩ hσ hτ hJp hJq huJ hvJ
    (α := α) (by rw [← hα, mextDerivₗ_apply])
  exact ⟨_, hφ⟩

omit [FiniteDimensional ℝ E] [BoundarylessManifold I X] in
/-- An immersed pseudoholomorphic sphere has positive area for a taming form. -/
private theorem integralTopForm_mpullback_pos_of_tames (hΩ : Ω.Tames J)
    (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) (hinj : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) I u z))
    (huJ : IsPseudoholomorphic (.ofComplexManifold ℂ (OnePoint ℂ)) J u) :
    0 < integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (SmoothForm.mpullback u hu Ω).val := by
  have ho :=
    SmoothAlmostComplexStructure.orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold
      (N := OnePoint ℂ) ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)
  have hhol := isPseudoholomorphic_iff.1 huJ
  exact integralTopForm_mpullback_pos hu ho hhol (fun z ↦ SmoothTwoForm.tames_iff.1 hΩ (u z))
    (mfderiv_ne_zero_of_injective (hinj OnePoint.infty))

/-- **Recognition of `S² × S²` with a split Fubini–Study form.** Let `Ω` be a closed form taming
`J` on `X`, let the leaves of two transverse rulings be `J`-complex, and let the seeds `u` and `v`
be pseudoholomorphic spheres parametrizing one leaf of each ruling, of areas
`a = ∫ u^* Ω` and `b = ∫ v^* Ω`. Then `(X, Ω)` is symplectomorphic to `S² × S²` with the form
`pr₁^*(a • ω_FS) + pr₂^*(b • ω_FS)`, where the Fubini–Study form `ω_FS` has area one. -/
theorem exists_diffeomorph_mpullback_eq_prod_smul_fubiniStudyForm
    (h : IsTransverseRulingPair I JA JB ∞ q p)
    (hu : IsLeafParametrization I JB 𝓘(ℝ, ℂ) ∞ p b u)
    (hv : IsLeafParametrization I JA 𝓘(ℝ, ℂ) ∞ q a v) (hΩc : Ω.IsClosed) (hΩ : Ω.Tames J)
    (hJp : J.HasComplexFibers JB p) (hJq : J.HasComplexFibers JA q)
    (huJ : IsPseudoholomorphic (.ofComplexManifold ℂ (OnePoint ℂ)) J u)
    (hvJ : IsPseudoholomorphic (.ofComplexManifold ℂ (OnePoint ℂ)) J v) :
    ∃ G : (OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), I⟯ X,
      SmoothForm.mpullback G G.contMDiff Ω =
        (integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          (SmoothForm.mpullback u hu.contMDiff Ω).val • OnePoint.fubiniStudyForm).prod
        (integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          (SmoothForm.mpullback v hv.contMDiff Ω).val • OnePoint.fubiniStudyForm) :=
  h.exists_diffeomorph_mpullback_eq_prod hu hv hΩc hΩ hJp hJq huJ hvJ
    (OnePoint.compatible_fubiniStudyForm.tames.smul
      (integralTopForm_mpullback_pos_of_tames hΩ hu.contMDiff hu.injective_mfderiv huJ))
    (OnePoint.compatible_fubiniStudyForm.tames.smul
      (integralTopForm_mpullback_pos_of_tames hΩ hv.contMDiff hv.injective_mfderiv hvJ))
    (by simp [integralTopForm_smul, OnePoint.integralTopForm_fubiniStudyForm])
    (by simp [integralTopForm_smul, OnePoint.integralTopForm_fubiniStudyForm])

end TauCeti.IsTransverseRulingPair
