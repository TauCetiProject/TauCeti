/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.HermitianLine
public import TauCeti.Topology.VectorBundle.Associated.Circle.Character

/-!
# Rank-one Chern–Weil on closed surfaces, for the first Chern class of a character

Let `P → B` be a smooth principal `G`-bundle with a connection form `A`, let `χ : G → U(1)` be a
continuous character, and let `c_χ(A)` be the central curvature form of the real weight of `χ`. For
every smooth map `g : N → B` from a closed oriented surface,

`∫_N g^* c_χ(A) = -2π ⟨c₁(P ×_χ ℂ), g_*[N]⟩`

(`TauCeti.AssociatedBundle.integralTopForm_mpullback_curvaturePairing_eq_characterFirstChernClass`).
This is `TauCeti.AssociatedBundle.`
`integralTopForm_mpullback_curvaturePairing_eq_neg_two_pi_mul_eulerClass_characterLine`, which
computes the integral by the Euler class of the line `P ×_χ ℂ` for an orientation by frames
`(e, i e)`, together with the fact that the orientation underlying the complex structure, whose
Euler class is `c₁` (`TauCeti.PrincipalBundle.characterFirstChernClass`), is of this kind
(`TauCeti.AssociatedBundle.exists_orthonormalBasis_orientation_eq_complex_characterLine`).

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience, 1969,
  Chapter XII, §§3–4 (Chern classes and the Euler class from curvature).
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold Real

namespace TauCeti.AssociatedBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type} [Group G] [TopologicalSpace G] [TopologicalSpace B]
  {P : B → Type} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] {χ : G →ₜ* Circle}

/-- **The complex orientation of the line of a character has the frames `(e, i e)`.** Every fibre of
`P ×_χ ℂ` has an orthonormal basis `(e, i e)` which is positive for the orientation underlying the
complex structure. -/
theorem exists_orthonormalBasis_orientation_eq_complex_characterLine
    (h : 2 * finrank ℂ (CharacterLine χ) = 2) (x : B) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ (AssociatedBundle G P (CharacterLine χ) x),
      b.toBasis.orientation = VectorBundleOrientation.reindex (finCongr h)
          (VectorBundleOrientation.complex (CharacterLine χ)
            (AssociatedBundle G P (CharacterLine χ))) x ∧
        b 1 = Complex.I • b 0 := by
  have := VectorBundle.finiteDimensional ℂ (CharacterLine χ)
    (AssociatedBundle G P (CharacterLine χ)) x
  obtain ⟨p⟩ := nonempty_fiber_of_nonempty G P x
  -- A principal frame `p` identifies the fibre with `ℂ`, complex linearly and isometrically.
  let f : ℂ ≃ₗ[ℂ] AssociatedBundle G P (CharacterLine χ) x :=
    (CharacterLine.toComplex χ).symm.toLinearEquiv.trans
      (mkContinuousLinearEquiv ℂ G p).toLinearEquiv
  let e : ℂ ≃ₗᵢ[ℝ] AssociatedBundle G P (CharacterLine χ) x :=
    { toLinearEquiv := f.restrictScalars ℝ
      norm_map' := fun z ↦ by
        simpa [f] using (CharacterLine.norm_toComplex ((CharacterLine.toComplex χ).symm z)).symm }
  refine ⟨Complex.orthonormalBasisOneI.map e, ?_, ?_⟩
  · have hb : (Complex.orthonormalBasisOneI.map e).toBasis =
        Complex.basisOneI.map (f.restrictScalars ℝ) := by
      ext i
      simp [e]
    rw [hb, Basis.orientation_map, ← Complex.orientation,
      VectorBundleOrientation.reindex_apply, VectorBundleOrientation.complex_apply,
      Orientation.reindex_finCongr_reindex_finCongr, ← reindex_complexOrientation_complex,
      Orientation.map_reindex, f.map_complexOrientation,
      Orientation.reindex_finCongr_reindex_finCongr]
  · have h1 : f Complex.I = Complex.I • f 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    simpa [e] using h1

/-- **Rank-one Chern–Weil on closed surfaces, for the first Chern class of a character.** Let
`χ : G → U(1)` be a continuous character and `A` a connection form on a principal `G`-bundle `P`.
For a smooth map `g : N → B` from a closed surface oriented by `oN`, the central curvature form
`c_χ(A)` of the real weight of `χ` satisfies

`∫_N g^* c_χ(A) = -2π ⟨c₁(P ×_χ ℂ), g_*[N]⟩`. -/
theorem integralTopForm_mpullback_curvaturePairing_eq_characterFirstChernClass
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
    [ChartedSpace HB B] [T2Space B] [IsManifold IB ∞ B]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
    [ChartedSpace HG G] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
    {β : EG →L[ℝ] EG →L[ℝ] EG} {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {X N : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ, X) ∞ N] [T2Space N] [CompactSpace N]
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : PrincipalBundle.IsConnectionForm A)
    (hX : finrank ℝ X = 2) (oN : Manifold.Orientation 𝓘(ℝ, X) N (Fin 2))
    (g : C^∞⟮𝓘(ℝ, X), N; IB, B⟯) :
    integralTopForm oN (mpullback 𝓘(ℝ, X) IB g (hA.curvaturePairing hβ
        (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG))).val) =
      -(2 * π * ((oN.toHomologicalOrientation hX).evalFundamentalClass hX
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.ofClass g)
        (PrincipalBundle.characterFirstChernClass P χ)).down) := by
  rw [PrincipalBundle.characterFirstChernClass_def, lineFirstChernClass_def, complexEulerClass_def]
  exact integralTopForm_mpullback_curvaturePairing_eq_neg_two_pi_mul_eulerClass_characterLine
    hβ hA hX oN _ (exists_orthonormalBasis_orientation_eq_complex_characterLine _) g

end TauCeti.AssociatedBundle
