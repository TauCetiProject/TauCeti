/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.HermitianLine
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.AddCircleProd

/-!
# Lines of characters over `(ℝ / pℤ) × Y` whose curvature has no circle component

Let `Y` be a path-connected smooth manifold without boundary, `P` a principal `G`-bundle over
`(ℝ / pℤ) × Y` with a connection form `A`, and `χ : G → U(1)` a continuous character. The central
curvature form `c_χ(A)` of the real weight of `χ` is the real curvature form of the Hermitian line
`P ×_χ ℂ` with the connection induced by `A`. If its contraction with the unit field `∂ₛ = (1, 0)`
of the circle factor vanishes, then the first Chern class of `P ×_χ ℂ` is pulled back from `Y`,
two-torsion included. This is
`CovariantDerivative.IsHermitianLine.`
`uliftIntegralCohomologyEquiv_eulerClass_mem_range_singularCohomologyMap_snd_of_interior_eq_zero`
for the line of a character, with the first Chern class
`TauCeti.PrincipalBundle.characterFirstChernClass`.

## Main results

* `TauCeti.AssociatedBundle.`
  `uliftIntegralCohomologyEquiv_characterFirstChernClass_mem_range_snd_of_interior_eq_zero`: if
  `ι_{∂ₛ} c_χ(A) = 0`, then `c₁(P ×_χ ℂ)` is pulled back from `Y`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience, 1969,
  Chapter XII, §§3–4 (Chern classes and the Euler class from curvature).
-/

public section

noncomputable section

open Bundle CategoryTheory Module MonoidalCategory
open scoped ContDiff Manifold

namespace TauCeti.AssociatedBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y] [IsManifold I ∞ Y]
  [PathConnectedSpace Y] {p : ℝ} [Fact (0 < p)]
  {G : Type} {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {β : EG →L[ℝ] EG →L[ℝ] EG}
  {P : AddCircle p × Y → Type} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P (𝓘(ℝ).prod I) IG]
  {A : SmoothForm ((𝓘(ℝ).prod I).prod IG) (ManifoldTotalSpace G P) EG 1}

attribute [local instance 1100] ModuleCat.instLinear in
/-- **The line of a character whose curvature has no circle component is pulled back from `Y`.** Let
`A` be a connection form on a principal `G`-bundle `P` over `(ℝ / pℤ) × Y`, with `Y` path-connected,
and `χ : G → U(1)` a continuous character. If the central curvature form `c_χ(A)` of the real weight
of `χ` satisfies `ι_{∂ₛ} c_χ(A) = 0` for the unit field `∂ₛ = (1, 0)` of the circle factor, then the
first Chern class of `P ×_χ ℂ` is pulled back from `Y`, two-torsion included. -/
theorem uliftIntegralCohomologyEquiv_characterFirstChernClass_mem_range_snd_of_interior_eq_zero
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : PrincipalBundle.IsConnectionForm A)
    (χ : G →ₜ* Circle)
    (hι : RoughForm.interior (I := 𝓘(ℝ).prod I) (M := AddCircle p × Y) (F := ℝ)
      (fun _ ↦ ((1 : ℝ), (0 : E))) (hA.curvaturePairing hβ
        (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG))).val = 0) :
    (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2
        (PrincipalBundle.characterFirstChernClass P χ) ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
        (M := 𝟙_ (ModuleCat.{0} ℤ))
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom := by
  have : ContMDiffVectorBundle ∞ (CharacterLine χ) (AssociatedBundle G P (CharacterLine χ))
    (𝓘(ℝ).prod I) := contMDiffVectorBundle IG
  have := contMDiffCovariantDerivative_covariantDerivative (F := CharacterLine χ) hA ⊤
  -- Multiplication by `i` on `P ×_χ ℂ` is induced by multiplication by `i` on the model `ℂ`.
  have hJ₀ (g : G) (w : CharacterLine χ) : ContinuousLinearMap.lsmul ℝ ℂ Complex.I (g • w) =
      g • ContinuousLinearMap.lsmul ℝ ℂ Complex.I w := (smul_comm g Complex.I w).symm
  have hsq (a : CharacterLine χ) : ContinuousLinearMap.lsmul ℝ ℂ Complex.I
      (ContinuousLinearMap.lsmul ℝ ℂ Complex.I a) = -a := by simp [smul_smul]
  have hL := isHermitianLine_covariantDerivative hJ₀ (CharacterLine.finrank_real_eq_two χ)
    CharacterLine.real_inner_I_smul_left hsq hA
  have hf := lineCurvatureForm_covariantDerivative hJ₀ (CharacterLine.finrank_real_eq_two χ)
    CharacterLine.real_inner_I_smul_left hsq hβ hA
    fun ξ w ↦ fundamentalLinearMap_characterLine_apply ξ w
  rw [PrincipalBundle.characterFirstChernClass_def, lineFirstChernClass_def, complexEulerClass_def]
  open CovariantDerivative.IsHermitianLine in
  refine
    uliftIntegralCohomologyEquiv_eulerClass_mem_range_singularCohomologyMap_snd_of_interior_eq_zero
      hL _ (fun x ↦ ?_) (hf ▸ hι)
  obtain ⟨b, hb, hb'⟩ := exists_orthonormalBasis_orientation_eq_complex_characterLine (P := P)
    (χ := χ) (by rw [CharacterLine.finrank_eq_one]) x
  refine ⟨b, hb, ?_⟩
  obtain ⟨q, v, hv⟩ := exists_mk (b 0)
  rw [hb', ← hv, continuousLinearMap_mk, ContinuousLinearMap.lsmul_apply, mk_smul_scalar]

end TauCeti.AssociatedBundle
