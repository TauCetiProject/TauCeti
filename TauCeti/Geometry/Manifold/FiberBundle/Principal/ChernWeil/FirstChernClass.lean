/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.Geometry.Manifold.SmoothSingular.Area
public import TauCeti.Geometry.Lie.FundamentalVectorField.Character
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central
public import TauCeti.Topology.VectorBundle.Associated.Circle.Character
import TauCeti.Geometry.Lie.MaurerCartan.Circle
import TauCeti.Geometry.Lie.Tangent.Bracket
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pushforward
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central.Naturality
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Extension
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Hopf.Classifying
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Generator
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.PrescribedPeriods
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.HermitianLine.FirstChernClass

/-!
# Rank-one Chern–Weil: the integrals of the curvature form are the values of the first Chern class

Let `P → M` be a smooth principal `G`-bundle over a compact manifold, `χ : G → U(1)` a continuous
character, and `A` a connection form on `P`. The central curvature form
`c_χ(A) = ⟨L_χ, F_A⟩` of the real weight `L_χ = Im (ι_* ∘ dχ)` of `χ`
(`ContinuousMonoidHom.groupLieAlgebraWeight`) is a closed two-form on `M`. This file proves that its
integrals over integral homology classes are `-2π` times the values of the first Chern class of the
line `P ×_χ ℂ`: for every class `z ∈ H₂(M; ℤ)`,

`∫_z c_χ(A) = -2π ⟨c₁(P ×_χ ℂ), z⟩`

(`TauCeti.PrincipalBundle.IsConnectionForm.areaHom_curvaturePairing_groupLieAlgebraWeight`). The
integral `∫_z` is `TauCeti.areaHom`. A closed two-form is determined up to exact forms by these
integrals (`TauCeti.mem_exactForms_iff_areaHom_eq_zero`), so this determines the de Rham class of
`c_χ(A)`: the periods of `c_χ(A) / 2π` are those of `c₁(P ×_χ ℂ)`.

**Signs.** The group acts on the fibres of `P` on the right, and `P ×_χ ℂ` is the quotient of
`P × ℂ` by `(p · g, w) ∼ (p, χ(g) w)`. On it `A` induces the covariant derivative with curvature
`i c_χ(A)`, whose first Chern form is `(i / 2π) (i c_χ(A)) = -c_χ(A) / 2π`. The period
`TauCeti.closedFormHomologyPeriod` is minus the integral, so in terms of periods the class of
`c_χ(A) / 2π` is `c₁(P ×_χ ℂ)`.

**The proof.** On a class carried by a closed oriented surface the formula is
`TauCeti.AssociatedBundle.`
`integralTopForm_mpullback_curvaturePairing_eq_characterFirstChernClass`; the proof reduces to that
case without representing arbitrary homology classes by surfaces. Both sides are unchanged when the
structure group is extended to the circle along `χ`. A circle bundle is the pullback of a Hopf
bundle along a smooth map `f : M → CPⁿ⁺¹`
(`TauCeti.ComplexProjectiveSpace.eventually_exists_contMDiff_equivariant_hopf`), both sides are
natural, and the integrals of the curvature do not depend on the connection. On `CPⁿ⁺¹` every class
is a multiple of the class of a line
(`TauCeti.ComplexProjectiveSpace.exists_eq_zsmul_lineHomologyClass`), a smooth sphere.

**Consequences.** Suppose that some `ξ ∈ 𝔤` fixed by the adjoint action has `L_χ ξ = 1`. Then a
closed two-form `σ` is the curvature form `c_χ(A)` of some connection on the given bundle `P`
exactly when `∫_z σ = -2π ⟨c₁(P ×_χ ℂ), z⟩` for all `z`
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_curvaturePairing_eq_iff_areaHom_eq`). In
particular a circle bundle has a flat connection exactly when its first Chern class vanishes on
`H₂(M; ℤ)` (`TauCeti.PrincipalBundle.IsConnectionForm.exists_gaugeCurvature_eq_zero_iff`).

## Main results

All in the namespace `TauCeti.PrincipalBundle.IsConnectionForm`.

* `areaHom_curvaturePairing_eq`: the integrals of the central curvature form do not depend on the
  connection.
* `areaHom_curvaturePairing_groupLieAlgebraWeight`: rank-one Chern–Weil.
* `closedFormHomologyPeriod_curvaturePairing_groupLieAlgebraWeight`: rank-one Chern–Weil for the
  periods, with the first Chern class read in unit coefficients.
* `closedFormHomologyPeriod_inv_two_pi_smul_curvaturePairing_groupLieAlgebraWeight`: the form
  `c_χ(A) / 2π` represents the first Chern class.
* `singularKronecker_characterFirstChernClass_eq_zero_of_gaugeCurvature_eq_zero`: on a flat bundle
  the first Chern classes of the lines of characters vanish on `H₂(M; ℤ)`.
* `exists_curvaturePairing_eq_iff_areaHom_eq`: the closed two-forms that are curvature forms of
  connections on `P`.
* `exists_gaugeCurvature_eq_zero_iff`: circle bundles with a flat connection.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience, 1969,
  Chapter XII, §§3–4 (Chern classes from curvature, and universal bundles).
* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, 3rd ed., World Scientific, 2020,
  Section 8.2 (the first Chern class of a line bundle, and its real image).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite Module
open scoped ContDiff Manifold Real TauCeti.ComplexManifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle.IsConnectionForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {G : Type} {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {β : EG →L[ℝ] EG →L[ℝ] EG}

open ComplexProjectiveSpace in
/-- **Rank-one Chern–Weil over projective space.** Over `CPⁿ⁺¹` both sides are additive in the class
`z`, which is a multiple of the class of a line, a smooth sphere. -/
private theorem areaHom_curvaturePairing_complexProjectiveSpace {n : ℕ}
    {P : ComplexProjectiveSpace (n + 1) → Type} [TopologicalSpace (TotalSpace G P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    [PrincipalBundle G P] [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, Fin (n + 1) → ℂ) IG]
    {A : SmoothForm (𝓘(ℝ, Fin (n + 1) → ℂ).prod IG) (ManifoldTotalSpace G P) EG 1}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (χ : G →ₜ* Circle) (z : secondHomology (ComplexProjectiveSpace (n + 1))) :
    areaHom ⟨hA.curvaturePairing hβ
        (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)),
        hA.isClosed_curvaturePairing.mem_closedForms⟩ z =
      -(2 * π * (((TopCat.of (ComplexProjectiveSpace (n + 1))).singularKronecker ℤ 2
        (characterFirstChernClass P χ)).hom z).down) := by
  obtain ⟨k, rfl⟩ := exists_eq_zsmul_lineHomologyClass z
  -- Both sides are additive, so it suffices to evaluate them on the class of a line.
  suffices h : areaHom ⟨hA.curvaturePairing hβ
        (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)),
        hA.isClosed_curvaturePairing.mem_closedForms⟩ (lineHomologyClass n) =
      -(2 * π * (((TopCat.of (ComplexProjectiveSpace (n + 1))).singularKronecker ℤ 2
        (characterFirstChernClass P χ)).hom (lineHomologyClass n)).down) by
    have hk (a : ModuleCat.of ℤ (ULift.{0} ℤ)) : (k • a).down = k * a.down :=
      (ULift.smul_down _ _).trans (smul_eq_mul _ _)
    rw [map_zsmul, h, map_zsmul, hk, zsmul_eq_mul, Int.cast_mul]
    ring
  rw [lineHomologyClass_def, complexHomologicalOrientation_def]
  refine (areaHom_mapFundamentalClass Complex.finrank_real_complex _
    contMDiff_coordinateLine_real _).trans ?_
  refine (AssociatedBundle.integralTopForm_mpullback_curvaturePairing_eq_characterFirstChernClass
    (χ := χ) hβ hA Complex.finrank_real_complex _
    ⟨coordinateLine n, contMDiff_coordinateLine_real⟩).trans ?_
  -- The smooth map `coordinateLine n`, read back as a continuous map, is `coordinateLine n`.
  have hl : ContinuousMap.ofClass
      (F := C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, Fin (n + 1) → ℂ), ComplexProjectiveSpace (n + 1)⟯)
      ⟨coordinateLine n, contMDiff_coordinateLine_real⟩ = coordinateLine n :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [HomologicalOrientation.evalFundamentalClass_apply, hl]

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **The integrals of the central curvature form over `H₂(M; ℤ)` do not depend on the
connection**: two such forms differ by an exact form. -/
theorem areaHom_curvaturePairing_eq [SigmaCompactSpace M]
    {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
    [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
    [ContMDiffFiberBundle ∞ G P I IG] {L : EG →L[ℝ] ℝ}
    {hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆}
    {hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X}
    {A A' : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') :
    areaHom ⟨hA.curvaturePairing hβ hL, hA.isClosed_curvaturePairing.mem_closedForms⟩ =
      areaHom ⟨hA'.curvaturePairing hβ hL, hA'.isClosed_curvaturePairing.mem_closedForms⟩ := by
  rw [← sub_eq_zero, ← areaHom_sub]
  ext z
  rw [areaHom_apply, closedFormHomologyPeriod_eq_zero_of_mem_exactForms _
    (curvaturePairing_sub_mem_exactForms hA hA')]
  exact neg_zero

variable [CompactSpace M]

open ComplexProjectiveSpace in
/-- **Rank-one Chern–Weil for circle bundles**, by pulling back from a Hopf bundle. -/
private theorem areaHom_curvaturePairing_circle
    {P : M → Type} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
    [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
    [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
    {β : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)}
    {A : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) (EuclideanSpace ℝ (Fin 1)) 1}
    (hβ : ∀ a b : GroupLieAlgebra (𝓡 1) Circle, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (χ : Circle →ₜ* Circle) (z : secondHomology M) :
    areaHom ⟨hA.curvaturePairing hβ
        (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := 𝓡 1)),
        hA.isClosed_curvaturePairing.mem_closedForms⟩ z =
      -(2 * π * (((TopCat.of M).singularKronecker ℤ 2
        (characterFirstChernClass P χ)).hom z).down) := by
  -- Classify `P` by an equivariant map `Φ` to a Hopf bundle, over a smooth map `f`.
  obtain ⟨n, f, Φ, hΦ, hΦG, hΦf⟩ := (eventually_exists_contMDiff_equivariant_hopf I P).exists
  obtain ⟨A', hA'⟩ := exists_isConnectionForm (IB := 𝓘(ℝ, Fin (n + 1) → ℂ)) (IG := 𝓡 1)
    (G := Circle) (P := MapFiber (ComplexProjectiveSpace.mk (n + 1)))
  -- The area does not depend on the connection, so take the pullback `Φ^* A'`.
  rw [areaHom_curvaturePairing_eq hA (hA'.mpullback hΦ hΦG)]
  have hσ : (⟨(hA'.mpullback hΦ hΦG).curvaturePairing hβ
      (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := 𝓡 1)),
      (hA'.mpullback hΦ hΦG).isClosed_curvaturePairing.mem_closedForms⟩ : closedForms I M 2) =
      closedForms.mpullback f f.contMDiff 2 ⟨hA'.curvaturePairing hβ
        (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := 𝓡 1)),
        hA'.isClosed_curvaturePairing.mem_closedForms⟩ := by
    apply Subtype.ext
    rw [closedForms.coe_mpullback]
    exact (mpullback_curvaturePairing hA' hΦ f.contMDiff hΦf _).symm
  have hc : characterFirstChernClass P χ = _ :=
    characterFirstChernClass_eq_singularCohomologyMap_of_equivariant P
      (MapFiber (ComplexProjectiveSpace.mk (n + 1))) χ ⟨f, f.contMDiff.continuous⟩
      (Φ := (ManifoldTotalSpace.homeomorph _ _).symm ∘ Φ ∘ ManifoldTotalSpace.homeomorph _ _)
      ((Homeomorph.continuous _).comp (hΦ.continuous.comp (Homeomorph.continuous _)))
      (fun u x ↦ by
        simp only [Function.comp_apply]
        rw [← ManifoldTotalSpace.smul_homeomorph_eq, hΦG,
          ManifoldTotalSpace.homeomorph_symm_smul_eq])
      (fun x ↦ (hΦf _).trans (congrArg f (ManifoldTotalSpace.proj_homeomorph _ x.proj x.snd)))
  rw [hσ, areaHom_mpullback, areaHom_curvaturePairing_complexProjectiveSpace, hc,
    TopCat.singularKronecker_naturality, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- **Rank-one Chern–Weil.** Let `P` be a smooth principal `G`-bundle over a compact manifold `M`,
`A` a connection form on `P`, and `χ : G → U(1)` a continuous character. For every `z ∈ H₂(M; ℤ)`,
the integral over `z` of the central curvature form `c_χ(A)` of the real weight of `χ` is

`∫_z c_χ(A) = -2π ⟨c₁(P ×_χ ℂ), z⟩`. -/
theorem areaHom_curvaturePairing_groupLieAlgebraWeight
    {P : M → Type} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
    [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
    [ContMDiffFiberBundle ∞ G P I IG]
    {A : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (χ : G →ₜ* Circle) (z : secondHomology M) :
    areaHom ⟨hA.curvaturePairing hβ
        (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)),
        hA.isClosed_curvaturePairing.mem_closedForms⟩ z =
      -(2 * π * (((TopCat.of M).singularKronecker ℤ 2
        (characterFirstChernClass P χ)).hom z).down) := by
  have hχ : ContMDiff IG (𝓡 1) ∞ (χ : G →* Circle) :=
    Lie.contMDiff_of_continuous_monoidHom χ (map_continuous χ)
  -- Extend the structure group to the circle along `χ`, and push the connection forward.
  let Q := Extend P (χ : G →* Circle) (map_continuous χ)
  let ι : ∀ x, P x → Q x := fun _ p ↦ Extend.inl (χ : G →* Circle) (map_continuous χ) p
  have : ContMDiffFiberBundle ∞ Circle Q I (𝓡 1) := Extend.contMDiffFiberBundle IG hχ
  have hι : ContMDiff (I.prod IG) (I.prod (𝓡 1)) ∞
      (ManifoldTotalSpace.fiberwiseMap (F := G) (F' := Circle) ι) :=
    (Extend.contMDiff_inl (map_continuous χ) hχ).congr fun x ↦
      (ManifoldTotalSpace.homeomorph Circle Q).symm.injective (by
        rw [ManifoldTotalSpace.homeomorph_symm_fiberwiseMap]
        exact (Homeomorph.symm_apply_apply _ _).symm)
  have hιG (x : M) (p : P x) (g : G) : ι x (op g • p) = op ((χ : G →* Circle) g) • ι x p :=
    Extend.inl_smul _ _ p g
  have hA' := hA.pushforwardForm (hf := hι) hχ hιG
  have hβ' (a b : GroupLieAlgebra (𝓡 1) Circle) :
      GroupLieAlgebra.bracketCLM (𝓡 1) Circle a b = ⁅a, b⁆ :=
    GroupLieAlgebra.bracketCLM_apply _ _ a b
  have hσ : hA.curvaturePairing hβ
      (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)) = hA'.curvaturePairing hβ'
        ((ContinuousMonoidHom.id Circle).groupLieAlgebraWeight_adjointContinuousLinearMap
          (IG := 𝓡 1)) := by
    refine (mpullback_curvaturePairing_of_mapCoeff_eq hA hA' hι contMDiff_id (fun x ↦ ?_)
      ?_).symm.trans (LinearMap.congr_fun SmoothForm.mpullback_id _)
    · exact congrArg TotalSpace.proj (ManifoldTotalSpace.homeomorph_symm_fiberwiseMap ι x)
    · -- `ι^* A' = dχ ∘ A`, and the weight of `χ` is that of the identity character after `dχ`.
      have hL : (ContinuousMonoidHom.id Circle).groupLieAlgebraWeight (𝓡 1) ∘L
          (χ : G →* Circle).groupLieAlgebraMap IG (𝓡 1) = χ.groupLieAlgebraWeight IG :=
        ContinuousLinearMap.ext fun ξ ↦
          (ContinuousMonoidHom.groupLieAlgebraWeight_id_apply _).trans
            (ContinuousMonoidHom.groupLieAlgebraWeight_apply χ ξ).symm
      rw [SmoothForm.mpullback_mapCoeff]
      refine (congrArg _ (hA.mpullback_pushforwardForm hχ hιG)).trans ?_
      exact (SmoothForm.mapCoeff_mapCoeff _ _ A).trans
        (congrArg (fun L ↦ SmoothForm.mapCoeff L A) hL)
  have hc : characterFirstChernClass P χ =
      characterFirstChernClass Q (ContinuousMonoidHom.id Circle) :=
    characterFirstChernClass_comp_of_equivariant P Q χ (ContinuousMonoidHom.id Circle) ι hιG
      (Extend.continuous_inl P _ (map_continuous χ))
  simp only [hσ, hc]
  exact areaHom_curvaturePairing_circle hβ' hA' _ z

section UnitCoefficients

-- The first Chern class is read in unit coefficients, whose cohomology has the `ℤ`-linear structure
-- `ModuleCat.instLinear`; instance search would find `Linear.preadditiveIntLinear`.
attribute [local instance 1100] ModuleCat.instLinear

/-- **Rank-one Chern–Weil, for periods.** For a connection form `A` on `P` and a continuous
character `χ : G → U(1)`, the period of the central curvature form `c_χ(A)` on `z ∈ H₂(M; ℤ)` is
`2π ⟨c₁(P ×_χ ℂ), z⟩`. There is no sign, because the period of a two-form is minus its integral
(`TauCeti.areaHom_apply`). -/
theorem closedFormHomologyPeriod_curvaturePairing_groupLieAlgebraWeight
    {P : M → Type} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
    [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
    [ContMDiffFiberBundle ∞ G P I IG]
    {A : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (χ : G →ₜ* Circle) (z : ((singularChains ℤ).obj (TopCat.of M)).homology 2) :
    closedFormHomologyPeriod ⟨hA.curvaturePairing hβ
        (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)),
        hA.isClosed_curvaturePairing.mem_closedForms⟩ z =
      2 * π * (((TopCat.of M).singularKronecker ℤ 2 ((TopCat.of M).uliftIntegralCohomologyEquiv 2
        (characterFirstChernClass P χ))).hom z : ℤ) := by
  obtain ⟨z, rfl⟩ := (uliftIntHomologyIso (TopCat.of M) 2).toLinearEquiv.surjective z
  have h := areaHom_curvaturePairing_groupLieAlgebraWeight hβ hA χ z
  refine (neg_injective ((areaHom_apply _ _).symm.trans h)).trans ?_
  exact congrArg (fun k : ℤ ↦ 2 * π * (k : ℝ))
    (TopCat.singularKronecker_uliftIntegralCohomologyEquiv (TopCat.of M) 2
      (characterFirstChernClass P χ) z).symm

/-- **The form `c_χ(A) / 2π` represents the first Chern class.** For a connection form `A` on `P`
and a continuous character `χ : G → U(1)`, the period of the closed form `(2π)⁻¹ c_χ(A)` on
`z ∈ H₂(M; ℤ)` is the integer `⟨c₁(P ×_χ ℂ), z⟩`. -/
theorem closedFormHomologyPeriod_inv_two_pi_smul_curvaturePairing_groupLieAlgebraWeight
    {P : M → Type} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
    [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
    [ContMDiffFiberBundle ∞ G P I IG]
    {A : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (χ : G →ₜ* Circle) (z : ((singularChains ℤ).obj (TopCat.of M)).homology 2) :
    closedFormHomologyPeriod ((2 * π)⁻¹ • (⟨hA.curvaturePairing hβ
        (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)),
        hA.isClosed_curvaturePairing.mem_closedForms⟩ : closedForms I M 2)) z =
      (((TopCat.of M).singularKronecker ℤ 2 ((TopCat.of M).uliftIntegralCohomologyEquiv 2
        (characterFirstChernClass P χ))).hom z : ℤ) := by
  rw [closedFormHomologyPeriod_smul, AddMonoidHom.smul_apply, smul_eq_mul,
    closedFormHomologyPeriod_curvaturePairing_groupLieAlgebraWeight hβ hA χ z,
    inv_mul_cancel_left₀ (by positivity)]

end UnitCoefficients

section General

variable {P : M → Type} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P I IG]

/-- **On a flat bundle the lines of characters have first Chern class zero on `H₂(M; ℤ)`.** If
`P` carries a flat connection form, then the first Chern class of the line of every character of `G`
vanishes on `H₂(M; ℤ)`. -/
theorem singularKronecker_characterFirstChernClass_eq_zero_of_gaugeCurvature_eq_zero
    {A : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (hflat : gaugeCurvature β A = 0) (χ : G →ₜ* Circle) (z : secondHomology M) :
    (((TopCat.of M).singularKronecker ℤ 2 (characterFirstChernClass P χ)).hom z).down = 0 := by
  have h := areaHom_curvaturePairing_groupLieAlgebraWeight hβ hA χ z
  simp only [curvaturePairing_eq_zero_of_gaugeCurvature_eq_zero hA hflat] at h
  have h0 : areaHom (⟨0, zero_mem _⟩ : closedForms I M 2) z = 0 :=
    DFunLike.congr_fun areaHom_zero z
  rw [h0, zero_eq_neg, mul_eq_zero] at h
  exact_mod_cast h.resolve_left (by positivity)

/-- **The two-forms that are curvatures of a given bundle.** Let `ξ` be an element of the Lie
algebra fixed by the adjoint action on which the real weight of `χ` is one. A closed two-form `σ` on
`M` is the central curvature form `c_χ(A)` of some connection form `A` on `P` exactly when its
integrals over classes of `H₂(M; ℤ)` are `-2π` times the values of `c₁(P ×_χ ℂ)`. -/
theorem exists_curvaturePairing_eq_iff_areaHom_eq
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (χ : G →ₜ* Circle) {ξ : EG}
    (hξ : ∀ g : G, Lie.adjointContinuousLinearMap (I := IG) g ξ = ξ)
    (hχξ : χ.groupLieAlgebraWeight IG ξ = 1) (σ : closedForms I M 2) :
    (∃ (A : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) EG 1) (hA : IsConnectionForm A),
        hA.curvaturePairing hβ (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)) =
          σ.val) ↔
      ∀ z : secondHomology M, areaHom σ z = -(2 * π * (((TopCat.of M).singularKronecker ℤ 2
        (characterFirstChernClass P χ)).hom z).down) := by
  constructor
  · rintro ⟨A, hA, h⟩ z
    rw [← areaHom_curvaturePairing_groupLieAlgebraWeight hβ hA χ z]
    exact congrArg (areaHom · z) (Subtype.ext h.symm)
  · intro h
    obtain ⟨A, hA⟩ := exists_isConnectionForm (IB := I) (IG := IG) (G := G) (P := P)
    let τ : closedForms I M 2 := ⟨hA.curvaturePairing hβ
      (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)),
      hA.isClosed_curvaturePairing.mem_closedForms⟩
    -- `σ` has the periods of `c_χ(A)`, so the two forms differ by an exact form.
    have hστ : σ.val - τ.val ∈ exactForms I M 2 :=
      (mem_exactForms_iff_areaHom_eq_zero (σ - τ)).2 <| AddMonoidHom.ext fun z ↦ by
        rw [areaHom_sub, sub_apply, h z,
          areaHom_curvaturePairing_groupLieAlgebraWeight hβ hA χ z, sub_self,
          zero_apply]
    obtain ⟨A', hA', h'⟩ := (exists_curvaturePairing_eq_add_iff hξ hχξ hA).2 hστ
    exact ⟨A', hA', h'.trans (add_sub_cancel _ _)⟩

end General

section Circle

variable {P : M → Type} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {β : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)}

/-- **Circle bundles with a flat connection.** A smooth principal circle bundle over a compact
manifold `M` has a flat connection exactly when the first Chern class of its line vanishes on
`H₂(M; ℤ)`. -/
theorem exists_gaugeCurvature_eq_zero_iff
    (hβ : ∀ a b : GroupLieAlgebra (𝓡 1) Circle, β a b = ⁅a, b⁆) :
    (∃ A : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) (EuclideanSpace ℝ (Fin 1)) 1,
        IsConnectionForm A ∧ gaugeCurvature β A = 0) ↔
      ∀ z : secondHomology M, (((TopCat.of M).singularKronecker ℤ 2 (lineFirstChernClass ℂ
        (AssociatedBundle Circle P ℂ) (finrank_self ℂ))).hom z).down = 0 := by
  rw [← characterFirstChernClass_id]
  refine ⟨fun ⟨A, hA, hflat⟩ ↦
    singularKronecker_characterFirstChernClass_eq_zero_of_gaugeCurvature_eq_zero hβ hA hflat _,
    fun h ↦ ?_⟩
  -- The weight of the identity character is the coordinate `circleGroupLieAlgebraEquiv`.
  have hχ (ξ : GroupLieAlgebra (𝓡 1) Circle) :
      (ContinuousMonoidHom.id Circle).groupLieAlgebraWeight (𝓡 1) ξ =
        circleGroupLieAlgebraEquiv ξ := by
    rw [ContinuousMonoidHom.groupLieAlgebraWeight_id_apply,
      imCircleLieAlgebra_apply_eq_circleGroupLieAlgebraEquiv]
  obtain ⟨A, hA, hA0⟩ := (exists_curvaturePairing_eq_iff_areaHom_eq (P := P) hβ
    (ContinuousMonoidHom.id Circle) (ξ := circleGroupLieAlgebraEquiv.symm 1)
    (fun g ↦ Lie.adjointContinuousLinearMap_apply_of_isMulCommutative g _)
    ((hχ _).trans (ContinuousLinearEquiv.apply_symm_apply _ _)) (0 : closedForms I M 2)).2
    fun z ↦ by
      rw [h z, areaHom_zero]
      simp
  refine ⟨A, hA, ?_⟩
  -- The weight is injective on the one-dimensional Lie algebra, so it detects the curvature.
  have hinj : Function.Injective ((ContinuousMonoidHom.id Circle).groupLieAlgebraWeight (𝓡 1)) :=
    fun a b hab ↦ circleGroupLieAlgebraEquiv.injective ((hχ a).symm.trans (hab.trans (hχ b)))
  have h0 := mpullback_proj_curvaturePairing (hβ := hβ)
    (hL := (ContinuousMonoidHom.id Circle).groupLieAlgebraWeight_adjointContinuousLinearMap
      (IG := 𝓡 1)) hA
  rw [hA0, ZeroMemClass.coe_zero, map_zero] at h0
  refine SmoothBundleForm.ext fun x v ↦ hinj ?_
  have hx := congrArg (fun η : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 2 ↦
    η.val x v) h0
  simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply] at hx
  exact hx.symm.trans
    (map_zero ((ContinuousMonoidHom.id Circle).groupLieAlgebraWeight (𝓡 1))).symm

end Circle

end TauCeti.PrincipalBundle.IsConnectionForm
