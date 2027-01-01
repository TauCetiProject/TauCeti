/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.DiagonalOrbits
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Character
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient.ChernClass
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient.RationalChernClass
public import TauCeti.Geometry.Manifold.GroupAction.BasicCohomology.Prod
public import TauCeti.Geometry.Manifold.GroupAction.BasicCohomology.Quotient
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Area
import TauCeti.Algebra.Group.ULift
import TauCeti.Geometry.Lie.Tangent.Bracket
import TauCeti.Geometry.Manifold.DeRham.Sphere
import TauCeti.Geometry.Sphere.Connected

/-!
# Basic classes of degree two on a finite Borel model

Let a Lie group `G` act smoothly on a Hausdorff manifold `M`, and let `N` be a second manifold on
which `G` acts smoothly, properly and *freely*. The quotient `(N × M) ⧸ G` by the
diagonal action is a manifold, whatever the stabilizers of the action on `M`: it is a
finite-dimensional model of the Borel construction of `M`. A basic class of degree two on `M` can
be pulled back to `N × M` and integrated over the classes of `H₂((N × M) ⧸ G; ℤ)`. This gives the
homomorphism `TauCeti.basicCohomology.borelAreaHom`. When the action on `M` is locally free and
proper, basic classes are the de Rham classes of the orbifold `M ⧸ G`, and these integrals read
them on a manifold. Three facts make the homomorphism useful.

* **The integrals determine the class.** If `G` is compact, `N` is nonempty and `H¹(N) = 0`, then
  `borelAreaHom` is injective (`TauCeti.basicCohomology.borelAreaHom_injective`): pullback to
  `N × M` is injective in degree two, and de Rham classes of the manifold `(N × M) ⧸ G` are
  determined by their integrals.
  For the circle, the unit sphere of a complex inner product space of real dimension at least three
  is such an `N` (`TauCeti.basicCohomology.borelAreaHom_circle_sphere_injective`).
* **Every homomorphism is realised.** If moreover the action on `M` is locally free, `N` is
  connected and `H²(N) = 0`, then `borelAreaHom` is bijective
  (`TauCeti.basicCohomology.borelAreaHom_bijective`): pullback to `N × M` is then an isomorphism in
  degree two (`TauCeti.basicCohomology.map_snd_two_bijective`), and closed forms with prescribed
  periods exist. So `TauCeti.basicCohomology.borelAreaEquiv` identifies the basic cohomology of `M`
  in degree two with `Hom(H₂((N × M) ⧸ G; ℤ), ℝ)`. Local freeness is needed: for the circle acting
  trivially on a point and `N = S⁵`, the basic cohomology of the point vanishes in degree two while
  `H₂(ℂP²; ℤ) = ℤ`. For the circle, spheres of dimension at least three serve as `N`
  (`TauCeti.basicCohomology.borelAreaHom_circle_sphere_bijective`).
* **On curvature classes the integrals are Chern numbers.** Let `A` be a connection form of a
  locally free action on `M`, that is, a `𝔤`-valued one-form with `(g • ·)^* A = Ad(g) ∘ A` and
  `A(ξ_M) = -ξ`, and let the covector `ν = ∑ᵢ tᵢ L_{χᵢ}` be a real combination of the real weights
  `L_χ = Im (dχ)` of continuous characters `χᵢ : G → U(1)`. The pullback of `A` to `N × M` is a
  connection form of the principal bundle `N × M → (N × M) ⧸ G`, so by rank-one Chern–Weil theory,
  when `(N × M) ⧸ G` is compact,

  `∫_z [⟨ν, dA⟩] = -2π ∑ᵢ tᵢ ⟨c₁((N × M) ×_{χᵢ} ℂ), z⟩`

  for every `z ∈ H₂((N × M) ⧸ G; ℤ)`
  (`TauCeti.basicCohomology.borelAreaHom_curvaturePairing`). The class `c₁((N × M) ×_χ ℂ)` is the
  integral first Chern class, read on the Borel model, of the equivariant line `M × ℂ` on which `G`
  acts on `ℂ` through `χ`. When `G` and `M` are compact and the action on `M` is locally free, its
  rational image is the pullback to the Borel model of the rational first Chern class of the
  orbifold line bundle `M ×_χ ℂ` over `M ⧸ G`
  (`TauCeti.ProperSMul.singularCohomologyMap_rationalFirstChernClass_eq_characterFirstChernClass`,
  and `singularCohomologyMap_orbitProjContinuousMap_orbitRationalFirstChernClass`, in the namespace
  `TauCeti`, in `TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient.OrbitChernClass`).

  Under the hypotheses that make `borelAreaHom` bijective, these Chern numbers are the integrals of
  a class `TauCeti.basicCohomology.borelFirstChernClass` in the basic cohomology of `M`, and
  `[⟨ν, dA⟩] = -2π ∑ᵢ tᵢ c₁(χᵢ)` there
  (`TauCeti.basicCohomology.curvaturePairing_eq_neg_two_pi_smul_sum_borelFirstChernClass`). That
  class is the real image of the rational first Chern class of `M ×_χ ℂ`
  (`TauCeti.basicCohomology.borelAreaHom_borelFirstChernClass_eq_rationalFirstChernClass`).

The first section treats the case in which `G` acts freely on `M` itself, where the integrals are
those of the descended forms over `H₂(M ⧸ G; ℤ)`.

## Main definitions

* `TauCeti.basicCohomology.quotientAreaHom`: the integrals of a basic class of degree two of a free
  proper action over the classes of `H₂(M ⧸ G; ℤ)`.
* `TauCeti.basicCohomology.borelAreaHom`: the integrals of a basic class of degree two over the
  classes of `H₂((N × M) ⧸ G; ℤ)`.
* `TauCeti.basicCohomology.borelAreaEquiv`: for a locally free action of a compact group, the
  resulting isomorphism from basic cohomology of degree two to `Hom(H₂((N × M) ⧸ G; ℤ), ℝ)`.
* `TauCeti.basicCohomology.borelFirstChernClass`: the real first Chern class of a character of `G`
  in the basic cohomology of `M`.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28.
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in Mathematics
  171, Cambridge University Press, 2007, Chapter 1 (the classifying space of a quotient orbifold).
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience, 1969,
  Chapter XII, §§3–4 (Chern classes from curvature).
-/

public section

noncomputable section

open Function ProperSMul
open scoped ContDiff Manifold Real

namespace TauCeti.basicCohomology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]

/-! ### Integrals of basic classes of a free proper action -/

section Free

variable [ProperSMul G M] [IsCancelSMul G M]

variable (I G I' M) in
/-- **The integrals of a basic class of degree two of a free proper action.** The basic class of a
closed basic two-form `α` on `M` is the class of the two-form on `M ⧸ G` that pulls back to `α`;
this is the integral of that form over the classes of `H₂(M ⧸ G; ℤ)`. -/
def quotientAreaHom [SigmaCompactSpace (MulAction.orbitRel.Quotient G M)] :
    basicCohomology I G I' M 2 →ₗ[ℝ] secondHomology (MulAction.orbitRel.Quotient G M) →+ ℝ :=
  letI := orbitRelQuotientChartedSpace I G I' M
  deRhamCohomology.areaHom 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G M) ∘ₗ
    (quotientEquiv I G I' M 2).symm.toLinearMap

/-- The integrals of a basic class are those of the corresponding de Rham class of `M ⧸ G`. -/
theorem quotientAreaHom_def [SigmaCompactSpace (MulAction.orbitRel.Quotient G M)] :
    letI := orbitRelQuotientChartedSpace I G I' M
    quotientAreaHom I G I' M =
      deRhamCohomology.areaHom 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G M) ∘ₗ
        (quotientEquiv I G I' M 2).symm.toLinearMap :=
  (rfl)

/-- The integrals of the class of a closed basic form are those of the form it descends to. -/
theorem quotientAreaHom_mk [SigmaCompactSpace (MulAction.orbitRel.Quotient G M)]
    {α : SmoothForm I' M ℝ 2} (hα : α ∈ basicForms I G I' M ℝ 2) (hdα : mextDerivₗ I' 2 α = 0) :
    letI := orbitRelQuotientChartedSpace I G I' M
    ∀ b : closedForms 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G M) 2,
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G M))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := M)) b.val = α →
        quotientAreaHom I G I' M (mk I G α hα hdα) = TauCeti.areaHom b := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  intro b hb
  rw [quotientAreaHom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    quotientEquiv_symm_mk_eq hα hdα b hb, deRhamCohomology.areaHom_mk]

variable (I G I' M) in
/-- A basic class of degree two of a free proper action is determined by its integrals over the
classes of `H₂(M ⧸ G; ℤ)`. -/
theorem quotientAreaHom_injective [SigmaCompactSpace (MulAction.orbitRel.Quotient G M)] :
    Injective (quotientAreaHom I G I' M) :=
  letI := orbitRelQuotientChartedSpace I G I' M
  (deRhamCohomology.areaHom_injective 𝓘(ℝ, QuotientModelSpace E E')
    (MulAction.orbitRel.Quotient G M)).comp (quotientEquiv I G I' M 2).symm.injective

variable (I G I' M) in
/-- Every homomorphism `H₂(M ⧸ G; ℤ) → ℝ` gives the integrals of a basic class of degree two of a
free proper action. -/
theorem quotientAreaHom_surjective [SigmaCompactSpace (MulAction.orbitRel.Quotient G M)] :
    Surjective (quotientAreaHom I G I' M) :=
  letI := orbitRelQuotientChartedSpace I G I' M
  (deRhamCohomology.areaHom_surjective 𝓘(ℝ, QuotientModelSpace E E')
    (MulAction.orbitRel.Quotient G M)).comp (quotientEquiv I G I' M 2).symm.surjective

variable [I.Boundaryless] [CompactSpace (MulAction.orbitRel.Quotient G M)]

/-- **The integrals of the curvature class of a free action are Chern numbers.** Let `G` act freely
and properly on `M` with compact quotient, let `A` be a `𝔤`-valued one-form on `M` with
`(g • ·)^* A = Ad(g) ∘ A` and `A(ξ_M) = -ξ`, and let `ν = ∑ᵢ tᵢ L_{χᵢ}` be a real combination of the
real weights of finitely many continuous characters `χᵢ : G → U(1)`. Then for every class
`z ∈ H₂(M ⧸ G; ℤ)`

`∫_z [⟨ν, dA⟩] = -2π ∑ᵢ tᵢ ⟨c₁(M ×_{χᵢ} ℂ), z⟩`,

where `M ×_χ ℂ` is the quotient of `M × ℂ` by `(x, w) ∼ (g • x, χ(g) w)`. -/
theorem quotientAreaHom_curvaturePairing {ν : Module.Dual ℝ (GroupLieAlgebra I G)}
    {A : SmoothForm I' M E 1}
    (hAinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A)
    (hA : ∀ x (ξ : GroupLieAlgebra I G), A.val x ![fundamentalVectorField I' ξ x] = -ξ)
    {ι : Type*} (s : Finset ι) (χ : ι → G →ₜ* Circle) (t : ι → ℝ)
    (hνχ : (LinearMap.toContinuousLinearMap ν : E →L[ℝ] ℝ) =
      ∑ i ∈ s, t i • (χ i).groupLieAlgebraWeight I)
    (z : secondHomology (MulAction.orbitRel.Quotient G M)) :
    haveI : T2Space G := I.t2Space_of_lieGroup ∞
    haveI : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelFiberBundle I G I' M
    haveI := principalBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
    quotientAreaHom I G I' M (curvaturePairing ν
        (Lie.coadjointRepresentation_eq_self_of_eq_sum_groupLieAlgebraWeight hνχ) A hAinv hA) z =
      -(2 * π * ∑ i ∈ s, t i *
        (((TopCat.of (MulAction.orbitRel.Quotient G M)).singularKronecker ℤ 2
          (PrincipalBundle.characterFirstChernClass (orbitRelFiber G M) (χ i))).hom z).down) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  let _ := orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelFiberBundle I G I' M
  have := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
  have := principalBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
  have hν := Lie.coadjointRepresentation_eq_self_of_eq_sum_groupLieAlgebraWeight hνχ
  -- The form `A` is a connection form of the bundle of orbits, read on `M`.
  set φ := orbitRelFiberDiffeomorph I G I' M
  have hφA := PrincipalBundle.isConnectionForm_mpullback_of_apply_op_smul_eq_inv_smul hA hAinv
    φ.contMDiff fun x g ↦ orbitRelFiberDiffeomorph_op_smul g x
  have hread : orbitConnectionForm (SmoothForm.mpullback φ φ.contMDiff A) = A := by
    rw [orbitConnectionForm_def, SmoothForm.mpullback_symm_mpullback]
  have hβ := GroupLieAlgebra.bracketCLM_apply I G
  obtain ⟨b, hb⟩ := exists_closedForms_mpullback_quotientMk_eq
    (mapCoeff_mextDerivₗ_mem_basicForms_of_connection hν hAinv hA)
    (SmoothForm.mextDerivₗ_mapCoeff_mextDerivₗ _ A)
  rw [curvaturePairing_def, quotientAreaHom_mk _ _ b hb]
  refine areaHom_eq_neg_two_pi_mul_sum_characterFirstChernClass hφA hβ s χ t hνχ b ?_ z
  rw [hb, hread, Lie.mapCoeff_gaugeCurvature_eq_mextDerivₗ hβ hν, SmoothForm.mextDerivₗ_mapCoeff]

end Free

/-! ### Integrals over the Borel model -/

section Borel

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type} [TopologicalSpace K] (J : ModelWithCorners ℝ F K) [J.Boundaryless]
  (N : Type) [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [MulAction G N]
  [ContMDiffSMul I J ∞ G N] [ProperSMul G N] [IsCancelSMul G N] [T2Space M]

variable (I G I' M) in
/-- **The integrals of a basic class over a finite Borel model.** Let `G` act smoothly on the
Hausdorff manifold `M`, and smoothly, properly and freely on `N`. This sends a basic class of
degree two on `M` to the integrals of its pullback to `N × M`, a de Rham class of the manifold
`(N × M) ⧸ G`, over the classes of `H₂((N × M) ⧸ G; ℤ)`. -/
def borelAreaHom [SigmaCompactSpace (MulAction.orbitRel.Quotient G (N × M))] :
    basicCohomology I G I' M 2 →ₗ[ℝ]
      secondHomology (MulAction.orbitRel.Quotient G (N × M)) →+ ℝ :=
  -- The diagonal action on `N × M` is proper because it is proper on `N`.
  haveI := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := M) ∞
  quotientAreaHom I G (J.prod I') (N × M) ∘ₗ
    map (I := I) (G := G) contMDiff_id (Prod.snd : N × M → M) contMDiff_snd (fun _ _ ↦ rfl) 2

/-- The integrals over the Borel model of a basic class are those of its pullback to `N × M`. -/
theorem borelAreaHom_def [SigmaCompactSpace (MulAction.orbitRel.Quotient G (N × M))] :
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := M) ∞
    borelAreaHom I G I' M J N =
      quotientAreaHom I G (J.prod I') (N × M) ∘ₗ
        map (I := I) (G := G) contMDiff_id (Prod.snd : N × M → M) contMDiff_snd (fun _ _ ↦ rfl) 2 :=
  (rfl)

/-- The integrals over the Borel model of the class of a closed basic form `α` are those of the form
on `(N × M) ⧸ G` that pulls back to `pr₂^* α`. -/
theorem borelAreaHom_mk [SigmaCompactSpace (MulAction.orbitRel.Quotient G (N × M))]
    {α : SmoothForm I' M ℝ 2} (hα : α ∈ basicForms I G I' M ℝ 2) (hdα : mextDerivₗ I' 2 α = 0) :
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := M) ∞
    letI := orbitRelQuotientChartedSpace I G (J.prod I') (N × M)
    ∀ b : closedForms 𝓘(ℝ, QuotientModelSpace E (F × E'))
        (MulAction.orbitRel.Quotient G (N × M)) 2,
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G (N × M)))
          (contMDiff_quotientMk (I := I) (G := G) (I' := J.prod I') (M := N × M)) b.val =
            SmoothForm.mpullback Prod.snd contMDiff_snd α →
        borelAreaHom I G I' M J N (mk I G α hα hdα) = TauCeti.areaHom b := by
  have := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := M) ∞
  let _ := orbitRelQuotientChartedSpace I G (J.prod I') (N × M)
  intro b hb
  rw [borelAreaHom_def, LinearMap.comp_apply, map_mk]
  exact quotientAreaHom_mk _ _ b hb

variable [CompactSpace G]

variable (I G I' M) in
/-- **The integrals over a Borel model determine a basic class of degree two.** Let a compact Lie
group `G` act smoothly on `M`, and smoothly, properly and freely on a nonempty manifold `N` with
`H¹(N) = 0`. Then a basic class of degree two on `M` is determined by its integrals over the classes
of `H₂((N × M) ⧸ G; ℤ)`. -/
theorem borelAreaHom_injective [SigmaCompactSpace (MulAction.orbitRel.Quotient G (N × M))]
    [Nonempty N] [Subsingleton (deRhamCohomology J N 1)] :
    Injective (borelAreaHom I G I' M J N) :=
  haveI := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := M) ∞
  (quotientAreaHom_injective I G (J.prod I') (N × M)).comp map_snd_two_injective

section LocallyFree

variable [SigmaCompactSpace (MulAction.orbitRel.Quotient G (N × M))] [ConnectedSpace N]
  [Subsingleton (deRhamCohomology J N 1)] [Subsingleton (deRhamCohomology J N 2)]

/-- **De Rham's theorem in degree two for basic cohomology.** Let a compact Lie group `G` act
smoothly on `M` with trivial isotropy algebras, and smoothly and freely on a connected manifold `N`
with `H¹(N) = H²(N) = 0`. Then integration over the classes of `H₂((N × M) ⧸ G; ℤ)` is a bijection
from the basic cohomology of `M` in degree two to the homomorphisms `H₂((N × M) ⧸ G; ℤ) → ℝ`. -/
theorem borelAreaHom_bijective
    (h : ∀ x, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    Bijective (borelAreaHom I G I' M J N) := by
  have := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := M) ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space N := t2Space_of_properSMul_of_t1Group (G := G)
  have : ContinuousSMul G (N × M) :=
    ContMDiffSMul.continuousSMul (I := I) (I' := J.prod I') (G := G) (M := N × M) ∞
  -- The quotient map by a compact group is proper, so `N × M` is `σ`-compact.
  have : SigmaCompactSpace (N × M) :=
    (MulAction.isProperMap_quotientMk_of_compactSpace (G := G) (X := N × M)).sigmaCompactSpace
  refine ⟨borelAreaHom_injective I G I' M J N,
    (quotientAreaHom_surjective I G (J.prod I') (N × M)).comp ?_⟩
  rcases isEmpty_or_nonempty M with hM | hM
  · -- Forms on the empty manifold `N × M` are equal.
    intro c
    obtain ⟨β, hβ, hdβ, rfl⟩ := exists_mk_eq c
    refine ⟨0, ?_⟩
    obtain rfl : β = 0 := SmoothBundleForm.ext fun p ↦ isEmptyElim p
    rw [map_zero, mk_zero]
  · have : SigmaCompactSpace N := isSigmaCompact_univ_iff.1
      (Set.image_univ_of_surjective (Prod.fst_surjective (α := N) (β := M)) ▸
        isSigmaCompact_univ.image continuous_fst)
    have : SigmaCompactSpace M := isSigmaCompact_univ_iff.1
      (Set.image_univ_of_surjective (Prod.snd_surjective (α := N) (β := M)) ▸
        isSigmaCompact_univ.image continuous_snd)
    exact map_snd_two_surjective h

variable (I G I' M) in
/-- **Basic cohomology of degree two on a finite Borel model.** For a compact Lie group `G` acting
smoothly on `M` with trivial isotropy algebras, and smoothly and freely on a connected manifold `N`
with `H¹(N) = H²(N) = 0`, the identification of the basic cohomology of `M` in degree two with
`Hom(H₂((N × M) ⧸ G; ℤ), ℝ)` by integration. -/
def borelAreaEquiv (h : ∀ x, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    basicCohomology I G I' M 2 ≃ₗ[ℝ]
      (secondHomology (MulAction.orbitRel.Quotient G (N × M)) →+ ℝ) :=
  LinearEquiv.ofBijective (borelAreaHom I G I' M J N) (borelAreaHom_bijective J N h)

/-- The identification of basic cohomology with real functionals on the homology of the Borel
model is given by integration. -/
@[simp]
theorem borelAreaEquiv_apply
    (h : ∀ x, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥)
    (c : basicCohomology I G I' M 2) :
    borelAreaEquiv I G I' M J N h c = borelAreaHom I G I' M J N c :=
  (rfl)

/-- The basic class that `borelAreaEquiv` assigns to a homomorphism `f` has the integrals `f`. -/
@[simp]
theorem borelAreaHom_borelAreaEquiv_symm
    (h : ∀ x, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥)
    (f : secondHomology (MulAction.orbitRel.Quotient G (N × M)) →+ ℝ) :
    borelAreaHom I G I' M J N ((borelAreaEquiv I G I' M J N h).symm f) = f :=
  (borelAreaEquiv I G I' M J N h).apply_symm_apply f

end LocallyFree

omit [CompactSpace G] in
/-- **The integrals of a curvature class over a Borel model are Chern numbers.** Let `A` be a
`𝔤`-valued one-form on `M` with `(g • ·)^* A = Ad(g) ∘ A` and `A(ξ_M) = -ξ`, let `G` act
smoothly, properly and freely on `N`, with `(N × M) ⧸ G` compact, and let `ν = ∑ᵢ tᵢ L_{χᵢ}` be a
real combination of the real weights of finitely many continuous characters `χᵢ : G → U(1)`. Then
for every class `z ∈ H₂((N × M) ⧸ G; ℤ)`

`∫_z [⟨ν, dA⟩] = -2π ∑ᵢ tᵢ ⟨c₁((N × M) ×_{χᵢ} ℂ), z⟩`. -/
theorem borelAreaHom_curvaturePairing [I.Boundaryless]
    [CompactSpace (MulAction.orbitRel.Quotient G (N × M))]
    {ν : Module.Dual ℝ (GroupLieAlgebra I G)} {A : SmoothForm I' M E 1}
    (hAinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A)
    (hA : ∀ x (ξ : GroupLieAlgebra I G), A.val x ![fundamentalVectorField I' ξ x] = -ξ)
    {ι : Type*} (s : Finset ι) (χ : ι → G →ₜ* Circle) (t : ι → ℝ)
    (hνχ : (LinearMap.toContinuousLinearMap ν : E →L[ℝ] ℝ) =
      ∑ i ∈ s, t i • (χ i).groupLieAlgebraWeight I)
    (z : secondHomology (MulAction.orbitRel.Quotient G (N × M))) :
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := M) ∞
    letI := orbitRelQuotientChartedSpace I G (J.prod I') (N × M)
    letI := orbitRelFiberBundle I G (J.prod I') (N × M)
    haveI := principalBundle_orbitRelFiber (I := I) (G := G) (I' := J.prod I') (M := N × M)
    borelAreaHom I G I' M J N (curvaturePairing ν
        (Lie.coadjointRepresentation_eq_self_of_eq_sum_groupLieAlgebraWeight hνχ) A hAinv hA) z =
      -(2 * π * ∑ i ∈ s, t i *
        (((TopCat.of (MulAction.orbitRel.Quotient G (N × M))).singularKronecker ℤ 2
          (PrincipalBundle.characterFirstChernClass (orbitRelFiber G (N × M))
            (χ i))).hom z).down) := by
  have := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := M) ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space N := t2Space_of_properSMul_of_t1Group (G := G)
  rw [borelAreaHom_def, LinearMap.comp_apply, map_curvaturePairing]
  exact quotientAreaHom_curvaturePairing _ _ s χ t hνχ z

section ChernClass

variable [ConnectedSpace N]
  [Subsingleton (deRhamCohomology J N 1)] [Subsingleton (deRhamCohomology J N 2)]

section SigmaCompact

variable [SigmaCompactSpace (MulAction.orbitRel.Quotient G (N × M))]

variable (I G I' M) in
/-- **The real first Chern class of a character in basic cohomology.** Let a compact Lie group `G`
act smoothly on `M` with trivial isotropy algebras, and smoothly and freely on a connected manifold
`N` with `H¹(N) = H²(N) = 0` and `(N × M) ⧸ G` `σ`-compact. For a continuous character
`χ : G → U(1)` this is the basic class of degree two on `M` whose integral over every
`z ∈ H₂((N × M) ⧸ G; ℤ)` is the Chern number `⟨c₁((N × M) ×_χ ℂ), z⟩`. -/
def borelFirstChernClass (h : ∀ x, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥)
    (χ : G →ₜ* Circle) : basicCohomology I G I' M 2 :=
  haveI := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := M) ∞
  letI := orbitRelQuotientChartedSpace I G (J.prod I') (N × M)
  letI := orbitRelFiberBundle I G (J.prod I') (N × M)
  haveI := principalBundle_orbitRelFiber (I := I) (G := G) (I' := J.prod I') (M := N × M)
  (borelAreaEquiv I G I' M J N h).symm <|
    (Int.castAddHom ℝ).comp <| AddEquiv.ulift.toAddMonoidHom.comp
      ((TopCat.of (MulAction.orbitRel.Quotient G (N × M))).singularKronecker ℤ 2
        (PrincipalBundle.characterFirstChernClass (orbitRelFiber G (N × M)) χ)).hom.toAddMonoidHom

/-- The integrals of the real first Chern class of a character are the Chern numbers of the line
bundle it defines over the Borel model. -/
@[simp]
theorem borelAreaHom_borelFirstChernClass
    (h : ∀ x, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) (χ : G →ₜ* Circle)
    (z : secondHomology (MulAction.orbitRel.Quotient G (N × M))) :
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := M) ∞
    letI := orbitRelQuotientChartedSpace I G (J.prod I') (N × M)
    letI := orbitRelFiberBundle I G (J.prod I') (N × M)
    haveI := principalBundle_orbitRelFiber (I := I) (G := G) (I' := J.prod I') (M := N × M)
    borelAreaHom I G I' M J N (borelFirstChernClass I G I' M J N h χ) z =
      (((TopCat.of (MulAction.orbitRel.Quotient G (N × M))).singularKronecker ℤ 2
        (PrincipalBundle.characterFirstChernClass (orbitRelFiber G (N × M)) χ)).hom z).down := by
  rw [borelFirstChernClass, borelAreaHom_borelAreaEquiv_symm]
  simp

/-- **The real first Chern class of a character is the image of the rational orbifold class.** The
integral of `borelFirstChernClass` over `z ∈ H₂((N × M) ⧸ G; ℤ)` is the value of the rational first
Chern class `c₁^ℚ(M, χ) ∈ H²(M ⧸ G; ℚ)` of the orbifold line bundle `M ×_χ ℂ` on the image of `z`
under the map `(N × M) ⧸ G → M ⧸ G` induced by the projection. -/
theorem borelAreaHom_borelFirstChernClass_eq_rationalFirstChernClass [NormalSpace M]
    (h : ∀ x, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) {χ : G →ₜ* Circle}
    (hχ : IsTorsionOnStabilizers M χ) (z : secondHomology (MulAction.orbitRel.Quotient G (N × M))) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := M) ∞
    borelAreaHom I G I' M J N (borelFirstChernClass I G I' M J N h χ) z =
      (TopCat.of (MulAction.orbitRel.Quotient G M)).integralKronecker ℚ 2
        (OrbitCircle.rationalFirstChernClass hχ)
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
            ⟨_, (MulActionHom.snd G N M).continuous_orbitRelQuotientMap
              continuous_snd⟩)).hom z) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := M) ∞
  rw [ProperSMul.integralKronecker_rationalFirstChernClass I (J.prod I') (MulActionHom.snd G N M)
    continuous_snd, Rat.cast_intCast, borelAreaHom_borelFirstChernClass]

end SigmaCompact

/-- **Chern–Weil theory for characters in basic cohomology.** Let `(N × M) ⧸ G` be compact, let `A`
be a connection form of the action on `M` and let `ν = ∑ᵢ tᵢ L_{χᵢ}` be a real combination of the
real weights of finitely many continuous characters `χᵢ : G → U(1)`. Then the class of `⟨ν, dA⟩` in
basic cohomology is `-2π ∑ᵢ tᵢ c₁(χᵢ)`. -/
theorem curvaturePairing_eq_neg_two_pi_smul_sum_borelFirstChernClass [I.Boundaryless]
    [CompactSpace (MulAction.orbitRel.Quotient G (N × M))]
    (h : ∀ x, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥)
    {ν : Module.Dual ℝ (GroupLieAlgebra I G)} {A : SmoothForm I' M E 1}
    (hAinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A)
    (hA : ∀ x (ξ : GroupLieAlgebra I G), A.val x ![fundamentalVectorField I' ξ x] = -ξ)
    {ι : Type*} (s : Finset ι) (χ : ι → G →ₜ* Circle) (t : ι → ℝ)
    (hνχ : (LinearMap.toContinuousLinearMap ν : E →L[ℝ] ℝ) =
      ∑ i ∈ s, t i • (χ i).groupLieAlgebraWeight I) :
    curvaturePairing ν
        (Lie.coadjointRepresentation_eq_self_of_eq_sum_groupLieAlgebraWeight hνχ) A hAinv hA =
      -(2 * π) • ∑ i ∈ s, t i • borelFirstChernClass I G I' M J N h (χ i) := by
  refine (borelAreaHom_bijective J N h).injective (AddMonoidHom.ext fun z ↦ ?_)
  rw [borelAreaHom_curvaturePairing J N hAinv hA s χ t hνχ z, map_smul, map_sum]
  simp only [map_smul, AddMonoidHom.smul_apply, sum_apply,
    borelAreaHom_borelFirstChernClass, smul_eq_mul, neg_mul]

end ChernClass

/-- **Spheres are Borel models for the circle.** Let the circle act smoothly on `M`,
and by scalar multiplication on the unit sphere `S` of a complex inner product space of real
dimension at least three. Then a basic class of degree two on `M` is determined by its integrals
over the classes of `H₂((S × M) ⧸ U(1); ℤ)`. -/
theorem borelAreaHom_circle_sphere_injective {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] {d : ℕ}
    [Fact (Module.finrank ℝ W = d + 1)] (hd : 1 < d) [MulAction Circle M]
    [ContMDiffSMul (𝓡 1) I' ∞ Circle M]
    [SigmaCompactSpace (MulAction.orbitRel.Quotient Circle (Metric.sphere (0 : W) 1 × M))] :
    Injective (borelAreaHom (𝓡 1) Circle I' M (𝓡 d) (Metric.sphere (0 : W) 1)) := by
  have := subsingleton_deRhamCohomology_sphere_one (E := W) hd
  have : Nontrivial W :=
    Module.nontrivial_of_finrank_eq_succ (Fact.out (p := Module.finrank ℝ W = d + 1))
  have : Nonempty (Metric.sphere (0 : W) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  exact borelAreaHom_injective _ _ _ _ _ _

/-- **Spheres are Borel models for locally free circle actions.** Let the circle act smoothly on
`M` with trivial isotropy algebras, and by scalar multiplication on the unit sphere `S` of a complex
inner product space of real dimension at least four. Then every homomorphism
`H₂((S × M) ⧸ U(1); ℤ) → ℝ` gives the integrals of exactly one basic class of degree two on `M`. -/
theorem borelAreaHom_circle_sphere_bijective {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] {d : ℕ}
    [Fact (Module.finrank ℝ W = d + 1)] (hd : 2 < d) [MulAction Circle M]
    [ContMDiffSMul (𝓡 1) I' ∞ Circle M]
    [SigmaCompactSpace (MulAction.orbitRel.Quotient Circle (Metric.sphere (0 : W) 1 × M))]
    (h : ∀ x, (InfinitesimalAction.fundamental (𝓡 1) Circle I' M).isotropy x = ⊥) :
    Bijective (borelAreaHom (𝓡 1) Circle I' M (𝓡 d) (Metric.sphere (0 : W) 1)) := by
  have := subsingleton_deRhamCohomology_sphere (E := W) one_pos (one_lt_two.trans hd)
  have := subsingleton_deRhamCohomology_sphere (E := W) two_pos hd
  have : FiniteDimensional ℝ W := .of_fact_finrank_eq_succ d
  have : PathConnectedSpace (Metric.sphere (0 : W) 1) :=
    pathConnectedSpace_sphere_of_finrank_eq (n := d - 1)
      ((Fact.out (p := Module.finrank ℝ W = d + 1)).trans (by omega)) 0 zero_le_one
  exact borelAreaHom_bijective _ _ h

end Borel

end TauCeti.basicCohomology
