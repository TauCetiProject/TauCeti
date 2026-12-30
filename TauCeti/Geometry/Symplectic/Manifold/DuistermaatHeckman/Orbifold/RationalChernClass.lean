/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient.RationalChernClass
public import TauCeti.Geometry.Manifold.GroupAction.BasicCohomology.RationalChernClass
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree.Torsion
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Chamber.Transport
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Orbifold.ChernClass
public import TauCeti.Topology.Maps.Proper.DualBasis
import TauCeti.Geometry.Manifold.GroupAction.LocallyFree.Connection
import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Chamber.Trivialization
import TauCeti.LinearAlgebra.Dual.Basis
import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Maps.Proper.LocalAtTarget

/-!
# The Duistermaat–Heckman variation through the rational Chern classes of the reduced orbifold

Let a compact Lie group `G` act smoothly on a manifold `M`, preserving a closed two-form `σ`, with a
`G`-invariant moment map `μ : M → 𝔤*`. Over a regular value `c₀` the level `P₀ = μ⁻¹(c₀)` carries a
locally free action, the reduced space `P₀ ⧸ G` is an orbifold, and `P₀ → P₀ ⧸ G` is a principal
`G`-bundle in the sense of orbifolds. Its characteristic classes live in the rational cohomology of
the reduced space: a character `χ : G → U(1)` has a rational first Chern class
`c₁(P₀; χ) ∈ H²(P₀ ⧸ G; ℚ)`. It is written `TauCeti.OrbitCircle.rationalFirstChernClass` when read
in cohomology over `ℚ`, and `TauCeti.orbitRationalFirstChernClass` when read on integral chains with
values in `ℚ`. Both have the same values on `H₂(P₀ ⧸ G; ℤ)`
(`TauCeti.OrbitCircle.integralKronecker_rationalFirstChernClass_eq_singularKronecker`, in
`TauCeti.Topology.VectorBundle.Associated.Circle.OrbitSpace.Comparison`).

This file states the variation of the reduced classes with these classes. Let
`c₁ - c₀ = ∑ᵢ tᵢ L_{χᵢ}` be a real combination of the real weights `L_χ = Im (dχ)` of characters, as
every covector is for a torus. Let `T` be the comparison of the cohomologies of the reduced spaces
at `c₁` and at `c₀`. Then

`∫_z T [ω_{c₁}] = ∫_z [ω_{c₀}] - 2π ∑ᵢ tᵢ ⟨c₁(P₀; χᵢ), pr_* z⟩`.

Here `z` is a class of `H₂((N × P₀) ⧸ G; ℤ)`, for any manifold `N` on which `G` acts freely with
`(N × P₀) ⧸ G` compact, `pr : (N × P₀) ⧸ G → P₀ ⧸ G` is the projection, and `∫_z` is the integral of
the pullback of a basic class to the manifold `(N × P₀) ⧸ G`. The coefficients
`⟨c₁(P₀; χᵢ), pr_* z⟩` do not depend on `c₁`, so the periods of the reduced classes are affine
functions of the value of the moment map.

* **Along a segment** of regular values, `T` is the Gauss–Manin transport
  (`borelAreaHom_gaussManinTransport_basicClass_eq_sub_rationalFirstChernClass`, in the namespace
  `TauCeti.SmoothTwoForm.IsMomentMap`). The form of the identity through the integral classes of the
  Borel model is `TauCeti.SmoothTwoForm.IsMomentMap.borelAreaHom_gaussManinTransport_basicClass`.
* **Over a connected set `U` of values** with a level trivialization, `T` is the transport over `U`
  and the segment from `c₀` to `c₁` need not lie in `U`
  (`borelAreaHom_transport_basicClass_eq_sub_sum_orbitRationalFirstChernClass`, in the namespace
  `TauCeti.IsLevelTrivialization`). When `N` is nonempty with `H¹(N) = 0`, the formula characterizes
  the class `T [ω_{c₁}]` (`TauCeti.IsLevelTrivialization.eq_transport_basicClass_iff`).
* **Over a contractible chamber** `U` of regular values over which `μ` is proper, a level
  trivialization `Θ : P₀ × U → M` extending the inclusion of the level at `c₀` exists, and the
  formula holds for all the classes `[Θ(·, u)^* σ]`, `u ∈ U`
  (`exists_borelAreaHom_basicClass_slice_eq_sub_sum_orbitRationalFirstChernClass`, in the
  namespace `TauCeti.SmoothTwoForm.IsMomentMap`).

Nondegeneracy of `σ` is not used.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268, Section 2.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, Section 2.
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in Mathematics
  171, Cambridge University Press, 2007, Chapters 1 and 2.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Function ProperSMul Set TopologicalSpace
open scoped ContDiff Manifold Real

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c₀ c₁ : Module.Dual ℝ (GroupLieAlgebra I G)}
  {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  {P₀ : Type} [TopologicalSpace P₀] [ChartedSpace H₀ P₀] [IsManifold I₀ ∞ P₀] [MulAction G P₀]
  [ContMDiffSMul I I₀ ∞ G P₀]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {K' : Type} [TopologicalSpace K'] (J' : ModelWithCorners ℝ F' K') [J'.Boundaryless]
  (N : Type) [TopologicalSpace N] [ChartedSpace K' N] [IsManifold J' ∞ N] [MulAction G N]
  [ContMDiffSMul I J' ∞ G N] [IsCancelSMul G N] [T2Space N]
  [CompactSpace (MulAction.orbitRel.Quotient G (N × P₀))]

/-! ### Along a segment of regular values -/

namespace SmoothTwoForm.IsMomentMap

/-- **The Duistermaat–Heckman variation of orbifold reduced classes through rational first Chern
classes.** Let a compact Lie group `G` act smoothly on `M`, preserving a closed two-form `σ`, with a
`G`-invariant moment map `μ`, proper when read in a basis `b` of `𝔤`. Let `dμ_x` be surjective
wherever `μ x` lies on the segment from `c₀` to `c₁`, and let equivariant smooth embeddings
`i₀ : P₀ → M` and `i₁ : P₁ → M` present the levels `μ⁻¹(c₀)` and `μ⁻¹(c₁)`, on which the action need
not be free. Suppose that `c₁ - c₀ = ∑ᵢ tᵢ L_{χᵢ}` is a real combination of the real weights of
finitely many continuous characters `χᵢ : G → U(1)`, and let `G` act freely on a Hausdorff manifold
`N`, with `(N × P₀) ⧸ G` compact.

If `T` is the Gauss–Manin transport from the level at `c₁` to the level at `c₀`, then for every
class `z ∈ H₂((N × P₀) ⧸ G; ℤ)`

`∫_z T [i₁^* σ] = ∫_z [i₀^* σ] - 2π ∑ᵢ tᵢ ⟨c₁^ℚ(P₀, χᵢ), q_* z⟩`,

where the basic classes are integrated after pullback to `N × P₀`, the class
`c₁^ℚ(P₀, χ) ∈ H²(P₀ ⧸ G; ℚ)` is the rational first Chern class of the orbifold line bundle
`P₀ ×_χ ℂ`, and `q : (N × P₀) ⧸ G → P₀ ⧸ G` is induced by the second projection. -/
theorem borelAreaHom_gaussManinTransport_basicClass_eq_sub_rationalFirstChernClass
    {P₁ : Type} [TopologicalSpace P₁] [ChartedSpace H₀ P₁] [IsManifold I₀ ∞ P₁] [MulAction G P₁]
    [ContMDiffSMul I I₀ ∞ G P₁] [BoundarylessManifold J M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hμG : ∀ (g : G) x, μ (g • x) = μ x) {κ : Type*}
    (b : Module.Basis κ ℝ (GroupLieAlgebra I G)) (hμp : IsProperMap fun x i ↦ μ x (b i))
    (hreg : ∀ x, μ x ∈ segment ℝ c₀ c₁ → Surjective (h.differential x))
    {i₀ : P₀ → M} {i₁ : P₁ → M} (hi₀ : Manifold.IsSmoothEmbedding I₀ J ∞ i₀)
    (hi₁ : Manifold.IsSmoothEmbedding I₀ J ∞ i₁) (hi₀G : ∀ (g : G) p, i₀ (g • p) = g • i₀ p)
    (hi₁G : ∀ (g : G) p, i₁ (g • p) = g • i₁ p) (hi₀μ : range i₀ = μ ⁻¹' {c₀})
    (hi₁μ : range i₁ = μ ⁻¹' {c₁}) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {ι : Type*} (s : Finset ι) (χ : ι → G →ₜ* Circle) (t : ι → ℝ)
    (hc : (LinearMap.toContinuousLinearMap (c₁ - c₀) : E →L[ℝ] ℝ) =
      ∑ i ∈ s, t i • (χ i).groupLieAlgebraWeight I)
    (z : secondHomology (MulAction.orbitRel.Quotient G (N × P₀))) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    haveI : T2Space G := I.t2Space_of_lieGroup ∞
    haveI : Finite κ := Module.Finite.finite_basis b
    haveI := hμp.sigmaCompactSpace
    haveI := hi₀.isEmbedding.t2Space
    haveI : CompactSpace P₀ :=
      b.compactSpace_of_isInducing_of_range_eq hμp hi₀.isEmbedding.isInducing hi₀μ
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := I₀) (G := G) (M := P₀) ∞
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := J') (G := G) (M := N) ∞
    haveI := properSMul_of_compactSpace G N
    letI := orbitRelQuotientChartedSpace I G (J'.prod I₀) (N × P₀)
    basicCohomology.borelAreaHom I G I₀ P₀ J' N
        (h.gaussManinTransport hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ 2
          (h.basicClass hσ hσinv hi₁.contMDiff hi₁G fun p ↦
            mem_singleton_iff.1 (hi₁μ.subset (mem_range_self p)))) z =
      basicCohomology.borelAreaHom I G I₀ P₀ J' N
          (h.basicClass hσ hσinv hi₀.contMDiff hi₀G fun p ↦
            mem_singleton_iff.1 (hi₀μ.subset (mem_range_self p))) z -
        2 * π * ∑ i ∈ s, t i *
          (TopCat.of (MulAction.orbitRel.Quotient G P₀)).integralKronecker ℚ 2
            (OrbitCircle.rationalFirstChernClass
              (h.isTorsionOnStabilizers_of_differential_surjective b hμp
                (fun x hx ↦ hreg x (hx ▸ left_mem_segment ℝ c₀ c₁)) hi₀ hi₀G hi₀μ (χ i)))
            ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
                ⟨_, (MulActionHom.snd G N P₀).continuous_orbitRelQuotientMap
                  continuous_snd⟩)).hom z) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : Finite κ := Module.Finite.finite_basis b
  have := hμp.sigmaCompactSpace
  have := hi₀.isEmbedding.t2Space
  have : CompactSpace P₀ :=
    b.compactSpace_of_isInducing_of_range_eq hμp hi₀.isEmbedding.isInducing hi₀μ
  have := ContMDiffSMul.continuousSMul (I := I) (I' := I₀) (G := G) (M := P₀) ∞
  have := ContMDiffSMul.continuousSMul (I := I) (I' := J') (G := G) (M := N) ∞
  have := properSMul_of_compactSpace G N
  rw [h.borelAreaHom_gaussManinTransport_basicClass J' N hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ
    hσ hσinv s χ t hc z]
  congr! 4 with i
  rw [ProperSMul.integralKronecker_rationalFirstChernClass I (J'.prod I₀) (MulActionHom.snd G N P₀)
    continuous_snd, Rat.cast_intCast]

end SmoothTwoForm.IsMomentMap

variable [J.Boundaryless]

/-! ### Over a connected set of values -/

namespace IsLevelTrivialization

section Transport

variable [CompactSpace P₀] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {P : Type} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P]
  [MulAction G P] [ContMDiffSMul I I' ∞ G P]
  {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  {H₁ : Type} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {P₁ : Type} [TopologicalSpace P₁] [ChartedSpace H₁ P₁] [IsManifold I₁ ∞ P₁] [MulAction G P₁]
  [ContMDiffSMul I I₁ ∞ G P₁]
  {κ : Type*} [Fintype κ] {b : Module.Basis κ ℝ (GroupLieAlgebra I G)} {U : Opens (κ → ℝ)}
  [PreconnectedSpace U] {u₀ u₁ : U} {Θ : P × U → M}
  (hΘ : IsLevelTrivialization J I' μ b U Θ)
  (hu₀ : ∀ i, c₀ (b i) = (u₀ : κ → ℝ) i) (hu₁ : ∀ i, c₁ (b i) = (u₁ : κ → ℝ) i)
  {i₀ : P₀ → M} {i₁ : P₁ → M} (hi₀ : Manifold.IsSmoothEmbedding I₀ J ∞ i₀)
  (hi₁ : Manifold.IsSmoothEmbedding I₁ J ∞ i₁) (hi₀G : ∀ (g : G) p, i₀ (g • p) = g • i₀ p)
  (hi₁G : ∀ (g : G) p, i₁ (g • p) = g • i₁ p) (hi₀μ : range i₀ = μ ⁻¹' {c₀})
  (hi₁μ : range i₁ = μ ⁻¹' {c₁})
  (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
  (hreg : ∀ x, μ x = c₀ → Surjective (h.differential x)) (hσ : σ.IsClosed)
  (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
    (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
  {ι : Type*} (s : Finset ι) (χ : ι → G →ₜ* Circle) (t : ι → ℝ)
  (hc : (LinearMap.toContinuousLinearMap (c₁ - c₀) : E →L[ℝ] ℝ) =
    ∑ i ∈ s, t i • (χ i).groupLieAlgebraWeight I)

include hreg hc

/-- **The Duistermaat–Heckman variation over a connected set of values, through the rational Chern
classes of the reduced orbifold.** Let `Θ` be a level trivialization over a connected open set `U`
of values of the moment map `μ` of a closed invariant two-form `σ`. Let the level at the regular
value `c₀` be presented by `i₀ : P₀ → M`, with `P₀` compact, and the level at `c₁` by
`i₁ : P₁ → M`. Let `G` act smoothly and freely on a Hausdorff manifold `N` with `(N × P₀) ⧸ G`
compact. If `c₁ - c₀ = ∑ᵢ tᵢ L_{χᵢ}` is a real combination of the real weights of characters, then
the transport `T` over `U` from the level at `c₁` to the level at `c₀` satisfies

`∫_z T [i₁^* σ] = ∫_z [i₀^* σ] - 2π ∑ᵢ tᵢ ⟨c₁(P₀; χᵢ), pr_* z⟩`

for every `z ∈ H₂((N × P₀) ⧸ G; ℤ)`. The segment from `c₀` to `c₁` need not lie in `U`. If the level
at `c₀` is nonempty, the hypotheses force the coadjoint action of `G` to be trivial. -/
theorem borelAreaHom_transport_basicClass_eq_sub_sum_orbitRationalFirstChernClass
    (z : secondHomology (MulAction.orbitRel.Quotient G (N × P₀))) :
    haveI := hi₀.isEmbedding.t2Space
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := I₀) (G := G) (M := P₀) ∞
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := J') (G := G) (M := N) ∞
    haveI := properSMul_of_compactSpace G N
    basicCohomology.borelAreaHom I G I₀ P₀ J' N
        (hΘ.transport hu₀ hu₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ 2
          (h.basicClass hσ hσinv hi₁.contMDiff hi₁G fun p ↦
            mem_singleton_iff.1 (hi₁μ.subset (mem_range_self p)))) z =
      basicCohomology.borelAreaHom I G I₀ P₀ J' N
          (h.basicClass hσ hσinv hi₀.contMDiff hi₀G fun p ↦
            mem_singleton_iff.1 (hi₀μ.subset (mem_range_self p))) z -
        2 * π * ∑ i ∈ s, t i *
          (((TopCat.of (MulAction.orbitRel.Quotient G P₀)).singularKronecker ℤ 2
            (orbitRationalFirstChernClass P₀ (χ i))).hom
              ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).map
                  (TopCat.ofHom (BalancedProduct.orbitProjContinuousMap G N P₀))).hom z) : ℚ) := by
  have := hi₀.isEmbedding.t2Space
  have := ContMDiffSMul.continuousSMul (I := I) (I' := I₀) (G := G) (M := P₀) ∞
  have := ContMDiffSMul.continuousSMul (I := I) (I' := J') (G := G) (M := N) ∞
  have := properSMul_of_compactSpace G N
  have hμ₀ (p : P₀) : μ (i₀ p) = c₀ := mem_singleton_iff.1 (hi₀μ.subset (mem_range_self p))
  -- The action on the level over the regular value `c₀` is locally free, so it has a connection.
  obtain ⟨A, hAinv, hA⟩ :=
    exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg (I := I) (G := G)
      (I' := I₀) (M := P₀) fun p ↦ h.isotropy_fundamental_eq_bot_of_differential_surjective
        ((hi₀.contMDiff p).mdifferentiableAt (by simp)) (hi₀G · p) (hreg _ (hμ₀ p))
  rw [hΘ.transport_basicClass_of_differential_surjective hu₀ hu₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ h
      hreg hσ hσinv (Lie.coadjointRepresentation_eq_self_of_eq_sum_groupLieAlgebraWeight hc) hAinv
      hA, map_add, add_apply,
    basicCohomology.borelAreaHom_curvaturePairing_eq_orbitRationalFirstChernClass J' N hAinv hA s χ
      t hc z, sub_eq_add_neg]

omit [CompactSpace P₀] in
/-- **The rational Chern classes of the reduced orbifold determine the transported reduced class.**
In the setting of `borelAreaHom_transport_basicClass_eq_sub_sum_orbitRationalFirstChernClass`, let
`N` be nonempty with `H¹(N) = 0`. Then the transport over `U` of the reduced class at `c₁` is the
only basic class `a` of degree two on `P₀` with

`∫_z a = ∫_z [i₀^* σ] - 2π ∑ᵢ tᵢ ⟨c₁(P₀; χᵢ), pr_* z⟩`

for every `z ∈ H₂((N × P₀) ⧸ G; ℤ)`. The level `P₀` is compact because `N` is nonempty and
`(N × P₀) ⧸ G` is compact. -/
theorem eq_transport_basicClass_iff [Nonempty N] [Subsingleton (deRhamCohomology J' N 1)]
    (a : basicCohomology I G I₀ P₀ 2) :
    haveI := hi₀.isEmbedding.t2Space
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := I₀) (G := G) (M := P₀) ∞
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := J') (G := G) (M := N) ∞
    haveI := properSMul_of_compactSpace G N
    a = hΘ.transport hu₀ hu₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ 2
        (h.basicClass hσ hσinv hi₁.contMDiff hi₁G fun p ↦
          mem_singleton_iff.1 (hi₁μ.subset (mem_range_self p))) ↔
      ∀ z : secondHomology (MulAction.orbitRel.Quotient G (N × P₀)),
        basicCohomology.borelAreaHom I G I₀ P₀ J' N a z =
          basicCohomology.borelAreaHom I G I₀ P₀ J' N
              (h.basicClass hσ hσinv hi₀.contMDiff hi₀G fun p ↦
                mem_singleton_iff.1 (hi₀μ.subset (mem_range_self p))) z -
            2 * π * ∑ i ∈ s, t i *
              (((TopCat.of (MulAction.orbitRel.Quotient G P₀)).singularKronecker ℤ 2
                (orbitRationalFirstChernClass P₀ (χ i))).hom
                  ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                    (ModuleCat.of ℤ (ULift.{0} ℤ))).map
                      (TopCat.ofHom (BalancedProduct.orbitProjContinuousMap G N P₀))).hom z) :
                        ℚ) := by
  have := hi₀.isEmbedding.t2Space
  have := ContMDiffSMul.continuousSMul (I := I) (I' := I₀) (G := G) (M := P₀) ∞
  have := ContMDiffSMul.continuousSMul (I := I) (I' := J') (G := G) (M := N) ∞
  have := properSMul_of_compactSpace G N
  -- The orbit map of a compact group is proper, so `N × P₀` is compact, and hence so is `P₀`.
  have : CompactSpace (N × P₀) := MulAction.isProperMap_quotientMk_of_compactSpace (G := G)
    |>.compactSpace
  have : CompactSpace P₀ := Prod.snd_surjective (α := N).compactSpace continuous_snd
  have hT := hΘ.borelAreaHom_transport_basicClass_eq_sub_sum_orbitRationalFirstChernClass J' N hu₀
    hu₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ h hreg hσ hσinv s χ t hc
  refine ⟨fun ha z ↦ ha ▸ hT z, fun ha ↦
    basicCohomology.borelAreaHom_injective I G I₀ P₀ J' N (AddMonoidHom.ext fun z ↦ ?_)⟩
  rw [ha z, hT z]

end Transport

end IsLevelTrivialization

/-! ### Over a contractible chamber -/

namespace SmoothTwoForm.IsMomentMap

/-- **The Duistermaat–Heckman variation over a contractible chamber.** Let a compact Lie group `G`
act smoothly on a σ-compact manifold `M`, preserving a closed two-form `σ`, with a `G`-invariant
moment map `μ`. Let `U` be a contractible open set of values, in the coordinates of a basis `b` of
`𝔤`, which are regular and over which `μ` is proper, and let `i₀ : P₀ → M` present the level at a
value `c₀` with coordinates `u₀ ∈ U`. Let `G` act smoothly and freely on a Hausdorff manifold `N`
with `(N × P₀) ⧸ G` compact. Then there is a level trivialization `Θ : P₀ × U → M` extending `i₀`,
and for every `u ∈ U`, the coordinates of a value `c` with `c - c₀ = ∑ᵢ tᵢ L_{χᵢ}`, and every
`z ∈ H₂((N × P₀) ⧸ G; ℤ)`

`∫_z [Θ(·, u)^* σ] = ∫_z [i₀^* σ] - 2π ∑ᵢ tᵢ ⟨c₁(P₀; χᵢ), pr_* z⟩`.

So the reduced classes over the whole chamber, read on the level at `c₀`, have periods which are
affine in the value, with slope given by the rational first Chern classes of the orbifold principal
bundle `P₀ → P₀ ⧸ G`. -/
theorem exists_borelAreaHom_basicClass_slice_eq_sub_sum_orbitRationalFirstChernClass
    [SigmaCompactSpace M] (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hμG : ∀ (g : G) x, μ (g • x) = μ x) {κ : Type*} [Fintype κ]
    (b : Module.Basis κ ℝ (GroupLieAlgebra I G)) {U : Opens (κ → ℝ)} [ContractibleSpace U]
    (hμp : IsProperMap ((U : Set (κ → ℝ)).restrictPreimage fun x i ↦ μ x (b i)))
    (hreg : ∀ x, (fun i ↦ μ x (b i)) ∈ U → Surjective (h.differential x))
    {u₀ : U} (hu₀ : ∀ i, c₀ (b i) = (u₀ : κ → ℝ) i) {i₀ : P₀ → M}
    (hi₀ : Manifold.IsSmoothEmbedding I₀ J ∞ i₀) (hi₀G : ∀ (g : G) p, i₀ (g • p) = g • i₀ p)
    (hi₀μ : range i₀ = μ ⁻¹' {c₀}) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    haveI := hi₀.isEmbedding.t2Space
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := I₀) (G := G) (M := P₀) ∞
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := J') (G := G) (M := N) ∞
    haveI := properSMul_of_compactSpace G N
    ∃ (Θ : P₀ × U → M) (hΘ : IsLevelTrivialization J I₀ μ b U Θ), (∀ p, Θ (p, u₀) = i₀ p) ∧
      ∀ (u : U) (c : Module.Dual ℝ (GroupLieAlgebra I G)) (hu : ∀ i, c (b i) = (u : κ → ℝ) i)
        {ι : Type*} (s : Finset ι) (χ : ι → G →ₜ* Circle) (t : ι → ℝ),
        (LinearMap.toContinuousLinearMap (c - c₀) : E →L[ℝ] ℝ) =
          ∑ i ∈ s, t i • (χ i).groupLieAlgebraWeight I →
        ∀ z : secondHomology (MulAction.orbitRel.Quotient G (N × P₀)),
          basicCohomology.borelAreaHom I G I₀ P₀ J' N
              (h.basicClass hσ hσinv (hΘ.isSmoothEmbedding_slice u).contMDiff
                (fun g p ↦ hΘ.map_smul g p u) fun p ↦
                  mem_singleton_iff.1 ((hΘ.range_slice hu).subset (mem_range_self p))) z =
            basicCohomology.borelAreaHom I G I₀ P₀ J' N
                (h.basicClass hσ hσinv hi₀.contMDiff hi₀G fun p ↦
                  mem_singleton_iff.1 (hi₀μ.subset (mem_range_self p))) z -
              2 * π * ∑ i ∈ s, t i *
                (((TopCat.of (MulAction.orbitRel.Quotient G P₀)).singularKronecker ℤ 2
                  (orbitRationalFirstChernClass P₀ (χ i))).hom
                    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                      (ModuleCat.of ℤ (ULift.{0} ℤ))).map
                        (TopCat.ofHom (BalancedProduct.orbitProjContinuousMap G N P₀))).hom z) :
                          ℚ) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := hi₀.isEmbedding.t2Space
  have := ContMDiffSMul.continuousSMul (I := I) (I' := I₀) (G := G) (M := P₀) ∞
  have := ContMDiffSMul.continuousSMul (I := I) (I' := J') (G := G) (M := N) ∞
  have := properSMul_of_compactSpace G N
  have := ContMDiffSMul.continuousSMul (I := I) (I' := J) (G := G) (M := M) ∞
  -- The level at `c₀` is compact, because the moment map is proper over the chamber.
  have : CompactSpace P₀ := hμp.compactSpace_of_isInducing_of_restrictPreimage
    hi₀.isEmbedding.isInducing u₀.property
    (by rw [hi₀μ, b.preimage_singleton_eq_preimage_apply, funext hu₀])
  obtain ⟨Θ, hΘ, hΘ₀⟩ := h.exists_isLevelTrivialization_of_contractibleSpace hμG b hμp hreg hu₀ hi₀
    hi₀μ hi₀G
  obtain rfl : (fun p ↦ Θ (p, u₀)) = i₀ := funext hΘ₀
  refine ⟨Θ, hΘ, hΘ₀, fun u c hu ι s χ t hc z ↦ ?_⟩
  have H := hΘ.borelAreaHom_transport_basicClass_eq_sub_sum_orbitRationalFirstChernClass J' N hu₀ hu
    hi₀ (hΘ.isSmoothEmbedding_slice u) hi₀G (fun g p ↦ hΘ.map_smul g p u) hi₀μ (hΘ.range_slice hu) h
    (fun x hx ↦ hreg x (by simp only [hx, hu₀]; exact u₀.property)) hσ hσinv s χ t hc z
  rwa [IsLevelTrivialization.transport_def, hΘ.basicCohomologyEquiv_slice,
    hΘ.basicCohomologyEquiv_slice] at H

end SmoothTwoForm.IsMomentMap

end TauCeti
