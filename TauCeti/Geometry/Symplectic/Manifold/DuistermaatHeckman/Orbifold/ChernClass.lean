/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.BasicCohomology.Borel
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.BasicCohomology
import TauCeti.Geometry.Manifold.GroupAction.LocallyFree.Connection
import TauCeti.Topology.Maps.Proper.DualBasis

/-!
# The Duistermaat–Heckman variation of orbifold reduced spaces through first Chern classes

Let a compact Lie group `G` act smoothly on a Hausdorff boundaryless manifold `M`, preserving a
closed two-form `σ`, with a `G`-invariant proper moment map `μ : M → 𝔤*`, `ι_{ξ_M} σ = d μ_ξ`, and
let the segment `[c₀, c₁]` of `𝔤*` consist of regular values. The action on the levels over the
segment is locally free but in general not free, so the reduced spaces are orbifolds. Present the
levels by equivariant embeddings `i₀ : P₀ → M` and `i₁ : P₁ → M`. The reduced classes `[i₀^* σ]`,
`[i₁^* σ]` live in the basic cohomology of `P₀` and `P₁`, the Gauss–Manin transport `T` compares
them, and `T [i₁^* σ] - [i₀^* σ]` is the class of `⟨c₁ - c₀, dA⟩` for a connection form `A` of the
level (`TauCeti.SmoothTwoForm.IsMomentMap.gaussManinTransport_basicClass_of_connection`).

This file expresses that difference through first Chern classes, without assuming the action on the
level free. The principal bundle `P₀ → P₀ ⧸ G` exists only in the orbifold sense, and its Chern
classes live in the rational cohomology of `P₀ ⧸ G`. To work with integral cohomology, let `N` be a
Hausdorff manifold on which `G` acts freely, and so properly, with `(N × P₀) ⧸ G` compact. Then
`N × P₀ → (N × P₀) ⧸ G` is an honest principal bundle over a compact manifold, a finite-dimensional
model of the Borel construction of `P₀`, and a basic class on `P₀` has integrals over the classes
`z ∈ H₂((N × P₀) ⧸ G; ℤ)` (`TauCeti.basicCohomology.borelAreaHom`). If
`c₁ - c₀ = ∑ᵢ tᵢ L_{χᵢ}` is a real combination of the real weights `L_χ = Im (dχ)` of characters
`χᵢ : G → U(1)`, as every covector is for a torus, then

`∫_z T [i₁^* σ] = ∫_z [i₀^* σ] - 2π ∑ᵢ tᵢ ⟨c₁((N × P₀) ×_{χᵢ} ℂ), z⟩`

(`TauCeti.SmoothTwoForm.IsMomentMap.borelAreaHom_gaussManinTransport_basicClass`). When `N` is
nonempty and `H¹(N) = 0` these equations determine the class `T [i₁^* σ]`
(`TauCeti.SmoothTwoForm.IsMomentMap.eq_gaussManinTransport_basicClass_iff`), so no information is
lost by reading it on the Borel model. For the circle one may take for `N` an odd-dimensional sphere
of dimension at least three. The rational images of the Chern classes on the Borel model are
pulled back from rational first Chern classes of the reduced orbifold `P₀ ⧸ G`. The formula in terms
of those is `borelAreaHom_gaussManinTransport_basicClass_eq_sub_rationalFirstChernClass`, in the
namespace `TauCeti.SmoothTwoForm.IsMomentMap`. It is in the module
`TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Orbifold.RationalChernClass`, together with
its versions over connected sets of values and contractible chambers.

When moreover `N` is connected and `H²(N) = 0`, the Chern numbers above are the integrals of real
first Chern classes `c₁(χᵢ)` in the basic cohomology of `P₀`
(`TauCeti.basicCohomology.borelFirstChernClass`), and the variation is an identity there:

`T [i₁^* σ] = [i₀^* σ] - 2π ∑ᵢ tᵢ c₁(χᵢ)`

(`gaussManinTransport_basicClass_eq_sub_sum_borelFirstChernClass`, in the same namespace).

The connection form does not appear in the statements. It exists because the action on a level of
regular values is locally free
(`TauCeti.SmoothTwoForm.IsMomentMap.isotropy_eq_bot_of_differential_surjective`), for which
nondegeneracy of `σ` is not needed. When `G` acts freely on the levels, the corresponding statement
over the reduced manifold itself is
`TauCeti.SmoothTwoForm.IsMomentMap.exists_areaHom_mpullback_eq_sub_sum_characterFirstChernClass`.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, Section 2.
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in Mathematics
  171, Cambridge University Press, 2007, Chapter 1.
-/

public section

noncomputable section

open Set Function ProperSMul
open scoped ContDiff Manifold Real

namespace TauCeti.SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
  [BoundarylessManifold J M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c₀ c₁ : Module.Dual ℝ (GroupLieAlgebra I G)}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {P₀ : Type} [TopologicalSpace P₀] [ChartedSpace H' P₀] [IsManifold I' ∞ P₀] [MulAction G P₀]
  [ContMDiffSMul I I' ∞ G P₀]
  {P₁ : Type} [TopologicalSpace P₁] [ChartedSpace H' P₁] [IsManifold I' ∞ P₁] [MulAction G P₁]
  [ContMDiffSMul I I' ∞ G P₁]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {K' : Type} [TopologicalSpace K'] (J' : ModelWithCorners ℝ F' K') [J'.Boundaryless]
  (N : Type) [TopologicalSpace N] [ChartedSpace K' N] [IsManifold J' ∞ N] [MulAction G N]
  [ContMDiffSMul I J' ∞ G N] [IsCancelSMul G N] [T2Space N]
  [CompactSpace (MulAction.orbitRel.Quotient G (N × P₀))]

variable (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
  (hμG : ∀ (g : G) x, μ (g • x) = μ x) {κ : Type*}
  (b : Module.Basis κ ℝ (GroupLieAlgebra I G)) (hμp : IsProperMap fun x i ↦ μ x (b i))
  (hreg : ∀ x, μ x ∈ segment ℝ c₀ c₁ → Surjective (h.differential x))
  {i₀ : P₀ → M} {i₁ : P₁ → M} (hi₀ : Manifold.IsSmoothEmbedding I' J ∞ i₀)
  (hi₁ : Manifold.IsSmoothEmbedding I' J ∞ i₁) (hi₀G : ∀ (g : G) p, i₀ (g • p) = g • i₀ p)
  (hi₁G : ∀ (g : G) p, i₁ (g • p) = g • i₁ p) (hi₀μ : range i₀ = μ ⁻¹' {c₀})
  (hi₁μ : range i₁ = μ ⁻¹' {c₁})

omit [I.Boundaryless] [CompactSpace G] [T2Space M] [BoundarylessManifold J M] [I'.Boundaryless] in
include hreg hi₀ hi₀G hi₀μ in
/-- **The action on an end level is locally free.** If `dμ_x` is surjective wherever `μ x` lies on
the segment from `c₀` to `c₁`, then the action on a level `P₀` presenting `μ⁻¹(c₀)` has trivial
isotropy algebras. -/
theorem isotropy_fundamental_eq_bot_of_forall_mem_segment (p : P₀) :
    (InfinitesimalAction.fundamental I G I' P₀).isotropy p = ⊥ :=
  h.isotropy_fundamental_eq_bot_of_differential_surjective
    (hi₀.contMDiff.mdifferentiableAt (by simp)) (hi₀G · p) <| hreg _ <|
      mem_singleton_iff.1 (hi₀μ.subset (mem_range_self p)) ▸ left_mem_segment ℝ c₀ c₁

/-- **The Duistermaat–Heckman variation of orbifold reduced classes through first Chern classes.**
Let a compact Lie group `G` act smoothly on `M`, preserving a closed two-form `σ`, with a
`G`-invariant moment map `μ`, proper when read in a basis `b` of `𝔤`. Let `dμ_x` be surjective
wherever `μ x` lies on the segment from `c₀` to `c₁`, and let equivariant smooth embeddings
`i₀ : P₀ → M` and `i₁ : P₁ → M` present the levels `μ⁻¹(c₀)` and `μ⁻¹(c₁)`, on which the action need
not be free. Suppose that `c₁ - c₀ = ∑ᵢ tᵢ L_{χᵢ}` is a real combination of the real weights of
finitely many continuous characters `χᵢ : G → U(1)`, and let `G` act freely on a Hausdorff manifold
`N`, with `(N × P₀) ⧸ G` compact.

If `T` is the Gauss–Manin transport from the level at `c₁` to the level at `c₀`, then for every
class `z ∈ H₂((N × P₀) ⧸ G; ℤ)`

`∫_z T [i₁^* σ] = ∫_z [i₀^* σ] - 2π ∑ᵢ tᵢ ⟨c₁((N × P₀) ×_{χᵢ} ℂ), z⟩`,

where the basic classes are integrated after pullback to `N × P₀` and `(N × P₀) ×_χ ℂ` is the
quotient of `(N × P₀) × ℂ` by `(q, w) ∼ (g • q, χ(g) w)`. -/
theorem borelAreaHom_gaussManinTransport_basicClass (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {ι : Type*} (s : Finset ι) (χ : ι → G →ₜ* Circle) (t : ι → ℝ)
    (hc : (LinearMap.toContinuousLinearMap (c₁ - c₀) : E →L[ℝ] ℝ) =
      ∑ i ∈ s, t i • (χ i).groupLieAlgebraWeight I)
    (z : secondHomology (MulAction.orbitRel.Quotient G (N × P₀))) :
    haveI : T2Space G := I.t2Space_of_lieGroup ∞
    haveI : Finite κ := Module.Finite.finite_basis b
    haveI := hμp.sigmaCompactSpace
    haveI := hi₀.isEmbedding.t2Space
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := P₀) ∞
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := J') (G := G) (M := N) ∞
    haveI := properSMul_of_compactSpace G N
    letI := orbitRelQuotientChartedSpace I G (J'.prod I') (N × P₀)
    letI := orbitRelFiberBundle I G (J'.prod I') (N × P₀)
    haveI := principalBundle_orbitRelFiber (I := I) (G := G) (I' := J'.prod I') (M := N × P₀)
    basicCohomology.borelAreaHom I G I' P₀ J' N
        (h.gaussManinTransport hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ 2
          (h.basicClass hσ hσinv hi₁.contMDiff hi₁G fun p ↦
            mem_singleton_iff.1 (hi₁μ.subset (mem_range_self p)))) z =
      basicCohomology.borelAreaHom I G I' P₀ J' N
          (h.basicClass hσ hσinv hi₀.contMDiff hi₀G fun p ↦
            mem_singleton_iff.1 (hi₀μ.subset (mem_range_self p))) z -
        2 * π * ∑ i ∈ s, t i *
          (((TopCat.of (MulAction.orbitRel.Quotient G (N × P₀))).singularKronecker ℤ 2
            (PrincipalBundle.characterFirstChernClass (orbitRelFiber G (N × P₀))
              (χ i))).hom z).down := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : Finite κ := Module.Finite.finite_basis b
  have := hμp.sigmaCompactSpace
  have := hi₀.isEmbedding.t2Space
  have := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := P₀) ∞
  have := ContMDiffSMul.continuousSMul (I := I) (I' := J') (G := G) (M := N) ∞
  have := properSMul_of_compactSpace G N
  have hcG := Lie.coadjointRepresentation_eq_self_of_eq_sum_groupLieAlgebraWeight hc
  -- The level over `c₀` is compact, because the moment map is proper.
  have : CompactSpace P₀ :=
    b.compactSpace_of_isInducing_of_range_eq hμp hi₀.isEmbedding.isInducing hi₀μ
  -- The action on the level over the regular value `c₀` is locally free, so it has a connection.
  obtain ⟨A, hAinv, hA⟩ :=
    TauCeti.exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg
      (h.isotropy_fundamental_eq_bot_of_forall_mem_segment hreg hi₀ hi₀G hi₀μ)
  rw [h.gaussManinTransport_basicClass_of_connection hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ hσ
    hσinv hcG hAinv hA, map_add, add_apply,
    basicCohomology.borelAreaHom_curvaturePairing J' N hAinv hA s χ t hc z, sub_eq_add_neg]

/-- **The first Chern classes determine the transported reduced class.** In the setting of
`TauCeti.SmoothTwoForm.IsMomentMap.borelAreaHom_gaussManinTransport_basicClass`, let `N` be nonempty
with `H¹(N) = 0`. Then the Gauss–Manin transport of the reduced class at `c₁` is the only basic
class `a` of degree two on `P₀` with

`∫_z a = ∫_z [i₀^* σ] - 2π ∑ᵢ tᵢ ⟨c₁((N × P₀) ×_{χᵢ} ℂ), z⟩`

for every `z ∈ H₂((N × P₀) ⧸ G; ℤ)`. -/
theorem eq_gaussManinTransport_basicClass_iff [Nonempty N]
    [Subsingleton (deRhamCohomology J' N 1)] (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {ι : Type*} (s : Finset ι) (χ : ι → G →ₜ* Circle) (t : ι → ℝ)
    (hc : (LinearMap.toContinuousLinearMap (c₁ - c₀) : E →L[ℝ] ℝ) =
      ∑ i ∈ s, t i • (χ i).groupLieAlgebraWeight I) (a : basicCohomology I G I' P₀ 2) :
    haveI : T2Space G := I.t2Space_of_lieGroup ∞
    haveI : Finite κ := Module.Finite.finite_basis b
    haveI := hμp.sigmaCompactSpace
    haveI := hi₀.isEmbedding.t2Space
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := P₀) ∞
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := J') (G := G) (M := N) ∞
    haveI := properSMul_of_compactSpace G N
    letI := orbitRelQuotientChartedSpace I G (J'.prod I') (N × P₀)
    letI := orbitRelFiberBundle I G (J'.prod I') (N × P₀)
    haveI := principalBundle_orbitRelFiber (I := I) (G := G) (I' := J'.prod I') (M := N × P₀)
    a = h.gaussManinTransport hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ 2
        (h.basicClass hσ hσinv hi₁.contMDiff hi₁G fun p ↦
          mem_singleton_iff.1 (hi₁μ.subset (mem_range_self p))) ↔
      ∀ z : secondHomology (MulAction.orbitRel.Quotient G (N × P₀)),
        basicCohomology.borelAreaHom I G I' P₀ J' N a z =
          basicCohomology.borelAreaHom I G I' P₀ J' N
              (h.basicClass hσ hσinv hi₀.contMDiff hi₀G fun p ↦
                mem_singleton_iff.1 (hi₀μ.subset (mem_range_self p))) z -
            2 * π * ∑ i ∈ s, t i *
              (((TopCat.of (MulAction.orbitRel.Quotient G (N × P₀))).singularKronecker ℤ 2
                (PrincipalBundle.characterFirstChernClass (orbitRelFiber G (N × P₀))
                  (χ i))).hom z).down := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : Finite κ := Module.Finite.finite_basis b
  have := hμp.sigmaCompactSpace
  have := hi₀.isEmbedding.t2Space
  have := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := P₀) ∞
  have := ContMDiffSMul.continuousSMul (I := I) (I' := J') (G := G) (M := N) ∞
  have := properSMul_of_compactSpace G N
  have hT := h.borelAreaHom_gaussManinTransport_basicClass J' N hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G
    hi₀μ hi₁μ hσ hσinv s χ t hc
  refine ⟨fun ha z ↦ ha ▸ hT z, fun ha ↦
    basicCohomology.borelAreaHom_injective I G I' P₀ J' N (AddMonoidHom.ext fun z ↦ ?_)⟩
  rw [ha z, hT z]

/-- **The Duistermaat–Heckman variation as an identity of reduced classes.** In the setting of
`TauCeti.SmoothTwoForm.IsMomentMap.borelAreaHom_gaussManinTransport_basicClass`, let `N` be
connected with `H¹(N) = H²(N) = 0`. Then the characters `χᵢ` have real first Chern classes `c₁(χᵢ)`
in the basic cohomology of the level `P₀`, although the action on it need not be free, and

`T [i₁^* σ] = [i₀^* σ] - 2π ∑ᵢ tᵢ c₁(χᵢ)`

in the basic cohomology of `P₀`. -/
theorem gaussManinTransport_basicClass_eq_sub_sum_borelFirstChernClass [ConnectedSpace N]
    [Subsingleton (deRhamCohomology J' N 1)] [Subsingleton (deRhamCohomology J' N 2)]
    (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {ι : Type*} (s : Finset ι) (χ : ι → G →ₜ* Circle) (t : ι → ℝ)
    (hc : (LinearMap.toContinuousLinearMap (c₁ - c₀) : E →L[ℝ] ℝ) =
      ∑ i ∈ s, t i • (χ i).groupLieAlgebraWeight I) :
    haveI : T2Space G := I.t2Space_of_lieGroup ∞
    haveI : Finite κ := Module.Finite.finite_basis b
    haveI := hμp.sigmaCompactSpace
    haveI := hi₀.isEmbedding.t2Space
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := J') (G := G) (M := N) ∞
    haveI := properSMul_of_compactSpace G N
    h.gaussManinTransport hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ 2
        (h.basicClass hσ hσinv hi₁.contMDiff hi₁G fun p ↦
          mem_singleton_iff.1 (hi₁μ.subset (mem_range_self p))) =
      h.basicClass hσ hσinv hi₀.contMDiff hi₀G
          (fun p ↦ mem_singleton_iff.1 (hi₀μ.subset (mem_range_self p))) -
        (2 * π) • ∑ i ∈ s, t i • basicCohomology.borelFirstChernClass I G I' P₀ J' N
          (h.isotropy_fundamental_eq_bot_of_forall_mem_segment hreg hi₀ hi₀G hi₀μ) (χ i) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : Finite κ := Module.Finite.finite_basis b
  have := hμp.sigmaCompactSpace
  have := hi₀.isEmbedding.t2Space
  have : CompactSpace P₀ :=
    b.compactSpace_of_isInducing_of_range_eq hμp hi₀.isEmbedding.isInducing hi₀μ
  have := ContMDiffSMul.continuousSMul (I := I) (I' := J') (G := G) (M := N) ∞
  have := properSMul_of_compactSpace G N
  have hfree := h.isotropy_fundamental_eq_bot_of_forall_mem_segment hreg hi₀ hi₀G hi₀μ
  obtain ⟨A, hAinv, hA⟩ :=
    TauCeti.exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg hfree
  rw [h.gaussManinTransport_basicClass_of_connection hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ hσ
    hσinv (Lie.coadjointRepresentation_eq_self_of_eq_sum_groupLieAlgebraWeight hc) hAinv hA,
    basicCohomology.curvaturePairing_eq_neg_two_pi_smul_sum_borelFirstChernClass J' N hfree hAinv
      hA s χ t hc, neg_smul, sub_eq_add_neg]

end TauCeti.SmoothTwoForm.IsMomentMap
