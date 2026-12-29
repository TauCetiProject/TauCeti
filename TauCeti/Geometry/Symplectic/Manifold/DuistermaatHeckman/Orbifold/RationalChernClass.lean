/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Stabilizer.Torsion
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient.RationalChernClass
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Level.Transport
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Orbifold.ChernClass
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree.Connection

/-!
# The Duistermaat–Heckman variation through rational orbifold Chern classes

Let a compact Lie group `G` act smoothly on a Hausdorff boundaryless manifold `M`, preserving a
closed two-form `σ`, with a `G`-invariant proper moment map `μ : M → 𝔤*`, and let the segment
`[c₀, c₁]` of `𝔤*` consist of regular values. The action on the level `P₀` at `c₀` is locally free,
and the reduced space `P₀ ⧸ G` is an orbifold, over which a character `χ : G → U(1)` has an orbifold
line bundle `P₀ ×_χ ℂ`. Its rational first Chern class `c₁^ℚ(P₀, χ) ∈ H²(P₀ ⧸ G; ℚ)`
(`TauCeti.OrbitCircle.rationalFirstChernClass`) is a class on the reduced orbifold itself.

This file expresses the variation of the reduced classes through these classes. Let
`c₁ - c₀ = ∑ᵢ tᵢ L_{χᵢ}` be a real combination of the real weights `L_χ = Im (dχ)` of characters, as
every covector is for a torus, let `T` be the Gauss–Manin transport of basic classes from the level
at `c₁` to the level at `c₀`, and let `G` act freely on a manifold `N` with `(N × P₀) ⧸ G` compact.
Then

`∫_z T [i₁^* σ] = ∫_z [i₀^* σ] - 2π ∑ᵢ tᵢ ⟨c₁^ℚ(P₀, χᵢ), q_* z⟩`

for every `z ∈ H₂((N × P₀) ⧸ G; ℤ)`, where `q : (N × P₀) ⧸ G → P₀ ⧸ G` is induced by the projection.
Here `∫_z` of a basic class of `P₀` is the integral of its pullback to the Borel model
(`TauCeti.basicCohomology.borelAreaHom`). The form of the identity through the integral classes of
the Borel model is
`TauCeti.SmoothTwoForm.IsMomentMap.borelAreaHom_gaussManinTransport_basicClass`.

As `c₀` and `c₁` may be any two points of a convex set of regular values, the formula describes the
variation over the whole of such a chamber.

## Main results

The results are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `isTorsionOnStabilizers_of_differential_surjective`: every character is torsion on the
  stabilizers of a regular level of a proper moment map.
* `borelAreaHom_gaussManinTransport_basicClass_eq_sub_rationalFirstChernClass`: the variation
  formula.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, Section 2.
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in Mathematics
  171, Cambridge University Press, 2007, Chapters 1 and 2.
-/

public section

noncomputable section

open Set Function ProperSMul
open scoped ContDiff Manifold Real

namespace TauCeti.SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c₀ c₁ : Module.Dual ℝ (GroupLieAlgebra I G)}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P₀ : Type} [TopologicalSpace P₀] [ChartedSpace H' P₀] [IsManifold I' ∞ P₀] [MulAction G P₀]
  [ContMDiffSMul I I' ∞ G P₀]

variable (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)

/-- **Characters are torsion on the stabilizers of a regular level.** Let `c₀` be a regular value of
a moment map which is proper when read in a basis of `𝔤`, and let the equivariant smooth embedding
`i₀ : P₀ → M` present the level `μ⁻¹(c₀)`. The action on the compact manifold `P₀` is locally free,
so every continuous character of `G` has a nonzero power trivial on all stabilizers of `P₀`, and
hence a rational first Chern class over the reduced orbifold `P₀ ⧸ G`. -/
theorem isTorsionOnStabilizers_of_differential_surjective {κ : Type*}
    (b : Module.Basis κ ℝ (GroupLieAlgebra I G)) (hμp : IsProperMap fun x i ↦ μ x (b i))
    (hreg : ∀ x, μ x = c₀ → Surjective (h.differential x)) {i₀ : P₀ → M}
    (hi₀ : Manifold.IsSmoothEmbedding I' J ∞ i₀) (hi₀G : ∀ (g : G) p, i₀ (g • p) = g • i₀ p)
    (hi₀μ : range i₀ = μ ⁻¹' {c₀}) (χ : G →ₜ* Circle) : IsTorsionOnStabilizers P₀ χ := by
  have := hi₀.isEmbedding.t2Space
  have : CompactSpace P₀ :=
    b.compactSpace_of_isInducing_of_range_eq hμp hi₀.isEmbedding.isInducing hi₀μ
  exact .of_isotropy_eq_bot I I' (h.isotropy_fundamental_eq_bot_of_forall_differential_surjective
    (hi₀.contMDiff.mdifferentiable (by simp)) hi₀G
      fun p ↦ hreg _ (hi₀μ.subset (mem_range_self p))) χ

variable [I.Boundaryless] [BoundarylessManifold J M] [I'.Boundaryless]
  {P₁ : Type} [TopologicalSpace P₁] [ChartedSpace H' P₁] [IsManifold I' ∞ P₁] [MulAction G P₁]
  [ContMDiffSMul I I' ∞ G P₁]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {K' : Type} [TopologicalSpace K'] (J' : ModelWithCorners ℝ F' K') [J'.Boundaryless]
  (N : Type) [TopologicalSpace N] [ChartedSpace K' N] [IsManifold J' ∞ N] [MulAction G N]
  [ContMDiffSMul I J' ∞ G N] [IsCancelSMul G N] [T2Space N]
  [CompactSpace (MulAction.orbitRel.Quotient G (N × P₀))]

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
    (hμG : ∀ (g : G) x, μ (g • x) = μ x) {κ : Type*}
    (b : Module.Basis κ ℝ (GroupLieAlgebra I G)) (hμp : IsProperMap fun x i ↦ μ x (b i))
    (hreg : ∀ x, μ x ∈ segment ℝ c₀ c₁ → Surjective (h.differential x))
    {i₀ : P₀ → M} {i₁ : P₁ → M} (hi₀ : Manifold.IsSmoothEmbedding I' J ∞ i₀)
    (hi₁ : Manifold.IsSmoothEmbedding I' J ∞ i₁) (hi₀G : ∀ (g : G) p, i₀ (g • p) = g • i₀ p)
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
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := P₀) ∞
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := J') (G := G) (M := N) ∞
    haveI := properSMul_of_compactSpace G N
    letI := orbitRelQuotientChartedSpace I G (J'.prod I') (N × P₀)
    basicCohomology.borelAreaHom I G I' P₀ J' N
        (h.gaussManinTransport hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ 2
          (h.basicClass hσ hσinv hi₁.contMDiff hi₁G fun p ↦
            mem_singleton_iff.1 (hi₁μ.subset (mem_range_self p)))) z =
      basicCohomology.borelAreaHom I G I' P₀ J' N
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
  have := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := P₀) ∞
  have := ContMDiffSMul.continuousSMul (I := I) (I' := J') (G := G) (M := N) ∞
  have := properSMul_of_compactSpace G N
  rw [h.borelAreaHom_gaussManinTransport_basicClass J' N hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ
    hσ hσinv s χ t hc z]
  congr! 4 with i
  rw [ProperSMul.integralKronecker_rationalFirstChernClass I (J'.prod I') (MulActionHom.snd G N P₀)
    continuous_snd, Rat.cast_intCast]

end TauCeti.SmoothTwoForm.IsMomentMap
