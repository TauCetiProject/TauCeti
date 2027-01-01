/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RepresentationSpace.GoodLocus.Symplectic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.GoodLocus

/-!
# The moduli space of flat connections over a surface is symplectic on its good locus

Let `P → B` be a smooth principal `G`-bundle with compact connected structure group over a closed
surface of genus `g`, or more generally over a closed manifold with the fundamental group of such a
surface, and let `Φ` be a nondegenerate symmetric `Ad`-invariant bilinear form on the Lie algebra of
`G`. The good locus of the moduli space of flat connections on `P`
(`TauCeti.PrincipalBundle.flatGoodLocus`) is a smooth manifold, and the holonomy is a local
diffeomorphism from it to the moduli space of good representations of the fundamental group. The
pullback of Goldman's form (`TauCeti.Lie.homGoodModuliForm`) along the holonomy is therefore a
symplectic form on the good locus (`TauCeti.PrincipalBundle.isSymplectic_flatGoodLocusForm`). On the
tangent space `H¹(π₁(B, b₀); 𝔤_Ad ρ)` at the class of a connection with holonomy `ρ` it is the cup
product pairing
(`TauCeti.PrincipalBundle.flatGoodLocusForm_apply_flatGoodLocusTangentEquiv_symm`).

## Main definitions

* `TauCeti.PrincipalBundle.flatGoodLocusForm`: Goldman's two-form on the good locus.

## Main results

* `TauCeti.PrincipalBundle.isSymplectic_flatGoodLocusForm`: the good locus of the moduli space of
  flat connections is a symplectic manifold.
* `TauCeti.PrincipalBundle.flatGoodLocusForm_apply_flatGoodLocusTangentEquiv_symm`: the form pairs
  cohomology classes by the cup product.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615.
* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225.
-/

public section

noncomputable section

open Bundle Manifold
open groupCohomology (H1π)
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney TauCeti.PointwiseTopology

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

-- The cup product pairing is defined for a group and coefficients in `Type`.
variable {B : Type} {G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EG : Type} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] [PathConnectedSpace B]
  [T2Space B] [CompactSpace B] [PreconnectedSpace G] [CompactSpace G]
  {b₀ : B} {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {y₀ : ManifoldTotalSpace G P} (hy₀ : ManifoldTotalSpace.proj G P y₀ = b₀)
  {g : ℕ} {Φ : LinearMap.BilinForm ℝ (GroupLieAlgebra IG G)}
  (hΦ : Representation.IsInvariantForm (Lie.adjointRepresentation ℝ IG G) Φ)
  (hΦ' : Φ.Nondegenerate) (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup B b₀)
  (hΦs : Φ.IsSymm)

variable (IB IG y₀) in
/-- **Goldman's two-form on the good locus of the moduli space of flat connections** over a closed
surface: the pullback of the two-form `TauCeti.Lie.homGoodModuliForm` on the moduli space of good
representations along the holonomy map. -/
def flatGoodLocusForm :
    letI := flatGoodLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
    haveI := isManifold_flatGoodLocus (IB := IB) hβ hy₀ hΦ hΦ' e
    SmoothForm 𝓘(ℝ, Lie.homGoodModuliModelSpace IG G (FundamentalGroup B b₀) g)
      (flatGoodLocus IB IG hβ y₀ hy₀) ℝ 2 :=
  letI := Lie.homGoodModuliChartedSpace hΦ hΦ' e
  haveI := Lie.isManifold_homGoodModuli hΦ hΦ' e
  letI := flatGoodLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
  haveI := isManifold_flatGoodLocus (IB := IB) hβ hy₀ hΦ hΦ' e
  SmoothForm.mpullback (F := ℝ) (k := 2) (flatGoodLocusHolonomy IB IG hβ y₀ hy₀)
    (isLocalDiffeomorph_flatGoodLocusHolonomy hβ hy₀ hΦ hΦ' e).contMDiff
    (Lie.homGoodModuliForm hΦ hΦ' e hΦs)

/-- Goldman's two-form on the good locus of the moduli space of flat connections is the pullback of
the form on the moduli space of good representations along the holonomy map. -/
theorem flatGoodLocusForm_def :
    letI := Lie.homGoodModuliChartedSpace hΦ hΦ' e
    haveI := Lie.isManifold_homGoodModuli hΦ hΦ' e
    letI := flatGoodLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
    haveI := isManifold_flatGoodLocus (IB := IB) hβ hy₀ hΦ hΦ' e
    flatGoodLocusForm IB IG hβ y₀ hy₀ hΦ hΦ' e hΦs =
      SmoothForm.mpullback (F := ℝ) (k := 2) (flatGoodLocusHolonomy IB IG hβ y₀ hy₀)
        (isLocalDiffeomorph_flatGoodLocusHolonomy hβ hy₀ hΦ hΦ' e).contMDiff
        (Lie.homGoodModuliForm hΦ hΦ' e hΦs) :=
  (rfl)

/-- **The good locus of the moduli space of flat connections over a closed surface is a symplectic
manifold**, with Goldman's two-form, for a compact connected structure group and a nondegenerate
symmetric `Ad`-invariant form on its Lie algebra. -/
theorem isSymplectic_flatGoodLocusForm :
    letI := flatGoodLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
    haveI := isManifold_flatGoodLocus (IB := IB) hβ hy₀ hΦ hΦ' e
    SmoothTwoForm.IsSymplectic (flatGoodLocusForm IB IG hβ y₀ hy₀ hΦ hΦ' e hΦs) := by
  let := Lie.homGoodModuliChartedSpace hΦ hΦ' e
  have := Lie.isManifold_homGoodModuli hΦ hΦ' e
  let := flatGoodLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
  have := isManifold_flatGoodLocus (IB := IB) hβ hy₀ hΦ hΦ' e
  have hs := Lie.isSymplectic_homGoodModuliForm hΦ hΦ' e hΦs
  have hd := isLocalDiffeomorph_flatGoodLocusHolonomy (IB := IB) hβ hy₀ hΦ hΦ' e
  rw [flatGoodLocusForm_def]
  exact ⟨hs.isClosed.mpullback _ hd.contMDiff,
    hs.isNondegenerate.isNondegenerate_mpullback_of_isLocalDiffeomorph hd⟩

/-- **Goldman's two-form is the cup product pairing on cohomology.** At the class of a flat
connection `A` with holonomy `ρ`, where the tangent space is `H¹(π₁(B, b₀); 𝔤_Ad ρ)`
(`TauCeti.PrincipalBundle.flatGoodLocusTangentEquiv`), the form pairs the classes of two
one-cocycles by their cup product, paired through `Φ` and evaluated on the fundamental class of the
surface. -/
theorem flatGoodLocusForm_apply_flatGoodLocusTangentEquiv_symm
    {A : flatConnectionForms G P IB IG hβ}
    (hA : (Quotient.mk'' A : flatModuli G P IB IG hβ) ∈ flatGoodLocus IB IG hβ y₀ hy₀)
    (c c' : groupCohomology.cocycles₁ (Rep.of ((Lie.adjointRepresentation ℝ IG G).comp
      (flatHolonomy hβ y₀ hy₀ A)))) :
    letI := flatGoodLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
    haveI := isManifold_flatGoodLocus (IB := IB) hβ hy₀ hΦ hΦ' e
    (flatGoodLocusForm IB IG hβ y₀ hy₀ hΦ hΦ' e hΦs).val ⟨Quotient.mk'' A, hA⟩
        ![(flatGoodLocusTangentEquiv hβ hy₀ hΦ hΦ' e hA).symm (H1π _ c),
          (flatGoodLocusTangentEquiv hβ hy₀ hΦ hΦ' e hA).symm (H1π _ c')] =
      _root_.Representation.orientableCocyclesPairing
        (((Lie.adjointRepresentation ℝ IG G).comp (flatHolonomy hβ y₀ hy₀ A)).comp
          (e : SurfaceGroup.Orientable g 0 →* FundamentalGroup B b₀)) Φ
        (groupCohomology.cocycles₁CompEquiv _ e c) (groupCohomology.cocycles₁CompEquiv _ e c') := by
  let := Lie.homGoodModuliChartedSpace hΦ hΦ' e
  have := Lie.isManifold_homGoodModuli hΦ hΦ' e
  let := flatGoodLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
  have := isManifold_flatGoodLocus (IB := IB) hβ hy₀ hΦ hΦ' e
  let W := Lie.homGoodModuliModelSpace IG G (FundamentalGroup B b₀) g
  let ρ : homGoodLocus G (FundamentalGroup B b₀) :=
    ⟨flatHolonomy hβ y₀ hy₀ A, (mk_mem_flatGoodLocus_iff_flatHolonomy_mem hβ hy₀).1 hA⟩
  let L := flatGoodLocusTangentEquiv hβ hy₀ hΦ hΦ' e hA
  let d (v : W) : W := mfderiv 𝓘(ℝ, W) 𝓘(ℝ, W) (flatGoodLocusHolonomy IB IG hβ y₀ hy₀)
    ⟨Quotient.mk'' A, hA⟩ v
  -- The tangent spaces of the moduli space are by definition the model space `W`, so the value of
  -- the form on two vectors of `W` only depends on the base point.
  have hbase {p q : Lie.homGoodModuli G (FundamentalGroup B b₀)} (h : p = q) (v w : W) :
      (Lie.homGoodModuliForm hΦ hΦ' e hΦs).val p ![v, w] =
        (Lie.homGoodModuliForm hΦ hΦ' e hΦs).val q ![v, w] := by subst h; rfl
  have hd (x) : d (L.symm x) = (Lie.homGoodModuliTangentEquiv hΦ hΦ' e ρ).symm x := by
    refine (LinearEquiv.eq_symm_apply _).2 ?_
    exact (flatGoodLocusTangentEquiv_apply hβ hy₀ hΦ hΦ' e hA (L.symm x)).symm.trans
      (L.apply_symm_apply x)
  rw [flatGoodLocusForm_def, SmoothForm.coe_mpullback, mpullback_apply_pair]
  refine (hbase (flatGoodLocusHolonomy_mk hβ hy₀ hA) (d (L.symm _)) (d (L.symm _))).trans ?_
  rw [hd, hd]
  exact Lie.homGoodModuliForm_apply_homGoodModuliTangentEquiv_symm hΦ hΦ' e hΦs ρ c c'

end TauCeti.PrincipalBundle
