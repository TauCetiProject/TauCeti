/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.ChernWeil.FirstChernClass
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient.Connection

/-!
# First Chern classes of the bundle of orbits of a free proper action

Let a Lie group `G` act smoothly, freely and properly on the left on a boundaryless manifold `M`.
The orbit projection `π : M → M ⧸ G` is a smooth principal `G`-bundle for the right action
`x · g = g⁻¹ • x` (`ProperSMul.principalBundle_orbitRelFiber`). A connection form `A` of this
bundle is read on `M` as the `𝔤`-valued one-form `A_M` (`ProperSMul.orbitConnectionForm`), and
for a real functional `L` on `𝔤` invariant under the adjoint action, the pairing `⟨L, F⟩` of `L`
with the curvature `F` of `A_M` descends to a closed two-form on `M ⧸ G`
(`ProperSMul.existsUnique_mpullback_quotientMk_eq_mapCoeff_gaugeCurvature`). This is how the
curvature of the bundle of orbits enters symplectic reduction, for instance in the
Duistermaat–Heckman variation of reduced classes. This file computes the de Rham class of the
descended form through first Chern classes.

* **The descended form is the central curvature form.** The descended form is the central
  curvature form `c_L(A)` of the principal bundle `M → M ⧸ G`
  (`ProperSMul.mpullback_quotientMk_curvaturePairing`), whose pullback along the bundle projection
  is `⟨L, F_A⟩`.
* **Its integrals are Chern numbers.** Let `M ⧸ G` be compact. For a continuous character
  `χ : G → U(1)`, the line `M ×_χ ℂ` associated with the bundle of orbits is the quotient of
  `M × ℂ` by `(x, w) ∼ (g • x, χ(g) w)`. If `L = ∑ᵢ tᵢ L_{χᵢ}` is a real combination of the real
  weights `L_χ = Im (dχ)` (`ContinuousMonoidHom.groupLieAlgebraWeight`) of finitely many
  characters, then for every class `z ∈ H₂(M ⧸ G; ℤ)` the descended form `b` has the integral

  `∫_z b = -2π ∑ᵢ tᵢ ⟨c₁(M ×_{χᵢ} ℂ), z⟩`

  (`ProperSMul.areaHom_eq_neg_two_pi_mul_sum_characterFirstChernClass`), by rank-one Chern–Weil
  (`TauCeti.PrincipalBundle.IsConnectionForm.areaHom_curvaturePairing_groupLieAlgebraWeight`).
  Since a closed two-form is determined up to exact forms by its integrals over `H₂(M ⧸ G; ℤ)`
  (`TauCeti.mem_exactForms_iff_areaHom_eq_zero`), this determines the de Rham class of `b`. For
  a torus every functional on `𝔤` is such a combination; for a circle and the identity character
  it reads `[b / 2π] = -t c₁(M ×_{U(1)} ℂ)`.

## Main results

All in the namespace `ProperSMul`.

* `mpullback_quotientMk_curvaturePairing`: the curvature pairing of `A_M` descends to the central
  curvature form of `A`.
* `areaHom_eq_neg_two_pi_mul_sum_characterFirstChernClass`: the integrals of a descended curvature
  pairing are `-2π` times combinations of first Chern classes of lines of characters.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience, 1969,
  Chapter XII, §§3–4 (Chern classes from curvature).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3 (the curvature of the bundle of orbits of a level and its Chern
  class).
-/

public section

noncomputable section

open Bundle Function Manifold TauCeti
open scoped ContDiff Manifold Real
open TauCeti.ManifoldTotalSpace (proj)

namespace ProperSMul

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section CurvaturePairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M] [IsCancelSMul G M]
  {A : letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelFiberBundle I G I' M
    haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
    SmoothForm (𝓘(ℝ, QuotientModelSpace E E').prod I) (ManifoldTotalSpace G (orbitRelFiber G M))
      E 1}
  {β : E →L[ℝ] E →L[ℝ] E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E →L[ℝ] F}

/-- **The curvature pairing of a connection read on `M` descends to the central curvature form.**
For a connection form `A` of the bundle of orbits and a continuous linear map `L` invariant under
the adjoint action, the central curvature form `c_L(A)` on `M ⧸ G` pulls back along the orbit
projection to the pairing `⟨L, F⟩` of `L` with the curvature `F` of the connection form `A_M` read
on `M`. -/
@[simp]
theorem mpullback_quotientMk_curvaturePairing
    (hA : letI := orbitRelQuotientChartedSpace I G I' M
      letI := orbitRelFiberBundle I G I' M
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
      haveI := principalBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
      PrincipalBundle.IsConnectionForm A)
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    (hL : ∀ (g : G) (X : E), L (Lie.adjointContinuousLinearMap (I := I) g X) = L X) :
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelFiberBundle I G I' M
    haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
    haveI := principalBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
    SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G M))
        (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := M))
        (hA.curvaturePairing hβ hL) =
      SmoothForm.mapCoeff L (gaugeCurvature β (orbitConnectionForm A)) := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelFiberBundle I G I' M
  have := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
  have := principalBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
  set φ := orbitRelFiberDiffeomorph I G I' M
  -- The orbit projection is the bundle projection after the identification `φ⁻¹` of `M` with the
  -- total space.
  have hcomp : Quotient.mk (MulAction.orbitRel G M) = proj G (orbitRelFiber G M) ∘ φ.symm :=
    funext fun x ↦ by
      have h := quotientMk_orbitRelFiberDiffeomorph (I := I) (G := G) (I' := I') (φ.symm x)
      rwa [φ.apply_symm_apply] at h
  rw [SmoothForm.mpullback_congr _
      ((ManifoldTotalSpace.contMDiff_proj ∞ G _ _ I).comp φ.symm.contMDiff) hcomp,
    ← SmoothForm.mpullback_mpullback φ.symm _ φ.symm.contMDiff
      (ManifoldTotalSpace.contMDiff_proj ∞ G _ _ I),
    PrincipalBundle.IsConnectionForm.mpullback_proj_curvaturePairing,
    SmoothForm.mpullback_mapCoeff, mpullback_gaugeCurvature, orbitConnectionForm_def]

end CurvaturePairing

section ChernClass

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M] [IsCancelSMul G M]
  [CompactSpace (MulAction.orbitRel.Quotient G M)]
  {A : letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelFiberBundle I G I' M
    haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
    SmoothForm (𝓘(ℝ, QuotientModelSpace E E').prod I) (ManifoldTotalSpace G (orbitRelFiber G M))
      E 1}
  {β : E →L[ℝ] E →L[ℝ] E}

/-- **The integrals of a descended curvature pairing are Chern numbers.** Let `G` act freely and
properly on a manifold `M` with compact quotient `M ⧸ G`, let `A` be a connection form of the
bundle of orbits, read on `M` as `A_M`, and let `L = ∑ᵢ tᵢ L_{χᵢ}` be a real combination of the real
weights of finitely many continuous characters `χᵢ : G → U(1)`. If a closed two-form `b` on `M ⧸ G`
pulls back along the orbit projection to the pairing `⟨L, F⟩` with the curvature `F` of `A_M`, then
for every class `z ∈ H₂(M ⧸ G; ℤ)`,

`∫_z b = -2π ∑ᵢ tᵢ ⟨c₁(M ×_{χᵢ} ℂ), z⟩`,

where `M ×_χ ℂ` is the line of `χ` associated with the bundle of orbits, the quotient of `M × ℂ` by
`(x, w) ∼ (g • x, χ(g) w)`. -/
theorem areaHom_eq_neg_two_pi_mul_sum_characterFirstChernClass
    (hA : letI := orbitRelQuotientChartedSpace I G I' M
      letI := orbitRelFiberBundle I G I' M
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
      haveI := principalBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
      PrincipalBundle.IsConnectionForm A)
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    {ι : Type*} (s : Finset ι) (χ : ι → G →ₜ* Circle) (t : ι → ℝ) {L : E →L[ℝ] ℝ}
    (hL : L = ∑ i ∈ s, t i • (χ i).groupLieAlgebraWeight I) :
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelFiberBundle I G I' M
    haveI := principalBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
    ∀ (b : closedForms 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G M) 2),
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G M))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := M)) b.val =
        SmoothForm.mapCoeff L (gaugeCurvature β (orbitConnectionForm A)) →
      ∀ z : secondHomology (MulAction.orbitRel.Quotient G M),
        areaHom b z = -(2 * π * ∑ i ∈ s, t i *
          (((TopCat.of (MulAction.orbitRel.Quotient G M)).singularKronecker ℤ 2
            (PrincipalBundle.characterFirstChernClass (orbitRelFiber G M) (χ i))).hom z).down) := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelFiberBundle I G I' M
  have := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
  have := principalBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
  intro b hb z
  -- The central curvature form of each character, as a closed form on `M ⧸ G`.
  let c : ι → closedForms 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G M) 2 :=
    fun i ↦ ⟨hA.curvaturePairing hβ
      ((χ i).groupLieAlgebraWeight_adjointContinuousLinearMap (IG := I)),
      hA.isClosed_curvaturePairing.mem_closedForms⟩
  -- `b` is the combination of these forms, as both pull back to `⟨L, F⟩`.
  have hbc : b = ∑ i ∈ s, t i • c i := by
    refine Subtype.ext ((isSubmersion_quotientMk (I := I) (G := G) (I' := I')
      (M := M)).mpullback_injective Quotient.mk_surjective ?_)
    rw [hb, hL, SmoothForm.mapCoeff_sum_left, LinearMap.sum_apply, Submodule.coe_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SmoothForm.mapCoeff_smul_left, LinearMap.smul_apply, Submodule.coe_smul, map_smul,
      mpullback_quotientMk_curvaturePairing hA hβ]
  -- The area homomorphism is additive in the form.
  have hsum : areaHom (∑ i ∈ s, t i • c i) = ∑ i ∈ s, areaHom (t i • c i) :=
    map_sum (AddMonoidHom.mk' areaHom areaHom_add) _ s
  rw [hbc, hsum, sum_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [areaHom_smul, AddMonoidHom.smul_apply, smul_eq_mul,
    PrincipalBundle.IsConnectionForm.areaHom_curvaturePairing_groupLieAlgebraWeight hβ hA (χ i) z]
  ring

end ChernClass

end ProperSMul
