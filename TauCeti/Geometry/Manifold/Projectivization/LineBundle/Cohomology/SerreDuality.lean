/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Cohomology.Sum
import TauCeti.LinearAlgebra.Pi

/-!
# The residue pairing for split bundles on the projective line

The component of a split bundle of degree `k` corresponds to the divisor `k[∞]` on the
sphere. Its Serre-dual sections are meromorphic differentials of order at least `k` at
infinity and holomorphic at every finite point. Summing the component residue pairings
identifies these tuples of differentials with the dual of the first cohomology of the
holomorphic sections of the split bundle.

## References

* O. Forster, *Lectures on Riemann Surfaces*, §§16–17.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits OnePoint
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open scoped Manifold LinearAlgebra.Projectivization

namespace Projectivization

variable {ι : Type} [Fintype ι] (k : ι → ℤ)

private abbrev atInfinity (a : ℤ) := a • WeilDivisor.ofPoint (∞ : OnePoint ℂ)
private abbrev lineH (a : ℤ) := holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) ℂ
  (twistCore (𝕜 := ℂ) (n := 1) a).Fiber 1
private abbrev splitH := holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) (ι → ℂ)
  (twistSumCore (𝕜 := ℂ) (n := 1) k).Fiber 1

private def sphereLineIso (a : ℤ) : divisorCechCohomology (atInfinity a) 1 ≅ lineH a :=
  asIso (TopCat.Hom.cechCohomologyPullback projectiveLineToSphere 1 (twistCoreDivisorHom a))

private def splitCoordinates : splitH k ≃ₗ[ℂ] ∀ i, divisorCechCohomology (atInfinity (k i)) 1 := by
  classical
  exact ((twistSumCechIso 1 k 1 ≪≫ ModuleCat.biproductIsoPi _).toLinearEquiv).trans
    (LinearEquiv.piCongrRight fun i ↦ (sphereLineIso (k i)).symm.toLinearEquiv)

open scoped Classical in
private theorem splitCoordinates_apply (x : splitH k) :
    splitCoordinates k x = LinearEquiv.piCongrRight
      (fun i ↦ (sphereLineIso (k i)).symm.toLinearEquiv)
      ((twistSumCechIso 1 k 1 ≪≫ ModuleCat.biproductIsoPi _).hom x) :=
  rfl

/-- Serre duality for a finite split bundle on the projective line, expressed through
differentials on the sphere with the prescribed order at infinity in each summand. -/
def twistSumSerreDualityEquiv :
    (∀ i, differentialSections (-(k i • WeilDivisor.ofPoint (∞ : OnePoint ℂ))) ⊤) ≃ₗ[ℂ]
      Module.Dual ℂ (holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) (ι → ℂ)
        (twistSumCore (𝕜 := ℂ) (n := 1) k).Fiber 1) := by
  classical
  exact (LinearEquiv.piCongrRight fun i ↦ serreDualityEquiv (atInfinity (k i))).trans
    ((LinearMap.lsum ℂ _ ℂ).trans (splitCoordinates k).dualMap)

open scoped Classical in
private theorem twistSumSerreDualityEquiv_apply_splitCoordinates (ω) (x : splitH k) :
    twistSumSerreDualityEquiv k ω x =
      LinearMap.lsum ℂ _ ℂ (fun j ↦ serreDualityEquiv (atInfinity (k j)) (ω j))
        (splitCoordinates k x) :=
  rfl

/-- The pairing of a tuple of differentials with a class of the first cohomology of the split bundle
is the sum, over the summands, of the scalar duality pairings of the differential with the
component of the class: the projection of the class onto the summand, transported to the sphere by
the inverse of the pullback along `projectiveLineToSphere`. -/
theorem twistSumSerreDualityEquiv_apply
    (ω : ∀ i, differentialSections (-(k i • WeilDivisor.ofPoint (∞ : OnePoint ℂ))) ⊤)
    (x : holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) (ι → ℂ)
      (twistSumCore (𝕜 := ℂ) (n := 1) k).Fiber 1) :
    twistSumSerreDualityEquiv k ω x = ∑ i : ι,
      (serreDualityEquiv (k i • WeilDivisor.ofPoint (∞ : OnePoint ℂ)) (ω i)
        ((asIso (TopCat.Hom.cechCohomologyPullback projectiveLineToSphere 1
          (twistCoreDivisorHom (k i)))).symm.toLinearEquiv
        ((Topology.cechCohomology (TopCat.of (ℙ ℂ (Fin (1 + 1) → ℂ))) (ModuleCat.{0} ℂ) 1).map
          (twistSumSectionProj k i).hom x)) : ℂ) := by
  classical
  rw [twistSumSerreDualityEquiv_apply_splitCoordinates, LinearMap.lsum_apply]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [splitCoordinates_apply, LinearEquiv.piCongrRight_apply]
  congr 1
  have hπ := congr($(ModuleCat.biproductIsoPi_inv_comp_π (fun l ↦ lineH (k l)) i)
    ((ModuleCat.biproductIsoPi _).hom ((twistSumCechIso 1 k 1).hom x)))
  have hh := congr($(twistSumCechIso_hom_π 1 k 1 i) x)
  rw [ConcreteCategory.comp_apply, Iso.hom_inv_id_apply] at hπ
  rw [← hh, ConcreteCategory.comp_apply]
  exact hπ.symm

/-- On a class included from one summand by the Mittag-Leffler connecting map, the pairing
reads precisely the residue pairing with the differential of that summand. The inclusion of the
summand is the one of the biproduct `twistSumCechBicone`, written as the map induced by
`twistSumSectionSingle`. -/
@[simp]
theorem twistSumSerreDualityEquiv_mittagLefflerConnecting [de : DecidableEq ι] (ω) (i : ι)
    (μ : PrincipalParts (k i • WeilDivisor.ofPoint (∞ : OnePoint ℂ))) :
    twistSumSerreDualityEquiv k ω
      ((Topology.cechCohomology (TopCat.of (ℙ ℂ (Fin (1 + 1) → ℂ))) (ModuleCat.{0} ℂ) 1).map
        (twistSumSectionSingle k i).hom
        (TopCat.Hom.cechCohomologyPullback projectiveLineToSphere 1 (twistCoreDivisorHom (k i))
          (mittagLefflerConnecting _ μ))) =
      PrincipalParts.residuePairing _ μ (ω i) := by
  have hd : de = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst de
  classical
  let D := atInfinity (k i)
  let ξ := mittagLefflerConnecting D μ
  let ξ' := (sphereLineIso (k i)).hom ξ
  let e := twistSumCechIso 1 k 1
  let b := ModuleCat.biproductIsoPi (fun j ↦ lineH (k j))
  -- Moving the summand inclusion across `e.hom` turns it into the inclusion of the biproduct.
  have hincl : (e ≪≫ b).hom ((Topology.cechCohomology (TopCat.of (ℙ ℂ (Fin (1 + 1) → ℂ)))
      (ModuleCat.{0} ℂ) 1).map (twistSumSectionSingle k i).hom ξ') = Pi.single i ξ' := by
    have h := congr($(e.eq_comp_inv.mp (ι_twistSumCechIso_inv 1 k 1 i).symm) ξ')
    have hπ := congr($(ModuleCat.ι_biproductIsoPi_hom (fun j ↦ lineH (k j)) i) ξ')
    exact (congrArg b.hom h).trans hπ
  have hcoord : splitCoordinates k ((Topology.cechCohomology (TopCat.of (ℙ ℂ (Fin (1 + 1) → ℂ)))
      (ModuleCat.{0} ℂ) 1).map (twistSumSectionSingle k i).hom ξ') = Pi.single i ξ := by
    refine (splitCoordinates_apply k _).trans ?_
    rw [hincl, LinearEquiv.piCongrRight_single]
    simp [ξ', ξ]
  -- `ξ'` is the image of `ξ` under the pullback map, as `sphereLineIso` is `asIso` of it.
  rw [show TopCat.Hom.cechCohomologyPullback projectiveLineToSphere 1
    (twistCoreDivisorHom (k i)) (mittagLefflerConnecting _ μ) = ξ' from rfl]
  refine (twistSumSerreDualityEquiv_apply_splitCoordinates k ω _).trans ?_
  rw [hcoord, LinearMap.lsum_piSingle]
  simp [ξ, D]

end Projectivization
