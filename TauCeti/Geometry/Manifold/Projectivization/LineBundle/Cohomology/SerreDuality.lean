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
private theorem twistSumSerreDualityEquiv_apply (ω) (x : splitH k) :
    twistSumSerreDualityEquiv k ω x =
      LinearMap.lsum ℂ _ ℂ (fun j ↦ serreDualityEquiv (atInfinity (k j)) (ω j))
        (splitCoordinates k x) :=
  rfl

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
  rw [← twistSumCechBicone_ι 1 k 1 i]
  have hd : de = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst de
  classical
  let D := atInfinity (k i)
  let ξ := mittagLefflerConnecting D μ
  let ξ' := (sphereLineIso (k i)).hom ξ
  let e := twistSumCechIso 1 k 1
  let b := ModuleCat.biproductIsoPi (fun j ↦ lineH (k j))
  have hincl : (e ≪≫ b).hom ((twistSumCechBicone 1 k 1).ι i ξ') = Pi.single i ξ' := by
    have hι := ι_twistSumCechIso_inv 1 k 1 i
    have hπ := ModuleCat.ι_biproductIsoPi_hom (fun j ↦ lineH (k j)) i
    let v := biproduct.ι (fun j ↦ lineH (k j)) i ξ'
    have hv : e.inv v = (twistSumCechBicone 1 k 1).ι i ξ' := congr($(hι) ξ')
    calc
      _ = b.hom (e.hom (e.inv v)) := congrArg (fun w ↦ b.hom (e.hom w)) hv.symm
      _ = b.hom v := congrArg b.hom (e.toLinearEquiv.apply_symm_apply v)
      _ = _ := congr($(hπ) ξ')
  have hcoord : splitCoordinates k ((twistSumCechBicone 1 k 1).ι i ξ') = Pi.single i ξ := by
    refine (splitCoordinates_apply k _).trans ?_
    rw [hincl, LinearEquiv.piCongrRight_single]
    simp [ξ', ξ]
  -- `ξ'` is the image of `ξ` under the pullback map, as `sphereLineIso` is `asIso` of it.
  rw [show TopCat.Hom.cechCohomologyPullback projectiveLineToSphere 1
    (twistCoreDivisorHom (k i)) (mittagLefflerConnecting _ μ) = ξ' from rfl]
  refine (twistSumSerreDualityEquiv_apply k ω _).trans ?_
  -- `erw`: the class lives in `(twistSumCechBicone 1 k 1).pt`, which is `splitH k` only up to
  -- unfolding the reducible abbreviations, so the syntactic `rw` does not see through it.
  erw [hcoord]
  rw [LinearMap.lsum_piSingle]
  simp [ξ, D]

end Projectivization
