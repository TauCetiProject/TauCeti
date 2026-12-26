/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Cyclic.InvariantQuotient
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Normal
public import TauCeti.AlgebraicGeometry.Quotient.Normal
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# Normality of the coarse cyclic moduli scheme

When N is invertible on the universal level-three base, the marked parameter is smooth over B.
If B is locally Noetherian and normal, so is the marked parameter. Serre's criterion gives
integral closedness in the total ring of fractions on each affine chart, even when the
chart has several components. Taking invariants then gives a normal quotient.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics
  Studies 108, Princeton University Press, 1985, §8.1.2.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable (B : Scheme.{u}) (N : ℕ)

/-- The quotient is normal over a locally Noetherian normal base when N is invertible
on the universal level-three base. -/
theorem isNormalScheme_cyclicInvariantQuotient [IsLocallyNoetherian B] [IsNormalScheme B]
    (hN : ∀ x : (EllObj.universalLevelThree B).base,
      (N : (EllObj.universalLevelThree B).base.residueField x) ≠ 0) :
    IsNormalScheme (cyclicInvariantQuotient B N) := by
  let V := gammaOneLevelThreeFamily B N
  have : SmoothOfRelativeDimension 1 V.structureMap :=
    smoothOfRelativeDimension_gammaOneLevelThreeFamily_structureMap B N hN
  have : Smooth V.structureMap := SmoothOfRelativeDimension.smooth 1 V.structureMap
  have : IsLocallyNoetherian V.base := LocallyOfFiniteType.isLocallyNoetherian V.structureMap
  have : IsNormalScheme V.base := IsNormalScheme.of_smooth V.structureMap
  let σ := gammaOneLevelThreeBaseAction B N
  have hσ := hasInvariantAffineCover_gammaOneLevelThreeBaseAction B N
  refine IsNormalScheme.of_forall_exists_isOpenImmersion fun y ↦ ?_
  obtain ⟨x, rfl⟩ := Surjective.surj (f := cyclicInvariantProjection B N) y
  obtain ⟨U, hx⟩ := InvariantQuotient.hasInvariantAffineCover_iff.mp hσ x
  refine ⟨_, InvariantQuotient.chartι σ U, inferInstance, ?normal, ?range⟩
  case range =>
    have hm : x ∈ InvariantQuotient.projection σ hσ ⁻¹ᵁ
        (InvariantQuotient.chartι σ U).opensRange := by
      rw [InvariantQuotient.projection_preimage_opensRange_chartι]
      exact hx
    exact Scheme.Hom.mem_opensRange.mp hm
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  let A := Γ(V.base, U.val)
  have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U.val, U.property.1⟩
  have hA := (isNormalScheme_Spec_iff_forall_localization A).mp
    (isNormalScheme_iff_forall_affineOpens.mp ‹IsNormalScheme V.base› ⟨U.val, U.property.1⟩)
  obtain ⟨hR, hS⟩ :=
    forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two.mp hA
  have : IsIntegrallyClosed A :=
    isIntegrallyClosed_of_satisfiesSerreR_one_of_satisfiesSerreS_two hR hS
  exact TauCeti.AffineInvariantQuotient.isNormalScheme_quotient Γ(V.base, U.val)
    (CyclicLevelThreeGroup N)

end TauCeti.AlgebraicGeometry.ModuliProblem
