/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Cyclic.InvariantQuotient
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.AlgebraicGeometry.Quotient.Normal
public import TauCeti.RingTheory.RegularLocalRing.Normal

/-!
# Normality of the coarse cyclic moduli scheme

When N is invertible on the universal level-three base and B is regular, the marked
parameter is regular by smoothness. Each invariant affine chart of the quotient is normal,
even if the marked parameter has several components.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics
  Studies 108, Princeton University Press, 1985, §8.1.2.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable (B : Scheme.{u}) (N : ℕ)

/-- The quotient is normal over a regular base when N is invertible on the universal
level-three base. -/
theorem isNormalScheme_cyclicInvariantQuotient [IsRegular B]
    (hN : ∀ x : (EllObj.universalLevelThree B).base,
      (N : (EllObj.universalLevelThree B).base.residueField x) ≠ 0) :
    IsNormalScheme (cyclicInvariantQuotient B N) := by
  let V := gammaOneLevelThreeFamily B N
  have : SmoothOfRelativeDimension 1 V.structureMap :=
    smoothOfRelativeDimension_gammaOneLevelThreeFamily_structureMap B N hN
  have : Smooth V.structureMap := SmoothOfRelativeDimension.smooth 1 V.structureMap
  have : IsRegular V.base := IsRegular.of_smooth V.structureMap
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
  have : IsRegularRing Γ(V.base, U.val) :=
    IsRegular.component_regular (X := V.base) ⟨U.val, U.property.1⟩
  have : IsNoetherianRing Γ(V.base, U.val) :=
    IsLocallyNoetherian.component_noetherian ⟨U.val, U.property.1⟩
  exact TauCeti.AffineInvariantQuotient.isNormalScheme_quotient Γ(V.base, U.val)
    (CyclicLevelThreeGroup N)

end TauCeti.AlgebraicGeometry.ModuliProblem
