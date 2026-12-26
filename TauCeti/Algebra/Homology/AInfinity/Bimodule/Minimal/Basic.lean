/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Hom.Cohomology

/-!
# Minimal A-infinity bimodules

An `(A, B)` `A∞` bimodule is **minimal** when its unary operation `m₁ = b_{0,0}` vanishes
(`TauCeti.AInfinityBimodule.IsMinimal`).  Its cohomology `ker m₁ ⧸ im m₁` is then the bimodule
itself (`LinearMap.homologyEquivOfEqZero`), and the map induced on cohomology by a morphism between
minimal bimodules is its linear part.  So a morphism between minimal bimodules is a
quasi-isomorphism exactly when its linear part is bijective.  This holds over any commutative
ring.  The minimal model of a bimodule over a field is constructed in
`TauCeti.Algebra.Homology.AInfinity.Bimodule.Minimal.Model`.

## Main definitions

* `TauCeti.AInfinityBimodule.IsMinimal`: an `A∞` bimodule with zero unary operation.

## Main results

* `TauCeti.AInfinityBimoduleHom.homologyEquivOfEqZero_cohomologyMap`: between minimal bimodules,
  the map induced on cohomology is the linear part.
* `TauCeti.AInfinityBimoduleHom.isQuasiIso_iff_linearPart_bijective`: between minimal bimodules, a
  morphism is a quasi-isomorphism exactly when its linear part is bijective.

The algebra and right module counterparts are `TauCeti.AInfinityAlgebra.IsMinimal` and
`TauCeti.AInfinityRightModule.IsMinimal`.

## References

* B. Keller, *Introduction to A-infinity algebras and modules*, Sections 4 and 5.
* V. Lyubashenko and O. Manzyuk, *A-infinity-bimodules and Serre A-infinity-functors*.
-/

public section

namespace TauCeti

universe uR uA uB uM uN

variable {R : Type uR} {A : Type uA} {B : Type uB} {M : Type uM} {N : Type uN}
  [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {AA : AInfinityAlgebra R A} {BB : AInfinityAlgebra R B}

namespace AInfinityBimodule

/-- An `A∞` bimodule is **minimal** when its unary operation `m₁` vanishes. -/
def IsMinimal (MM : AInfinityBimodule AA BB M) : Prop :=
  MM.differential = 0

/-- An `A∞` bimodule is minimal exactly when its unary operation vanishes. -/
theorem isMinimal_def (MM : AInfinityBimodule AA BB M) : MM.IsMinimal ↔ MM.differential = 0 :=
  Iff.rfl

/-- An `A∞` bimodule is minimal exactly when every element is a cycle. -/
theorem isMinimal_iff_ker_eq_top (MM : AInfinityBimodule AA BB M) :
    MM.IsMinimal ↔ LinearMap.ker MM.differential = ⊤ := by
  rw [isMinimal_def, LinearMap.ker_eq_top]

/-- An `A∞` bimodule is minimal exactly when zero is its only boundary. -/
theorem isMinimal_iff_range_eq_bot (MM : AInfinityBimodule AA BB M) :
    MM.IsMinimal ↔ LinearMap.range MM.differential = ⊥ := by
  rw [isMinimal_def, LinearMap.range_eq_bot]

end AInfinityBimodule

namespace AInfinityBimoduleHom

variable {MM : AInfinityBimodule AA BB M} {NN : AInfinityBimodule AA BB N}

/-- Between minimal bimodules, the map induced on cohomology is the linear part, transported along
the identifications of the cohomology of a minimal bimodule with the bimodule itself. -/
theorem homologyEquivOfEqZero_cohomologyMap (hM : MM.IsMinimal) (hN : NN.IsMinimal)
    (f : AInfinityBimoduleHom MM NN) (c : MM.Cohomology) :
    NN.differential.homologyEquivOfEqZero NN.differential_comp_self_eq_zero
        ((NN.isMinimal_def).1 hN) (f.cohomologyMap c) =
      f.linearPart (MM.differential.homologyEquivOfEqZero MM.differential_comp_self_eq_zero
        ((MM.isMinimal_def).1 hM) c) := by
  rw [cohomologyMap_eq_homologyMap]
  exact LinearMap.homologyEquivOfEqZero_homologyMap ..

/-- Between minimal bimodules, a morphism is a quasi-isomorphism exactly when its linear part is
bijective. -/
theorem isQuasiIso_iff_linearPart_bijective (hM : MM.IsMinimal) (hN : NN.IsMinimal)
    (f : AInfinityBimoduleHom MM NN) : f.IsQuasiIso ↔ Function.Bijective f.linearPart := by
  rw [isQuasiIso_def, cohomologyMap_eq_homologyMap]
  exact LinearMap.homologyMap_bijective_iff_of_eq_zero _ _ _ _ ((MM.isMinimal_def).1 hM)
    ((NN.isMinimal_def).1 hN)

end AInfinityBimoduleHom

end TauCeti
