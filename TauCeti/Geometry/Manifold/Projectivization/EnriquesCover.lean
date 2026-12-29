/-
Copyright (c) 2026 JC Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JC Guu
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.WeightedChern
public import TauCeti.Topology.Algebra.Projectivization.EnriquesCover

/-!
# Weighted Chern classes on the Enriques three-quadric zero set

Pull back the positive hyperplane class of native complex projective five-space along the
inclusion of the common zero set `TauCeti.enriquesZeroSet` of the three diagonal quadrics. The
ordered weighted three-twist bundle restricted to this zero set has the three-factor total Chern
class in the pulled-back class.

## Main declarations

* `TauCeti.enriquesEvenHyperplaneClass`: the pulled-back hyperplane class in even integral
  cohomology.
* `TauCeti.totalChernClass_enriques_twistSumCore`: the ordered three-factor formula.
* `TauCeti.totalChernClass_enriques_twistSumCore_two`: the quadratic model.

## References

* I. Dolgachev, A Brief Introduction to Enriques Surfaces, arXiv:1412.7744v2, Section 4, page 12.
-/

public noncomputable section

open Bundle CategoryTheory MonoidalCategory DirectSum Projectivization
open scoped Bundle LinearAlgebra.Projectivization Projectivization.TwistHermitian

namespace TauCeti

attribute [local instance 1100] ModuleCat.instLinear

local instance : Fact (Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) =
    Module.finrank ℂ (Fin 3 → ℂ)) :=
  ⟨by simp⟩

/-- The positive hyperplane class pulled back along the actual closed inclusion, in even
integral cohomology. -/
def enriquesEvenHyperplaneClass : ⨁ i : ℕ,
    ((TopCat.of enriquesZeroSet).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (2 * i) : Type) :=
  TopCat.evenSingularCohomologyAlgHom (TopCat.ofHom (ContinuousMap.subtypeVal enriquesZeroSet))
    (evenHyperplaneClass 5)

/-- The pulled-back class is the image of the projective even hyperplane class under the
even-cohomology map of the inclusion. -/
theorem enriquesEvenHyperplaneClass_def :
    enriquesEvenHyperplaneClass =
      TopCat.evenSingularCohomologyAlgHom
        (TopCat.ofHom (ContinuousMap.subtypeVal enriquesZeroSet)) (evenHyperplaneClass 5) :=
  (rfl)

/-- The ordered weighted model bundle restricted to the actual Enriques zero set has the same
three-factor formula with the hyperplane class pulled back along its closed inclusion. -/
theorem totalChernClass_enriques_twistSumCore (k : Fin 3 → ℤ) :
    totalChernClass (Fin 3 → ℂ)
        ((ContinuousMap.subtypeVal enriquesZeroSet : enriquesZeroSet → ℙ ℂ (Fin 6 → ℂ)) *ᵖ
          (twistSumCore (𝕜 := ℂ) (n := 5) k).Fiber) (EuclideanSpace ℂ (Fin 3)) =
      ∏ i : Fin 3, (1 + k i • enriquesEvenHyperplaneClass) := by
  rw [totalChernClass_pullback, totalChernClass_twistSumCore, map_prod]
  simp only [map_add, map_one, map_zsmul, enriquesEvenHyperplaneClass_def]

/-- The quadratic model on the actual native Enriques zero set has Chern terms `6 h`, `12 h²`
and `8 h³`, where `h` is the pulled-back marked hyperplane class. -/
theorem totalChernClass_enriques_twistSumCore_two :
    totalChernClass (Fin 3 → ℂ)
        ((ContinuousMap.subtypeVal enriquesZeroSet : enriquesZeroSet → ℙ ℂ (Fin 6 → ℂ)) *ᵖ
          (twistSumCore (𝕜 := ℂ) (n := 5) (fun _ : Fin 3 ↦ (2 : ℤ))).Fiber)
        (EuclideanSpace ℂ (Fin 3)) =
      1 + 6 * enriquesEvenHyperplaneClass + 12 * enriquesEvenHyperplaneClass ^ 2 +
        8 * enriquesEvenHyperplaneClass ^ 3 := by
  rw [totalChernClass_pullback, totalChernClass_twistSumCore_two]
  simp only [map_add, map_one, map_mul, map_ofNat, map_pow, enriquesEvenHyperplaneClass_def]

end TauCeti
