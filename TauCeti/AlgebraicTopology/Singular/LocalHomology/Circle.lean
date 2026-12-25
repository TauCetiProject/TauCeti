/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Circle
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Sphere

/-!
# The class of the standard loop of the circle is a fundamental class

The class `TauCeti.circleFundamentalClass` of the standard loop `t ↦ (cos 2πt, sin 2πt)` of the
unit circle `S¹ ⊆ ℝ²` generates `H₁(S¹; k)` for every ring `k`
(`TauCeti.isIso_circleFundamentalClass`): it is minus the Hurewicz class of the standard loop
(`TauCeti.hurewicz_circleGenLoop`), and the standard loop is a homeomorphism off the end points of
the interval. Since the circle has a fundamental class in the local sense of
`TauCeti.IsFundamentalClass` (`TauCeti.exists_isFundamentalClass_sphere`), which is a multiple of
this generator, the class of the standard loop is itself a fundamental class
(`TauCeti.isFundamentalClass_circleFundamentalClass`). This lets the circle factor of a product be
read through the standard loop, as in the degree-raising map of double loop spaces.

## Main results

* `TauCeti.isIso_circleFundamentalClass`: the class of the standard loop generates `H₁(S¹; k)`.
* `TauCeti.isFundamentalClass_circleFundamentalClass`: it is a fundamental class of the circle.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti

variable (k : Type) [Ring k]

/-- **The class of the standard loop generates the first homology of the circle**: with
coefficients in any ring `k`, `TauCeti.circleFundamentalClass` is an isomorphism
`k ≅ H₁(S¹; k)`. -/
theorem isIso_circleFundamentalClass : IsIso (circleFundamentalClass (ModuleCat.of k k)) := by
  have : IsIso (GenLoop.hurewicz (ModuleCat.of k k) circleGenLoop) :=
    GenLoop.isIso_hurewicz_of_forall_ne _
      (fun q _ ↦ (circleLoop_surjective q).imp fun _ h ↦ (circleGenLoop_apply _).trans h)
      (fun _ _ h ↦ eq_or_of_circleLoop_eq
        ((circleGenLoop_apply _).symm.trans (h.trans (circleGenLoop_apply _))))
  rw [← neg_neg (circleFundamentalClass (ModuleCat.of k k)), ← hurewicz_circleGenLoop]
  exact inferInstanceAs (IsIso (-asIso (GenLoop.hurewicz (ModuleCat.of k k) circleGenLoop)).hom)

/-- **The class of the standard loop is a fundamental class of the circle**, with coefficients in
any ring `k`: its image in the local homology `H₁(S¹, S¹ ∖ {x}; k)` generates it at every point
`x`. -/
theorem isFundamentalClass_circleFundamentalClass :
    IsFundamentalClass ((circleFundamentalClass (ModuleCat.of k k)).hom 1) := by
  obtain ⟨μ, hμ⟩ := exists_isFundamentalClass_sphere (E := EuclideanSpace ℝ (Fin 2)) (d := 0)
    (by simp) k
  -- `μ` is a multiple of the generator given by the standard loop.
  have := isIso_circleFundamentalClass k
  obtain ⟨r, hr⟩ := (ConcreteCategory.bijective_of_isIso
    (circleFundamentalClass (ModuleCat.of k k))).2 μ
  have h2 : r • (circleFundamentalClass (ModuleCat.of k k)).hom 1 = μ := by
    rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
    exact hr
  exact IsFundamentalClass.of_smul (r := r) (h2 ▸ hμ)

end TauCeti
