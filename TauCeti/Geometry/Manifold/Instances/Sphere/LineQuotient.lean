/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Algebra.GroupAction.DiagonalOrbits
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.Instances.Sphere.IntUnitsAction
public import TauCeti.Geometry.Manifold.Algebra.SMul.IntUnitsReal
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Topology.Covering.Quotient

/-!
# The antipodal sphere-line quotient

On `Sⁿ × ℝ` the nonidentity integer unit acts by `(x, z) ↦ (-x, -z)`. The projection to the
orbit space is a two-sheeted smooth covering.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 9.42.
* [LeanEval Poincaré formalization](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Manifold Metric Module Topology
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable (n : ℕ)

local notation "S" => sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
local notation "C" => S × ℝ
local notation "P" => ModelWithCorners.prod (𝓡 n) 𝓘(ℝ)

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- The orbit space of the simultaneous antipodal and reflection action on `Sⁿ × ℝ`. -/
abbrev SphereLineQuotient : Type := MulAction.orbitRel.Quotient ℤˣ C

namespace SphereLineQuotient

/-- The antipodal action on the sphere and simultaneous reflection of the real factor. -/
@[simp]
theorem neg_one_smul (p : C) : (-1 : ℤˣ) • p = (-p.1, -p.2) := by
  exact Prod.ext (by rw [Prod.smul_fst, Sphere.neg_one_smul]) (by simp [Units.smul_def])

/-- An integer unit acts on the cylinder by the identity or by simultaneous negation. -/
theorem smul_eq_id_or_neg (u : ℤˣ) :
    ((u • ·) : C → C) = id ∨ ((u • ·) : C → C) = Prod.map Neg.neg Neg.neg := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact Or.inl (one_smul_eq_id ℤˣ)
  · exact Or.inr (funext (neg_one_smul n))

/-- The orbit projection from the round sphere crossed with the real line. -/
def mk : C → SphereLineQuotient n := Quotient.mk (MulAction.orbitRel ℤˣ C)

/-- The projection is the orbit quotient map for the integer-unit action. -/
theorem mk_def : mk n = Quotient.mk (MulAction.orbitRel ℤˣ C) := (rfl)

/-- Every point of the quotient is represented by a point of the sphere-line product. -/
theorem mk_surjective : Function.Surjective (mk n) := Quotient.mk_surjective

/-- The free action has a quotient covering with deck group `ℤˣ`. -/
theorem isQuotientCoveringMap_mk : IsQuotientCoveringMap (mk n) ℤˣ :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := ℤˣ) (E := C)

/-- Two representatives of an orbit differ by simultaneous negation or are equal. -/
theorem mk_eq_mk_iff (p q : C) : mk n p = mk n q ↔ p = q ∨ p = (-q.1, -q.2) := by
  refine ⟨(isQuotientCoveringMap_mk n).eq_or_eq_of_forall_eq_neg_one_smul
    (fun x ↦ (neg_one_smul n x).symm) q p, ?_⟩
  rintro (rfl | rfl)
  · rfl
  · rw [← neg_one_smul]
    exact (isQuotientCoveringMap_mk n).map_smul (-1)

/-- The quotient covering is locally a diffeomorphism at every regularity order. -/
theorem isLocalDiffeomorph_mk (m : ℕ∞ω) : IsLocalDiffeomorph P P m (mk n) :=
  TauCeti.isLocalDiffeomorph_quotientMk (I := P) (G := ℤˣ) (M := C) (n := m)

end SphereLineQuotient

end TauCeti

end
