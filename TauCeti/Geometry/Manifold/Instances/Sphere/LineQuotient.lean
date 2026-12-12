/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Algebra.GroupAction.DiagonalOrbits
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.Instances.Sphere.IntUnitsAction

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

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The orbit space of the simultaneous antipodal and reflection action on `Sⁿ × ℝ`. -/
abbrev SphereLineQuotient : Type := MulAction.orbitRel.Quotient ℤˣ C

namespace SphereLineQuotient

/-- The antipodal action on the sphere and simultaneous reflection of the real factor. -/
@[simp]
theorem neg_one_smul (p : C) : (-1 : ℤˣ) • p = (-p.1, -p.2) := by
  exact Prod.ext (Sphere.neg_one_smul p.1) (by simp [Units.smul_def])

/-- An integer unit acts on the cylinder by the identity or by simultaneous negation. -/
theorem smul_eq_id_or_neg (u : ℤˣ) :
    ((u • ·) : C → C) = id ∨ ((u • ·) : C → C) = Prod.map Neg.neg Neg.neg := by
  obtain rfl | rfl := Int.units_eq_one_or u
  · exact Or.inl (funext (one_smul ℤˣ))
  · exact Or.inr (funext (neg_one_smul n))

private theorem contMDiff_smul (m : ℕ∞ω) (u : ℤˣ) :
    ContMDiff P P m ((u • ·) : C → C) := by
  rcases smul_eq_id_or_neg n u with h | h
  · rw [h]
    exact contMDiff_id
  · rw [h]
    have hs : ContMDiff (𝓡 n) (𝓡 n) m (Neg.neg : S → S) := by
      have hSphere : ContMDiff (𝓡 n) (𝓡 n) m ((-1 : ℤˣ) • · : S → S) :=
        contMDiff_const_smul (-1 : ℤˣ)
      simpa only [Sphere.neg_one_smul] using hSphere
    exact hs.prodMap (contMDiff_id (I := 𝓘(ℝ)) (n := m)).neg

/-- The diagonal integer-unit action on the sphere-line product is smooth. -/
instance instContMDiffConstSMul (m : ℕ∞ω) : ContMDiffConstSMul P m ℤˣ C :=
  ⟨contMDiff_smul n m⟩

/-- The orbit projection from the round sphere crossed with the real line. -/
def mk : C → SphereLineQuotient n := Quotient.mk (MulAction.orbitRel ℤˣ C)

/-- The projection is the orbit quotient map for the integer-unit action. -/
theorem mk_def : mk n = Quotient.mk (MulAction.orbitRel ℤˣ C) := (rfl)

/-- Every point of the quotient is represented by a point of the sphere-line product. -/
theorem mk_surjective : Function.Surjective (mk n) := Quotient.mk_surjective

/-- Two representatives of an orbit differ by simultaneous negation or are equal. -/
theorem mk_eq_mk_iff (p q : C) : mk n p = mk n q ↔ p = q ∨ p = (-q.1, -q.2) := by
  unfold mk SphereLineQuotient
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨u, rfl⟩
    obtain rfl | rfl := Int.units_eq_one_or u
    · exact Or.inl (one_smul ℤˣ q)
    · exact Or.inr (neg_one_smul n q)
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul ℤˣ p⟩
    · exact ⟨-1, neg_one_smul n q⟩

/-- The free action has a quotient covering with deck group `ℤˣ`. -/
theorem isQuotientCoveringMap_mk : IsQuotientCoveringMap (mk n) ℤˣ :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := ℤˣ) (E := C)

/-- The quotient covering is locally a diffeomorphism at every regularity order. -/
theorem isLocalDiffeomorph_mk (m : ℕ∞ω) : IsLocalDiffeomorph P P m (mk n) :=
  TauCeti.isLocalDiffeomorph_quotientMk (I := P) (G := ℤˣ) (M := C) (n := m)

end SphereLineQuotient

end TauCeti

end
