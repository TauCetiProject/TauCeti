/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Graded.Quadratic.Power.Relations
import Mathlib.LinearAlgebra.Quotient.Bilinear
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# Composition modulo quadratic relations

The two-sided ideal property proved in `Power.Relations` lets `LinearMap.liftQ₂`
descend `Power.comp` to the positive components of a quadratic category.
Composition remains associative, including when a single relation involves paths
through several different vertices.
-/

public section

namespace TauCeti.Quadratic.Power

noncomputable section

variable {ι : Type*} {V : ι → ι → Type*} [∀ i j, AddCommMonoid (V i j)]
  {i j k t : ι} {l m n : ℕ}

variable {R : Type*} [CommRing R] [∀ i j, Module R (V i j)]
  (L : ∀ i j, Submodule R (Square R V i j))

/-- Composition in positive degrees of the quotient by the quadratic relations `L`. -/
def quotientComp :
    (Power R V m j k ⧸ relations L m j k) →ₗ[R]
      (Power R V n i j ⧸ relations L n i j) →ₗ[R]
        (Power R V (n + 1 + m) i k ⧸ relations L (n + 1 + m) i k) :=
  LinearMap.liftQ₂ _ _ (comp.compr₂ (relations L (n + 1 + m) i k).mkQ) (by
    intro u hu
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.compr₂_apply,
      Submodule.mkQ_apply, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    exact comp_mem_relations_right hu) (by
    intro v hv
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.flip_apply, LinearMap.compr₂_apply,
      Submodule.mkQ_apply, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    exact fun u => comp_mem_relations_left u hv)

@[simp]
theorem quotientComp_mk (u : Power R V m j k) (v : Power R V n i j) :
    quotientComp L (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (comp u v) := by
  rw [quotientComp, LinearMap.liftQ₂_mk, LinearMap.compr₂_apply, Submodule.mkQ_apply]

/-- Reindexing a class amounts to reindexing its representative. -/
theorem cast_mk (h : m = n) (u : Power R V m i j) :
    LinearEquiv.cast (R := R) (M := fun d => Power R V d i j ⧸ relations L d i j) h
      (Submodule.Quotient.mk u) =
    Submodule.Quotient.mk (LinearEquiv.cast (R := R) (M := fun d => ↥(Power R V d i j)) h u) :=
  (LinearEquiv.map_cast (fun d => (relations L d i j).mkQ) h u).symm

/-- Associativity in the positive components of the quadratic quotient. -/
theorem quotientComp_assoc (u : Power R V l k t ⧸ relations L l k t)
    (v : Power R V m j k ⧸ relations L m j k) (w : Power R V n i j ⧸ relations L n i j) :
    LinearEquiv.cast (R := R) (M := fun d => Power R V d i t ⧸ relations L d i t)
      (Nat.add_assoc (n + 1) (m + 1) l) (quotientComp L u (quotientComp L v w)) =
        quotientComp L (quotientComp L u v) w := by
  induction u using Submodule.Quotient.induction_on with | _ u =>
  induction v using Submodule.Quotient.induction_on with | _ v =>
  induction w using Submodule.Quotient.induction_on with | _ w =>
  simp only [quotientComp_mk, cast_mk, comp_assoc]

end

end TauCeti.Quadratic.Power
