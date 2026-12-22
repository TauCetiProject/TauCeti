/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.RingTheory.DualNumber
import TauCeti.Algebra.Ring.BooleanRing.Free
import TauCeti.CategoryTheory.Preadditive.CategoryAlgebra.Free
import TauCeti.CategoryTheory.Preadditive.ModCat.GlobalDimension.Free
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Matrix
import TauCeti.RingTheory.GlobalDimension.Noetherian
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.RingTheory.TrivSqZeroExt

/-!
# Tests: the weak global dimension of small rings

The weak global dimension `TauCeti.weakGlobalDimension A` of a ring is the supremum of the flat
dimensions of its modules. Over a left Noetherian ring it equals the global dimension
(`TauCeti.globalDimension_eq_weakGlobalDimension`, Auslander's theorem). This file tests it on
small examples:

* a field has weak global dimension `0`, and the zero ring has weak global dimension `⊥`;
* `ℤ` has weak global dimension `1`;
* the dual numbers `k[ε] = k[x] ⧸ (x²)` over a field `k` have infinite weak global dimension;
* the algebra `T₂(k)` of upper triangular `2 × 2` matrices over a field `k` has weak global
  dimension `1`. It is the category algebra of the `k`-linear quiver `0 → 1`, so its left modules
  are the modules over that category, which has weak global dimension `1`;
* the free Boolean ring on any type has weak global dimension `0`, like every nonzero von Neumann
  regular ring.
-/

namespace TauCeti

universe u

variable (k : Type u) [Field k]

/-- *weakGlobalDimension_field*: a field has weak global dimension `0`. -/
example : weakGlobalDimension.{u} k = 0 :=
  weakGlobalDimension_eq_zero_of_isSemisimpleRing k

/-- *weakGlobalDimension_punit*: the zero ring has weak global dimension `⊥`. -/
example : weakGlobalDimension.{0} PUnit = ⊥ :=
  (weakGlobalDimension_eq_bot_iff PUnit).2 inferInstance

/-- *weakGlobalDimension_int*: `ℤ` has weak global dimension `1`. -/
example : weakGlobalDimension.{0} ℤ = 1 :=
  weakGlobalDimension_eq_one_of_isDedekindDomain Int.not_isField

/-- *weakGlobalDimension_dualNumbers*: the dual numbers over a field have infinite weak global
dimension. They form a Noetherian ring, so their weak global dimension is their global dimension,
which is infinite since they are a local ring that is not regular (`ε² = 0` with `ε ≠ 0`). -/
example : weakGlobalDimension.{u} (DualNumber k) = ⊤ := by
  rw [← globalDimension_eq_weakGlobalDimension]
  have hreg : ¬ IsRegularLocalRing (DualNumber k) := fun _ ↦ by
    have hε : (DualNumber.eps : DualNumber k) = 0 := mul_self_eq_zero.mp DualNumber.eps_mul_eps
    simpa using congr_arg TrivSqZeroExt.snd hε
  exact not_lt_top_iff.mp (hreg ∘ isRegularLocalRing_iff_globalDimension_lt_top.mpr)


open CategoryTheory in
/-- *weakGlobalDimension_upperTriangular*: the algebra `T₂(k)` of upper triangular `2 × 2`
matrices over a field has weak global dimension `1`. It is the category algebra of the `k`-linear
quiver `0 → 1`, the linearization `Free k (Fin 2)` of the order `0 < 1`, by
`TauCeti.categoryAlgebraFreeRingEquiv` and `IncidenceAlgebra.upperTriangularAlgEquiv`. So its left
modules are the modules over `Free k (Fin 2)` (`TauCeti.CategoryAlgebra.moduleCatEquivModCat`),
which has weak global dimension `1` (`TauCeti.ModCat.weakGlobalDimension_free`). -/
example :
    weakGlobalDimension.{u} (Matrix.blockTriangularSubalgebra k k (id : Fin 2 → Fin 2)) = 1 := by
  rw [weakGlobalDimension_eq_of_equivalence
    ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      ((categoryAlgebraFreeRingEquiv k (Fin 2)).trans
        (IncidenceAlgebra.upperTriangularAlgEquiv k k (Fin 2)).toRingEquiv)).trans
      (CategoryAlgebra.moduleCatEquivModCat _))]
  exact ModCat.weakGlobalDimension_free k (Fin 2)

/-- *weakGlobalDimension_freeBooleanRing*: the free Boolean ring `𝔽₂[x_j : j ∈ J] ⧸ (x_j² - x_j)`
has weak global dimension `0`. It is a Boolean ring, hence von Neumann regular, so every module
over it is flat, and it is nonzero. -/
example (J : Type u) : weakGlobalDimension.{u} (FreeBooleanRing J) = 0 := by
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp fun h ↦
    not_subsingleton _ ((weakGlobalDimension_eq_bot_iff (FreeBooleanRing J)).mp h)
  have h0 := (isVonNeumannRegularRing_iff_weakGlobalDimension_le_zero (FreeBooleanRing J)).mp
    inferInstance
  rw [← hd] at h0 ⊢
  exact le_antisymm h0 (WithBot.coe_le_coe.mpr bot_le)

end TauCeti
