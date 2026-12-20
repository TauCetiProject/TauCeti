/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike

/-!
# The cotangent classes of the standard basis of a monoid algebra

For a commutative monoid `G`, the standard basis elements `[g]` of the monoid algebra `R[G]` are
group-like, so `g ↦ [[g] - 1]` is an additive map from `G` to the cotangent space at the identity
of `R[G]`. These classes span the cotangent space, and when `G` is a cyclic group, the class of a
generator alone spans it.

## Main declarations

* `TauCeti.Bialgebra.monoidAlgebraCotangentHom`: the additive map `g ↦ [[g] - 1]` into the
  cotangent space of a commutative monoid algebra.
* `TauCeti.Bialgebra.span_range_cotangentMap_single_one_eq_top`: the classes `[g] - 1` span the
  cotangent space of a commutative monoid algebra.
* `TauCeti.Bialgebra.span_singleton_cotangentMap_single_one_eq_top_of_forall_mem_zpowers`: the
  class of `[g] - 1` for a generator `g` of a cyclic group spans the cotangent space.
-/

public section

namespace TauCeti.Bialgebra

variable (R : Type*) [CommRing R]

/-- The additive map `g ↦ [[g] - 1]` from a commutative monoid `G` to the cotangent space of its
monoid algebra: `groupLikeCotangentHom` on the standard basis elements. -/
noncomputable def monoidAlgebraCotangentHom (G : Type*) [CommMonoid G] :
    Additive G →+ CotangentSpace R (MonoidAlgebra R G) :=
  (groupLikeCotangentHom R (MonoidAlgebra R G)).comp (MonoidAlgebra.groupLikeOf R G).toAdditive

/-- `monoidAlgebraCotangentHom` sends `g` to the class of `[g] - 1`. -/
@[simp]
theorem monoidAlgebraCotangentHom_apply {G : Type*} [CommMonoid G] (g : Additive G) :
    monoidAlgebraCotangentHom R G g =
      cotangentMap R (MonoidAlgebra R G) (MonoidAlgebra.single g.toMul 1) := by
  simp [monoidAlgebraCotangentHom]

/-- **The classes `[g] - 1` span the cotangent space of a monoid algebra.** For a commutative
monoid `G`, the cotangent space at the identity of `R[G]` is spanned by the classes of the
standard basis elements `[g]`. -/
theorem span_range_cotangentMap_single_one_eq_top (G : Type*) [CommMonoid G] :
    Submodule.span R (Set.range fun h : G ↦
      cotangentMap R (MonoidAlgebra R G) (MonoidAlgebra.single h 1)) = ⊤ := by
  rw [eq_top_iff]
  rintro c -
  obtain ⟨a, rfl⟩ := cotangentMap_surjective R (MonoidAlgebra R G) c
  induction a using MonoidAlgebra.induction_on with
  | of h => exact Submodule.subset_span ⟨h, rfl⟩
  | add a b ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb
  | smul r a ha => simpa only [map_smul] using Submodule.smul_mem _ r ha

/-- **A generator of a cyclic group spans the cotangent space of its group algebra.** If `g`
generates the commutative group `G`, the class of `[g] - 1` spans the cotangent space of `R[G]`:
for `μ_n`, the class of `t - 1` generates `ω_{μ_n}`. -/
theorem span_singleton_cotangentMap_single_one_eq_top_of_forall_mem_zpowers {G : Type*}
    [CommGroup G] (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g) :
    Submodule.span R {cotangentMap R (MonoidAlgebra R G) (MonoidAlgebra.single g 1)} = ⊤ := by
  have hF (h : G) : monoidAlgebraCotangentHom R G (Additive.ofMul h) =
      cotangentMap R (MonoidAlgebra R G) (MonoidAlgebra.single h 1) :=
    monoidAlgebraCotangentHom_apply R _
  rw [eq_top_iff, ← span_range_cotangentMap_single_one_eq_top R G, Submodule.span_le]
  rintro _ ⟨h, rfl⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg h)
  dsimp only
  rw [← hF (g ^ k), ofMul_zpow, map_zsmul, hF]
  exact Submodule.smul_of_tower_mem _ k (Submodule.mem_span_singleton_self _)

end TauCeti.Bialgebra
