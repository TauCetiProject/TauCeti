/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.RingTheory.Grassmannian.SMulTop

/-!
# Sublattices from points of a Grassmannian

Let `ϖ` be a nonzerodivisor of a commutative ring `B` which becomes invertible in a `B`-algebra `K`,
and let `Λ` be a finite projective lattice in a `K`-module `V` (`TauCeti.ProjectiveLattice`). For a
quotient of `Λ ⧸ ϖ Λ` which is finite projective of rank `k` over `B ⧸ (ϖ)`, that is, a point of a
Grassmannian, the kernel of the map from `Λ` to this quotient is again a finite projective lattice
in `V`. It lies between `ϖ Λ` and `Λ`.

## Main definitions

* `TauCeti.ProjectiveLattice.ofGrassmannian`: the sublattice of `Λ` which is the kernel of a finite
  projective quotient of `Λ ⧸ ϖ Λ`.
-/

public section

open scoped Module.Grassmannian

namespace TauCeti.ProjectiveLattice

variable {B K V : Type*} [CommRing B] [CommRing K] [Algebra B K]
variable [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V]
variable {ϖ : B} {k : ℕ} (hϖ : ϖ ∈ nonZeroDivisors B) (hK : IsUnit (algebraMap B K ϖ))
  (Λ : ProjectiveLattice B K V)
  (x : G(k, Λ.toSubmodule ⧸ Ideal.span {ϖ} • (⊤ : Submodule B Λ.toSubmodule); B ⧸ Ideal.span {ϖ}))

/-- **The sublattice of a quotient of `Λ ⧸ ϖ Λ`.** Let `ϖ` be a nonzerodivisor of `B` which is
invertible in `K`. For a point `x` of the Grassmannian of quotients of `Λ ⧸ ϖ Λ` over `B ⧸ (ϖ)`, the
kernel of `Λ → (Λ ⧸ ϖ Λ) ⧸ x` is a lattice between `ϖ Λ` and `Λ`. -/
def ofGrassmannian : ProjectiveLattice B K V where
  toSubmodule := x.comapMkQ.map Λ.toSubmodule.subtype
  fg := (Module.Finite.iff_fg.mp (x.finite_projective_comapMkQ hϖ).1).map _
  projective :=
    have := (x.finite_projective_comapMkQ hϖ).2
    .of_equiv (x.comapMkQ.equivMapOfInjective _ Λ.toSubmodule.injective_subtype)
  span_eq_top := by
    refine top_unique (Λ.span_eq_top.ge.trans (Submodule.span_le.mpr fun v hv ↦ ?_))
    -- The lattice contains `ϖ v`, and `ϖ` is invertible in `K`.
    have h := x.smul_le_map_subtype_comapMkQ
      (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self ϖ) hv)
    rw [SetLike.mem_coe, ← (Submodule.span K _).smul_mem_iff_of_isUnit hK, algebraMap_smul]
    exact Submodule.subset_span h

/-- The submodule underlying `ofGrassmannian hϖ hK Λ x` is the kernel of `Λ → (Λ ⧸ ϖ Λ) ⧸ x`. -/
@[simp]
theorem toSubmodule_ofGrassmannian :
    (ofGrassmannian hϖ hK Λ x).toSubmodule = x.comapMkQ.map Λ.toSubmodule.subtype :=
  (rfl)

end TauCeti.ProjectiveLattice
