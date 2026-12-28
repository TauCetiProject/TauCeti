/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.RingTheory.Grassmannian.SMulTop
import TauCeti.RingTheory.Ideal.Operations

/-!
# Sublattices from points of a Grassmannian

Let `ϖ` be a nonzerodivisor of a commutative ring `B` which becomes invertible in a `B`-algebra `K`,
and let `Λ` be a finite projective lattice in a `K`-module `V` (`TauCeti.ProjectiveLattice`). For a
quotient of `Λ ⧸ ϖ Λ` which is finite projective of rank `k` over `B ⧸ (ϖ)`, that is, a point of a
Grassmannian, the kernel of the map from `Λ` to this quotient is again a finite projective lattice
in `V`. It lies between `ϖ Λ` and `Λ`.

For the standard lattice `Bᶥ ⊆ Kᶥ`, the quotient `Λ ⧸ ϖ Λ` is `(B ⧸ (ϖ))ᶥ`. This holds for every
ideal in place of `(ϖ)`.

## Main definitions

* `TauCeti.ProjectiveLattice.ofGrassmannian`: the sublattice of `Λ` which is the kernel of a finite
  projective quotient of `Λ ⧸ ϖ Λ`.
* `TauCeti.ProjectiveLattice.standardQuotientEquiv`: the reduction of the standard lattice modulo an
  ideal `I` is `(B ⧸ I)ᶥ`.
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

section Standard

variable {B : Type*} (K : Type*) [CommRing B] [CommRing K] [Algebra B K] [FaithfulSMul B K]
  (I : Ideal B) (ι : Type*) [Finite ι]

/-- **The reduction of the standard lattice.** For an ideal `I` of `B`, the quotient of the standard
lattice `Bᶥ ⊆ Kᶥ` by its multiple by `I` is `(B ⧸ I)ᶥ`. -/
noncomputable def standardQuotientEquiv :
    ((standard B K ι).toSubmodule ⧸ I • (⊤ : Submodule B (standard B K ι).toSubmodule)) ≃ₗ[B ⧸ I]
      (ι → B ⧸ I) :=
  let f : (standard B K ι).toSubmodule →ₗ[B] ι → B ⧸ I :=
    (Algebra.linearMap B (B ⧸ I)).compLeft ι ∘ₗ (standardEquiv B K ι).symm.toLinearMap
  have hf : Function.Surjective f := by
    rw [LinearMap.coe_comp]
    exact Ideal.Quotient.mk_surjective.comp_left.comp (standardEquiv B K ι).symm.surjective
  have hker : I • (⊤ : Submodule B (standard B K ι).toSubmodule) = LinearMap.ker f := by
    have h : I • (⊤ : Submodule B (standard B K ι).toSubmodule) =
        (I • (⊤ : Submodule B (ι → B))).map (standardEquiv B K ι).toLinearMap := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
    ext x
    rw [h, Submodule.mem_map_equiv, Ideal.mem_smul_top_pi_iff]
    simp [f, funext_iff, Ideal.Quotient.eq_zero_iff_mem]
  ((Submodule.quotEquivOfEq _ _ hker).trans
    (f.quotKerEquivOfSurjective hf)).extendScalarsOfSurjective Ideal.Quotient.mk_surjective

/-- `standardQuotientEquiv` sends the class of the vector of the standard lattice with coordinates
`x i` to the vector with coordinates `x i` modulo `I`. -/
@[simp]
theorem standardQuotientEquiv_mk_standardEquiv (x : ι → B) :
    standardQuotientEquiv K I ι (Submodule.Quotient.mk (standardEquiv B K ι x)) =
      fun i ↦ Ideal.Quotient.mk I (x i) := by
  rw [standardQuotientEquiv, LinearEquiv.extendScalarsOfSurjective_apply, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  ext i
  simp

end Standard

end TauCeti.ProjectiveLattice
