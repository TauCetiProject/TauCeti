/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Transition
public import TauCeti.Topology.Algebra.Group.Connected
public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups

import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.GroupTheory.GroupExtension.Basic
import TauCeti.GroupTheory.Index.Map
import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.Existence
import TauCeti.NumberTheory.NumberField.Global.Ideles.IdentityComponent.ClassGroup
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.IdentityComponent

/-!
# Homomorphisms with finite image from the relative Weil group

Let `L/K` be a finite Galois extension of number fields. If `M/L` is a finite extension that is
Galois over `K`, then a homomorphism `φ` from `W_{L/K}` can be composed with the transition map
`W_{M/K} → W_{L/K}`. This file proves that `φ` has open kernel exactly when, for some `M`, this
composite is the inflation of a homomorphism from the Galois group `Gal(M/K)`, and that `φ` then has
finite image. Here the target of `φ` is any monoid, so the statement applies to representations, as
homomorphisms to the endomorphisms of a module. If the target has a `T₁` topology, then the
continuous homomorphisms with finite image from the relative Weil groups of `K` are those that come
from finite Galois groups over `K`.

On `C_M` the transition map is the norm `C_M → C_L`, so the composite is inflated from `Gal(M/K)`
exactly when `φ` is trivial on the norm group `N_{M/L}(C_M)`. By the existence theorem of global
class field theory every open subgroup of `C_L` contains such a norm group.

If `M` is replaced by a larger field `N`, then the homomorphism from `Gal(N/K)` is the restriction
`Gal(N/K) → Gal(M/K)` followed by the homomorphism from `Gal(M/K)`, up to conjugation by an element
of `φ(C_L)`. The conjugation appears because the transition maps are compatible only up to
conjugation by `C_L`.

If the target has no small subgroups, as `GLₙ(ℂ)` does, then a continuous homomorphism has finite
image exactly when it is trivial on the identity component of `C_L`.

## Main results

All in the namespace `TauCeti.ClassFieldTheory`:

* `exists_comp_rightHom_eq_comp_relativeGlobalWeilTransition_iff`: the criterion for a given `M`.
* `isOpen_ker_relativeGlobalWeilGroup_iff`: `φ` has open kernel exactly when it comes from a finite
  Galois group.
* `finite_range_of_isOpen_ker_relativeGlobalWeilGroup`: if `φ` has open kernel, its image is finite.
* `finite_range_relativeGlobalWeilGroup_iff`: a continuous homomorphism to a `T₁` space has finite
  image exactly when it comes from a finite Galois group.
* `exists_apply_relativeGlobalWeilTransition_eq_conj`: compatibility for `M ⊆ N`, up to
  conjugation.
* `finite_range_relativeGlobalWeilGroup_iff_connectedComponentOfOne_le_ker`: the criterion on the
  identity component of `C_L`.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapters XIV and XV.
* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Sections 1 and 2.
-/

public section

open NumberField TauCeti.GlobalNumberFields
open scoped AdeleGaloisAction

namespace TauCeti.ClassFieldTheory

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L]

section Monoid

variable {H : Type*} [Monoid H]

/-- Let `K ⊆ L ⊆ M` be number fields with `L/K` and `M/K` Galois. The composite of a homomorphism
`φ` from `W_{L/K}` with the transition map `W_{M/K} → W_{L/K}` is inflated from `Gal(M/K)` exactly
when `φ` is trivial on the norm group `N_{M/L}(C_M)`. -/
theorem exists_comp_rightHom_eq_comp_relativeGlobalWeilTransition_iff
    (φ : RelativeGlobalWeilGroup K L →* H) (M : Type) [Field M] [NumberField M] [Algebra K M]
    [Algebra L M] [IsScalarTower K L M] [IsGalois K M] :
    (∃ ψ : Gal(M/K) →* H, ψ.comp (relativeGlobalWeilExtension K M).rightHom =
        φ.comp (relativeGlobalWeilTransition K L M : _ →* RelativeGlobalWeilGroup K L)) ↔
      (ideleClassNormMap L M : IdeleClassGroup (𝓞 M) M →* IdeleClassGroup (𝓞 L) L).range ≤
        (φ.comp (relativeGlobalWeilExtension K L).inl).ker := by
  have h : (φ.comp (relativeGlobalWeilTransition K L M : _ →* RelativeGlobalWeilGroup K L)).comp
        (relativeGlobalWeilExtension K M).inl =
      (φ.comp (relativeGlobalWeilExtension K L).inl).comp (ideleClassNormMap L M) := by
    ext c
    simp
  have hs := (relativeGlobalWeilExtension K M).rightHom_surjective
  rw [MonoidHom.range_le_ker_iff, ← h, ← MonoidHom.range_le_ker_iff,
    GroupExtension.range_inl_eq_ker_rightHom, ← MonoidHom.existsUnique_comp_eq_iff_ker_le _ _ hs]
  exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨ψ, hψ, fun _ h' ↦ (MonoidHom.cancel_right hs).1 (h'.trans hψ.symm)⟩,
    ExistsUnique.exists⟩

/-- A homomorphism `φ` from `W_{L/K}` to a monoid has open kernel exactly when its restriction to
`C_L` does. -/
theorem isOpen_ker_comp_inl_relativeGlobalWeilExtension_iff
    (φ : RelativeGlobalWeilGroup K L →* H) :
    IsOpen ((φ.comp (relativeGlobalWeilExtension K L).inl).ker : Set (IdeleClassGroup (𝓞 L) L)) ↔
      IsOpen (φ.ker : Set (RelativeGlobalWeilGroup K L)) :=
  have hinl := isOpenEmbedding_inl_relativeGlobalWeilExtension K L
  φ.isOpen_ker_comp_iff hinl.continuous hinl.isOpenMap

/-- **Homomorphisms with open kernel from the relative Weil group come from Galois groups.** A
homomorphism `φ` from `W_{L/K}` to a monoid has open kernel exactly when there is a finite extension
`M/L`, Galois over `K`, such that the composite of `φ` with the transition map `W_{M/K} → W_{L/K}`
is inflated from `Gal(M/K)`. -/
theorem isOpen_ker_relativeGlobalWeilGroup_iff (φ : RelativeGlobalWeilGroup K L →* H) :
    IsOpen (φ.ker : Set (RelativeGlobalWeilGroup K L)) ↔
      ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (_ : Algebra L M)
        (_ : IsScalarTower K L M) (_ : IsGalois K M) (ψ : Gal(M/K) →* H),
        ψ.comp (relativeGlobalWeilExtension K M).rightHom =
          φ.comp (relativeGlobalWeilTransition K L M : _ →* RelativeGlobalWeilGroup K L) := by
  rw [← isOpen_ker_comp_inl_relativeGlobalWeilExtension_iff]
  refine ⟨fun h ↦ ?_, fun ⟨M, _, _, _, _, _, _, h⟩ ↦ ?_⟩
  · obtain ⟨M, _, _, _, _, _, _, hM⟩ := exists_isGalois_range_ideleClassNormMap_le K h
    exact ⟨M, _, _, _, _, _, _,
      (exists_comp_rightHom_eq_comp_relativeGlobalWeilTransition_iff φ M).2 hM⟩
  · exact Subgroup.isOpen_mono
      ((exists_comp_rightHom_eq_comp_relativeGlobalWeilTransition_iff φ M).1 h)
      (isOpen_range_ideleClassNormMap L M)

/-- A homomorphism with open kernel from the relative Weil group to a monoid has finite image,
because the open subgroups of the idele class group have finite index. -/
theorem finite_range_of_isOpen_ker_relativeGlobalWeilGroup {φ : RelativeGlobalWeilGroup K L →* H}
    (hφ : IsOpen (φ.ker : Set (RelativeGlobalWeilGroup K L))) : (Set.range φ).Finite := by
  have := IdeleClassGroup.finiteIndex_of_isOpen
    ((isOpen_ker_comp_inl_relativeGlobalWeilExtension_iff φ).2 hφ)
  have := (relativeGlobalWeilExtension K L).finiteIndex_range_inl
  refine φ.finite_range_of_le_ker (H := (φ.comp (relativeGlobalWeilExtension K L).inl).ker.map
    (relativeGlobalWeilExtension K L).inl) ?_
  rw [Subgroup.map_le_iff_le_comap, MonoidHom.comap_ker]

/-- **Continuous homomorphisms with finite image from the relative Weil group come from Galois
groups.** A continuous homomorphism `φ` from `W_{L/K}` to a monoid with a `T₁` topology has finite
image exactly when there is a finite extension `M/L`, Galois over `K`, such that the composite of
`φ` with the transition map `W_{M/K} → W_{L/K}` is inflated from `Gal(M/K)`. -/
theorem finite_range_relativeGlobalWeilGroup_iff [TopologicalSpace H] [T1Space H]
    (φ : RelativeGlobalWeilGroup K L →ₜ* H) :
    (Set.range φ).Finite ↔
      ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (_ : Algebra L M)
        (_ : IsScalarTower K L M) (_ : IsGalois K M) (ψ : Gal(M/K) →* H),
        ψ.comp (relativeGlobalWeilExtension K M).rightHom =
          (φ : RelativeGlobalWeilGroup K L →* H).comp
            (relativeGlobalWeilTransition K L M : _ →* RelativeGlobalWeilGroup K L) := by
  rw [← isOpen_ker_relativeGlobalWeilGroup_iff]
  exact ⟨(φ : RelativeGlobalWeilGroup K L →* H).isOpen_ker_of_finite_range φ.continuous,
    finite_range_of_isOpen_ker_relativeGlobalWeilGroup⟩

/-- **Compatibility in a tower, up to conjugation.** Let `K ⊆ L ⊆ M ⊆ N` be number fields that
are Galois over `K`, and suppose that the composite of `φ` with the transition map
`W_{M/K} → W_{L/K}` is inflated from the homomorphism `ψ` on `Gal(M/K)`. Then the composite of `φ`
with `W_{N/K} → W_{L/K}` is inflated from the composite of `ψ` with the restriction
`Gal(N/K) → Gal(M/K)`, followed by conjugation by the value of `φ` at an element of `C_L`. -/
theorem exists_apply_relativeGlobalWeilTransition_eq_conj (φ : RelativeGlobalWeilGroup K L →* H)
    (M N : Type) [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [IsGalois K M] [Field N] [NumberField N] [Algebra K N] [Algebra L N] [Algebra M N]
    [IsScalarTower K L N] [IsScalarTower K M N] [IsScalarTower L M N] [IsGalois K N]
    {ψ : Gal(M/K) →* H}
    (hψ : ψ.comp (relativeGlobalWeilExtension K M).rightHom =
      φ.comp (relativeGlobalWeilTransition K L M : _ →* RelativeGlobalWeilGroup K L)) :
    ∃ c : IdeleClassGroup (𝓞 L) L, ∀ w, φ (relativeGlobalWeilTransition K L N w) =
      φ ((relativeGlobalWeilExtension K L).inl c) *
        ψ (AlgEquiv.restrictNormalHom M ((relativeGlobalWeilExtension K N).rightHom w)) *
          φ ((relativeGlobalWeilExtension K L).inl c⁻¹) := by
  obtain ⟨c, hc⟩ := GroupExtension.isKerConj_iff.1 <|
    isKerConj_relativeGlobalWeilTransition_comp K L M N
  refine ⟨c⁻¹, fun w ↦ ?_⟩
  have hw := DFunLike.congr_fun hψ (relativeGlobalWeilTransition K M N w)
  simp only [MonoidHom.comp_apply, rightHom_relativeGlobalWeilTransition,
    MonoidHom.coe_ofClass] at hw
  rw [hw, ← map_mul, ← map_mul, hc w]
  simp [mul_assoc]

end Monoid

/-- **The criterion on the identity component.** A continuous homomorphism from `W_{L/K}` to a group
with no small subgroups, such as `GLₙ(ℂ)`, has finite image exactly when it is trivial on the
identity component of the idele class group `C_L`. -/
theorem finite_range_relativeGlobalWeilGroup_iff_connectedComponentOfOne_le_ker {H : Type*}
    [Group H] [TopologicalSpace H] (hH : HasNoSmallSubgroups H)
    (φ : RelativeGlobalWeilGroup K L →ₜ* H) :
    (Set.range φ).Finite ↔ Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 L) L) ≤
      ((φ : RelativeGlobalWeilGroup K L →* H).comp (relativeGlobalWeilExtension K L).inl).ker := by
  let i : IdeleClassGroup (𝓞 L) L →ₜ* RelativeGlobalWeilGroup K L :=
    ⟨(relativeGlobalWeilExtension K L).inl,
      (isOpenEmbedding_inl_relativeGlobalWeilExtension K L).continuous⟩
  refine ⟨fun h ↦ ((φ.comp i).finite_range_iff_connectedComponentOfOne_le_ker hH).1
    (h.subset (Set.range_comp_subset_range i φ)), fun h ↦ ?_⟩
  exact finite_range_of_isOpen_ker_relativeGlobalWeilGroup
    ((isOpen_ker_comp_inl_relativeGlobalWeilExtension_iff _).1
      (((φ.comp i).isOpen_ker_iff_connectedComponentOfOne_le_ker hH).2 h))

end TauCeti.ClassFieldTheory
