/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Relative.Reciprocity
public import TauCeti.NumberTheory.LocalField.Norm.Basic
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified

/-!
# The inertia subgroup of the relative local Weil group

Let `L/K` be a finite Galois extension of a nonarchimedean local field, with relative Weil extension

`1 → Lˣ → W_{L/K} → Gal(L/K) → 1`.

This file defines the inertia subgroup of `W_{L/K}` as the inverse image of the units of `𝒪_K` under
the homomorphism `W_{L/K} → Kˣ` that is given by the transfer. The motivation is that for the Weil
group `W_K` of `K` the inertia group is the inverse image of the units under the reciprocity map
`W_K → Kˣ`. The group `W_{L/K}` is constructed from the fundamental class, and its inertia subgroup
is not compared here with the image of the inertia group of `W_K`.

If `L/K` is unramified, then the inertia subgroup is `𝒪_Lˣ`, regarded as a subgroup of `W_{L/K}`.

## Main definitions

* `TauCeti.ClassFieldTheory.relativeLocalWeilInertia K L`: the inertia subgroup of `W_{L/K}`.

## Main results

* `TauCeti.ClassFieldTheory.inl_mem_relativeLocalWeilInertia_iff`: its intersection with `Lˣ` is
  `𝒪_Lˣ`.
* `TauCeti.ClassFieldTheory.relativeLocalWeilInertia_eq_map_of_isUnramified`: it is `𝒪_Lˣ` if `L/K`
  is unramified.

## References

* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

noncomputable section

open GroupExtension

namespace TauCeti.ClassFieldTheory

variable {K L : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

variable (K L) in
/-- **The inertia subgroup of the relative local Weil group** `W_{L/K}`: the elements whose image in
`Kˣ` under `relativeLocalWeilToUnits K L` is a unit of the ring of integers. -/
def relativeLocalWeilInertia : Subgroup (RelativeLocalWeilGroup K L) :=
  (unitFiltration K 0).comap (relativeLocalWeilToUnits K L)

/-- The defining condition for membership in the inertia subgroup. -/
theorem mem_relativeLocalWeilInertia_iff {w : RelativeLocalWeilGroup K L} :
    w ∈ relativeLocalWeilInertia K L ↔ relativeLocalWeilToUnits K L w ∈ unitFiltration K 0 :=
  .rfl

instance : (relativeLocalWeilInertia K L).Normal :=
  Subgroup.normal_comap _

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension K L]

/-- A unit of `L` lies in the inertia subgroup of `W_{L/K}` exactly when it is a unit of the ring of
integers of `L`. -/
@[simp]
theorem inl_mem_relativeLocalWeilInertia_iff {b : Lˣ} :
    (relativeLocalWeilExtension K L).inl b ∈ relativeLocalWeilInertia K L ↔
      b ∈ unitFiltration L 0 := by
  rw [mem_relativeLocalWeilInertia_iff, relativeLocalWeilToUnits_inl,
    normUnits_mem_unitFiltration_zero_iff]

/-- **Inertia in the unramified case.** If `L/K` is unramified, then the inertia subgroup of
`W_{L/K}` is the unit group of the ring of integers of `L`. The local Artin symbol of a unit of `K`
is trivial in this case, so an element of the inertia subgroup has trivial image in `Gal(L/K)`. -/
theorem relativeLocalWeilInertia_eq_map_of_isUnramified [IsUnramified K L] :
    relativeLocalWeilInertia K L =
      (unitFiltration L 0).map (relativeLocalWeilExtension K L).inl := by
  refine le_antisymm (fun w hw ↦ ?_) (Subgroup.map_le_iff_le_comap.2 fun b hb ↦
    inl_mem_relativeLocalWeilInertia_iff.2 hb)
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  have h : Group.Abelianization.of ((relativeLocalWeilExtension K L).rightHom w) = 1 := by
    rw [← ofMul_eq_zero, ← localArtinMap_relativeLocalWeilToUnits ι]
    exact localArtinMap_unit_of_unramified K L ι ((mem_unitFiltration_zero _).1 hw)
  -- `Gal(L/K)` is cyclic, so it is its own abelianization.
  obtain ⟨b, rfl⟩ := (GroupExtension.rightHom_eq_one_iff _).1 <|
    Group.Abelianization.of_injective (h.trans (_root_.map_one _).symm)
  exact ⟨b, inl_mem_relativeLocalWeilInertia_iff.1 hw, rfl⟩

end TauCeti.ClassFieldTheory
