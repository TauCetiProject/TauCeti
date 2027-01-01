/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Relative.Reciprocity
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.ShafarevichWeil.Basic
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
`W_K → Kˣ`.

The group `W_{L/K}` is constructed from the fundamental class. By the theorem of Shafarevich and
Weil it is isomorphic, as an extension, to the quotient `W_K / closure [W_L, W_L]`. Every such
isomorphism is compatible with the two reciprocity maps, so it carries the image of the inertia
group of `W_K` onto the inertia subgroup of `W_{L/K}`.

If `L/K` is unramified, then the inertia subgroup is `𝒪_Lˣ`, regarded as a subgroup of `W_{L/K}`.

## Main definitions

* `TauCeti.ClassFieldTheory.relativeLocalWeilInertia K L`: the inertia subgroup of `W_{L/K}`.

## Main results

* `TauCeti.ClassFieldTheory.inl_mem_relativeLocalWeilInertia_iff`: its intersection with `Lˣ` is
  `𝒪_Lˣ`.
* `TauCeti.ClassFieldTheory.relativeLocalWeilInertia_eq_map_of_isUnramified`: it is `𝒪_Lˣ` if `L/K`
  is unramified.
* `TauCeti.ClassFieldTheory.relativeLocalWeilToUnits_equiv_mk`: the isomorphisms
  `W_K / closure [W_L, W_L] ≃ W_{L/K}` are compatible with the reciprocity maps.
* `TauCeti.ClassFieldTheory.map_range_inertiaToWeil_eq_relativeLocalWeilInertia`: the inertia
  subgroup is the image of the inertia group of `W_K`.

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
`W_{L/K}` is the unit group of the ring of integers of `L`. -/
theorem relativeLocalWeilInertia_eq_map_of_isUnramified [IsUnramified K L] :
    relativeLocalWeilInertia K L =
      (unitFiltration L 0).map (relativeLocalWeilExtension K L).inl := by
  refine le_antisymm (fun w hw ↦ ?_) (Subgroup.map_le_iff_le_comap.2 fun b hb ↦
    inl_mem_relativeLocalWeilInertia_iff.2 hb)
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  -- The local Artin symbol of a unit of `K` is trivial, so `w` has trivial image in `Gal(L/K)^ab`.
  have h : Group.Abelianization.of ((relativeLocalWeilExtension K L).rightHom w) = 1 := by
    rw [← ofMul_eq_zero, ← localArtinMap_relativeLocalWeilToUnits ι]
    exact localArtinMap_unit_of_unramified K L ι ((mem_unitFiltration_zero _).1 hw)
  -- `Gal(L/K)` is cyclic, so it is its own abelianization.
  obtain ⟨b, rfl⟩ := (GroupExtension.rightHom_eq_one_iff _).1 <|
    Group.Abelianization.of_injective (h.trans (_root_.map_one _).symm)
  exact ⟨b, inl_mem_relativeLocalWeilInertia_iff.1 hw, rfl⟩

/-! ### Comparison with the inertia group of `W_K` -/

section Comparison

variable {κ : L →ₐ[K] SeparableClosure K}

/-- **The isomorphisms of Shafarevich and Weil are compatible with the reciprocity maps.** If
`g ∈ W_K` represents the Artin symbol of `x ∈ Kˣ`, then every equivalence of extensions
`W_K / closure [W_L, W_L] ≃ W_{L/K}` sends the class of `g` to an element with image `x` under
`W_{L/K} → Kˣ`. -/
theorem relativeLocalWeilToUnits_equiv_mk
    (e : (weilQuotientExtension K L κ).Equiv (relativeLocalWeilExtension K L)) {g : WeilGroup K}
    {x : Kˣ} (hg : (g : TopologicalAbelianization (WeilGroup K)) = weilArtinMap K x) :
    relativeLocalWeilToUnits K L (e (g : WeilQuotient K L κ)) = x := by
  refine Units.map_injective (f := (algebraMap K L : K →* L)) (algebraMap K L).injective ?_
  rw [unitsMap_algebraMap_relativeLocalWeilToUnits, ← transfer_weilQuotientExtension_mk κ hg]
  exact GroupExtension.transfer_apply_of_bijective (S := relativeLocalWeilExtension K L)
    (S₁ := weilQuotientExtension K L κ) (p := .id Gal(L/K)) (ρ := (e : _ →* _))
    Function.bijective_id (MonoidHom.ext fun b ↦ by simp) (MonoidHom.ext fun y ↦ by simp) _

/-- An equivalence of extensions `W_K / closure [W_L, W_L] ≃ W_{L/K}` sends the class of `g ∈ W_K`
to the inertia subgroup exactly when `g` lies in the inertia group of `W_K`. -/
theorem equiv_mk_mem_relativeLocalWeilInertia_iff
    (e : (weilQuotientExtension K L κ).Equiv (relativeLocalWeilExtension K L)) {g : WeilGroup K} :
    e (g : WeilQuotient K L κ) ∈ relativeLocalWeilInertia K L ↔ g ∈ (inertiaToWeil K).range := by
  obtain ⟨x, hx⟩ := surjective_weilArtinMap K (g : TopologicalAbelianization (WeilGroup K))
  -- Both conditions say that the valuation of `x` is trivial.
  have hdeg : weilDegree K g = normalizedValuation K x := by
    rw [← weilDegreeAbelianization_mk, ← hx, weilDegreeAbelianization_weilArtinMap]
  have hg : g ∈ (inertiaToWeil K).range ↔ x ∈ unitFiltration K 0 := by
    rw [range_inertiaToWeil, ← ker_weilDegree, MonoidHom.mem_ker, hdeg,
      normalizedValuation_eq_one_iff, mem_unitFiltration_zero]
  rw [hg, mem_relativeLocalWeilInertia_iff, relativeLocalWeilToUnits_equiv_mk e hx.symm]

/-- **The inertia subgroup of `W_{L/K}` is the image of the inertia group of `W_K`** under the
composite of `W_K → W_K / closure [W_L, W_L]` with any equivalence of extensions to `W_{L/K}`. -/
theorem map_range_inertiaToWeil_eq_relativeLocalWeilInertia
    (e : (weilQuotientExtension K L κ).Equiv (relativeLocalWeilExtension K L)) :
    (inertiaToWeil K).range.map ((e : _ →* RelativeLocalWeilGroup K L).comp
      (QuotientGroup.mk' (weilCommutatorSubgroup K L κ))) = relativeLocalWeilInertia K L := by
  ext w
  obtain ⟨y, rfl⟩ := EquivLike.surjective e w
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  rw [equiv_mk_mem_relativeLocalWeilInertia_iff]
  refine ⟨?_, fun hg ↦ ⟨g, hg, rfl⟩⟩
  rintro ⟨g', hg', h⟩
  exact (equiv_mk_mem_relativeLocalWeilInertia_iff e).1
    (h ▸ (equiv_mk_mem_relativeLocalWeilInertia_iff e).2 hg')

end Comparison

end TauCeti.ClassFieldTheory
