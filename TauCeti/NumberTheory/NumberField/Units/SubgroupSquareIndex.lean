/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import TauCeti.Algebra.Group.PowMonoidHom

import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.GroupTheory.Subgroup.Square
import TauCeti.NumberTheory.NumberField.Units.Dirichlet

/-!
# Square classes of subgroups of integer units

For any subgroup `P` of the integer units of a number field `F`, the index `[P : P²]`
divides `2 ^ (NumberField.Units.rank F + 1)` and hence `2 ^ [F : ℚ]`. In particular its
square-class quotient is finite. This bounds the square classes of the congruence units
that occur in the connected polarization groups. The proof uses the Dirichlet decomposition
formalized in `TauCeti.NumberTheory.NumberField.Units.Dirichlet`.

## Main results

* `NumberField.subgroup_units_sq_index_dvd`: divisibility by two to the unit rank plus one.
* `NumberField.subgroup_units_sq_index_dvd_pow_finrank`: divisibility by two to the field degree.
-/

public section

namespace NumberField

open NumberField.Units

/-- A number field's integer units are a quotient of a free abelian group of rank
`rank F + 1`. -/
private theorem exists_surjective_units_of_free (F : Type*) [Field F] [NumberField F] :
    ∃ f : Multiplicative (ℤ × (Fin (rank F) → ℤ)) →* (𝓞 F)ˣ, Function.Surjective f := by
  let e := unitsMulEquivTorsionProdMultiplicative F
  obtain ⟨ζ, hζ⟩ := exists_zpow_surjective (torsion F)
  let t := MulEquiv.prodMultiplicative ℤ (Fin (rank F) → ℤ)
  let z : Multiplicative ℤ →* torsion F := zpowersHom (torsion F) ζ
  have hz : Function.Surjective z := fun x => by
    obtain ⟨n, hn⟩ := hζ x
    refine ⟨Multiplicative.ofAdd n, ?_⟩
    simp only [z, zpowersHom_apply]
    exact hn
  exact ⟨e.symm.toMonoidHom.comp ((z.prodMap (MonoidHom.id _)).comp t.toMonoidHom),
    e.symm.surjective.comp ((hz.prodMap Function.surjective_id).comp t.surjective)⟩

/-- For a number field, the square index of a subgroup of integer units divides
two to one more than the unit rank. -/
theorem subgroup_units_sq_index_dvd {F : Type*} [Field F] [NumberField F]
    (P : Subgroup (𝓞 F)ˣ) :
    (Subgroup.square P).index ∣ 2 ^ (rank F + 1) := by
  let A := ℤ × (Fin (rank F) → ℤ)
  obtain ⟨f, hf⟩ := exists_surjective_units_of_free F
  let L := P.comap f
  let V := L.toAddSubgroup.toIntSubmodule
  have hLP : L.map f = P := Subgroup.map_comap_eq_self_of_surjective hf P
  let e : L.map f ≃* P := MulEquiv.subgroupCongr hLP
  let g : L →* P := e.toMonoidHom.comp (f.subgroupMap L)
  have hg : Function.Surjective g := e.surjective.comp (f.subgroupMap_surjective L)
  have hmap : (Subgroup.square L).map g = Subgroup.square P := by
    rw [← Subgroup.squareSubgroup_top_eq_square L, ← Subgroup.squareSubgroup_top_eq_square P,
      Subgroup.map_squareSubgroup, Subgroup.map_top_of_surjective g hg]
  have hind : (Subgroup.square L).index = 2 ^ Module.finrank ℤ V := by
    let sqL : L →* L := powMonoidHom 2
    have h : sqL.toAdditive = nsmulAddMonoidHom (α := Additive L) 2 := by
      exact AddMonoidHom.ext fun x => ofMul_pow 2 x.toMul
    calc
      _ = (nsmulAddMonoidHom (α := Additive L) 2).range.index := by
        rw [TauCeti.square_eq_range_powMonoidHom]
        -- `sqL` is the squaring endomorphism whose range defines the square subgroup.
        change sqL.range.index = _
        rw [← Subgroup.index_toAddSubgroup, ← MonoidHom.coe_toAdditive_range, h]
      -- `V` has the additive carrier of `L` with its induced integer module structure.
      _ = _ := AddSubgroup.index_range_nsmul V 2
  have hdim : Module.finrank ℤ V ≤ rank F + 1 := by
    calc
      _ ≤ Module.finrank ℤ A := Submodule.finrank_le V
      _ = _ := by simp [A, Module.finrank_prod, add_comm]
  calc
    _ ∣ (Subgroup.square L).index := hmap ▸ (Subgroup.square L).index_map_dvd hg
    _ ∣ _ := hind.symm ▸ pow_dvd_pow 2 hdim

/-- For a number field, the square index of a subgroup of integer units divides
two to the field degree. -/
theorem subgroup_units_sq_index_dvd_pow_finrank {F : Type*} [Field F] [NumberField F]
    (P : Subgroup (𝓞 F)ˣ) :
    (Subgroup.square P).index ∣ 2 ^ Module.finrank ℚ F := by
  refine (subgroup_units_sq_index_dvd P).trans (pow_dvd_pow 2 ?_)
  have := rank_add_nrComplexPlaces_add_one F
  omega

/-- Each subgroup of the integer units of a number field has finitely many square classes. -/
instance finiteIndex_square_subgroup_units {F : Type*} [Field F] [NumberField F]
    (P : Subgroup (𝓞 F)ˣ) : (Subgroup.square P).FiniteIndex :=
  Subgroup.finiteIndex_iff.mpr
    (ne_zero_of_dvd_ne_zero (by positivity) (subgroup_units_sq_index_dvd P))

/-- A subgroup of the integer units of a number field has at most two to the field degree
square classes, counted by the index of its square subgroup. -/
theorem subgroup_units_sq_index_le {F : Type*} [Field F] [NumberField F]
    (P : Subgroup (𝓞 F)ˣ) : (Subgroup.square P).index ≤ 2 ^ Module.finrank ℚ F :=
  Nat.le_of_dvd (by positivity) (subgroup_units_sq_index_dvd_pow_finrank P)

end NumberField
