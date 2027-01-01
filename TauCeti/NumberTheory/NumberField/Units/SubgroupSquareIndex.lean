/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.Algebra.Group.PowMonoidHom

import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.NumberTheory.NumberField.Units.Dirichlet

/-!
# Square classes of subgroups of integer units

Dirichlet's decomposition presents the units as a quotient of a finite-rank free abelian
group. Pulling a subgroup back to that group bounds the number of its square classes.
-/

public section

namespace NumberField

open NumberField.Units

/-- The square index of a subgroup of integer units divides two to the field degree. -/
theorem subgroup_units_sq_index_dvd {F : Type*} [Field F] [NumberField F]
    (P : Subgroup (𝓞 F)ˣ) :
    (Subgroup.square P).index ∣ 2 ^ Module.finrank ℚ F := by
  let A := ℤ × (Fin (rank F) → ℤ)
  let e := unitsMulEquivTorsionProdMultiplicative F
  obtain ⟨ζ, hζ⟩ := exists_zpow_surjective (torsion F)
  let f : Multiplicative A →* (𝓞 F)ˣ :=
    e.symm.toMonoidHom.comp
      { toFun := fun x => (ζ ^ x.toAdd.1, Multiplicative.ofAdd x.toAdd.2)
        map_one' := by simp
        map_mul' := fun x y => Prod.ext (zpow_add _ _ _) rfl }
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨n, hn⟩ := hζ (e x).1
    exact ⟨Multiplicative.ofAdd (n, (e x).2.toAdd), e.symm_apply_eq.mpr (Prod.ext hn rfl)⟩
  let L := P.comap f
  let V := L.toAddSubgroup.toIntSubmodule
  let g : L →* P := (f.comp L.subtype).codRestrict P fun x => x.property
  have hg : Function.Surjective g := by
    intro p
    obtain ⟨x, hx⟩ := hf (p : (𝓞 F)ˣ)
    exact ⟨⟨x, show f x ∈ P by rw [hx]; exact p.property⟩, Subtype.ext hx⟩
  let sqL : L →* L := powMonoidHom 2
  have hmap : sqL.range.map g = Subgroup.square P := by
    rw [TauCeti.square_eq_range_powMonoidHom]
    ext p
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨g x, (map_pow g x 2).symm⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := hg x
      exact ⟨sqL y, ⟨y, rfl⟩, map_pow g y 2⟩
  have hind : sqL.range.index = 2 ^ Module.finrank ℤ V := by
    have h : sqL.toAdditive = nsmulAddMonoidHom (α := Additive L) 2 :=
      AddMonoidHom.ext fun _ => rfl
    calc
      _ = (nsmulAddMonoidHom (α := Additive L) 2).range.index := by
        rw [← Subgroup.index_toAddSubgroup, ← MonoidHom.coe_toAdditive_range, h]
      _ = _ := AddSubgroup.index_range_nsmul V 2
  have hdim : Module.finrank ℤ V ≤ rank F + 1 := by
    calc
      _ ≤ Module.finrank ℤ A := Submodule.finrank_le V
      _ = _ := by simp [A, Module.finrank_prod, add_comm]
  have hrank : rank F + 1 ≤ Module.finrank ℚ F := by
    have := rank_add_nrComplexPlaces_add_one F
    omega
  calc
    _ ∣ sqL.range.index := hmap ▸ sqL.range.index_map_dvd hg
    _ ∣ _ := by rw [hind]; exact pow_dvd_pow 2 (hdim.trans hrank)

/-- Each subgroup of the integer units has finitely many square classes. -/
theorem finiteIndex_square_subgroup_units {F : Type*} [Field F] [NumberField F]
    (P : Subgroup (𝓞 F)ˣ) : (Subgroup.square P).FiniteIndex :=
  Subgroup.finiteIndex_iff.mpr
    (ne_zero_of_dvd_ne_zero (by positivity) (subgroup_units_sq_index_dvd P))

/-- A subgroup of the integer units has at most two to the field degree square classes. -/
theorem subgroup_units_sq_index_le {F : Type*} [Field F] [NumberField F]
    (P : Subgroup (𝓞 F)ˣ) : (Subgroup.square P).index ≤ 2 ^ Module.finrank ℚ F :=
  Nat.le_of_dvd (by positivity) (subgroup_units_sq_index_dvd P)

end NumberField
