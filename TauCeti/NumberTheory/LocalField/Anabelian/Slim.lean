/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.NumberTheory.LocalField.NormalizedValuation

import TauCeti.FieldTheory.Galois.CentralizerFixingSubgroup
import TauCeti.NumberTheory.LocalField.ArtinSchreier
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.RamificationIndex

/-!
# The absolute Galois group of a local field is slim

Let `K` be a nonarchimedean local field of any characteristic and let `Ω` be a separable closure of
`K`. This file proves that the centralizer in `Gal(Ω/K)` of every open subgroup is trivial, a
property called *slimness* in anabelian geometry. In particular `Gal(Ω/K)` has trivial centre, and
so does every open subgroup.

An automorphism `σ` centralizing an open subgroup centralizes `Gal(Ω/L)` for all sufficiently large
finite extensions `L` of `K`, so it suffices to show that `σ` is then trivial on `L`. The usual
proof of this uses the reciprocity map of `L`. The one given here only uses the structure of `L`:

* in characteristic zero, Kummer theory shows that `σ` fixes all roots of unity and that `σ a / a`
  is an `n`-th power in `L` for all `n` and `a ≠ 0`, hence is `1`, as `Lˣ` is residually finite;
* in characteristic `p`, Artin–Schreier theory shows that `σ a - a` has the form `c ^ p - c` with
  `c ∈ L` for all `a ∈ L`. As `K` is imperfect, no nonzero `K`-line in `L` consists of such
  elements, so `σ a = a`.

## Main results

* `TauCeti.IsNonarchimedeanLocalField.centralizer_gal_eq_bot_of_isOpen`: the centralizer of an open
  subgroup of `Gal(Ω/K)` is trivial.
* `TauCeti.IsNonarchimedeanLocalField.center_gal_eq_bot`: the centre of `Gal(Ω/K)` is trivial.
* `TauCeti.IsNonarchimedeanLocalField.centralizer_absoluteGaloisGroup_eq_bot_of_isOpen` and
  `TauCeti.IsNonarchimedeanLocalField.center_absoluteGaloisGroup_eq_bot`: the same for
  `Field.absoluteGaloisGroup K`, the automorphism group of an algebraic closure.

## References

* S. Mochizuki, *The absolute anabelian geometry of hyperbolic curves*, §1.1, for the notion of
  slimness and the result for local fields of characteristic zero.
-/

public section

namespace TauCeti.IsNonarchimedeanLocalField

section Slim

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Ω : Type*} [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  [IsSepClosed Ω]

/-- An automorphism `σ` of a separable closure `Ω` of a local field `K` which commutes with
`Gal(Ω/L)`, for a finite extension `L` of `K` inside `Ω`, is trivial on `L`. -/
private theorem mem_fixingSubgroup_of_mem_centralizer {L : IntermediateField K Ω}
    [FiniteDimensional K L] {σ : Gal(Ω/K)}
    (hσ : σ ∈ Subgroup.centralizer (L.fixingSubgroup : Set Gal(Ω/K))) :
    σ ∈ L.fixingSubgroup := by
  obtain _ | ⟨p, hp, _⟩ := CharP.exists' K
  · let _ := finiteIntermediateFieldValuativeRel K Ω L
    let _ := finiteIntermediateFieldTopology K Ω L
    have := finiteIntermediateField_isNonarchimedeanLocalField K Ω L
    have := finiteIntermediateField_valuativeExtension K Ω L
    obtain ⟨x, hx⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
    refine L.mem_fixingSubgroup_of_mem_centralizer hσ (normalizedValuation L) (x := x) ?_
    rw [Ne, normalizedValuation_algebraMap_eq_one_iff, hx, ofAdd_eq_one]
    exact one_ne_zero
  · rw [IntermediateField.mem_fixingSubgroup_iff]
    intro a ha
    lift a to L using ha
    have h (y : K) : ∃ c : L, (c : Ω) ^ p - c = y • (σ a - a) := by
      obtain ⟨c, hc⟩ := L.exists_pow_sub_self_eq_apply_sub_self hσ (y • a)
      exact ⟨c, by rw [hc, IntermediateField.coe_smul, map_smul, smul_sub]⟩
    -- The difference `d = σ a - a` lies in `L`, by the case `y = 1`.
    obtain ⟨c, hc⟩ := h 1
    rw [one_smul] at hc
    have hd : c ^ p - c = 0 :=
      eq_zero_of_forall_exists_pow_sub_self_eq_smul K p fun y ↦ by
        obtain ⟨b, hb⟩ := h y
        exact ⟨b, Subtype.ext (by simpa [hc] using hb)⟩
    rw [← sub_eq_zero, ← hc]
    simpa only [map_sub, map_pow, map_zero, IntermediateField.algebraMap_apply] using
      congrArg (algebraMap L Ω) hd

/-- **The absolute Galois group of a local field is slim**: for a separable closure `Ω` of a
nonarchimedean local field `K`, the centralizer of every open subgroup of `Gal(Ω/K)` is trivial. -/
theorem centralizer_gal_eq_bot_of_isOpen {H : Subgroup Gal(Ω/K)}
    (hH : IsOpen (H : Set Gal(Ω/K))) :
    Subgroup.centralizer (H : Set Gal(Ω/K)) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ ↦ AlgEquiv.ext fun x ↦ ?_
  obtain ⟨L, _, hL⟩ := (krullTopology_mem_nhds_one_iff K Ω _).1 (hH.mem_nhds H.one_mem)
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) x)
  -- Enlarge `L` so that it contains `x`.
  have hσ' : σ ∈ (L ⊔ IntermediateField.adjoin K {x}).fixingSubgroup :=
    mem_fixingSubgroup_of_mem_centralizer <| Subgroup.centralizer_le
      ((IntermediateField.fixingSubgroup_antitone le_sup_left).trans hL) hσ
  exact (IntermediateField.mem_fixingSubgroup_iff _ σ).1 hσ' x
    (le_sup_right (a := L) (IntermediateField.mem_adjoin_simple_self K x))

variable (K Ω) in
/-- **The absolute Galois group of a local field has trivial centre**, for a separable closure `Ω`
of a nonarchimedean local field `K`. -/
@[simp]
theorem center_gal_eq_bot : Subgroup.center Gal(Ω/K) = ⊥ := by
  rw [← Subgroup.centralizer_univ, ← Subgroup.coe_top]
  exact centralizer_gal_eq_bot_of_isOpen isOpen_univ

end Slim

section AbsoluteGaloisGroup

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The centralizer of an open subgroup of `Field.absoluteGaloisGroup K` is trivial, for a
nonarchimedean local field `K`. -/
theorem centralizer_absoluteGaloisGroup_eq_bot_of_isOpen
    {H : Subgroup (Field.absoluteGaloisGroup K)}
    (hH : IsOpen (H : Set (Field.absoluteGaloisGroup K))) :
    Subgroup.centralizer (H : Set (Field.absoluteGaloisGroup K)) = ⊥ := by
  let e := absoluteGaloisGroupRestrictEquiv K
  have he : IsOpen (H.map e.toMonoidHom : Set (AbsoluteGaloisGroup K)) := by
    rw [Subgroup.coe_map]
    exact e.toHomeomorph.isOpenMap _ hH
  refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ ↦ (map_eq_one_iff e e.injective).1 ?_
  rw [← Subgroup.mem_bot, ← centralizer_gal_eq_bot_of_isOpen he, Subgroup.coe_map]
  exact Subgroup.map_centralizer_le_centralizer_image _ e.toMonoidHom
    (Subgroup.mem_map_of_mem e.toMonoidHom hσ)

variable (K) in
/-- The absolute Galois group `Field.absoluteGaloisGroup K` of a nonarchimedean local field has
trivial centre. -/
@[simp]
theorem center_absoluteGaloisGroup_eq_bot :
    Subgroup.center (Field.absoluteGaloisGroup K) = ⊥ := by
  rw [← Subgroup.centralizer_univ, ← Subgroup.coe_top]
  exact centralizer_absoluteGaloisGroup_eq_bot_of_isOpen isOpen_univ

end AbsoluteGaloisGroup

end TauCeti.IsNonarchimedeanLocalField
