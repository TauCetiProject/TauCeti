/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Basic

import TauCeti.NumberTheory.LocalField.Anabelian.Slim

/-!
# The centre of the local Weil group is trivial

Let `K` be a nonarchimedean local field, `G_K` its absolute Galois group and `W_K ≤ G_K` the local
Weil group. The centralizer of `W_K` in `G_K` is trivial: as `W_K` is dense in `G_K`, an element
commuting with `W_K` is central in `G_K`, and `G_K` has trivial centre
(`TauCeti.IsNonarchimedeanLocalField.center_absoluteGaloisGroup_eq_bot`). In particular the centre
of `W_K` is trivial.

This supplies the hypothesis `Subgroup.center W = ⊥` of
`TauCeti.WildInertialParameter.map_center_twistedCentralizer`, which computes the centre of the
twisted centralizer of a wild inertial parameter, for `W = W_K`.

## Main results

* `TauCeti.ClassFieldTheory.centralizer_localWeilGroup_eq_bot`: the centralizer of `W_K` in `G_K`
  is trivial.
* `TauCeti.ClassFieldTheory.center_weilGroup_eq_bot`: the centre of `W_K` is trivial.

## References

* R. Kurinczuk, D. Skodlerack, S. Stevens, *Endo-parameters for p-adic classical groups*,
  Invent. Math. 223 (2021), §1.21, where the triviality of the centre of the Weil group is used.
-/

public section

universe u

namespace TauCeti.ClassFieldTheory

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The centralizer of the local Weil group in the absolute Galois group is trivial. -/
@[simp]
theorem centralizer_localWeilGroup_eq_bot :
    Subgroup.centralizer (localWeilGroup K : Set (Field.absoluteGaloisGroup K)) = ⊥ := by
  rw [eq_bot_iff, ← IsNonarchimedeanLocalField.center_absoluteGaloisGroup_eq_bot K]
  intro σ hσ
  -- `σ` commutes with the dense subgroup `W_K`, hence with all of `G_K`.
  have h : (fun τ ↦ τ * σ) = fun τ ↦ σ * τ :=
    Continuous.ext_on (dense_localWeilGroup K) (by fun_prop) (by fun_prop)
      fun τ hτ ↦ Subgroup.mem_centralizer_iff.1 hσ τ hτ
  exact Subgroup.mem_center_iff.2 (congrFun h)

/-- **The centre of the local Weil group is trivial.** -/
@[simp]
theorem center_weilGroup_eq_bot : Subgroup.center (WeilGroup K) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun w hw ↦ injective_weilToAbsolute K ?_
  rw [← Subgroup.centralizer_univ] at hw
  rw [map_one, ← Subgroup.mem_bot, ← centralizer_localWeilGroup_eq_bot K, ← range_weilToAbsolute,
    MonoidHom.coe_range, ← Set.image_univ]
  exact Subgroup.map_centralizer_le_centralizer_image _ _ (Subgroup.mem_map_of_mem _ hw)

end TauCeti.ClassFieldTheory
