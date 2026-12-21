/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.TwoGeneration
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.RankOne

/-!
# Generation by opposite transvections

Over a prime field, any two nonidentity opposite transvections generate the special
linear group in dimension two. Over a commutative ring of prime characteristic, the
two unit-parameter transvections generate exactly when the ring is its prime subring.
-/

public section

open Subgroup

variable {p : ℕ} [Fact p.Prime]

namespace TauCeti

open Matrix

/-- Opposite nonidentity transvections over a prime field generate the determinant kernel. -/
theorem closure_pair_transvectionUnit_eq_ker_det {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    closure {transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) a,
      transvectionUnit one_ne_zero b} = GeneralLinearGroup.det.ker := by
  apply le_antisymm
  · rw [closure_le]
    simp [Set.insert_subset_iff, MonoidHom.mem_ker]
  rw [← SpecialLinearGroup.range_toGL_eq_ker_det]
  apply SpecialLinearGroup.toGL.sl2_range_le_of_transvection_mem
  · intro t
    rw [toGL_transvection_eq_transvectionUnit]
    exact transvectionUnit_mem_of_ne_zero _ _ ha (subset_closure (by simp)) t
  · intro t
    rw [toGL_transvection_eq_transvectionUnit]
    exact transvectionUnit_mem_of_ne_zero _ _ hb (subset_closure (by simp)) t

end TauCeti

namespace TauCeti.Matrix.SpecialLinearGroup

open _root_.Matrix.SpecialLinearGroup

/-- An upper and a lower nonidentity transvection generate `SL₂(𝔽ₚ)`. -/
theorem closure_pair_transvection_eq_top {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    closure {transvection (zero_ne_one : (0 : Fin 2) ≠ 1) a,
      transvection one_ne_zero b} = ⊤ := by
  apply Subgroup.map_injective toGL_injective
  simp only [MonoidHom.map_closure, Set.image_pair, toGL_transvection_eq_transvectionUnit,
    closure_pair_transvectionUnit_eq_ker_det ha hb, Subgroup.map_top, range_toGL_eq_ker_det]

/-- The two standard transvections generate over a commutative ring of characteristic `p`
exactly when the ring has `p` elements. In particular they do not generate over the field of
nine elements. -/
theorem closure_pair_transvection_one_eq_top_iff (R : Type*) [CommRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] :
    closure {transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : R),
      transvection one_ne_zero 1} = ⊤ ↔ Nat.card R = p := by
  let f := ZMod.castHom (dvd_refl p) R
  have hinj : Function.Injective f := ZMod.castHom_injective R
  have hr := congrArg (Subgroup.map (map (n := Fin 2) f))
    (closure_pair_transvection_eq_top (p := p) one_ne_zero one_ne_zero)
  simp only [MonoidHom.map_closure, Set.image_pair, map_transvection, map_one, Subgroup.map_top]
    at hr
  rw [hr, eq_top_iff]
  constructor
  · intro h
    have hsurj : Function.Surjective f := by
      intro x
      have hx := (mem_range_map_iff hinj _).mp
        (h (Subgroup.mem_top (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) x))) 0 1
      rw [transvection_apply_same] at hx
      exact hx
    rw [← Nat.card_eq_of_bijective f ⟨hinj, hsurj⟩, Nat.card_zmod]
  · intro h g _
    have := Nat.finite_of_card_ne_zero (h.symm ▸ (Fact.out : p.Prime).ne_zero : Nat.card R ≠ 0)
    have hf := hinj.bijective_of_nat_card_le (by rw [Nat.card_zmod, h])
    exact (mem_range_map_iff hinj g).mpr fun i j ↦ hf.surjective (g i j)

end TauCeti.Matrix.SpecialLinearGroup
