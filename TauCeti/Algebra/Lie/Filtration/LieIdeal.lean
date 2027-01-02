/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Filtration.Operations

/-!
# The filtration of a Lie algebra by the lower central series of an ideal

A Lie ideal `I` of a Lie algebra `L` gives the descending filtration

`L ⊇ I ⊇ [I, I] ⊇ [I, [I, I]] ⊇ …`

whose layer of degree `n + 1` is the `n`-th term of the lower central series of `I`, and whose
bracket adds degrees. For `I = L` it is `TauCeti.LieFiltration.lowerCentral`. If `I` is
nilpotent, then it has finite length.

## Main definitions

* `LieIdeal.lowerCentralFiltration`: the filtration.

## Main results

* `LieIdeal.lowerCentralFiltration_layer_succ`: the layer of degree `n + 1` is the image in `L` of
  the `n`-th term of the lower central series of `I`.
* `LieIdeal.lowerCentralFiltration_top`: for `I = L` it is the lower central filtration of `L`.
* `LieIdeal.exists_lowerCentralFiltration_layer_eq_bot`: some layer vanishes if `I` is nilpotent.
-/

public section

open TauCeti LieModule

namespace LieIdeal

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (I : LieIdeal R L)

/-- **The filtration `L ⊇ I ⊇ [I, I] ⊇ …`** of a Lie algebra by the lower central series of an
ideal `I`. The layer of degree zero is `L`, that of degree `n + 1` is the `n`-th term of the lower
central series of `I`. -/
def lowerCentralFiltration : LieFiltration ℕ R L where
  layer
    | 0 => ⊤
    | n + 1 => ((LieFiltration.lowerCentral R I).map I.incl).layer (n + 1)
  antitone := antitone_nat_of_succ_le fun n ↦ by
    cases n with
    | zero => exact le_top
    | succ n => exact ((LieFiltration.lowerCentral R I).map I.incl).antitone (Nat.le_succ _)
  lie_mem {i j x y} hx hy := by
    -- An element of `L` maps the terms of the lower central series of `I` into themselves.
    have h (k : ℕ) (x : L) {y : L}
        (hy : y ∈ ((LieFiltration.lowerCentral R I).map I.incl).layer (k + 1)) :
        ⁅x, y⁆ ∈ ((LieFiltration.lowerCentral R I).map I.incl).layer (k + 1) := by
      rw [LieFiltration.map_layer, LieFiltration.lowerCentral_layer_eq_toSubmodule,
        Nat.add_sub_cancel, ← coe_lcs_eq] at hy ⊢
      obtain ⟨z, hz, rfl⟩ := hy
      refine ⟨⁅x, z⁆, (I.lcs I k).lie_mem hz, ?_⟩
      rw [LieHom.coe_toLinearMap, incl_apply, incl_apply, LieSubmodule.coe_bracket]
    cases i with
    | zero =>
      rw [zero_add]
      cases j with
      | zero => exact Submodule.mem_top
      | succ j => exact h j x hy
    | succ i =>
      cases j with
      | zero =>
        rw [← lie_skew]
        exact neg_mem (h i y hx)
      | succ j =>
        have := ((LieFiltration.lowerCentral R I).map I.incl).lie_mem hx hy
        rw [← Nat.add_assoc] at this ⊢
        exact this

@[simp]
theorem lowerCentralFiltration_layer_zero : I.lowerCentralFiltration.layer 0 = ⊤ :=
  (rfl)

/-- The layer of degree `n + 1` is the `n`-th term of the lower central series of `I`. -/
@[simp low]
theorem lowerCentralFiltration_layer_succ (n : ℕ) :
    I.lowerCentralFiltration.layer (n + 1) =
      (lowerCentralSeries R I I n).toSubmodule.map (I.incl : I →ₗ[R] L) := by
  -- The layer is defined as the layer `n + 1` of the filtration `lowerCentral R I`, mapped to `L`.
  change ((LieFiltration.lowerCentral R I).map I.incl).layer (n + 1) = _
  rw [LieFiltration.map_layer, LieFiltration.lowerCentral_layer_eq_toSubmodule, Nat.add_sub_cancel]

@[simp]
theorem lowerCentralFiltration_layer_one : I.lowerCentralFiltration.layer 1 = I.toSubmodule := by
  rw [← Nat.zero_add 1, lowerCentralFiltration_layer_succ, lowerCentralSeries_zero,
    LieSubmodule.top_toSubmodule, Submodule.map_top, ← LieHom.range_toSubmodule, incl_range,
    toLieSubalgebra_toSubmodule]

/-- For `I = L` the filtration is the lower central filtration of `L`. -/
@[simp]
theorem lowerCentralFiltration_top :
    (⊤ : LieIdeal R L).lowerCentralFiltration = LieFiltration.lowerCentral R L := by
  ext n : 2
  cases n with
  | zero => simp
  | succ n =>
    have h : Function.Surjective (⊤ : LieIdeal R L).incl := fun x ↦
      ⟨⟨x, LieSubmodule.mem_top x⟩, rfl⟩
    rw [lowerCentralFiltration_layer_succ, LieFiltration.lowerCentral_layer_eq_toSubmodule,
      Nat.add_sub_cancel]
    exact h.lieModule_lcs_map_eq (fun x y ↦ (LieHom.map_lie _ x y).symm) h n

/-- The filtration attached to a nilpotent ideal has finite length. -/
theorem exists_lowerCentralFiltration_layer_eq_bot [LieRing.IsNilpotent I] :
    ∃ n, I.lowerCentralFiltration.layer n = ⊥ := by
  obtain ⟨n, hn⟩ := (isNilpotent_iff R I I).1 inferInstance
  refine ⟨n + 1, ?_⟩
  simp [hn]

end LieIdeal
