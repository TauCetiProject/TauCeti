/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Filtration.Basic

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

* `LieIdeal.lowerCentralFiltration_layer_succ`: the layer of degree `n + 1` is the image of
  `LieIdeal.lcs`.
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
    | n + 1 => ((I.lcs I n).map (LieSubmodule.incl I)).toSubmodule
  antitone := antitone_nat_of_succ_le fun n ↦ by
    cases n with
    | zero => exact le_top
    | succ n =>
      refine (LieSubmodule.toSubmodule_le_toSubmodule _ _).2 (LieSubmodule.map_mono ?_)
      rw [lcs_succ]
      exact LieSubmodule.lie_le_right _ _
  lie_mem {i j x y} hx hy := by
    cases i with
    | zero =>
      rw [zero_add]
      cases j with
      | zero => exact Submodule.mem_top
      | succ j => exact ((I.lcs I j).map (LieSubmodule.incl I)).lie_mem hy
    | succ i =>
      cases j with
      | zero =>
        rw [← lie_skew]
        exact neg_mem (((I.lcs I i).map (LieSubmodule.incl I)).lie_mem hx)
      | succ j =>
        obtain ⟨x, hx, rfl⟩ := hx
        obtain ⟨y, hy, rfl⟩ := hy
        rw [SetLike.mem_coe, coe_lcs_eq] at hx hy
        rw [← Nat.add_assoc]
        refine ⟨⁅x, y⁆, ?_, rfl⟩
        have h := lie_lowerCentralSeries_le (R := R) I i j (LieSubmodule.lie_mem_lie hx hy)
        rw [Nat.add_right_comm] at h
        rw [SetLike.mem_coe, coe_lcs_eq]
        exact h

@[simp]
theorem lowerCentralFiltration_layer_zero : I.lowerCentralFiltration.layer 0 = ⊤ :=
  (rfl)

/-- The layer of degree `n + 1` is the `n`-th term of the lower central series of `I`. -/
theorem lowerCentralFiltration_layer_succ (n : ℕ) :
    I.lowerCentralFiltration.layer (n + 1) = ((I.lcs I n).map (LieSubmodule.incl I)).toSubmodule :=
  (rfl)

@[simp]
theorem lowerCentralFiltration_layer_one : I.lowerCentralFiltration.layer 1 = I.toSubmodule := by
  ext x
  simp [lowerCentralFiltration_layer_succ]

/-- For `I = L` the filtration is the lower central filtration of `L`. -/
@[simp]
theorem lowerCentralFiltration_top :
    (⊤ : LieIdeal R L).lowerCentralFiltration = LieFiltration.lowerCentral R L := by
  ext n : 2
  cases n with
  | zero => simp
  | succ n =>
    rw [lowerCentralFiltration_layer_succ, lcs_top,
      LieModule.map_lowerCentralSeries_eq n fun x ↦ ⟨⟨x, LieSubmodule.mem_top x⟩, rfl⟩,
      LieFiltration.lowerCentral_layer_eq_toSubmodule, Nat.add_sub_cancel]

/-- The filtration attached to a nilpotent ideal has finite length. -/
theorem exists_lowerCentralFiltration_layer_eq_bot [LieRing.IsNilpotent I] :
    ∃ n, I.lowerCentralFiltration.layer n = ⊥ := by
  obtain ⟨n, hn⟩ := (isNilpotent_iff R I I).1 inferInstance
  refine ⟨n + 1, ?_⟩
  rw [lowerCentralFiltration_layer_succ, LieSubmodule.toSubmodule_map, coe_lcs_eq, hn]
  simp

end LieIdeal
