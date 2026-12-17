/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Int
public import TauCeti.Analysis.Complex.AppellHumbert.Positive
public import TauCeti.Analysis.Complex.AppellHumbert.Translation

/-!
# Twisting ample Appell–Humbert data by torsion points

Twisting by any unitary character `ψ` of `L` keeps a positive datum positive
(`TauCeti.AppellHumbertData.IsPositive.add_ofAddChar`). Twisting an Appell–Humbert datum `D` of
ample type (`TauCeti.AppellHumbertData.IsAmpleType`) by a
unitary character `ψ` of `L` of finite order preserves being of ample type
(`TauCeti.AppellHumbertData.IsAmpleType.add_ofAddChar`). In particular, so does twisting by the
Riemann character `D.riemannChar w` of a torsion point `w ∈ L.torsionPoints`
(`TauCeti.AppellHumbertData.IsAmpleType.add_ofAddChar_riemannChar`).

## Provenance

Adapted from the ampleness step of `New.ThetaTori.mul_shift_mem_sizes`
(file `src/Lib/Shimura/GoodReduction/TorsionSizes.lean`) in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC).
-/

public section

open scoped Real

namespace TauCeti.AppellHumbertData

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}

/-- Twisting a positive datum by a unitary character keeps it positive: the Riemann form does not
change. -/
theorem IsPositive.add_ofAddChar {D : AppellHumbertData L} (hD : D.IsPositive)
    (ψ : AddChar L Circle) : (D + ofAddChar ψ).IsPositive := by
  rw [isPositive_iff_hasPositiveRiemannForm, form_add_ofAddChar,
    ← isPositive_iff_hasPositiveRiemannForm]
  exact hD

/-- Twisting a datum of ample type by a unitary character of finite order preserves being of
ample type. -/
theorem IsAmpleType.add_ofAddChar {D : AppellHumbertData L} (hD : D.IsAmpleType)
    {ψ : AddChar L Circle} (hψ : IsOfFinOrder (ψ : L → Circle)) :
    (D + ofAddChar ψ).IsAmpleType := by
  refine ⟨hD.isPositive.add_ofAddChar ψ, ?_⟩
  rw [semichar_add, semichar_ofAddChar]
  exact hD.isOfFinOrder_semichar.mul hψ

/-- Twisting a datum of ample type by the Riemann character of a torsion point preserves being of
ample type. -/
theorem IsAmpleType.add_ofAddChar_riemannChar {D : AppellHumbertData L} (hD : D.IsAmpleType)
    (w : L.torsionPoints) : (D + ofAddChar (D.riemannChar w)).IsAmpleType := by
  obtain ⟨r, hr, hrw⟩ := Submodule.mem_torsionPoints_iff.mp w.property
  refine hD.add_ofAddChar (isOfFinOrder_iff_pow_eq_one.mpr ⟨r, Nat.pos_of_ne_zero hr,
    funext fun l ↦ ?_⟩)
  have hmul : r • (2 * π * D.riemannForm w l) = 2 * π * D.riemannForm (r • (w : V)) l := by
    simp [nsmul_eq_mul, mul_left_comm]
  rw [Pi.pow_apply, riemannChar_apply, ← Circle.exp_nsmul, hmul]
  exact D.circleExp_two_pi_mul_riemannForm_eq_one ⟨r • (w : V), hrw⟩ l

end TauCeti.AppellHumbertData
