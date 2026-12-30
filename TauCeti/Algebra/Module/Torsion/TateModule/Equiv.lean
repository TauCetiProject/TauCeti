/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Module.Torsion.TateModule

/-!
# Torsion projections of Tate-module equivalences

For an additive equivalence, `TauCeti.TateModule.proj_mapLinearEquiv` and
`TauCeti.TateModule.proj_mapLinearEquiv_symm` identify the maps at each level with
the restriction to prime-power torsion and its inverse.
-/

public section

namespace TauCeti.TateModule

variable {p : ℕ} [Fact p.Prime] {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The induced equivalence acts on each projection by restriction to torsion. -/
theorem proj_mapLinearEquiv (e : A ≃+ B) (x : TateModule p A) (n : ℕ) :
    proj n (mapLinearEquiv e x) = e.torsionByCongr (↑(p ^ n : ℕ)) (proj n x) := by
  apply Subtype.ext
  rw [mapLinearEquiv_apply, proj_map, levelMap_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.torsionByCongr_apply_coe]

/-- The inverse induced equivalence acts by the inverse equivalence on torsion. -/
theorem proj_mapLinearEquiv_symm (e : A ≃+ B) (x : TateModule p B) (n : ℕ) :
    proj n ((mapLinearEquiv e).symm x) =
      (e.torsionByCongr (↑(p ^ n : ℕ))).symm (proj n x) := by
  rw [AddEquiv.eq_symm_apply, ← proj_mapLinearEquiv, LinearEquiv.apply_symm_apply]

end TauCeti.TateModule
