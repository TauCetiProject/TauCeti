/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Translation
public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.ThetaCoordinates
import TauCeti.Analysis.Complex.AppellHumbert.Frobenius
import TauCeti.LinearAlgebra.BilinearForm.Dual.Lattice

/-!
# The Appell–Humbert datum of degree `r` of a polarized period map

Let `x = (β_Y, Q, B)` be a polarized period map for PEL data `D` (`TauCeti.PolarizedPeriodMap`),
with Riemann form `E_B`, lattices `Λ_S` over subgroups `S ⊆ T_n`, the subgroups `Λ ⊆ T` of `D`,
the padded norm `r` of `D` and the `r`-torsion `T[r]` of `T`. As `Λ` contains every class killed
by `r`, the lattice `Λ_{T[r]}` is `{u : r u ∈ Λ_0}`, and it lies in `Λ_Λ`. The **datum of degree
`r`** is `r (B, χ_D)` for `Λ_{T[r]}` (`TauCeti.PolarizedPeriodMap.paddedAppellHumbertData`), the
datum of products of `r` theta functions of `(B, χ_D)`. Then:

* the dual of `Λ_{T[r]}` for the Riemann form `r E_B` is `Λ_T`, the dual of `Λ_0` for `E_B`;
* for every unitary character `ψ` of `Λ_{T[r]}`, the theta functions of the twist of the datum by
  `ψ` have dimension `√[T : T[r]]`, by Frobenius' formula;
* adding a vector of `Λ_T` permutes the points `a_t`, `t ∈ T`, modulo `Λ_{T[r]}`.

These are the inputs of Riemann's theta relation for products of theta coordinates
(`TauCeti.AppellHumbertData.IsPositive.finrank_mul_sum_prod_twistedTranslate_mul_prod`).

## Main definitions and results

* `TauCeti.PolarizedPeriodMap.paddedAppellHumbertData`: the datum `r (B, χ_D)` for `Λ_{T[r]}`,
  with form `r B` and Riemann form `r E_B`; it is positive.
* `TauCeti.PolarizedPeriodMap.mem_latticeOver_rTorsion_iff`: `u ∈ Λ_{T[r]} ↔ r u ∈ Λ_0`.
* `TauCeti.PolarizedPeriodMap.dualSubmodule_riemannForm_paddedAppellHumbertData`: the dual of
  `Λ_{T[r]}` for `r E_B` is `Λ_T`.
* `TauCeti.PolarizedPeriodMap.finrank_thetaSpace_paddedAppellHumbertData_add_ofAddChar_sq`: the
  dimension `√[T : T[r]]`.
* `TauCeti.PolarizedPeriodMap.exists_perm_add_liftPoint_sub_liftPoint_mem`: translations by `Λ_T`
  permute the points over `T` modulo `Λ_{T[r]}`.

## Attribution

Adapted from the proof of `New.ThetaTori.ThetaTorus.riemann_relation`
(file `src/Lib/Shimura/ThetaNormality/RiemannRelation.lean`, the folder `grh` of grh-lean,
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ThetaNormality/RiemannRelation.lean,
commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open Module IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
  TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (x : PolarizedPeriodMap D g ℓ V)

variable {x} in
/-- `Λ_{T[r]}` is the set of `u` with `r u ∈ Λ_0`, as `Λ ⊆ T` contains every class killed by
`r`. -/
theorem mem_latticeOver_rTorsion_iff {u : V} :
    u ∈ x.latticeOver D.rTorsion ↔ D.paddedNorm • u ∈ x.periodLattice := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_latticeOver.mp hu
    rw [← map_nsmul, periodPoint_mem_latticeOver, map_nsmul, AddSubgroup.mem_bot]
    exact (D.mem_rTorsion_iff.mp hy).2
  · obtain ⟨y, hy, rfl⟩ := mem_latticeOver.mp (x.mem_latticeOver_lagrangian_of_nsmul_mem hu)
    rw [← map_nsmul, periodPoint_mem_latticeOver, map_nsmul, AddSubgroup.mem_bot] at hu
    exact periodPoint_mem_latticeOver.mpr
      (D.mem_rTorsion_iff.mpr ⟨D.lagrangian_le_dualTorsion hy, hu⟩)

/-- **The Appell–Humbert datum of degree `r`**: `r (B, χ_D)` for the lattice `Λ_{T[r]}`, which lies
in `Λ_Λ`, with form `r B` and semicharacter `χ_D ^ r`. -/
def paddedAppellHumbertData : AppellHumbertData (x.latticeOver D.rTorsion) :=
  D.paddedNorm • x.appellHumbertData _ (x.latticeOver_mono D.rTorsion_le_lagrangian)

/-- The datum of degree `r` is `r (B, χ_D)`. -/
theorem paddedAppellHumbertData_def :
    x.paddedAppellHumbertData =
      D.paddedNorm • x.appellHumbertData _ (x.latticeOver_mono D.rTorsion_le_lagrangian) :=
  (rfl)

/-- The form of the datum of degree `r` is `r B`. -/
@[simp]
theorem form_paddedAppellHumbertData : x.paddedAppellHumbertData.form = D.paddedNorm • x.form := by
  rw [paddedAppellHumbertData_def, AppellHumbertData.form_nsmul, form_appellHumbertData]

/-- The Riemann form of the datum of degree `r` is `r E_B`. -/
@[simp]
theorem riemannForm_paddedAppellHumbertData :
    x.paddedAppellHumbertData.riemannForm = D.paddedNorm • x.form.riemannForm := by
  rw [AppellHumbertData.riemannForm_eq_form_riemannForm, form_paddedAppellHumbertData,
    ContinuousLinearMap.riemannForm_nsmul]

/-- The datum of degree `r` is positive. -/
theorem isPositive_paddedAppellHumbertData : x.paddedAppellHumbertData.IsPositive :=
  (x.isPositive_appellHumbertData _).nsmul D.paddedNorm_ne_zero

/-- **The dual of `Λ_{T[r]}`** for the Riemann form `r E_B` of the datum of degree `r` is `Λ_T`. -/
theorem dualSubmodule_riemannForm_paddedAppellHumbertData :
    x.paddedAppellHumbertData.riemannForm.dualSubmodule (x.latticeOver D.rTorsion) =
      x.latticeOver D.dualTorsion := by
  rw [riemannForm_paddedAppellHumbertData, ← x.dualSubmodule_periodLattice]
  refine le_antisymm (LinearMap.BilinForm.dualSubmodule_le_of_nsmul_mem _
    (Nat.cast_ne_zero.mpr D.paddedNorm_ne_zero) fun u hu ↦ mem_latticeOver_rTorsion_iff.mpr hu) ?_
  -- `r E_B (u, l) = E_B (u, r l)` and `r l ∈ Λ_0`
  intro u hu l hl
  simpa only [LinearMap.smul_apply, map_nsmul] using hu _ (mem_latticeOver_rTorsion_iff.mp hl)

/-- **The dimension of the theta functions of degree `r`.** For every unitary character `ψ` of
`Λ_{T[r]}`, the square of the dimension of the theta functions of the datum of degree `r` twisted
by `ψ` is `[T : T[r]]`. -/
theorem finrank_thetaSpace_paddedAppellHumbertData_add_ofAddChar_sq
    (ψ : AddChar (x.latticeOver D.rTorsion) Circle) :
    finrank ℂ (x.paddedAppellHumbertData + AppellHumbertData.ofAddChar ψ).thetaSpace ^ 2 =
      D.rTorsion.relIndex D.dualTorsion := by
  have := x.finiteDimensional
  have hT := D.rTorsion_le_lagrangian.trans D.lagrangian_le_dualTorsion
  have := x.discreteTopology_latticeOver hT
  have := x.isZLattice_latticeOver hT
  rw [x.isPositive_paddedAppellHumbertData.finrank_thetaSpace_add_ofAddChar ψ,
    x.isPositive_paddedAppellHumbertData.finrank_thetaSpace_sq,
    dualSubmodule_riemannForm_paddedAppellHumbertData, relIndex_latticeOver]

/-- **Translations permute the points over `T` modulo `Λ_{T[r]}`.** For `u ∈ Λ_T` there is a
permutation `e` of `T` with `u + a_s - a_{e s} ∈ Λ_{T[r]}` for every `s ∈ T`. -/
theorem exists_perm_add_liftPoint_sub_liftPoint_mem {u : V}
    (hu : u ∈ x.latticeOver D.dualTorsion) :
    ∃ e : Equiv.Perm D.dualTorsion, ∀ s : D.dualTorsion,
      u + x.liftPoint s - x.liftPoint (e s) ∈ x.latticeOver D.rTorsion := by
  obtain ⟨y, hy, rfl⟩ := mem_latticeOver.mp hu
  refine ⟨Equiv.addLeft ⟨_, hy⟩, fun s ↦ x.latticeOver_mono bot_le ?_⟩
  -- `Q y - a_t ∈ Λ_0` for `t = [y]_g`, and `a_{t + s} - (a_t + a_s) ∈ Λ_0`
  have h := sub_mem (x.periodPoint_sub_liftPoint_mem_periodLattice (y := y) rfl)
    (x.liftPoint_add_sub_mem_periodLattice (g.torsionClass y) s)
  convert h using 1
  simp only [Equiv.coe_addLeft, AddSubgroup.coe_add]
  abel

end TauCeti.PolarizedPeriodMap
