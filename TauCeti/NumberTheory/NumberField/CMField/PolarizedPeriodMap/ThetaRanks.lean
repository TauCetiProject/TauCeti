/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap
import TauCeti.Analysis.Complex.AppellHumbert.Frobenius

/-!
# The dimensions of the theta functions of degree `r ^ j` of a polarized period map

Let `x` be a polarized period map for PEL data `D` (`TauCeti.PolarizedPeriodMap`), with Riemann
form `E_B`, period lattice `Λ_0`, lattices `Λ_S` over subgroups `S ⊆ T_n`, the group `T` of `D`
and its level `r` (`TauCeti.PELData.paddedNorm`). For `m ≠ 0` the dual of `Λ_0` for `m E_B` is
the lattice over the classes `y` with `m y ∈ T`, since `Λ_T` is the dual of `Λ_0` for `E_B`; its
index over `Λ_0` is the number of these classes. By Frobenius' dimension formula
(`TauCeti.AppellHumbertData.IsPositive.finrank_thetaSpace_sq`), the theta functions of
`m (B, χ_D)` for `Λ_0` have squared dimension `#{y : m y ∈ T}`. For `m = r ^ j` the dimension is
the count `σ_j = ⌊√#{y : r ^ j y ∈ T}⌋` of the degree bound of `D` (`AddSubgroup.thetaRank`):
these are the expected ranks of the ideals of reduced theta vectors in the degrees `r ^ j`.

## Main results

* `TauCeti.PolarizedPeriodMap.mem_latticeOver_comap_nsmulAddMonoidHom_iff`: for `m ≠ 0`, the
  lattice over `{y : m y ∈ S}` is `{u : m u ∈ Λ_S}`.
* `TauCeti.PolarizedPeriodMap.dualSubmodule_nsmul_periodLattice`: the dual of `Λ_0` for `m E_B`.
* `TauCeti.PolarizedPeriodMap.finrank_thetaSpace_nsmul_appellHumbertData_sq`: Frobenius' formula
  in degree `m`.
* `TauCeti.PolarizedPeriodMap.finrank_thetaSpace_pow_nsmul_appellHumbertData`: the dimension in
  degree `r ^ j` is `σ_j`.

## Provenance

Adapted from the dimension count in the proof of the private
`New.ThetaTori.ThetaTorus.finrank_imageMod_eq_thetaRanks` and the dual-lattice step of
`New.ThetaTori.ThetaTorus.isCutOutAt_reduction` in
`src/Lib/Shimura/ThetaNormality/RiemannRelation.lean` of leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6` (lineage: grh-lean, https://github.com/lsernau/grh-lean, commit `72fead1`,
Apache 2.0, Copyright 2026 Anthropic, PBC). Here the count holds for every polarized period map,
without good reduction, and in every degree `m ≠ 0`.
-/

public section

noncomputable section

open Module IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (x : PolarizedPeriodMap D g ℓ V)

/-- For `m ≠ 0`, the lattice over the classes `y` with `m y ∈ S` is `{u : m u ∈ Λ_S}`. -/
theorem mem_latticeOver_comap_nsmulAddMonoidHom_iff {S : AddSubgroup (n → AdeleQuotient (𝓞 E) E)}
    {m : ℕ} (hm : m ≠ 0) {u : V} :
    u ∈ x.latticeOver (S.comap (nsmulAddMonoidHom m)) ↔ m • u ∈ x.latticeOver S := by
  have key (y : n → E) : m • x.periodPoint y ∈ x.latticeOver S ↔ m • g.torsionClass y ∈ S := by
    rw [← map_nsmul, periodPoint_mem_latticeOver, map_nsmul]
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_latticeOver.mp hu
    exact (key y).mpr hy
  obtain ⟨y, -, hyu⟩ := mem_latticeOver.mp hu
  have hmy : m • ((m : E)⁻¹ • y) = y := by
    rw [← Nat.cast_smul_eq_nsmul E, smul_inv_smul₀ (Nat.cast_ne_zero.mpr hm)]
  obtain rfl : u = x.periodPoint ((m : E)⁻¹ • y) := by
    refine smul_right_injective V (Nat.cast_ne_zero.mpr hm : (m : ℝ) ≠ 0) ?_
    simp only [Nat.cast_smul_eq_nsmul, ← map_nsmul, hmy, hyu]
  exact periodPoint_mem_latticeOver.mpr ((key _).mp hu)

/-- For `m ≠ 0`, the dual of `Λ_0` for `m E_B` is the lattice over the classes `y` with
`m y ∈ T`. -/
theorem dualSubmodule_nsmul_periodLattice {m : ℕ} (hm : m ≠ 0) :
    (m • x.form.riemannForm).dualSubmodule x.periodLattice =
      x.latticeOver (D.dualTorsion.comap (nsmulAddMonoidHom m)) := by
  ext u
  rw [x.mem_latticeOver_comap_nsmulAddMonoidHom_iff hm, ← x.dualSubmodule_periodLattice,
    LinearMap.BilinForm.mem_dualSubmodule, LinearMap.BilinForm.mem_dualSubmodule]
  simp only [LinearMap.smul_apply, map_nsmul]

/-- **Frobenius' formula for the theta functions of degree `m`.** For `m ≠ 0`, the square of the
dimension of the theta functions of `m (B, χ_D)` for `Λ_0` is the number of classes `y` with
`m y ∈ T`. -/
theorem finrank_thetaSpace_nsmul_appellHumbertData_sq {m : ℕ} (hm : m ≠ 0) :
    finrank ℂ (m • x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace ^ 2 =
      Nat.card {y : n → AdeleQuotient (𝓞 E) E // m • y ∈ D.dualTorsion} := by
  have := x.finiteDimensional
  have := x.discreteTopology_latticeOver bot_le
  have := x.isZLattice_latticeOver bot_le
  rw [((x.isPositive_appellHumbertData _).nsmul hm).finrank_thetaSpace_sq,
    AppellHumbertData.riemannForm_eq_form_riemannForm, AppellHumbertData.form_nsmul,
    form_appellHumbertData, ContinuousLinearMap.riemannForm_nsmul,
    x.dualSubmodule_nsmul_periodLattice hm, relIndex_latticeOver, AddSubgroup.relIndex_bot_left]
  rfl

/-- **The theta ranks.** The theta functions of `r ^ j (B, χ_D)` for `Λ_0` have dimension
`σ_j = ⌊√#{y : r ^ j y ∈ T}⌋` (`AddSubgroup.thetaRank`). -/
theorem finrank_thetaSpace_pow_nsmul_appellHumbertData (j : ℕ) :
    finrank ℂ (D.paddedNorm ^ j •
      x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace =
        D.dualTorsion.thetaRank D.paddedNorm j := by
  rw [AddSubgroup.thetaRank_def, ← x.finrank_thetaSpace_nsmul_appellHumbertData_sq
    (pow_ne_zero j D.paddedNorm_ne_zero), Nat.sqrt_eq']

end TauCeti.PolarizedPeriodMap
