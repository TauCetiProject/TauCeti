/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Topology.Homeomorph.Quotient
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Diamond
public import TauCeti.NumberTheory.ModularForms.Fricke.Conjugation
import TauCeti.NumberTheory.ModularForms.Fricke.Operator

/-!
# The Fricke involution of the orbit space `Γ₁(N) \ ℍ`

The Fricke matrix `W = !![0, -1; N, 0]` acts on `ℍ` as `w_N z = -1 / (N z)`
(`TauCeti.coe_frickeGL_smul`). It conjugates the action of `σ ∈ Γ₀(N)` to that of `W σ W⁻¹`
(`TauCeti.frickeGL_smul_smul`), which lies in `Γ₁(N)` when `σ` does, so `w_N` carries
`Γ₁(N)`-orbits to `Γ₁(N)`-orbits (`TauCeti.frickeGL_smul_mem_orbit`) and descends to a
homeomorphism of `Γ₁(N) \ ℍ` (`TauCeti.gamma1QuotientFricke`). It is an involution, since `W²` is
scalar. It inverts the diamond operators: for `σ = !![a, b; c, d] ∈ Γ₀(N)` the lower-right entry of
`W σ W⁻¹` is `a`, the inverse of `d` modulo `N`, so `w_N ⟨d⟩ = ⟨d⁻¹⟩ w_N`.

## Main definitions

* `TauCeti.gamma1QuotientFricke`: the Fricke involution of `Γ₁(N) \ ℍ`.

## Main results

* `TauCeti.coe_frickeGL_smul`: `w_N z = -1 / (N z)`.
* `TauCeti.frickeGL_smul_smul`, `TauCeti.frickeGL_smul_mem_orbit`: the Fricke matrix conjugates
  the action of `σ ∈ Γ₀(N)` to that of `W σ W⁻¹`, so it carries `Γ₁(N)`-orbits to
  `Γ₁(N)`-orbits.
* `TauCeti.gamma1QuotientFricke_gamma1QuotientFricke`, `TauCeti.gamma1QuotientFricke_symm`: the
  Fricke involution of `Γ₁(N) \ ℍ` is an involution.
* `TauCeti.gamma1QuotientFricke_smul`: it carries the diamond operator `⟨d⟩` to `⟨d⁻¹⟩`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, §5.5.
-/

public section

open MulAction UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

namespace TauCeti

variable (N : ℕ) [NeZero N]

/-- **The Fricke involution of `ℍ`**: the Fricke matrix `!![0, -1; N, 0]` acts as
`z ↦ -1 / (N z)`. -/
theorem coe_frickeGL_smul (z : ℍ) : ((frickeGL ℝ N • z : ℍ) : ℂ) = -1 / (N * z) := by
  rw [coe_smul_of_det_pos val_det_frickeGL_pos]
  simp [num, denom, coe_frickeGL]

/-- The Fricke matrix carries the action of `σ ∈ Γ₀(N)` on `ℍ` to that of `W σ W⁻¹`. -/
theorem frickeGL_smul_smul (σ : Gamma0 N) (z : ℍ) :
    frickeGL ℝ N • ((σ : SL(2, ℤ)) • z) = frickeConjSL σ • frickeGL ℝ N • z := by
  rw [ModularGroup.sl_moeb, ModularGroup.sl_moeb, smul_smul, smul_smul]
  exact congrArg (· • z) (frickeGL_mul_mapGL ℝ σ)

/-- **The Fricke matrix normalizes `Γ₁(N)`** on `ℍ`: it carries the `Γ₁(N)`-orbit of `w` into
that of `w_N w`, `γ` to `W γ W⁻¹`. -/
theorem frickeGL_smul_mem_orbit {z w : ℍ} (h : z ∈ orbit (Gamma1 N) w) :
    frickeGL ℝ N • z ∈ orbit (Gamma1 N) (frickeGL ℝ N • w) := by
  obtain ⟨γ, rfl⟩ := mem_orbit_iff.mp h
  refine mem_orbit_iff.mpr ⟨frickeConjGamma1 γ, ?_⟩
  rw [Subgroup.smul_def, Subgroup.smul_def, coe_frickeConjGamma1]
  exact (frickeGL_smul_smul N ⟨γ, Gamma1_le_Gamma0 N γ.property⟩ w).symm

/-- **The Fricke involution of `Γ₁(N) \ ℍ`.** The Fricke involution `w_N z = -1 / (N z)` of `ℍ`
normalizes `Γ₁(N)`, so it descends to a homeomorphism of `Γ₁(N) \ ℍ` sending the orbit of `z` to
that of `w_N z`. It is its own inverse (`TauCeti.gamma1QuotientFricke_symm`). -/
noncomputable def gamma1QuotientFricke :
    orbitRel.Quotient (Gamma1 N) ℍ ≃ₜ orbitRel.Quotient (Gamma1 N) ℍ :=
  Homeomorph.Quotient.congr (Homeomorph.smul (frickeGL ℝ N)) fun z w ↦ by
    simp only [Homeomorph.smul_apply, orbitRel_apply]
    exact ⟨frickeGL_smul_mem_orbit N, fun h ↦ by
      simpa only [frickeGL_smul_frickeGL_smul] using frickeGL_smul_mem_orbit N h⟩

/-- The Fricke involution sends the orbit of `z` to the orbit of `w_N z`. -/
@[simp]
theorem gamma1QuotientFricke_mk (z : ℍ) :
    gamma1QuotientFricke N ⟦z⟧ = ⟦frickeGL ℝ N • z⟧ :=
  (rfl)

/-- The Fricke involution of `Γ₁(N) \ ℍ` is an involution. -/
@[simp]
theorem gamma1QuotientFricke_gamma1QuotientFricke (q : orbitRel.Quotient (Gamma1 N) ℍ) :
    gamma1QuotientFricke N (gamma1QuotientFricke N q) = q := by
  induction q using Quotient.inductionOn with
  | h z => rw [gamma1QuotientFricke_mk, gamma1QuotientFricke_mk, frickeGL_smul_frickeGL_smul]

/-- The Fricke involution of `Γ₁(N) \ ℍ` is its own inverse. -/
@[simp]
theorem gamma1QuotientFricke_symm : (gamma1QuotientFricke N).symm = gamma1QuotientFricke N :=
  Homeomorph.ext fun q ↦ (gamma1QuotientFricke N).symm_apply_eq.mpr
    (gamma1QuotientFricke_gamma1QuotientFricke N q).symm

/-- **The Fricke involution inverts the diamond operators**: `w_N ⟨d⟩ = ⟨d⁻¹⟩ w_N` on
`Γ₁(N) \ ℍ`. -/
theorem gamma1QuotientFricke_smul (d : (ZMod N)ˣ) (q : orbitRel.Quotient (Gamma1 N) ℍ) :
    gamma1QuotientFricke N (d • q) = d⁻¹ • gamma1QuotientFricke N q := by
  obtain ⟨σ, rfl⟩ := Gamma0Map_toHomUnits_surjective d
  induction q using Quotient.inductionOn with
  | h z =>
    rw [units_smul_gamma1Quotient_mk, gamma1QuotientFricke_mk, gamma1QuotientFricke_mk,
      frickeGL_smul_smul, ← toHomUnits_gamma0Map_frickeConjGamma0_eq_inv,
      units_smul_gamma1Quotient_mk, coe_frickeConjGamma0]

end TauCeti
