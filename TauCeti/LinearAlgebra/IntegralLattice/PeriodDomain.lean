/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import TauCeti.LinearAlgebra.BilinearForm.PeriodDomain
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic

/-!
# The action of lattice isometries on period domains

An integral lattice `L` on a rational vector space `V` has the real form `B_ℝ` on `ℝ ⊗[ℚ] V`, and
so a period domain `Ω_L` of lines in `ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)`
(`LinearMap.BilinForm.periodDomain`). Each lattice vector `δ` cuts out its period hyperplane `H_δ`,
the periods orthogonal to `δ` (`LinearMap.BilinForm.periodHyperplane`). This file lets an isometry
of lattices `e : L → M` act on lines of the complexification, through the complexification of its
real scalar extension (`TauCeti.IntegralLattice.Isometry.mapProjectivization`), and shows that the
action is functorial, carries `Ω_L` onto `Ω_M`, and carries `H_δ` onto `H_{e δ}`.

## Main definitions

* `TauCeti.IntegralLattice.Isometry.mapProjectivization`: the action of an isometry of lattices on
  lines of the complexification.

## Main results

* `TauCeti.IntegralLattice.Isometry.mapProjectivization_mk`: the action on the line of a vector.
* `TauCeti.IntegralLattice.Isometry.baseChange_map_app_tmul_tmul`: the complexified real scalar
  extension of an isometry preserves the forms against pure tensors.
* `TauCeti.IntegralLattice.Isometry.mapProjectivization_refl`,
  `TauCeti.IntegralLattice.Isometry.mapProjectivization_mapProjectivization`,
  `TauCeti.IntegralLattice.Isometry.mapProjectivization_trans` and
  `TauCeti.IntegralLattice.Isometry.mapProjectivization_symm`: isometries act functorially.
* `TauCeti.IntegralLattice.Isometry.mapProjectivization_mem_periodDomain_iff`: isometries carry
  `Ω_L` onto `Ω_M`.
* `TauCeti.IntegralLattice.Isometry.mapProjectivization_mem_periodHyperplane_iff`: isometries carry
  `H_δ` to `H_{e δ}`.

## References

* D. Huybrechts, *Lectures on K3 surfaces*, Cambridge University Press (2016), Chapter 6, §1.
* V. Gritsenko and K. Hulek, *Moduli of polarized Enriques surfaces*, §2.
-/

public section

open scoped TensorProduct LinearAlgebra.Projectivization
open LinearMap (BilinForm)

namespace TauCeti.IntegralLattice

variable {V W U : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup U] [Module ℚ U]
variable {L : IntegralLattice V} {M : IntegralLattice W} {N : IntegralLattice U}

/-! ### The action of isometries -/

namespace Isometry

/-- **The action of an isometry of lattices on lines of the complexification**: the projective map
induced by the complexification of its real scalar extension. -/
noncomputable def mapProjectivization (e : Isometry L M) :
    ℙ ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) ≃ ℙ ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] W)) :=
  (((e.toIsometryEquiv.baseChange ℝ : ℝ ⊗[ℚ] V ≃ₗ[ℝ] ℝ ⊗[ℚ] W)).baseChange ℝ ℂ _ _
    ).mapProjectivization

/-- The action of an isometry is induced by the complexification of its real scalar extension. -/
theorem mapProjectivization_def (e : Isometry L M) :
    e.mapProjectivization =
      ((e.toIsometryEquiv.baseChange ℝ : ℝ ⊗[ℚ] V ≃ₗ[ℝ] ℝ ⊗[ℚ] W).baseChange ℝ ℂ _ _
        ).mapProjectivization :=
  (rfl)

/-- The action of an isometry sends the line of `z` to the line of its image under the
complexification of the real scalar extension. -/
@[simp]
theorem mapProjectivization_mk (e : Isometry L M) (z : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) (hz : z ≠ 0) :
    e.mapProjectivization (Projectivization.mk ℂ z hz) =
      Projectivization.mk ℂ
        ((e.toIsometryEquiv.baseChange ℝ : ℝ ⊗[ℚ] V ≃ₗ[ℝ] ℝ ⊗[ℚ] W).baseChange ℝ ℂ _ _ z)
        (by simpa using hz) :=
  LinearEquiv.mapProjectivization_mk _ z hz

/-- The complexified real scalar extension of an isometry preserves the doubly base-changed forms
against a pure tensor of an ambient vector. -/
@[simp]
theorem baseChange_map_app_tmul_tmul (e : Isometry L M) (z : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) (a : ℂ)
    (b : ℝ) (v : V) :
    (M.form.baseChange ℝ).baseChange ℂ
        ((e.toIsometryEquiv.baseChange ℝ : ℝ ⊗[ℚ] V ≃ₗ[ℝ] ℝ ⊗[ℚ] W).baseChange ℝ ℂ _ _ z)
        (a ⊗ₜ (b ⊗ₜ e v)) =
      (L.form.baseChange ℝ).baseChange ℂ z (a ⊗ₜ (b ⊗ₜ v)) := by
  have h := (e.toIsometryEquiv.baseChange ℝ).baseChange_map_app_tmul z a (b ⊗ₜ v)
  rwa [LinearMap.BilinForm.IsometryEquiv.baseChange_tmul] at h

/-- The identity isometry acts trivially. -/
@[simp]
theorem mapProjectivization_refl :
    (Isometry.refl L).mapProjectivization = Equiv.refl (ℙ ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V))) := by
  rw [mapProjectivization_def, LinearMap.BilinForm.IsometryEquiv.toLinearEquiv_baseChange,
    toLinearEquiv_refl, ← LinearEquiv.one_eq_refl, LinearEquiv.baseChange_one,
    LinearEquiv.baseChange_one]
  exact LinearEquiv.mapProjectivization_refl

/-- **The action is compatible with composition**: acting by `e` and then by `f` is acting by
`e.trans f`. -/
@[simp]
theorem mapProjectivization_mapProjectivization (e : Isometry L M) (f : Isometry M N)
    (p : ℙ ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V))) :
    f.mapProjectivization (e.mapProjectivization p) = (e.trans f).mapProjectivization p := by
  simp only [mapProjectivization_def, LinearMap.BilinForm.IsometryEquiv.toLinearEquiv_baseChange,
    toLinearEquiv_trans, LinearEquiv.baseChange_trans,
    LinearEquiv.mapProjectivization_mapProjectivization]

/-- The bijection by which a composed isometry acts is the composite of the bijections by which
its factors act. -/
@[simp]
theorem mapProjectivization_trans (e : Isometry L M) (f : Isometry M N) :
    e.mapProjectivization.trans f.mapProjectivization = (e.trans f).mapProjectivization :=
  Equiv.ext (mapProjectivization_mapProjectivization e f)

/-- The action of the inverse isometry is the inverse action. -/
@[simp]
theorem mapProjectivization_symm (e : Isometry L M) :
    e.symm.mapProjectivization = e.mapProjectivization.symm := by
  ext p
  rw [Equiv.eq_symm_apply, mapProjectivization_mapProjectivization, Isometry.symm_trans_self,
    mapProjectivization_refl, Equiv.refl_apply]

/-- **Isometries act on period domains.** -/
@[simp]
theorem mapProjectivization_mem_periodDomain_iff (e : Isometry L M)
    (p : ℙ ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V))) :
    e.mapProjectivization p ∈ (M.form.baseChange ℝ).periodDomain ↔
      p ∈ (L.form.baseChange ℝ).periodDomain :=
  LinearMap.BilinForm.mapProjectivization_baseChange_mem_periodDomain_iff
    (e.toIsometryEquiv.baseChange ℝ) p

/-- **Isometries carry period hyperplanes to period hyperplanes**: `e` carries `H_δ` onto
`H_{e δ}`. -/
@[simp]
theorem mapProjectivization_mem_periodHyperplane_iff (e : Isometry L M)
    (p : ℙ ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V))) (δ : V) :
    e.mapProjectivization p ∈ (M.form.baseChange ℝ).periodHyperplane (1 ⊗ₜ[ℚ] e δ) ↔
      p ∈ (L.form.baseChange ℝ).periodHyperplane (1 ⊗ₜ[ℚ] δ) := by
  have h := LinearMap.BilinForm.mapProjectivization_baseChange_mem_periodHyperplane_iff
    (e.toIsometryEquiv.baseChange ℝ) p (1 ⊗ₜ[ℚ] δ)
  rwa [LinearMap.BilinForm.IsometryEquiv.baseChange_tmul] at h

end Isometry

end TauCeti.IntegralLattice
