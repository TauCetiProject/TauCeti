/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic

/-!
# Adding Hamiltonians linear in the target point to the Floer data

Let `(J, K_s, K_t)` be Floer data on a domain in `ℝ × ℝ` with values in a symplectic vector space
`(V, ω)`, and let `a, b : ℝ × ℝ → V`. The Hamiltonians `y ↦ ω(a(z), y)` and `y ↦ ω(b(z), y)` are
linear in the target point, with constant Hamiltonian vector fields `-a(z)` and `-b(z)`
(`TauCeti.SymplecticForm.hamiltonianVectorField_apply_left`). Adding them to `K_s` and `K_t`:

* shifts the Floer operator by the constant vector `a(z) + J(z, u(z)) b(z)` at each point
  (`TauCeti.SymplecticForm.floerOperator_add_apply_left`), so a suitable choice of `a` and `b` makes
  any map a solution of the Floer equation;
* changes the zeroth-order part of the linearized operator only through the target derivative of
  `J`: by `(dJ(u) ·) b(z)` (`TauCeti.SymplecticForm.floerLinearizationCoeff_add_apply_left`),
  since the target derivatives of the added vector fields vanish. In particular adding a linear
  Hamiltonian to `K_s` alone does not change the linearized operator.

This is how the index of a linearized operator along a map which solves the Floer equation only off
a compact set is compared with the index along a solution: the correction which makes the map a
solution is supported in the compact set, and it changes the linearized operator by a
compactly supported zeroth-order term.
-/

public section

open scoped Topology

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Adding linear Hamiltonians shifts the Floer operator by a constant vector.** Where `K_s(z)`
and `K_t(z)` are differentiable at `u(z)`, adding `ω(a(z), ·)` to `K_s` and `ω(b(z), ·)` to `K_t`
changes the Floer operator at `z` by `a(z) + J(z, u(z)) b(z)`. -/
theorem floerOperator_add_apply_left (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    {Ks Kt : ℝ × ℝ → V → ℝ} (u : ℝ × ℝ → V) (a b : ℝ × ℝ → V) {z : ℝ × ℝ}
    (hKs : DifferentiableAt ℝ (Ks z) (u z)) (hKt : DifferentiableAt ℝ (Kt z) (u z)) :
    ω.floerOperator J (fun z y ↦ Ks z y + ω (a z) y) (fun z y ↦ Kt z y + ω (b z) y) u z =
      ω.floerOperator J Ks Kt u z + a z + J z (u z) (b z) := by
  have hl (c : V) : DifferentiableAt ℝ (fun y ↦ ω c y) (u z) :=
    (ω.toBilinForm.toContinuousBilinearMap c).differentiableAt
  have hXs := ω.hamiltonianVectorField_add hKs (hl (a z))
  have hXt := ω.hamiltonianVectorField_add hKt (hl (b z))
  simp only [hamiltonianVectorField_apply_left] at hXs hXt
  simp only [floerOperator_def, Pi.add_def] at hXs hXt ⊢
  rw [hXs, hXt, map_sub, map_sub, map_add, map_neg]
  abel

/-- **Adding linear Hamiltonians changes the linearized operator only through `dJ`.** Where `K_s(z)`
and `K_t(z)` are differentiable near `u(z)`, adding `ω(a(z), ·)` to `K_s` and `ω(b(z), ·)` to `K_t`
changes the zeroth-order part of the linearized Floer operator at `z` by `(dJ(z, u(z)) ·) b(z)`.
In particular it does not depend on `a`. -/
theorem floerLinearizationCoeff_add_apply_left (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) {Ks Kt : ℝ × ℝ → V → ℝ} (u : ℝ × ℝ → V) (a b : ℝ × ℝ → V)
    {z : ℝ × ℝ} (hKs : ∀ᶠ y in 𝓝 (u z), DifferentiableAt ℝ (Ks z) y)
    (hKt : ∀ᶠ y in 𝓝 (u z), DifferentiableAt ℝ (Kt z) y) :
    ω.floerLinearizationCoeff J (fun z y ↦ Ks z y + ω (a z) y) (fun z y ↦ Kt z y + ω (b z) y) u
        z =
      ω.floerLinearizationCoeff J Ks Kt u z + (fderiv ℝ (J z) (u z)).flip (b z) := by
  have hl (c : V) (y : V) : DifferentiableAt ℝ (fun y ↦ ω c y) y :=
    (ω.toBilinForm.toContinuousBilinearMap c).differentiableAt
  -- Near `u z` the added Hamiltonians shift the vector fields by the constants `-a z`, `-b z`.
  have hX {K : ℝ × ℝ → V → ℝ} (c : V) (hK : ∀ᶠ y in 𝓝 (u z), DifferentiableAt ℝ (K z) y) :
      ω.hamiltonianVectorField (fun y ↦ K z y + ω c y) =ᶠ[𝓝 (u z)]
        fun y ↦ ω.hamiltonianVectorField (K z) y + -c := by
    filter_upwards [hK] with y hy
    have h := ω.hamiltonianVectorField_add hy (hl c y)
    rwa [hamiltonianVectorField_apply_left] at h
  have hXs := hX (a z) hKs
  have hXt := hX (b z) hKt
  ext v
  rw [_root_.add_apply, ContinuousLinearMap.flip_apply]
  simp only [floerLinearizationCoeff_apply, hXs.fderiv_eq, hXt.fderiv_eq, hXt.eq_of_nhds,
    fderiv_add_const, sub_add_eq_sub_sub, map_sub, map_neg]
  abel

end TauCeti.SymplecticForm
