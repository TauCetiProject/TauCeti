/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic

/-!
# The derivative of the Floer operator in a parameter of the data

Let `(J_q, K_{s,q}, K_{t,q})` be Floer data that depend on a parameter `q` in a normed space `P`.
The solutions of the Floer equations of the family are pairs `(q, u)`, and the linearization of the
equation at a pair `(p, u)` is `(ξ, μ) ↦ D_u ξ + S μ`, for the linearized operator `D_u` at the
parameter `p` and the derivative `S` of the Floer operator in the parameter. This file defines `S`
at a point of the domain and computes it from the derivatives of the data. Its realization as an
operator to `L²` is in `TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Parameter`.

## Main definitions

* `TauCeti.SymplecticForm.floerParameterDeriv`: the derivative of the Floer operator in the
  parameter, at a point.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `floerParameterDeriv_eq_zero` and `floerParameterDeriv_const`: the derivative vanishes where the
  data do not depend on the parameter.
* `floerParameterDeriv_congr_data_of_eventuallyEq`: the derivative along `u` at `z` only depends on
  the almost complex structures at the target point `u z` and the Hamiltonians near it.
* `hasFDerivAt_floerOperator_parameter` and `floerParameterDeriv_apply`: the Floer operator is
  differentiable in the parameter, and its derivative in terms of the derivatives of the data.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611, on one-parameter families of Floer data.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Section 3.1, on regular homotopies and the parametrized moduli spaces.
-/

public section

noncomputable section

open Function Filter Topology ContinuousLinearMap

namespace TauCeti.SymplecticForm

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The parameter derivative of the Floer operator.** For a family of Floer data
`(J_q, K_{s,q}, K_{t,q})` with parameter `q` in a normed space `P` and a fixed map `u`, this is the
derivative at `p` of `q ↦ ∂s u - X_{K_{s,q}}(u) + J_q(u) (∂t u - X_{K_{t,q}}(u))` at the domain
point `z`. Together with `TauCeti.SymplecticForm.floerLinearization` it is the linearization of the
Floer equation in the pair of a parameter and a map. -/
def floerParameterDeriv (ω : SymplecticForm V) (J : P → ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : P → ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (p : P) (z : ℝ × ℝ) : P →L[ℝ] V :=
  fderiv ℝ (fun q ↦ ω.floerOperator (J q) (Ks q) (Kt q) u z) p

/-- The definition of the parameter derivative of the Floer operator. -/
theorem floerParameterDeriv_def (ω : SymplecticForm V) (J : P → ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : P → ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (p : P) (z : ℝ × ℝ) :
    ω.floerParameterDeriv J Ks Kt u p z =
      fderiv ℝ (fun q ↦ ω.floerOperator (J q) (Ks q) (Kt q) u z) p :=
  (rfl)

/-- The parameter derivative vanishes at the domain points over which the data do not depend on the
parameter near `p`. -/
theorem floerParameterDeriv_eq_zero (ω : SymplecticForm V) {J : P → ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : P → ℝ × ℝ → V → ℝ} (u : ℝ × ℝ → V) {p : P} {z : ℝ × ℝ}
    (h : ∀ᶠ q in 𝓝 p, J q z = J p z ∧ Ks q z = Ks p z ∧ Kt q z = Kt p z) :
    ω.floerParameterDeriv J Ks Kt u p z = 0 := by
  have h' : (fun q ↦ ω.floerOperator (J q) (Ks q) (Kt q) u z) =ᶠ[𝓝 p]
      fun _ ↦ ω.floerOperator (J p) (Ks p) (Kt p) u z :=
    h.mono fun q hq ↦ ω.floerOperator_congr_data u hq.1 hq.2.1 hq.2.2
  rw [floerParameterDeriv_def, h'.fderiv_eq, fderiv_const_apply]

/-- The parameter derivative along `u` at `z` only depends, for parameters near `p`, on the almost
complex structures at the target point `u z` and on the Hamiltonians near it. -/
theorem floerParameterDeriv_congr_data_of_eventuallyEq (ω : SymplecticForm V)
    {J J' : P → ℝ × ℝ → V → V →L[ℝ] V} {Ks Ks' Kt Kt' : P → ℝ × ℝ → V → ℝ} (u : ℝ × ℝ → V) {p : P}
    {z : ℝ × ℝ} (h : ∀ᶠ q in 𝓝 p, J q z (u z) = J' q z (u z) ∧
      Ks q z =ᶠ[𝓝 (u z)] Ks' q z ∧ Kt q z =ᶠ[𝓝 (u z)] Kt' q z) :
    ω.floerParameterDeriv J Ks Kt u p z = ω.floerParameterDeriv J' Ks' Kt' u p z := by
  rw [floerParameterDeriv_def, floerParameterDeriv_def]
  exact Filter.EventuallyEq.fderiv_eq (h.mono fun q hq ↦
    ω.floerOperator_congr_data_of_eventuallyEq u hq.1 hq.2.1 hq.2.2)

/-- The parameter derivative of a constant family of data vanishes. -/
@[simp]
theorem floerParameterDeriv_const (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (p : P) (z : ℝ × ℝ) :
    ω.floerParameterDeriv (fun _ ↦ J) (fun _ ↦ Ks) (fun _ ↦ Kt) u p z = 0 :=
  ω.floerParameterDeriv_eq_zero u (.of_forall fun _ ↦ ⟨rfl, rfl, rfl⟩)

/-- The Floer operator of a family of data has a derivative in the parameter, together with its
value: the sum and product rule for `∂s u - X_{K_{s,q}}(u) + J_q(u) (∂t u - X_{K_{t,q}}(u))`. -/
private theorem hasFDerivAt_floerOperator_parameter_aux (ω : SymplecticForm V)
    {J : P → ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : P → ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {p : P}
    {z : ℝ × ℝ} (hJ : DifferentiableAt ℝ (fun q ↦ J q z (u z)) p)
    (hKs : ContDiffAt ℝ 2 (uncurry fun q ↦ Ks q z) (p, u z))
    (hKt : ContDiffAt ℝ 2 (uncurry fun q ↦ Kt q z) (p, u z)) :
    HasFDerivAt (fun q ↦ ω.floerOperator (J q) (Ks q) (Kt q) u z)
      (-fderiv ℝ (fun q ↦ ω.hamiltonianVectorField (Ks q z) (u z)) p +
        ((J p z (u z)).comp
            (-fderiv ℝ (fun q ↦ ω.hamiltonianVectorField (Kt q z) (u z)) p) +
          (fderiv ℝ (fun q ↦ J q z (u z)) p).flip
            (fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (Kt p z) (u z)))) p := by
  have hX {G : P → ℝ × ℝ → V → ℝ} (hG : ContDiffAt ℝ 2 (uncurry fun q ↦ G q z) (p, u z)) :
      HasFDerivAt (fun q ↦ ω.hamiltonianVectorField (G q z) (u z))
        (fderiv ℝ (fun q ↦ ω.hamiltonianVectorField (G q z) (u z)) p) p :=
    (DifferentiableAt.comp (g := fun w : P × V ↦ ω.hamiltonianVectorField (G w.1 z) w.2) p
      ((ω.contDiffAt_hamiltonianVectorField_uncurry (n := 1) hG).differentiableAt one_ne_zero)
      (differentiableAt_id.prodMk (differentiableAt_const (u z)))).hasFDerivAt
  simp only [floerOperator_def]
  exact ((hX hKs).const_sub _).fun_add (hJ.hasFDerivAt.clm_apply ((hX hKt).const_sub _))

/-- **The Floer operator is differentiable in the parameter.** If `q ↦ J_q(z, u z)` is
differentiable at `p` and the Hamiltonians `K_{s,q}(z, x)`, `K_{t,q}(z, x)` are `C²` in `(q, x)` at
`(p, u z)`, then the Floer operator at `z` along the fixed map `u` has the derivative
`TauCeti.SymplecticForm.floerParameterDeriv` in the parameter at `p`. -/
theorem hasFDerivAt_floerOperator_parameter (ω : SymplecticForm V)
    {J : P → ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : P → ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {p : P}
    {z : ℝ × ℝ} (hJ : DifferentiableAt ℝ (fun q ↦ J q z (u z)) p)
    (hKs : ContDiffAt ℝ 2 (uncurry fun q ↦ Ks q z) (p, u z))
    (hKt : ContDiffAt ℝ 2 (uncurry fun q ↦ Kt q z) (p, u z)) :
    HasFDerivAt (fun q ↦ ω.floerOperator (J q) (Ks q) (Kt q) u z)
      (ω.floerParameterDeriv J Ks Kt u p z) p := by
  rw [floerParameterDeriv_def]
  exact (ω.hasFDerivAt_floerOperator_parameter_aux hJ hKs hKt).differentiableAt.hasFDerivAt

/-- **The parameter derivative in terms of the data.** In the direction `μ` of the parameter, the
derivative of the Floer operator along `u` is
`-X_{∂_μ K_s}(u) + (∂_μ J)(u) (∂t u - X_{K_t}(u)) - J(u) X_{∂_μ K_t}(u)`, for the derivatives
`∂_μ` of the data in the parameter at `p`. -/
theorem floerParameterDeriv_apply (ω : SymplecticForm V)
    {J : P → ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : P → ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {p : P}
    {z : ℝ × ℝ} (hJ : DifferentiableAt ℝ (fun q ↦ J q z (u z)) p)
    (hKs : ContDiffAt ℝ 2 (uncurry fun q ↦ Ks q z) (p, u z))
    (hKt : ContDiffAt ℝ 2 (uncurry fun q ↦ Kt q z) (p, u z)) (μ : P) :
    ω.floerParameterDeriv J Ks Kt u p z μ =
      -ω.hamiltonianVectorField (fun y ↦ fderiv ℝ (fun q ↦ Ks q z y) p μ) (u z) +
        fderiv ℝ (fun q ↦ J q z (u z)) p μ
          (fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (Kt p z) (u z)) -
        J p z (u z) (ω.hamiltonianVectorField (fun y ↦ fderiv ℝ (fun q ↦ Kt q z y) p μ) (u z)) := by
  rw [floerParameterDeriv_def, (ω.hasFDerivAt_floerOperator_parameter_aux hJ hKs hKt).fderiv,
    ← ω.fderiv_hamiltonianVectorField_parameter_apply hKs,
    ← ω.fderiv_hamiltonianVectorField_parameter_apply hKt]
  simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply, flip_apply, map_neg]
  abel

end TauCeti.SymplecticForm
