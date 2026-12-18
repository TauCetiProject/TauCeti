/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.Standard.Compatible
import TauCeti.Geometry.Symplectic.Hamiltonian.Transport
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Hamilton's equations on `V × V`

Let `V` be a finite-dimensional real inner product space, and give the phase space `V × V` of
momenta `p` and positions `q` its standard symplectic form
`ω₀((p₁, q₁), (p₂, q₂)) = ⟪p₁, q₂⟫ - ⟪q₁, p₂⟫`, that is `ω₀ = Σ dpᵢ ∧ dqᵢ`. The momentum is the
first coordinate and the position the second, as for `z = p + i q` on `ℂⁿ`: this is the reading
in which the convention `ι_{X_H} ω₀ = -dH` gives the Hamilton equations of classical mechanics.

If a Hamiltonian `H` has derivative `(δp, δq) ↦ ⟪a, δp⟫ + ⟪b, δq⟫` at a point, so that `a` and
`b` are its partial gradients `∇_p H` and `∇_q H`, then its Hamiltonian vector field there is
`(-b, a)`. These are Hamilton's equations `p' = -∇_q H`, `q' = ∇_p H`
(`TauCeti.stdSymplecticForm_hamiltonianVectorField`). In particular, a Hamiltonian
`H(p, q) = h(p)` depending only on momentum has `X_H(p, q) = (0, ∇h(p))`
(`TauCeti.stdSymplecticForm_hamiltonianVectorField_comp_fst`). Consequently the Poisson bracket
`{F, G} = ω₀(X_F, X_G)` is given by `{F, G} = ⟪∇_p F, ∇_q G⟫ - ⟪∇_q F, ∇_p G⟫`
(`TauCeti.stdSymplecticForm_poissonBracket`). For the linear coordinates `⟪a, p⟫` and `⟪b, q⟫`
the Hamiltonian vector fields are the constants `(0, a)` and `(-b, 0)`, and their Poisson bracket
is `⟪a, b⟫` (`TauCeti.stdSymplecticForm_poissonBracket_inner_fst_inner_snd`); for `V = ℝ` this is
`{p, q} = 1`. If a group acts linearly and isometrically on `V`,
the Hamiltonian vector field of an invariant Hamiltonian commutes with the action
(`TauCeti.stdSymplecticForm_hamiltonianVectorField_smul`).

See V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Sections 15 and 40.
-/

public section

namespace TauCeti

open scoped InnerProductSpace Gradient

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Hamilton's equations.** If `H` has partial gradients `∇_p H = a` and `∇_q H = b` at `x`,
then its Hamiltonian vector field at `x` is `(-b, a)`: `p' = -∇_q H` and `q' = ∇_p H`. -/
theorem stdSymplecticForm_hamiltonianVectorField {H : V × V → ℝ} {x : V × V} {a b : V}
    (hH : HasFDerivAt H ((innerSL ℝ a).coprod (innerSL ℝ b)) x) :
    (stdSymplecticForm (V := V)).hamiltonianVectorField H x = (-b, a) := by
  rw [eq_comm, SymplecticForm.eq_hamiltonianVectorField_iff, hH.fderiv]
  intro v
  simp [inner_neg_left]
  ring

/-- In the phase space `V × V`, the Hamiltonian vector field of `H(p, q) = h(p)` is
`X_H(p, q) = (0, ∇h(p))`: the flow moves the position by `∇h` and fixes the momentum. If `h` is
not differentiable at `p`, both sides are `0` by convention. -/
theorem stdSymplecticForm_hamiltonianVectorField_comp_fst {h : V → ℝ} {x : V × V} :
    (stdSymplecticForm (V := V)).hamiltonianVectorField (fun y ↦ h y.1) x = (0, ∇ h x.1) := by
  by_cases hh : DifferentiableAt ℝ h x.1
  · have hcomp : HasFDerivAt (fun y : V × V ↦ h y.1)
        ((fderiv ℝ h x.1).comp (ContinuousLinearMap.fst ℝ V V)) x :=
      hh.hasFDerivAt.comp x hasFDerivAt_fst
    rw [stdSymplecticForm_hamiltonianVectorField (a := ∇ h x.1) (b := 0) ?_, neg_zero]
    convert hcomp using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [inner_gradient_left]
  · -- Differentiability of `h ∘ fst` at `x` would give that of `h`, along `q ↦ (q, x.2)`.
    have hd : ¬ DifferentiableAt ℝ (fun y : V × V ↦ h y.1) x := fun hd ↦ hh <|
      DifferentiableAt.comp (g := fun y : V × V ↦ h y.1) (f := fun q : V ↦ (q, x.2)) x.1 hd
        (differentiableAt_id.prodMk (differentiableAt_const x.2))
    rw [gradient_eq_zero_of_not_differentiableAt hh,
      (SymplecticForm.hamiltonianVectorField_eq_zero_iff _ _ _).2
        (fderiv_zero_of_not_differentiableAt hd)]
    rfl

/-- The Poisson bracket on `V × V` in terms of partial gradients:
`{F, G} = ⟪∇_p F, ∇_q G⟫ - ⟪∇_q F, ∇_p G⟫`. -/
theorem stdSymplecticForm_poissonBracket {F G : V × V → ℝ} {x : V × V} {a b c d : V}
    (hF : HasFDerivAt F ((innerSL ℝ a).coprod (innerSL ℝ b)) x)
    (hG : HasFDerivAt G ((innerSL ℝ c).coprod (innerSL ℝ d)) x) :
    (stdSymplecticForm (V := V)).poissonBracket F G x = ⟪a, d⟫_ℝ - ⟪b, c⟫_ℝ := by
  rw [SymplecticForm.poissonBracket_eq_fderiv, stdSymplecticForm_hamiltonianVectorField hF,
    hG.fderiv]
  simp [inner_neg_right, real_inner_comm]
  ring

/-- The linear momentum coordinate `p ↦ ⟪a, p⟫` has the constant Hamiltonian vector field
`(0, a)`. -/
@[simp]
theorem stdSymplecticForm_hamiltonianVectorField_inner_fst (a : V) (x : V × V) :
    (stdSymplecticForm (V := V)).hamiltonianVectorField (fun y ↦ ⟪a, y.1⟫_ℝ) x = (0, a) := by
  have h : HasFDerivAt (fun y : V × V ↦ ⟪a, y.1⟫_ℝ) ((innerSL ℝ a).coprod (innerSL ℝ 0)) x := by
    convert ((innerSL ℝ a).coprod (innerSL ℝ (0 : V))).hasFDerivAt using 1
    ext y
    simp
  simp [stdSymplecticForm_hamiltonianVectorField h]

/-- The linear position coordinate `q ↦ ⟪b, q⟫` has the constant Hamiltonian vector field
`(-b, 0)`. -/
@[simp]
theorem stdSymplecticForm_hamiltonianVectorField_inner_snd (b : V) (x : V × V) :
    (stdSymplecticForm (V := V)).hamiltonianVectorField (fun y ↦ ⟪b, y.2⟫_ℝ) x = (-b, 0) := by
  have h : HasFDerivAt (fun y : V × V ↦ ⟪b, y.2⟫_ℝ) ((innerSL ℝ 0).coprod (innerSL ℝ b)) x := by
    convert ((innerSL ℝ (0 : V)).coprod (innerSL ℝ b)).hasFDerivAt using 1
    ext y
    simp
  simp [stdSymplecticForm_hamiltonianVectorField h]

/-- **The canonical Poisson bracket.** The linear coordinates `⟪a, p⟫` and `⟪b, q⟫` have Poisson
bracket `⟪a, b⟫`; for `V = ℝ` and `a = b = 1` this is `{p, q} = 1`. -/
@[simp]
theorem stdSymplecticForm_poissonBracket_inner_fst_inner_snd (a b : V) (x : V × V) :
    (stdSymplecticForm (V := V)).poissonBracket (fun y ↦ ⟪a, y.1⟫_ℝ) (fun y ↦ ⟪b, y.2⟫_ℝ) x =
      ⟪a, b⟫_ℝ := by
  simp [SymplecticForm.poissonBracket_def]

/-- **Hamiltonian vector fields of invariant Hamiltonians are equivariant.** Let a group act
linearly and isometrically on `V`, and on positions and momenta of `V × V` alike. If a Hamiltonian
`H` is invariant under `g`, then its Hamiltonian vector field satisfies `X_H(g • x) = g • X_H(x)`.
For example, rotations commute with the Hamiltonian vector field of a central force. -/
theorem stdSymplecticForm_hamiltonianVectorField_smul {G : Type*} [Group G]
    [DistribMulAction G V] [SMulCommClass G ℝ V] [IsIsometricSMul G V] {H : V × V → ℝ} {g : G}
    (hH : ∀ y, H (g • y) = H y) (x : V × V) :
    (stdSymplecticForm (V := V)).hamiltonianVectorField H (g • x) =
      g • (stdSymplecticForm (V := V)).hamiltonianVectorField H x := by
  have he : SymplecticForm.IsSymplectomorphism stdSymplecticForm stdSymplecticForm
      (DistribMulAction.toLinearEquiv ℝ (V × V) g) :=
    SymplecticForm.isSymplectomorphism_iff.2 fun v w ↦ stdSymplecticForm_smul g v w
  have hHe : H ∘ (DistribMulAction.toLinearEquiv ℝ (V × V) g).symm = H := by
    funext y
    simpa using (hH (g⁻¹ • y)).symm
  simpa [hHe] using (he.map_hamiltonianVectorField H x).symm

/-! ### The canonical form on positions and momenta -/

omit [FiniteDimensional ℝ V] in
/-- The **canonical symplectic form** `ω = Σ dpᵢ ∧ dqᵢ` on the phase space `V × V` of positions `q`
and momenta `p`, `ω((q₁, p₁), (q₂, p₂)) = ⟪p₁, q₂⟫ - ⟪q₁, p₂⟫`. It is the negative of the standard
form `ω₀`, which reads the first factor as momentum. Through `(q, p) ↦ (q, ⟪p, ·⟫)` it is the
canonical form `dλ` of the cotangent space. -/
noncomputable def canSymplecticForm : SymplecticForm (V × V) where
  toBilinForm := -(stdSymplecticForm (V := V)).toBilinForm
  isAlt v := by simp [stdSymplecticForm.isAlt.self_eq_zero v]
  nondegenerate :=
    ⟨fun v hv ↦ stdSymplecticForm.nondegenerate.1 v fun w ↦ by
        simpa using neg_eq_zero.1 (hv w),
      fun w hw ↦ stdSymplecticForm.nondegenerate.2 w fun v ↦ by
        simpa using neg_eq_zero.1 (hw v)⟩

omit [FiniteDimensional ℝ V] in
theorem canSymplecticForm_apply_eq_neg (u w : V × V) :
    canSymplecticForm u w = -stdSymplecticForm u w :=
  (rfl)

omit [FiniteDimensional ℝ V] in
@[simp]
theorem canSymplecticForm_apply (u w : V × V) :
    canSymplecticForm u w = ⟪u.2, w.1⟫_ℝ - ⟪u.1, w.2⟫_ℝ := by
  rw [canSymplecticForm_apply_eq_neg, stdSymplecticForm_apply, neg_sub]

/-- On the plane `ℝ × ℝ` of position and momentum, the canonical form is the area form `dp ∧ dq`:
`ω(u, w) = u₂ w₁ - u₁ w₂`. -/
theorem canSymplecticForm_real_apply (u w : ℝ × ℝ) :
    canSymplecticForm u w = u.2 * w.1 - u.1 * w.2 := by
  simp [mul_comm]

omit [FiniteDimensional ℝ V] in
/-- **Isometries are symplectic** for the canonical form: acting on positions and momenta alike by
an isometry of `V` fixing the origin preserves it. -/
theorem canSymplecticForm_smul {M : Type*} [SMulZeroClass M V] [IsIsometricSMul M V] (g : M)
    (x y : V × V) : canSymplecticForm (g • x) (g • y) = canSymplecticForm x y := by
  rw [canSymplecticForm_apply_eq_neg, canSymplecticForm_apply_eq_neg,
    stdSymplecticForm_smul]

/-- The Hamiltonian vector field of the canonical form is minus that of the standard form. -/
theorem canSymplecticForm_hamiltonianVectorField_eq_neg (H : V × V → ℝ) (x : V × V) :
    canSymplecticForm.hamiltonianVectorField H x =
      -(stdSymplecticForm (V := V)).hamiltonianVectorField H x := by
  rw [eq_comm, SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v
  change -(stdSymplecticForm.toBilinForm (-stdSymplecticForm.hamiltonianVectorField H x) v) = _
  rw [map_neg, LinearMap.neg_apply, neg_neg]
  exact (stdSymplecticForm (V := V)).apply_hamiltonianVectorField H x v

/-- The Poisson bracket of the canonical form is minus that of the standard form. -/
theorem canSymplecticForm_poissonBracket_eq_neg (F G : V × V → ℝ) (x : V × V) :
    canSymplecticForm.poissonBracket F G x =
      -(stdSymplecticForm (V := V)).poissonBracket F G x := by
  rw [SymplecticForm.poissonBracket_eq_fderiv, SymplecticForm.poissonBracket_eq_fderiv,
    canSymplecticForm_hamiltonianVectorField_eq_neg, map_neg]

/-- **Hamilton's equations.** If `H` has partial gradients `∇_q H = a` and `∇_p H = b` at `x`,
then its Hamiltonian vector field for the canonical form at `x` is `(b, -a)`: `q' = ∇_p H` and
`p' = -∇_q H`. -/
theorem canSymplecticForm_hamiltonianVectorField {H : V × V → ℝ} {x : V × V} {a b : V}
    (hH : HasFDerivAt H ((innerSL ℝ a).coprod (innerSL ℝ b)) x) :
    canSymplecticForm.hamiltonianVectorField H x = (b, -a) := by
  rw [canSymplecticForm_hamiltonianVectorField_eq_neg,
    stdSymplecticForm_hamiltonianVectorField hH, Prod.neg_mk, neg_neg]

/-- For the canonical form, the Hamiltonian vector field of `H(q, p) = h(q)` is
`X_H(q, p) = (0, -∇h(q))`: the flow moves the momentum by `-∇h` and fixes the position. If `h` is
not differentiable at `q`, both sides are `0` by convention. -/
theorem canSymplecticForm_hamiltonianVectorField_comp_fst {h : V → ℝ} {x : V × V} :
    canSymplecticForm.hamiltonianVectorField (fun y ↦ h y.1) x = (0, -∇ h x.1) := by
  rw [canSymplecticForm_hamiltonianVectorField_eq_neg,
    stdSymplecticForm_hamiltonianVectorField_comp_fst, Prod.neg_mk, neg_zero]

/-- The Poisson bracket of the canonical form in terms of partial gradients:
`{F, G} = ⟪∇_p F, ∇_q G⟫ - ⟪∇_q F, ∇_p G⟫`. -/
theorem canSymplecticForm_poissonBracket {F G : V × V → ℝ} {x : V × V} {a b c d : V}
    (hF : HasFDerivAt F ((innerSL ℝ a).coprod (innerSL ℝ b)) x)
    (hG : HasFDerivAt G ((innerSL ℝ c).coprod (innerSL ℝ d)) x) :
    canSymplecticForm.poissonBracket F G x = ⟪b, c⟫_ℝ - ⟪a, d⟫_ℝ := by
  rw [canSymplecticForm_poissonBracket_eq_neg, stdSymplecticForm_poissonBracket hF hG,
    neg_sub]

/-- For the canonical form, the linear position coordinate `q ↦ ⟪a, q⟫` has the constant
Hamiltonian vector field `(0, -a)`. -/
@[simp]
theorem canSymplecticForm_hamiltonianVectorField_inner_fst (a : V) (x : V × V) :
    canSymplecticForm.hamiltonianVectorField (fun y ↦ ⟪a, y.1⟫_ℝ) x = (0, -a) := by
  simp [canSymplecticForm_hamiltonianVectorField_eq_neg]

/-- For the canonical form, the linear momentum coordinate `p ↦ ⟪b, p⟫` has the constant
Hamiltonian vector field `(b, 0)`. -/
@[simp]
theorem canSymplecticForm_hamiltonianVectorField_inner_snd (b : V) (x : V × V) :
    canSymplecticForm.hamiltonianVectorField (fun y ↦ ⟪b, y.2⟫_ℝ) x = (b, 0) := by
  simp [canSymplecticForm_hamiltonianVectorField_eq_neg]

/-- **The canonical Poisson bracket.** The linear coordinates `⟪b, p⟫` and `⟪a, q⟫` have Poisson
bracket `⟪a, b⟫`; for `V = ℝ` and `a = b = 1` this is `{p, q} = 1`. -/
@[simp]
theorem canSymplecticForm_poissonBracket_inner_snd_inner_fst (a b : V) (x : V × V) :
    canSymplecticForm.poissonBracket (fun y ↦ ⟪b, y.2⟫_ℝ) (fun y ↦ ⟪a, y.1⟫_ℝ) x =
      ⟪a, b⟫_ℝ := by
  simp [SymplecticForm.poissonBracket_def, real_inner_comm]

/-- **Hamiltonian vector fields of invariant Hamiltonians are equivariant**, for the canonical
form: if a group acts linearly and isometrically on `V`, and on positions and momenta alike, and
`H` is invariant under `g`, then `X_H(g • x) = g • X_H(x)`. -/
theorem canSymplecticForm_hamiltonianVectorField_smul {G : Type*} [Group G]
    [DistribMulAction G V] [SMulCommClass G ℝ V] [IsIsometricSMul G V] {H : V × V → ℝ} {g : G}
    (hH : ∀ y, H (g • y) = H y) (x : V × V) :
    canSymplecticForm.hamiltonianVectorField H (g • x) =
      g • canSymplecticForm.hamiltonianVectorField H x := by
  rw [canSymplecticForm_hamiltonianVectorField_eq_neg,
    canSymplecticForm_hamiltonianVectorField_eq_neg,
    stdSymplecticForm_hamiltonianVectorField_smul hH, smul_neg]

end TauCeti
