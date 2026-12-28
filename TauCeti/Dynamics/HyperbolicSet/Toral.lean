/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.ToralEndomorphism
public import TauCeti.Dynamics.HyperbolicSet.Basic
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
public import TauCeti.LinearAlgebra.Charpoly.Spectral.Subspace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Dynamics.HyperbolicSet.ConstantDerivative
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo.UnitCircle

/-!
# Hyperbolic toral automorphisms

An integer matrix `A` with an integer inverse acts on the torus `ι → AddCircle p` by the analytic
diffeomorphism `x ↦ A • x` (`Diffeomorph.constSmul`), the map induced by `x ↦ A x` on `ι → ℝ`, with
composites and inverses given by those of the matrices (`Diffeomorph.constSmul_mul`,
`Diffeomorph.constSmul_symm`). On `UnitAddTorus ι = (ℝ / ℤ)^ι` it is the toral automorphism
`TauCeti.toralAutomorphism` (`TauCeti.coe_constSmul_eq_toralAutomorphism`).

This diffeomorphism is Anosov, for any continuous Riemannian metric, exactly when no complex
eigenvalue of `A` has modulus `1` (`TauCeti.isAnosov_constSmul_iff`). In that case its stable and
unstable subspaces are at every point the same subspaces of `ι → ℝ = T_x(ι → AddCircle p)`: those
belonging to the eigenvalues of `A` of modulus `< 1` and of modulus `> 1`
(`TauCeti.stable_eq_of_isAnosov_constSmul`, `TauCeti.unstable_eq_of_isAnosov_constSmul`). These
results apply in particular to the flat metric `AddCircle.flatMetric`, an instance on the torus
defined in `TauCeti.Geometry.Manifold.Riemannian.FlatTorus.AddCircle`. On the two-torus the
criterion reads `1 + det A < |tr A|` (`TauCeti.isAnosov_constSmul_iff_fin_two`).

The tangent spaces of the torus are identified with `ι → ℝ` in its product charts. This is the flat
trivialisation of the tangent bundle: the covering map `(ι → ℝ) → (ι → AddCircle p)` has derivative
the identity (`AddCircle.mfderiv_coe_pi`), so the trivialisation is continuous
(`AddCircle.continuous_tangentBundle_mk_pi`), and `x ↦ A • x` has derivative `A` in it
(`AddCircle.mfderiv_constSmul`). The criterion is then that for a constant
derivative, `TauCeti.isHyperbolicSet_iff_of_mfderiv_eq`.

The cat map, the shear, the rotation of order four and the torus of dimension zero are treated in
`TauCeti/Examples/Dynamics/HyperbolicSet/Toral.lean`.

## References

* S. Smale, *Differentiable dynamical systems*, Bull. Amer. Math. Soc. 73 (1967), Part I, §1.3.
-/

public section

noncomputable section

open Bundle Function Set Module Matrix Polynomial
open scoped Manifold ContDiff

variable {ι : Type*} [Fintype ι]

namespace TauCeti

variable [DecidableEq ι]

/-- On the torus `(ℝ / ℤ)^ι` the diffeomorphism `x ↦ A • x` of an invertible integer matrix is the
toral automorphism of `A`. -/
theorem coe_constSmul_eq_toralAutomorphism (n : ℕ∞ω) (A : GL ι ℤ) :
    ⇑(Diffeomorph.constSmul (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) n A :
        UnitAddTorus ι ≃ₘ^n⟮_, _⟯ UnitAddTorus ι) =
      toralAutomorphism (A : Matrix ι ι ℤ) ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit) := by
  rw [coe_toralAutomorphism, toralEndomorphism_def]
  funext x
  rw [Diffeomorph.constSmul_apply]
  exact AddCircle.generalLinearGroup_smul_eq_smulVecHom 1 A x

variable {p : ℝ} [Fact (0 < p)]
  [RiemannianBundle
    (TangentSpace (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) : (ι → AddCircle p) → Type _)]
  {A : GL ι ℤ}

/-- **Hyperbolic toral automorphisms are Anosov.** For any continuous Riemannian metric on the
torus, the diffeomorphism `x ↦ A • x` of an integer matrix `A` with integer inverse is Anosov
exactly when no complex eigenvalue of `A` has modulus `1`. -/
theorem isAnosov_constSmul_iff
    [IsContinuousRiemannianBundle (ι → ℝ)
      (TangentSpace (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) : (ι → AddCircle p) → Type _)] :
    IsAnosov (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
        (Diffeomorph.constSmul (M := ι → AddCircle p)
          (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) 1 A) ↔
      ∀ z ∈ ((A : Matrix ι ι ℤ).map ((↑) : ℤ → ℝ)).charpoly.aroots ℂ, ‖z‖ ≠ 1 := by
  rw [isAnosov_iff, and_iff_right (inferInstance : CompactSpace (ι → AddCircle p)),
    isHyperbolicSet_iff_of_mfderiv_eq isCompact_univ univ_nonempty
      (image_univ_of_surjective (EquivLike.surjective _))
      (AddCircle.continuous_tangentBundle_mk_pi fun _ ↦ p).continuousOn
      fun x _ ↦ AddCircle.mfderiv_constSmul p A x,
    LinearMap.coe_toContinuousLinearMap, toLin'_apply', charpoly_mulVecLin]

section Splitting

variable (h : IsAnosov (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
    (Diffeomorph.constSmul (M := ι → AddCircle p) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) 1 A))
  (S : HyperbolicSplitting (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
    (Diffeomorph.constSmul (M := ι → AddCircle p)
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) 1 A) univ)
  (x : (univ : Set (ι → AddCircle p)))

include h

/-- **The stable subspaces of a hyperbolic toral automorphism** are at every point, in the flat
trivialisation, the real subspace of the eigenvalues of `A` of modulus `< 1`. -/
theorem stable_eq_of_isAnosov_constSmul :
    S.stable x = (toLin' ((A : Matrix ι ι ℤ).map ((↑) : ℤ → ℝ))).spectralSubspace
      {z | ‖z‖ < 1} :=
  h.isHyperbolicSet.stable_eq_spectralSubspace S
    (AddCircle.continuous_tangentBundle_mk_pi fun _ ↦ p).continuousOn
    (fun x _ ↦ AddCircle.mfderiv_constSmul p A x) x

/-- **The unstable subspaces of a hyperbolic toral automorphism** are at every point, in the flat
trivialisation, the real subspace of the eigenvalues of `A` of modulus `> 1`. -/
theorem unstable_eq_of_isAnosov_constSmul :
    S.unstable x = (toLin' ((A : Matrix ι ι ℤ).map ((↑) : ℤ → ℝ))).spectralSubspace
      {z | 1 < ‖z‖} :=
  h.isHyperbolicSet.unstable_eq_spectralSubspace S
    (AddCircle.continuous_tangentBundle_mk_pi fun _ ↦ p).continuousOn
    (fun x _ ↦ AddCircle.mfderiv_constSmul p A x) x

end Splitting

/-- **The trace criterion on the two-torus.** For any continuous Riemannian metric, the
diffeomorphism `x ↦ A • x` of the two-torus of an integer matrix `A` with integer inverse is
Anosov exactly when `1 + det A < |tr A|`. -/
theorem isAnosov_constSmul_iff_fin_two {A : GL (Fin 2) ℤ}
    [RiemannianBundle
      (TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) : (Fin 2 → AddCircle p) → Type _)]
    [IsContinuousRiemannianBundle (Fin 2 → ℝ)
      (TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) : (Fin 2 → AddCircle p) → Type _)] :
    IsAnosov (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (Diffeomorph.constSmul (M := Fin 2 → AddCircle p)
          (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 1 A) ↔
      1 + (A : Matrix (Fin 2) (Fin 2) ℤ).det < |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| := by
  have hdet : ((A : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ)).det =
      ((A : Matrix (Fin 2) (Fin 2) ℤ).det : ℝ) := (Int.cast_det _).symm
  have htr : ((A : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ)).trace =
      ((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) := by simp [Matrix.trace_fin_two]
  have habs : |((A : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ)).det| = 1 := by
    rw [hdet, ← Int.cast_abs, Int.isUnit_iff_abs_eq.1 ((isUnit_iff_isUnit_det _).1 A.isUnit),
      Int.cast_one]
  rw [isAnosov_constSmul_iff, ← isSpectrallyHyperbolic_iff, isSpectrallyHyperbolic_iff_fin_two habs,
    hdet, htr]
  exact_mod_cast Iff.rfl

end TauCeti
