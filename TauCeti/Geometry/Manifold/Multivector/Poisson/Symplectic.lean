/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Multivector.Nondegenerate
public import TauCeti.Geometry.Manifold.Multivector.Schouten
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.PoissonBracket
import TauCeti.Geometry.Symplectic.Hamiltonian.Bracket

/-!
# Symplectic forms are nondegenerate Poisson bivector fields

Let `σ` be a two-form with invertible flat maps on a real manifold `M`, as for a nondegenerate form
in finite dimension, and `π` its bivector field (`TauCeti.SmoothTwoForm.toBivector`), with
`π(α, β) = σ((σ♭)⁻¹ α, (σ♭)⁻¹ β)`. With Hamiltonian vector fields given by `ι_{X_f} σ = df`, the
bracket `π(df, dg)` of smooth functions is the Poisson bracket `{f, g} = σ(X_f, X_g)` of `σ`
(`TauCeti.SmoothTwoForm.coe_toBivector_poissonBracket`).

Let `M` be finite-dimensional. Then `π♯ = -(σ♭)⁻¹`, and so `π♯df = -X_f`
(`TauCeti.SmoothTwoForm.sharp_toBivector_mvfderivDerivation`). If `M` is Hausdorff, then `dσ = 0`
exactly when `[π, π] = 0` (`TauCeti.SmoothTwoForm.isPoisson_toBivector_iff`), since both say that
the bracket satisfies the Jacobi identity. So symplectic forms are the same as nondegenerate Poisson
bivector fields (`TauCeti.SmoothTwoForm.symplecticEquivPoisson`).

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), Chapter 2 (symplectic forms as
  nondegenerate Poisson structures).
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

namespace SmoothTwoForm

variable {σ : SmoothTwoForm I M}

/-- **The bracket of the bivector field of a two-form is its Poisson bracket**:
`π(df, dg) = σ(X_f, X_g)`, for a two-form with invertible flat maps. -/
@[simp]
theorem coe_toBivector_poissonBracket (hσ : ∀ x, (σ.flat x).IsInvertible)
    (f g : C^∞⟮I, M; ℝ⟯) : ⇑((σ.toBivector hσ).poissonBracket f g) = σ.poissonBracket f g := by
  funext x
  rw [MultivectorField.poissonBracket_apply, toBivector_apply, poissonBracket_def,
    hamiltonianVectorField_def, hamiltonianVectorField_def]

variable [FiniteDimensional ℝ E]

/-- The sharp map of the bivector field of a nondegenerate two-form takes `df` to `-X_f`, where
`X_f` is the Hamiltonian vector field, `ι_{X_f} σ = df`. -/
theorem sharp_toBivector_mvfderivDerivation (hσ : ∀ x, (σ.flat x).IsInvertible)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    (σ.toBivector hσ).sharp (mvfderivDerivation I M f) x = -σ.hamiltonianVectorField f x := by
  rw [sharp_toBivector_apply, mvfderivDerivation_apply, hamiltonianVectorField_def]

variable [T2Space M]

/-- **The bivector field of a nondegenerate two-form is Poisson exactly when the form is closed**:
`[π, π] = 0` if and only if `dσ = 0`. -/
@[simp]
theorem isPoisson_toBivector_iff (hσ : ∀ x, (σ.flat x).IsInvertible) :
    (σ.toBivector hσ).IsPoisson ↔ σ.IsClosed := by
  rw [MultivectorField.isPoisson_iff_jacobi,
    (isNondegenerate_iff_isInvertible_flat.2 hσ).isClosed_iff_jacobi]
  simp only [ContMDiffMap.ext_iff, ContMDiffMap.coe_add, Pi.add_apply,
    coe_toBivector_poissonBracket, ContMDiffMap.coe_zero, Pi.zero_apply]

/-- The bivector field of a symplectic form is Poisson. -/
theorem IsSymplectic.isPoisson_toBivector (h : σ.IsSymplectic) :
    (σ.toBivector h.isNondegenerate.isInvertible_flat).IsPoisson :=
  (isPoisson_toBivector_iff _).2 h.isClosed

end SmoothTwoForm

variable [FiniteDimensional ℝ E] [T2Space M]

/-- The two-form of a nondegenerate bivector field `π` is closed exactly when `π` is Poisson. -/
@[simp]
theorem MultivectorField.IsNondegenerate.isClosed_toTwoForm_iff {π : MultivectorField I M 2}
    (h : π.IsNondegenerate) : h.toTwoForm.IsClosed ↔ π.IsPoisson := by
  rw [← SmoothTwoForm.isPoisson_toBivector_iff h.isNondegenerate_toTwoForm.isInvertible_flat,
    h.toBivector_toTwoForm]

/-- The two-form of a nondegenerate Poisson bivector field is symplectic. -/
theorem MultivectorField.IsPoisson.isSymplectic_toTwoForm {π : MultivectorField I M 2}
    (hπ : π.IsPoisson) (h : π.IsNondegenerate) : h.toTwoForm.IsSymplectic :=
  ⟨h.isClosed_toTwoForm_iff.2 hπ, h.isNondegenerate_toTwoForm⟩

variable (I M) in
/-- **Symplectic forms are the same as nondegenerate Poisson bivector fields**, through
`π♯ = -(σ♭)⁻¹`. -/
def SmoothTwoForm.symplecticEquivPoisson :
    {σ : SmoothTwoForm I M // σ.IsSymplectic} ≃
      {π : MultivectorField I M 2 // π.IsPoisson ∧ π.IsNondegenerate} where
  toFun σ := ⟨σ.val.toBivector σ.property.isNondegenerate.isInvertible_flat,
    σ.property.isPoisson_toBivector, isNondegenerate_toBivector _⟩
  invFun π := ⟨π.property.2.toTwoForm, π.property.1.isSymplectic_toTwoForm π.property.2⟩
  left_inv σ := Subtype.ext
    (toTwoForm_toBivector σ.property.isNondegenerate.isInvertible_flat)
  right_inv π := Subtype.ext π.property.2.toBivector_toTwoForm

@[simp]
theorem SmoothTwoForm.coe_symplecticEquivPoisson_apply
    (σ : {σ : SmoothTwoForm I M // σ.IsSymplectic}) :
    (symplecticEquivPoisson I M σ : MultivectorField I M 2) =
      σ.val.toBivector σ.property.isNondegenerate.isInvertible_flat :=
  (rfl)

@[simp]
theorem SmoothTwoForm.coe_symplecticEquivPoisson_symm_apply
    (π : {π : MultivectorField I M 2 // π.IsPoisson ∧ π.IsNondegenerate}) :
    ((symplecticEquivPoisson I M).symm π : SmoothTwoForm I M) = π.property.2.toTwoForm :=
  (rfl)

end TauCeti
