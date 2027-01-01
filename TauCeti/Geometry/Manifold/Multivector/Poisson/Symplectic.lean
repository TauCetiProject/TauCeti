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

Let `σ` be a nondegenerate two-form on a finite-dimensional real manifold `M`, and `π` its bivector
field, with `π♯ = -(σ♭)⁻¹` (`TauCeti.SmoothTwoForm.IsNondegenerate.toBivector`). With Hamiltonian
vector fields given by `ι_{X_f} σ = df`, this sign gives `π♯df = -X_f`
(`TauCeti.SmoothTwoForm.IsNondegenerate.sharp_toBivector_mvfderivDerivation`), and the bracket
`π(df, dg)` of smooth functions is the Poisson bracket `{f, g} = σ(X_f, X_g)` of `σ`
(`TauCeti.SmoothTwoForm.IsNondegenerate.coe_toBivector_poissonBracket`).

On a Hausdorff manifold, `dσ = 0` exactly when `[π, π] = 0`
(`TauCeti.SmoothTwoForm.IsNondegenerate.isPoisson_toBivector_iff`), since both say that the bracket
satisfies the Jacobi identity. So symplectic forms are the same as nondegenerate Poisson bivector
fields (`TauCeti.SmoothTwoForm.symplecticEquivPoisson`).

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), Chapter 2 (symplectic forms as
  nondegenerate Poisson structures).
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

namespace SmoothTwoForm

variable {σ : SmoothTwoForm I M}

/-- The sharp map of the bivector field of a nondegenerate two-form takes `df` to `-X_f`, where
`X_f` is the Hamiltonian vector field, `ι_{X_f} σ = df`. -/
theorem IsNondegenerate.sharp_toBivector_mvfderivDerivation (h : σ.IsNondegenerate)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    h.toBivector.sharp (mvfderivDerivation I M f) x = -σ.hamiltonianVectorField f x := by
  rw [h.sharp_toBivector_apply, mvfderivDerivation_apply, hamiltonianVectorField_def]

/-- **The bracket of the bivector field of a nondegenerate two-form is its Poisson bracket**:
`π(df, dg) = σ(X_f, X_g)`. -/
@[simp]
theorem IsNondegenerate.coe_toBivector_poissonBracket (h : σ.IsNondegenerate)
    (f g : C^∞⟮I, M; ℝ⟯) : ⇑(h.toBivector.poissonBracket f g) = σ.poissonBracket f g := by
  funext x
  rw [MultivectorField.poissonBracket_apply, h.toBivector_apply, poissonBracket_def,
    hamiltonianVectorField_def, hamiltonianVectorField_def]

variable [T2Space M]

/-- **The bivector field of a nondegenerate two-form is Poisson exactly when the form is closed**:
`[π, π] = 0` if and only if `dσ = 0`. -/
@[simp]
theorem IsNondegenerate.isPoisson_toBivector_iff (h : σ.IsNondegenerate) :
    h.toBivector.IsPoisson ↔ σ.IsClosed := by
  rw [MultivectorField.isPoisson_iff_jacobi, h.isClosed_iff_jacobi]
  simp only [ContMDiffMap.ext_iff, ContMDiffMap.coe_add, Pi.add_apply,
    h.coe_toBivector_poissonBracket, ContMDiffMap.coe_zero, Pi.zero_apply]

/-- The bivector field of a symplectic form is Poisson. -/
theorem IsSymplectic.isPoisson_toBivector (h : σ.IsSymplectic) :
    h.isNondegenerate.toBivector.IsPoisson :=
  h.isNondegenerate.isPoisson_toBivector_iff.2 h.isClosed

end SmoothTwoForm

variable [T2Space M]

/-- The two-form of a nondegenerate bivector field `π` is closed exactly when `π` is Poisson. -/
@[simp]
theorem MultivectorField.IsNondegenerate.isClosed_toTwoForm_iff {π : MultivectorField I M 2}
    (h : π.IsNondegenerate) : h.toTwoForm.IsClosed ↔ π.IsPoisson := by
  rw [← h.isNondegenerate_toTwoForm.isPoisson_toBivector_iff, h.toBivector_toTwoForm]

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
  toFun σ := ⟨σ.property.isNondegenerate.toBivector, σ.property.isPoisson_toBivector,
    σ.property.isNondegenerate.isNondegenerate_toBivector⟩
  invFun π := ⟨π.property.2.toTwoForm, π.property.1.isSymplectic_toTwoForm π.property.2⟩
  left_inv σ := Subtype.ext σ.property.isNondegenerate.toTwoForm_toBivector
  right_inv π := Subtype.ext π.property.2.toBivector_toTwoForm

@[simp]
theorem SmoothTwoForm.coe_symplecticEquivPoisson_apply
    (σ : {σ : SmoothTwoForm I M // σ.IsSymplectic}) :
    (symplecticEquivPoisson I M σ : MultivectorField I M 2) =
      σ.property.isNondegenerate.toBivector :=
  (rfl)

@[simp]
theorem SmoothTwoForm.coe_symplecticEquivPoisson_symm_apply
    (π : {π : MultivectorField I M 2 // π.IsPoisson ∧ π.IsNondegenerate}) :
    ((symplecticEquivPoisson I M).symm π : SmoothTwoForm I M) = π.property.2.toTwoForm :=
  (rfl)

end TauCeti
