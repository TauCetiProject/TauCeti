/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
public import TauCeti.Geometry.Manifold.Multivector.Schouten
public import TauCeti.RingTheory.Poisson.LieAlgebra
import Mathlib.Data.Fin.Tuple.Reflection
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.RingTheory.Poisson.Multiderivation

/-!
# Poisson bivector fields and Poisson brackets

A bivector field `π` on a finite-dimensional Hausdorff real manifold `M` is Poisson when its
Schouten square `[π, π]` vanishes (`TauCeti.MultivectorField.IsPoisson`), that is, when its bracket
`{f, g} = π(df, dg)` of smooth functions satisfies the Jacobi identity
(`TauCeti.MultivectorField.isPoisson_iff_jacobi`). The bracket of a Poisson bivector field is then
a Poisson bracket on the algebra `C^∞(M)` (`TauCeti.MultivectorField.IsPoisson.toPoissonBracket`),
so the smooth functions form a Lie algebra under it, which acts by derivations of the product: the
Poisson algebra `TauCeti.PoissonBracket.PoissonAlgebra` of that Poisson bracket.

Conversely, on a boundaryless manifold every alternating biderivation of `C^∞(M)` is the bracket of
a unique bivector field, which is Poisson exactly when the biderivation satisfies the Jacobi
identity. So a Poisson bracket on `C^∞(M)` is the bracket of a unique bivector field, which is
Poisson (`TauCeti.PoissonBracket.toMultivectorField`): Poisson brackets and Poisson bivector fields
determine each other (`TauCeti.MultivectorField.poissonBracketEquiv`), as in
Crainic–Fernandes–Marcut, Theorem 2.8.

On a finite-dimensional vector space the Jacobi identity can be checked on linear functions, whose
differentials are all the covectors (`TauCeti.MultivectorField.isPoisson_iff_jacobi_linear`).

## Main definitions

* `TauCeti.MultivectorField.IsPoisson.toPoissonBracket`: the bracket of a Poisson bivector field,
  as a Poisson bracket `TauCeti.PoissonBracket` on `C^∞(M)`.
* `TauCeti.PoissonBracket.toMultivectorField`: the bivector field of a Poisson bracket on
  `C^∞(M)`.
* `TauCeti.MultivectorField.poissonBracketEquiv`: the correspondence between Poisson bivector
  fields and Poisson brackets on `C^∞(M)`.

## Main results

* `TauCeti.MultivectorField.isPoisson_toMultivectorField_iff`: the bivector field of an
  alternating biderivation of `C^∞(M)`, whose bracket it is
  (`TauCeti.MultivectorField.poissonBracket_toMultivectorField`), is Poisson if and only if the
  biderivation satisfies the Jacobi identity.
* `TauCeti.PoissonBracket.poissonBracket_toMultivectorField` and
  `TauCeti.PoissonBracket.isPoisson_toMultivectorField`: the bivector field of a Poisson bracket
  `ρ` has bracket `ρ` and is Poisson.
* `TauCeti.MultivectorField.isPoisson_iff_jacobi_linear`: a bivector field on a
  finite-dimensional vector space is Poisson if and only if its bracket satisfies the Jacobi
  identity on linear functions.
* `TauCeti.MultivectorField.isPoisson_of_poissonBracket_eq_algebraMap`: a bivector field on a
  finite-dimensional vector space whose brackets of linear functions are constant is Poisson.

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), §2.2: Definition 2.7 and Theorem 2.8.
-/

public section

noncomputable section

open Manifold
open scoped ContDiff

namespace TauCeti.MultivectorField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-! ### The Poisson bracket of a Poisson bivector field -/

section PoissonBracket

variable {π : MultivectorField I M 2}

/-- The bracket of a Poisson bivector field `π`, as a Poisson bracket on the algebra `C^∞(M)`. Its
Poisson algebra `h.toPoissonBracket.PoissonAlgebra` is the Lie algebra of smooth functions under
the bracket of `π` (`TauCeti.PoissonBracket.PoissonAlgebra`). -/
def IsPoisson.toPoissonBracket (h : π.IsPoisson) : PoissonBracket ℝ C^∞⟮I, M; ℝ⟯ :=
  .ofBilinear
    (.mk₂ ℝ π.poissonBracket (poissonBracket_add_left π)
      (fun c f g ↦ poissonBracket_smul_left π f g c) (poissonBracket_add_right π)
      (fun c f g ↦ poissonBracket_smul_right π f g c))
    (fun f ↦ by simp) (fun f g k ↦ by simpa using poissonBracket_mul_right π f g k)
    (fun f g k ↦ by simpa using h.jacobi f g k)

/-- The Poisson bracket of a Poisson bivector field `π` is the bracket of `π`. -/
@[simp]
theorem IsPoisson.toPoissonBracket_apply (h : π.IsPoisson) (f g : C^∞⟮I, M; ℝ⟯) :
    h.toPoissonBracket f g = π.poissonBracket f g := by
  rw [IsPoisson.toPoissonBracket, PoissonBracket.ofBilinear_apply, LinearMap.mk₂_apply]

end PoissonBracket

/-! ### Poisson brackets are Poisson bivector fields -/

section Biderivation

variable [BoundarylessManifold I M]

/-- **Poisson brackets are Poisson bivector fields.** The bivector field of an alternating
biderivation `B` of `C^∞(M)` is Poisson if and only if `B` satisfies the Jacobi identity. -/
theorem isPoisson_toMultivectorField_iff {B : C^∞⟮I, M; ℝ⟯ [⋀^Fin 2]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B ∈ AlternatingMap.multiderivations ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ (Fin 2)) :
    (B.toMultivectorField hB).IsPoisson ↔
      ∀ f g h, B ![f, B ![g, h]] + B ![g, B ![h, f]] + B ![h, B ![f, g]] = 0 := by
  simp [isPoisson_iff_jacobi]

/-- The bivector field of a Poisson bracket `ρ` on `C^∞(M)`: the bivector field whose bracket is `ρ`
(`TauCeti.PoissonBracket.poissonBracket_toMultivectorField`). It is Poisson
(`TauCeti.PoissonBracket.isPoisson_toMultivectorField`). -/
def _root_.TauCeti.PoissonBracket.toMultivectorField (ρ : PoissonBracket ℝ C^∞⟮I, M; ℝ⟯) :
    MultivectorField I M 2 :=
  ρ.toAlternatingMap.toMultivectorField ρ.toAlternatingMap_mem_multiderivations

/-- The bracket of the bivector field of a Poisson bracket `ρ` is `ρ`. -/
@[simp]
theorem _root_.TauCeti.PoissonBracket.poissonBracket_toMultivectorField
    (ρ : PoissonBracket ℝ C^∞⟮I, M; ℝ⟯) (f g : C^∞⟮I, M; ℝ⟯) :
    ρ.toMultivectorField.poissonBracket f g = ρ f g := by
  simp [PoissonBracket.toMultivectorField]

/-- The bivector field of a Poisson bracket on `C^∞(M)` is Poisson: its bracket is the Poisson
bracket, which satisfies the Jacobi identity. -/
theorem _root_.TauCeti.PoissonBracket.isPoisson_toMultivectorField
    (ρ : PoissonBracket ℝ C^∞⟮I, M; ℝ⟯) : ρ.toMultivectorField.IsPoisson := by
  rw [isPoisson_iff_jacobi]
  intro f g h
  simpa using ρ.jacobi f g h

/-- The Poisson bracket of the bivector field of a Poisson bracket `ρ` is `ρ`. -/
@[simp]
theorem _root_.TauCeti.PoissonBracket.toPoissonBracket_toMultivectorField
    (ρ : PoissonBracket ℝ C^∞⟮I, M; ℝ⟯) : ρ.isPoisson_toMultivectorField.toPoissonBracket = ρ :=
  PoissonBracket.ext fun f g ↦ by simp

/-- The bivector field of the Poisson bracket of a Poisson bivector field `π` is `π`. -/
@[simp]
theorem IsPoisson.toMultivectorField_toPoissonBracket {π : MultivectorField I M 2}
    (h : π.IsPoisson) : h.toPoissonBracket.toMultivectorField = π :=
  eq_of_poissonBracket_eq fun f g ↦ by simp

variable (I M) in
/-- **Poisson bivector fields are Poisson brackets.** On a finite-dimensional, Hausdorff,
boundaryless manifold, the Poisson bivector fields correspond to the Poisson brackets on `C^∞(M)`,
by `π ↦ ((f, g) ↦ π(df, dg))`. -/
def poissonBracketEquiv :
    {π : MultivectorField I M 2 // π.IsPoisson} ≃ PoissonBracket ℝ C^∞⟮I, M; ℝ⟯ where
  toFun π := π.property.toPoissonBracket
  invFun ρ := ⟨ρ.toMultivectorField, ρ.isPoisson_toMultivectorField⟩
  left_inv π := Subtype.ext π.property.toMultivectorField_toPoissonBracket
  right_inv := PoissonBracket.toPoissonBracket_toMultivectorField

@[simp]
theorem poissonBracketEquiv_apply (π : {π : MultivectorField I M 2 // π.IsPoisson}) :
    poissonBracketEquiv I M π = π.property.toPoissonBracket :=
  (rfl)

@[simp]
theorem coe_poissonBracketEquiv_symm_apply (ρ : PoissonBracket ℝ C^∞⟮I, M; ℝ⟯) :
    ((poissonBracketEquiv I M).symm ρ : MultivectorField I M 2) = ρ.toMultivectorField :=
  (rfl)

end Biderivation

/-! ### Linear functions on a vector space -/

section VectorSpace

/-- **Linear functions suffice.** A bivector field on a finite-dimensional vector space is Poisson
if and only if its bracket satisfies the Jacobi identity on linear functions: on the differentials
of three functions its Schouten square is twice the cyclic sum of the Jacobi identity, and the
differentials of linear functions are all the covectors. -/
theorem isPoisson_iff_jacobi_linear (π : MultivectorField 𝓘(ℝ, E) E 2) :
    π.IsPoisson ↔ ∀ ℓ₁ ℓ₂ ℓ₃ : E →L[ℝ] ℝ,
      π.poissonBracket (.ofContDiff ℓ₁ ℓ₁.contDiff)
          (π.poissonBracket (.ofContDiff ℓ₂ ℓ₂.contDiff) (.ofContDiff ℓ₃ ℓ₃.contDiff)) +
        π.poissonBracket (.ofContDiff ℓ₂ ℓ₂.contDiff)
          (π.poissonBracket (.ofContDiff ℓ₃ ℓ₃.contDiff) (.ofContDiff ℓ₁ ℓ₁.contDiff)) +
        π.poissonBracket (.ofContDiff ℓ₃ ℓ₃.contDiff)
          (π.poissonBracket (.ofContDiff ℓ₁ ℓ₁.contDiff) (.ofContDiff ℓ₂ ℓ₂.contDiff)) = 0 := by
  refine ⟨fun hπ ℓ₁ ℓ₂ ℓ₃ ↦ hπ.jacobi _ _ _, fun h ↦ ?_⟩
  rw [isPoisson_iff_schoutenBracket_self_eq_zero]
  ext z v
  -- A covector at `z` is the differential of the linear function it defines.
  let w : Fin 3 → E →L[ℝ] ℝ := v
  let ℓ (i : Fin 3) : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ := .ofContDiff (w i) (w i).contDiff
  have hv : v = fun i ↦ mvfderivDerivation 𝓘(ℝ, E) E (ℓ i) z := by
    funext i
    ext u
    simp only [ℓ, mvfderivDerivation_apply, mvfderiv_eq_fderiv_apply, ContMDiffMap.coe_ofContDiff,
      ContinuousLinearMap.fderiv]
    -- `w` is `v`, read on the model space.
    rfl
  have hd : (fun i ↦ mvfderivDerivation 𝓘(ℝ, E) E (ℓ i)) = ![mvfderivDerivation 𝓘(ℝ, E) E (ℓ 0),
      mvfderivDerivation 𝓘(ℝ, E) E (ℓ 1), mvfderivDerivation 𝓘(ℝ, E) E (ℓ 2)] :=
    (FinVec.etaExpand_eq _).symm
  rw [hv, ← ContMDiffSection.evalAlternating_apply, hd,
    evalAlternating_schoutenBracket_self_mvfderivDerivation]
  simp [ℓ, h (w 0) (w 1) (w 2)]

/-- **Constant brackets are Poisson.** A bivector field on a finite-dimensional vector space whose
brackets of linear functions are constant is Poisson. This covers the constant bivector fields. -/
theorem isPoisson_of_poissonBracket_eq_algebraMap (π : MultivectorField 𝓘(ℝ, E) E 2)
    (h : ∀ ℓ₁ ℓ₂ : E →L[ℝ] ℝ, ∃ c : ℝ,
      π.poissonBracket (.ofContDiff ℓ₁ ℓ₁.contDiff) (.ofContDiff ℓ₂ ℓ₂.contDiff) =
        algebraMap ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ c) :
    π.IsPoisson :=
  (isPoisson_iff_jacobi_linear π).2 fun ℓ₁ ℓ₂ ℓ₃ ↦ by
    obtain ⟨c₁, hc₁⟩ := h ℓ₂ ℓ₃
    obtain ⟨c₂, hc₂⟩ := h ℓ₃ ℓ₁
    obtain ⟨c₃, hc₃⟩ := h ℓ₁ ℓ₂
    simp [hc₁, hc₂, hc₃]

end VectorSpace

end TauCeti.MultivectorField
