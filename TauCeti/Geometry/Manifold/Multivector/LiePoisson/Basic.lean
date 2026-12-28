/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Coadjoint
public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
public import TauCeti.Geometry.Manifold.Multivector.Poisson.Map
public import TauCeti.Geometry.Manifold.Multivector.Schouten
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Multivector.NormedSpace
import TauCeti.Geometry.Manifold.Multivector.Poisson.Basic
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The Lie–Poisson structure on the dual of a Lie algebra

Let `𝔤` be a real Lie algebra and `V` a finite-dimensional normed space identified with its dual by
a linear equivalence `e : V ≃ 𝔤*`. Then `V` is a manifold, and it carries the **positive
Lie–Poisson structure** `TauCeti.MultivectorField.liePoisson e`: the Poisson bivector field for
which the linear functions `ℓ_ξ(v) = e v ξ` of `ξ ∈ 𝔤` (`TauCeti.LiePoisson.coordinate`) satisfy
`{ℓ_ξ, ℓ_η} = ℓ_⁅ξ, η⁆`.

The identification `e` is a parameter because `𝔤*` is presented in several ways: as the algebraic
dual `Module.Dual ℝ 𝔤`, which has no norm; as the continuous dual of the model space of a Lie group,
the coadjoint module `TauCeti.Lie.CoadjointModule`; or as `ℝⁿ`, by a basis of `𝔤`. The norm lives on
`V` only, so `𝔤` needs no topology.

A covector of `V` is an element of `𝔤` (`TauCeti.LiePoisson.covectorEquiv`). For the derivative of a
function `f` at `v` this is the functional derivative `δf/δv`, and the bracket is
`{f, g}(v) = e v ⁅δf/δv, δg/δv⁆` (`TauCeti.MultivectorField.liePoisson_poissonBracket_apply`).
Covectors and linear functions only use the duality of `V` with a vector space, so they are defined
for a linear equivalence `V ≃ W*` with any real vector space `W`.

## Main definitions

* `TauCeti.LiePoisson.covectorEquiv`: the covectors of `V ≃ W*` are the elements of `W`.
* `TauCeti.LiePoisson.coordinate`: the linear function `ℓ_ξ` on `V ≃ W*` of an element `ξ` of `W`.
* `TauCeti.MultivectorField.liePoisson`: the positive Lie–Poisson bivector field.

## Main results

* `TauCeti.MultivectorField.liePoisson_poissonBracket_coordinate`: `{ℓ_ξ, ℓ_η} = ℓ_⁅ξ, η⁆`, and
  `TauCeti.MultivectorField.eq_liePoisson_iff`: these brackets determine the bivector field.
* `TauCeti.MultivectorField.isPoisson_liePoisson`: the Lie–Poisson bivector field is Poisson. So is
  the negative Lie–Poisson structure `-liePoisson e`, by `TauCeti.MultivectorField.IsPoisson.neg`.
* `TauCeti.MultivectorField.apply_sharp_liePoisson_coordinate`: `π♯dℓ_ξ` at `v` is the functional
  `η ↦ e v ⁅ξ, η⁆`, the Kirillov form of `e v` applied to `ξ`.
* `TauCeti.MultivectorField.isPoissonMap_liePoisson`: the dual of a Lie algebra homomorphism is a
  Poisson map of Lie–Poisson structures.
* `TauCeti.MultivectorField.isPoissonMap_neg_liePoisson`: the negation `v ↦ -v` is a Poisson map
  from the positive Lie–Poisson structure to the negative one, `-liePoisson e`.

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021).
* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Section 10.1 (the Lie–Poisson bracket and functional
  derivatives).

Two other files of this library treat the same bracket, and this file follows them:

* `TauCeti.RingTheory.Poisson.LiePoisson` constructs it on polynomial functions, over any
  commutative ring and with a 2-cocycle. The name `liePoisson` and the characterisation
  `eq_liePoisson_iff` by the brackets of linear functions follow that file.
* `TauCeti.Geometry.Symplectic.Coadjoint.LiePoisson` compares it pointwise with the symplectic form
  of a coadjoint orbit. The positive sign convention `{ℓ_ξ, ℓ_η} = ℓ_⁅ξ, η⁆` and the description of
  the sharp map by the Kirillov form `Module.Dual.kirillovForm` follow that file.
-/

public section

noncomputable section

open Manifold Module
open scoped ContDiff

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace LiePoisson

variable {W : Type*} [AddCommGroup W] [Module ℝ W] (e : V ≃ₗ[ℝ] Dual ℝ W)

/-- The covectors of `V ≃ W*` are the elements of `W`: the covector `α` corresponds to the element
`X` with `α v = e v X` for all `v`. For `α` the derivative of a function `f` at `v`, `X` is the
functional derivative `δf/δv` of `f` there. -/
def covectorEquiv : (V →L[ℝ] ℝ) ≃ₗ[ℝ] W :=
  have : Module.Finite ℝ (Dual ℝ W) := .equiv e
  have : Module.Finite ℝ W := (finite_dual_iff ℝ).1 this
  LinearMap.toContinuousLinearMap.symm ≪≫ₗ e.flip.symm

/-- The element of `W` of a covector `α` pairs with `v` to `α v`. -/
@[simp]
theorem apply_covectorEquiv (v : V) (α : V →L[ℝ] ℝ) : e v (covectorEquiv e α) = α v := by
  have : Module.Finite ℝ (Dual ℝ W) := .equiv e
  have : Module.Finite ℝ W := (finite_dual_iff ℝ).1 this
  rw [covectorEquiv, ← LinearEquiv.flip_apply]
  simp

/-- The covector of `ξ ∈ W` is the linear function `v ↦ e v ξ`. -/
@[simp]
theorem covectorEquiv_symm_apply (ξ : W) (v : V) : (covectorEquiv e).symm ξ v = e v ξ := by
  rw [← apply_covectorEquiv e, LinearEquiv.apply_symm_apply]

/-- If `A : V' → V` is the dual `W'* → W*` of a linear map `φ : W → W'`, then precomposing covectors
with `A` applies `φ` to the elements of `W`. -/
theorem covectorEquiv_comp {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [FiniteDimensional ℝ V'] {W' : Type*} [AddCommGroup W'] [Module ℝ W']
    (e' : V' ≃ₗ[ℝ] Dual ℝ W') (φ : W →ₗ[ℝ] W') (A : V' →L[ℝ] V)
    (hA : ∀ v ξ, e (A v) ξ = e' v (φ ξ)) (α : V →L[ℝ] ℝ) :
    covectorEquiv e' (α ∘L A) = φ (covectorEquiv e α) := by
  rw [← LinearEquiv.eq_symm_apply]
  ext v
  simp [← hA]

/-- The identification of the tangent space of `V` at `v` with `V` does not change the element of `W`
of a covector. -/
@[simp]
theorem covectorEquiv_comp_fromTangentSpace (v : V) (α : V →L[ℝ] ℝ) :
    covectorEquiv e (α ∘L (NormedSpace.fromTangentSpace (𝕜 := ℝ) v :
      TangentSpace 𝓘(ℝ, V) v →L[ℝ] V) :) = covectorEquiv e α :=
  congrArg (covectorEquiv e) <| ContinuousLinearMap.ext fun w ↦
    congrArg α (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) v w)

/-- The linear function `ℓ_ξ(v) = e v ξ` on `V ≃ W*` of an element `ξ` of `W`. -/
def coordinate : W →ₗ[ℝ] C^∞⟮𝓘(ℝ, V), V; ℝ⟯ where
  toFun ξ := .ofContDiff ((covectorEquiv e).symm ξ) ((covectorEquiv e).symm ξ).contDiff
  map_add' ξ η := by ext v; simp
  map_smul' c ξ := by ext v; simp

/-- The function `ℓ_ξ` is the covector of `ξ`. -/
theorem coe_coordinate (ξ : W) : ⇑(coordinate e ξ) = (covectorEquiv e).symm ξ :=
  ContMDiffMap.coe_ofContDiff _ _

/-- The function `ℓ_ξ` takes the value `e v ξ` at `v`. -/
@[simp]
theorem coordinate_apply (ξ : W) (v : V) : coordinate e ξ v = e v ξ := by
  rw [coe_coordinate, covectorEquiv_symm_apply]

/-- Every linear function on `V ≃ W*` is the function `ℓ_ξ` of an element `ξ` of `W`. -/
theorem ofContDiff_eq_coordinate (α : V →L[ℝ] ℝ) :
    .ofContDiff α α.contDiff = coordinate e (covectorEquiv e α) := by
  ext v
  simp

/-- The derivative of the linear function `ℓ_ξ` is the covector of `ξ`: its functional derivative
is `ξ`. -/
@[simp]
theorem fderiv_coordinate (ξ : W) (v : V) :
    fderiv ℝ (coordinate e ξ) v = (covectorEquiv e).symm ξ := by
  rw [coe_coordinate, ContinuousLinearMap.fderiv]

/-- The differential of the linear function `ℓ_ξ`, on the manifold `V`, is the covector of `ξ`. -/
theorem mvfderiv_coordinate (ξ : W) (v : V) :
    mvfderiv 𝓘(ℝ, V) (coordinate e ξ) v = (covectorEquiv e).symm ξ :=
  ContinuousLinearMap.ext fun w ↦
    (mvfderiv_eq_fderiv_apply _ v w).trans (DFunLike.congr_fun (fderiv_coordinate e ξ v) w)

end LiePoisson

namespace MultivectorField

open LiePoisson

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (e : V ≃ₗ[ℝ] Dual ℝ 𝔤)

/-- The value of the Lie–Poisson structure at `v`: the Kirillov form of `e v`, on covectors read as
elements of `𝔤`. -/
private def liePoissonAux (v : V) : (V →L[ℝ] ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  ((LinearMap.IsAlt.toAlternatingMap (e v).isAlt_kirillovForm).compLinearMap
    (covectorEquiv e : (V →L[ℝ] ℝ) →ₗ[ℝ] 𝔤)).toContinuousAlternatingMap

private theorem liePoissonAux_apply (v : V) (α : Fin 2 → V →L[ℝ] ℝ) :
    liePoissonAux e v α = e v ⁅covectorEquiv e (α 0), covectorEquiv e (α 1)⁆ := by
  simp only [liePoissonAux, AlternatingMap.coe_toContinuousAlternatingMap,
    AlternatingMap.compLinearMap_apply]
  exact (LinearMap.IsAlt.toAlternatingMap_apply (e v).isAlt_kirillovForm _).trans
    ((e v).kirillovForm_apply _ _)

/-- The **positive Lie–Poisson structure** on `V ≃ 𝔤*`: the bivector field with
`π_v(α, β) = e v ⁅α, β⁆`, where the covectors `α` and `β` are read as elements of `𝔤`
(`TauCeti.MultivectorField.liePoisson_apply`). Its bracket satisfies `{ℓ_ξ, ℓ_η} = ℓ_⁅ξ, η⁆`
(`TauCeti.MultivectorField.liePoisson_poissonBracket_coordinate`). -/
def liePoisson : MultivectorField 𝓘(ℝ, V) V 2 :=
  .ofContDiff (liePoissonAux e) <| contMDiff_iff_contDiff.1 fun v ↦
    contMDiffAt_continuousAlternatingMap_apply.2 fun α ↦ by
      simp only [liePoissonAux_apply, ← covectorEquiv_symm_apply]
      exact ((covectorEquiv e).symm _).contDiff.contMDiff.contMDiffAt

/-- The Lie–Poisson structure at `v` takes the covectors `α 0` and `α 1` to `e v ⁅α 0, α 1⁆`, where
they are read as elements of `𝔤`. -/
@[simp]
theorem liePoisson_apply (v : V) (α : Fin 2 → TangentSpace 𝓘(ℝ, V) v →L[ℝ] ℝ) :
    liePoisson e v α = e v ⁅covectorEquiv e (α 0), covectorEquiv e (α 1)⁆ :=
  (ofContDiff_apply _ _ v α).trans (liePoissonAux_apply e v α)

/-- **The Lie–Poisson bracket.** At `v` the bracket of `f` and `g` is `e v ⁅δf/δv, δg/δv⁆`, where
the functional derivatives `δf/δv` and `δg/δv` are the derivatives of `f` and `g` at `v`, read as
elements of `𝔤`. -/
theorem liePoisson_poissonBracket_apply (f g : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (v : V) :
    (liePoisson e).poissonBracket f g v =
      e v ⁅covectorEquiv e (fderiv ℝ f v), covectorEquiv e (fderiv ℝ g v)⁆ := by
  simp

/-- **The brackets of linear functions** for the positive Lie–Poisson structure:
`{ℓ_ξ, ℓ_η} = ℓ_⁅ξ, η⁆`. -/
@[simp]
theorem liePoisson_poissonBracket_coordinate (ξ η : 𝔤) :
    (liePoisson e).poissonBracket (coordinate e ξ) (coordinate e η) = coordinate e ⁅ξ, η⁆ := by
  ext v
  simp

/-- **The Lie–Poisson structure is Poisson**, by the Jacobi identity of the Lie algebra. -/
theorem isPoisson_liePoisson : (liePoisson e).IsPoisson := by
  rw [isPoisson_iff_jacobi_linear]
  intro ℓ₁ ℓ₂ ℓ₃
  simp only [ofContDiff_eq_coordinate e, liePoisson_poissonBracket_coordinate, ← map_add,
    lie_jacobi, map_zero]

/-- **The Lie–Poisson structure is determined by the brackets of linear functions**: it is the only
bivector field on `V ≃ 𝔤*` with `{ℓ_ξ, ℓ_η} = ℓ_⁅ξ, η⁆`. -/
theorem eq_liePoisson_iff {π : MultivectorField 𝓘(ℝ, V) V 2} :
    π = liePoisson e ↔ ∀ ξ η : 𝔤,
      π.poissonBracket (coordinate e ξ) (coordinate e η) = coordinate e ⁅ξ, η⁆ := by
  refine ⟨fun h ξ η ↦ h ▸ liePoisson_poissonBracket_coordinate e ξ η, fun h ↦ ?_⟩
  ext v α
  -- Every covector is the differential of a linear function `ℓ_ξ`.
  obtain ⟨ξ, hξ⟩ := (covectorEquiv e).symm.surjective (α 0)
  obtain ⟨η, hη⟩ := (covectorEquiv e).symm.surjective (α 1)
  have hα : α = ![mvfderiv 𝓘(ℝ, V) (coordinate e ξ) v, mvfderiv 𝓘(ℝ, V) (coordinate e η) v] := by
    rw [mvfderiv_coordinate, mvfderiv_coordinate]
    exact funext (Fin.forall_fin_two.2 ⟨hξ.symm, hη.symm⟩)
  rw [hα, ← poissonBracket_apply, ← poissonBracket_apply, h, liePoisson_poissonBracket_coordinate]

/-- **The sharp map of the Lie–Poisson structure**: the vector `π♯dℓ_ξ` at `v` is the functional
`η ↦ e v ⁅ξ, η⁆`, the Kirillov form of `e v` applied to `ξ`. -/
theorem apply_sharp_liePoisson_coordinate (ξ : 𝔤) (v : V) :
    e ((liePoisson e).sharp (mvfderivDerivation 𝓘(ℝ, V) V (coordinate e ξ)) v) =
      (e v).kirillovForm ξ := by
  ext η
  rw [Dual.kirillovForm_apply, ← coordinate_apply e ⁅ξ, η⁆ v,
    ← liePoisson_poissonBracket_coordinate, poissonBracket_apply_eq_mvfderiv_sharp,
    mvfderiv_coordinate]
  exact (covectorEquiv_symm_apply e η _).symm

/-- **The dual of a Lie algebra homomorphism is a Poisson map.** If the smooth map `F : V' → V` is
the dual `𝔤'* → 𝔤*` of a Lie algebra homomorphism `φ : 𝔤 → 𝔤'`, then `F` is a Poisson map for the
positive Lie–Poisson structures. -/
theorem isPoissonMap_liePoisson {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [FiniteDimensional ℝ V'] {𝔤' : Type*} [LieRing 𝔤'] [LieAlgebra ℝ 𝔤']
    (e' : V' ≃ₗ[ℝ] Dual ℝ 𝔤') (φ : 𝔤 →ₗ⁅ℝ⁆ 𝔤') (F : C^∞⟮𝓘(ℝ, V'), V'; 𝓘(ℝ, V), V⟯)
    (hF : ∀ v ξ, e (F v) ξ = e' v (φ ξ)) :
    IsPoissonMap F (liePoisson e') (liePoisson e) := by
  -- `F` is the linear map dual to `φ`.
  let A : V' →L[ℝ] V := LinearMap.toContinuousLinearMap
    (e.symm.toLinearMap ∘ₗ (φ : 𝔤 →ₗ[ℝ] 𝔤').dualMap ∘ₗ e'.toLinearMap)
  have hA (v : V') (ξ : 𝔤) : e (A v) ξ = e' v (φ ξ) := by simp [A]
  have hFA : ⇑F = A := funext fun v ↦ e.injective <| by ext ξ; rw [hF, hA]
  refine (isRelated_iff_of_coe_eq hFA).2 fun v α ↦ ?_
  have h (β : TangentSpace 𝓘(ℝ, V) (A v) →L[ℝ] ℝ) :
      covectorEquiv e' (β ∘L mfderiv 𝓘(ℝ, V') 𝓘(ℝ, V) A v :) = φ (covectorEquiv e β) := by
    rw [ContinuousLinearMap.mfderiv_eq]
    exact covectorEquiv_comp e e' φ A hA β
  simp only [liePoisson_apply, h, hA, LieHom.map_lie]

/-- **Negation is a Poisson isomorphism from the positive to the negative Lie–Poisson structure**:
the diffeomorphism `v ↦ -v` is a Poisson map from `liePoisson e` to `-liePoisson e`. -/
theorem isPoissonMap_neg_liePoisson :
    IsPoissonMap (ContinuousLinearEquiv.neg ℝ : V ≃L[ℝ] V).toDiffeomorph.toContMDiffMap
      (liePoisson e) (-liePoisson e) := by
  let A : V →L[ℝ] V := (ContinuousLinearEquiv.neg ℝ : V ≃L[ℝ] V)
  have hA (v : V) : A v = -v := by simp [A]
  refine (isRelated_iff_of_coe_eq (f := A) (by ext v; simp [A])).2 fun v α ↦ ?_
  have h (β : TangentSpace 𝓘(ℝ, V) (A v) →L[ℝ] ℝ) :
      covectorEquiv e (β ∘L mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) A v :) = -covectorEquiv e β := by
    rw [ContinuousLinearMap.mfderiv_eq]
    exact covectorEquiv_comp e e (-LinearMap.id) A (fun v ξ ↦ by simp [hA]) β
  simp [h, hA]

end MultivectorField

end TauCeti
