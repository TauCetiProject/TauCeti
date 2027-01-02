/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Coadjoint
public import TauCeti.Geometry.Manifold.ContMDiffMap.DualCoordinate
public import TauCeti.Geometry.Manifold.Multivector.Poisson.Map
public import TauCeti.Geometry.Manifold.Multivector.Schouten
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.Multivector.NormedSpace
import TauCeti.Geometry.Manifold.Multivector.Poisson.Basic
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The Lie–Poisson structure on the dual of a Lie algebra

Let `𝔤` be a real Lie algebra and `V` a finite-dimensional normed space identified with its dual by
a linear equivalence `e : V ≃ 𝔤*`. Then `V` is a manifold, and it carries the **positive
Lie–Poisson structure** `TauCeti.MultivectorField.liePoisson e`: the Poisson bivector field for
which the linear functions `ℓ_ξ(v) = e v ξ` of `ξ ∈ 𝔤` (`LinearEquiv.coordinate`) satisfy
`{ℓ_ξ, ℓ_η} = ℓ_⁅ξ, η⁆`.

The identification `e` is a parameter because `𝔤*` is presented in several ways: as the algebraic
dual `Module.Dual ℝ 𝔤`, which has no norm; as the continuous dual of the model space of a Lie group,
the coadjoint module `TauCeti.Lie.CoadjointModule`; or as `ℝⁿ`, by a basis of `𝔤`. The norm lives on
`V` only, so `𝔤` needs no topology.

A covector of `V` is an element of `𝔤` (`LinearEquiv.covectorEquiv`). For the derivative of a
function `f` at `v` this is the functional derivative `δf/δv`, and the bracket is
`{f, g}(v) = e v ⁅δf/δv, δg/δv⁆` (`TauCeti.MultivectorField.liePoisson_poissonBracket_apply`).
Covectors and linear functions only use the duality of `V` with a vector space, and are defined in
that generality in `TauCeti.Topology.Algebra.Module.FiniteDimension.DualCovector` and
`TauCeti.Geometry.Manifold.ContMDiffMap.DualCoordinate`.

## Main definitions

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

namespace TauCeti.MultivectorField

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (e : V ≃ₗ[ℝ] Dual ℝ 𝔤)

/-- The value of the Lie–Poisson structure at `v`: the Kirillov form of `e v`, on covectors read as
elements of `𝔤`. -/
private def liePoissonAux (v : V) : (V →L[ℝ] ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  ((LinearMap.IsAlt.toAlternatingMap (e v).isAlt_kirillovForm).compLinearMap
    (e.covectorEquiv : (V →L[ℝ] ℝ) →ₗ[ℝ] 𝔤)).toContinuousAlternatingMap

private theorem liePoissonAux_apply (v : V) (α : Fin 2 → V →L[ℝ] ℝ) :
    liePoissonAux e v α = e v ⁅e.covectorEquiv (α 0), e.covectorEquiv (α 1)⁆ := by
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
      simp only [liePoissonAux_apply, ← LinearEquiv.covectorEquiv_symm_apply]
      exact (e.covectorEquiv.symm _).contDiff.contMDiff.contMDiffAt

/-- The Lie–Poisson structure at `v` takes the covectors `α 0` and `α 1` to `e v ⁅α 0, α 1⁆`, where
they are read as elements of `𝔤`. -/
@[simp]
theorem liePoisson_apply (v : V) (α : Fin 2 → TangentSpace 𝓘(ℝ, V) v →L[ℝ] ℝ) :
    liePoisson e v α = e v ⁅e.covectorEquiv (α 0), e.covectorEquiv (α 1)⁆ :=
  (ofContDiff_apply _ _ v α).trans (liePoissonAux_apply e v α)

/-- **The Lie–Poisson bracket.** At `v` the bracket of `f` and `g` is `e v ⁅δf/δv, δg/δv⁆`, where
the functional derivatives `δf/δv` and `δg/δv` are the derivatives of `f` and `g` at `v`, read as
elements of `𝔤`. -/
theorem liePoisson_poissonBracket_apply (f g : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (v : V) :
    (liePoisson e).poissonBracket f g v =
      e v ⁅e.covectorEquiv (fderiv ℝ f v), e.covectorEquiv (fderiv ℝ g v)⁆ := by
  simp

/-- **The brackets of linear functions** for the positive Lie–Poisson structure:
`{ℓ_ξ, ℓ_η} = ℓ_⁅ξ, η⁆`. -/
@[simp]
theorem liePoisson_poissonBracket_coordinate (ξ η : 𝔤) :
    (liePoisson e).poissonBracket (e.coordinate ξ) (e.coordinate η) = e.coordinate ⁅ξ, η⁆ := by
  ext v
  simp

/-- **The Lie–Poisson structure is Poisson**, by the Jacobi identity of the Lie algebra. -/
theorem isPoisson_liePoisson : (liePoisson e).IsPoisson := by
  rw [isPoisson_iff_jacobi_linear]
  intro ℓ₁ ℓ₂ ℓ₃
  simp only [e.ofContDiff_eq_coordinate, liePoisson_poissonBracket_coordinate, ← map_add,
    lie_jacobi, map_zero]

/-- **The Lie–Poisson structure is determined by the brackets of linear functions**: it is the only
bivector field on `V ≃ 𝔤*` with `{ℓ_ξ, ℓ_η} = ℓ_⁅ξ, η⁆`. -/
theorem eq_liePoisson_iff {π : MultivectorField 𝓘(ℝ, V) V 2} :
    π = liePoisson e ↔ ∀ ξ η : 𝔤,
      π.poissonBracket (e.coordinate ξ) (e.coordinate η) = e.coordinate ⁅ξ, η⁆ := by
  refine ⟨fun h ξ η ↦ h ▸ liePoisson_poissonBracket_coordinate e ξ η, fun h ↦ ?_⟩
  ext v α
  -- Every covector is the differential of a linear function `ℓ_ξ`.
  obtain ⟨ξ, hξ⟩ := e.covectorEquiv.symm.surjective (α 0)
  obtain ⟨η, hη⟩ := e.covectorEquiv.symm.surjective (α 1)
  have hα : α = ![mvfderiv 𝓘(ℝ, V) (e.coordinate ξ) v, mvfderiv 𝓘(ℝ, V) (e.coordinate η) v] := by
    rw [LinearEquiv.mvfderiv_coordinate, LinearEquiv.mvfderiv_coordinate]
    exact funext (Fin.forall_fin_two.2 ⟨hξ.symm, hη.symm⟩)
  rw [hα, ← poissonBracket_apply, ← poissonBracket_apply, h, liePoisson_poissonBracket_coordinate]

/-- **The sharp map of the Lie–Poisson structure**: the vector `π♯dℓ_ξ` at `v` is the functional
`η ↦ e v ⁅ξ, η⁆`, the Kirillov form of `e v` applied to `ξ`. -/
theorem apply_sharp_liePoisson_coordinate (ξ : 𝔤) (v : V) :
    e ((liePoisson e).sharp (mvfderivDerivation 𝓘(ℝ, V) V (e.coordinate ξ)) v) =
      (e v).kirillovForm ξ := by
  ext η
  rw [Dual.kirillovForm_apply, ← e.coordinate_apply ⁅ξ, η⁆ v,
    ← liePoisson_poissonBracket_coordinate, poissonBracket_apply_eq_mvfderiv_sharp,
    LinearEquiv.mvfderiv_coordinate]
  exact (e.covectorEquiv_symm_apply η _).symm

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
      e'.covectorEquiv (β ∘L mfderiv 𝓘(ℝ, V') 𝓘(ℝ, V) A v :) = φ (e.covectorEquiv β) := by
    rw [ContinuousLinearMap.mfderiv_eq]
    exact e.covectorEquiv_comp e' φ A hA β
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
      e.covectorEquiv (β ∘L mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) A v :) = -e.covectorEquiv β := by
    rw [ContinuousLinearMap.mfderiv_eq]
    exact e.covectorEquiv_comp e (-LinearMap.id) A (fun v ξ ↦ by simp [hA]) β
  simp [h, hA]

end TauCeti.MultivectorField
