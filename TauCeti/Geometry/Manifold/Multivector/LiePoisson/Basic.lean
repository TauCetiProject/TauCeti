/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Coadjoint
public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
public import TauCeti.Geometry.Manifold.Multivector.Schouten
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Multivector.NormedSpace
import TauCeti.Geometry.Manifold.Multivector.Poisson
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

## Main definitions

* `TauCeti.LiePoisson.covectorEquiv`: the covectors of `V ≃ 𝔤*` are the elements of `𝔤`.
* `TauCeti.LiePoisson.coordinate`: the linear function `ℓ_ξ` on `V ≃ 𝔤*` of an element `ξ` of `𝔤`.
* `TauCeti.MultivectorField.liePoisson`: the positive Lie–Poisson bivector field.

## Main results

* `TauCeti.MultivectorField.liePoisson_poissonBracket_coordinate`: `{ℓ_ξ, ℓ_η} = ℓ_⁅ξ, η⁆`, and
  `TauCeti.MultivectorField.eq_liePoisson_iff`: these brackets determine the bivector field.
* `TauCeti.MultivectorField.isPoisson_liePoisson`: the Lie–Poisson bivector field is Poisson, and
  so is its negative (`TauCeti.MultivectorField.isPoisson_neg_liePoisson`).
* `TauCeti.MultivectorField.apply_sharp_liePoisson_coordinate`: `π♯dℓ_ξ` at `v` is the functional
  `η ↦ e v ⁅ξ, η⁆`, the Kirillov form of `e v` applied to `ξ`.
* `TauCeti.MultivectorField.liePoisson_poissonBracket_comp`: the dual of a Lie algebra homomorphism
  preserves Lie–Poisson brackets.
* `TauCeti.MultivectorField.liePoisson_poissonBracket_comp_neg`: the negation `v ↦ -v` carries the
  positive Lie–Poisson structure to the negative one, `-liePoisson e`.

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021).
* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Section 10.1 (the Lie–Poisson bracket and functional
  derivatives).
-/

public section

noncomputable section

open Manifold Module
open scoped ContDiff

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (e : V ≃ₗ[ℝ] Dual ℝ 𝔤)

namespace LiePoisson

section Covector

variable [FiniteDimensional ℝ V]

/-- The covectors of `V ≃ 𝔤*` are the elements of the Lie algebra `𝔤`: the covector `α` corresponds
to the element `X` with `α v = e v X` for all `v`. For `α` the derivative of a function `f` at a
point, `X` is the functional derivative `δf/δν` of `f` there. -/
def covectorEquiv : (V →L[ℝ] ℝ) ≃ₗ[ℝ] 𝔤 :=
  have : Module.Finite ℝ (Dual ℝ 𝔤) := .equiv e
  have : Module.Finite ℝ 𝔤 := (finite_dual_iff ℝ).1 this
  LinearMap.toContinuousLinearMap.symm ≪≫ₗ e.symm.dualMap ≪≫ₗ (evalEquiv ℝ 𝔤).symm

/-- The element of `𝔤` of a covector `α` pairs with `v` to `α v`. -/
@[simp]
theorem apply_covectorEquiv (v : V) (α : V →L[ℝ] ℝ) : e v (covectorEquiv e α) = α v := by
  simp [covectorEquiv]

/-- The covector of `ξ ∈ 𝔤` is the linear function `v ↦ e v ξ`. -/
@[simp]
theorem covectorEquiv_symm_apply (ξ : 𝔤) (v : V) : (covectorEquiv e).symm ξ v = e v ξ := by
  rw [← apply_covectorEquiv e, LinearEquiv.apply_symm_apply]

/-- The linear function `ℓ_ξ(v) = e v ξ` on `V ≃ 𝔤*` of an element `ξ` of the Lie algebra. -/
def coordinate : 𝔤 →ₗ[ℝ] C^∞⟮𝓘(ℝ, V), V; ℝ⟯ where
  toFun ξ := .ofContDiff ((covectorEquiv e).symm ξ) ((covectorEquiv e).symm ξ).contDiff
  map_add' ξ η := by ext v; simp
  map_smul' c ξ := by ext v; simp

/-- The function `ℓ_ξ` takes the value `e v ξ` at `v`. -/
@[simp]
theorem coordinate_apply (ξ : 𝔤) (v : V) : coordinate e ξ v = e v ξ := by
  simp [coordinate]

/-- Every linear function on `V ≃ 𝔤*` is the function `ℓ_ξ` of an element `ξ` of `𝔤`. -/
theorem ofContDiff_eq_coordinate (α : V →L[ℝ] ℝ) :
    .ofContDiff α α.contDiff = coordinate e (covectorEquiv e α) := by
  ext v
  simp

/-- The functional derivative of the linear function `ℓ_ξ` is `ξ`. -/
@[simp]
theorem covectorEquiv_fderiv_coordinate (ξ : 𝔤) (v : V) :
    covectorEquiv e (fderiv ℝ (coordinate e ξ) v) = ξ := by
  rw [coordinate, LinearMap.coe_mk, AddHom.coe_mk, ContMDiffMap.coe_ofContDiff,
    ContinuousLinearMap.fderiv, LinearEquiv.apply_symm_apply]

end Covector

end LiePoisson

namespace MultivectorField

open LiePoisson

variable [FiniteDimensional ℝ V]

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

/-- The Lie–Poisson structure at `v` takes the covectors `α`, `β` to `e v ⁅α, β⁆`, where they are
read as elements of `𝔤`. -/
theorem liePoisson_apply (v : V) (α β : V →L[ℝ] ℝ) :
    liePoisson e v ![α, β] = e v ⁅covectorEquiv e α, covectorEquiv e β⁆ :=
  (ofContDiff_apply _ _ v ![α, β]).trans (liePoissonAux_apply e v ![α, β])

/-- **The Lie–Poisson bracket.** At `v` the bracket of `f` and `g` is `e v ⁅δf/δv, δg/δv⁆`, where
the functional derivatives `δf/δv` and `δg/δv` are the derivatives of `f` and `g` at `v`, read as
elements of `𝔤`. -/
theorem liePoisson_poissonBracket_apply (f g : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (v : V) :
    (liePoisson e).poissonBracket f g v =
      e v ⁅covectorEquiv e (fderiv ℝ f v), covectorEquiv e (fderiv ℝ g v)⁆ := by
  rw [poissonBracket_apply, mvfderiv_eq_fderiv, mvfderiv_eq_fderiv]
  exact liePoisson_apply e v _ _

/-- **The brackets of linear functions** for the positive Lie–Poisson structure:
`{ℓ_ξ, ℓ_η} = ℓ_⁅ξ, η⁆`. -/
@[simp]
theorem liePoisson_poissonBracket_coordinate (ξ η : 𝔤) :
    (liePoisson e).poissonBracket (coordinate e ξ) (coordinate e η) = coordinate e ⁅ξ, η⁆ := by
  ext v
  rw [liePoisson_poissonBracket_apply, covectorEquiv_fderiv_coordinate,
    covectorEquiv_fderiv_coordinate, coordinate_apply]

/-- **The Lie–Poisson structure is Poisson**, by the Jacobi identity of the Lie algebra. -/
theorem isPoisson_liePoisson : (liePoisson e).IsPoisson := by
  rw [isPoisson_iff_jacobi_linear]
  intro ℓ₁ ℓ₂ ℓ₃
  simp only [ofContDiff_eq_coordinate e, liePoisson_poissonBracket_coordinate, ← map_add,
    lie_jacobi, map_zero]

/-- The negative Lie–Poisson structure `-liePoisson e`, whose bracket is `{ℓ_ξ, ℓ_η} = -ℓ_⁅ξ, η⁆`,
is Poisson. -/
theorem isPoisson_neg_liePoisson : (-liePoisson e).IsPoisson := by
  rw [isPoisson_iff_schoutenBracket_self_eq_zero, neg_schoutenBracket, schoutenBracket_neg]
  exact (neg_neg _).trans
    ((isPoisson_iff_schoutenBracket_self_eq_zero _).1 (isPoisson_liePoisson e))

/-- The differential of the linear function `ℓ_ξ` is the covector of `ξ`. -/
private theorem mvfderiv_coordinate (ξ : 𝔤) (v : V) :
    mvfderiv 𝓘(ℝ, V) (coordinate e ξ) v = (covectorEquiv e).symm ξ := by
  have h : fderiv ℝ (coordinate e ξ) v = (covectorEquiv e).symm ξ := by
    rw [LinearEquiv.eq_symm_apply, covectorEquiv_fderiv_coordinate]
  exact ContinuousLinearMap.ext fun w ↦
    (mvfderiv_eq_fderiv_apply _ v w).trans (DFunLike.congr_fun h w)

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

section Naturality

variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {𝔤' : Type*} [LieRing 𝔤'] [LieAlgebra ℝ 𝔤'] (e' : V' ≃ₗ[ℝ] Dual ℝ 𝔤')

/-- **The dual of a Lie algebra homomorphism is a Poisson map.** If the smooth map `F : V' → V` is
the dual `𝔤'* → 𝔤*` of a Lie algebra homomorphism `φ : 𝔤 → 𝔤'`, then pulling functions back along
`F` preserves the Lie–Poisson brackets. -/
theorem liePoisson_poissonBracket_comp (φ : 𝔤 →ₗ⁅ℝ⁆ 𝔤')
    (F : C^∞⟮𝓘(ℝ, V'), V'; 𝓘(ℝ, V), V⟯) (hF : ∀ v ξ, e (F v) ξ = e' v (φ ξ))
    (f g : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) :
    (liePoisson e').poissonBracket (f.comp F) (g.comp F) =
      ((liePoisson e).poissonBracket f g).comp F := by
  -- `F` is the linear map dual to `φ`.
  let A : V' →L[ℝ] V := LinearMap.toContinuousLinearMap
    (e.symm.toLinearMap ∘ₗ (φ : 𝔤 →ₗ[ℝ] 𝔤').dualMap ∘ₗ e'.toLinearMap)
  have hA : ⇑F = A := funext fun v ↦ e.injective <| by ext ξ; simp [A, hF]
  have key (u : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (v : V') :
      covectorEquiv e' (fderiv ℝ (u.comp F) v) = φ (covectorEquiv e (fderiv ℝ u (F v))) := by
    refine (covectorEquiv e').symm.injective ?_
    ext w
    rw [LinearEquiv.symm_apply_apply, covectorEquiv_symm_apply, ← hF, apply_covectorEquiv,
      ContMDiffMap.coe_comp, hA,
      fderiv_comp v (u.contMDiff.contDiff.differentiable (by simp) _) A.differentiableAt,
      A.fderiv, ContinuousLinearMap.comp_apply]
  ext v
  rw [ContMDiffMap.comp_apply, liePoisson_poissonBracket_apply, liePoisson_poissonBracket_apply,
    key, key, ← LieHom.map_lie, hF]

end Naturality

/-- **Negation is a Poisson isomorphism from the positive to the negative Lie–Poisson structure**:
pulling functions back along the diffeomorphism `v ↦ -v` takes the bracket of `-liePoisson e` to the
bracket of `liePoisson e`. -/
theorem liePoisson_poissonBracket_comp_neg (f g : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) :
    (liePoisson e).poissonBracket
        (f.comp (ContinuousLinearEquiv.neg ℝ : V ≃L[ℝ] V).toDiffeomorph.toContMDiffMap)
        (g.comp (ContinuousLinearEquiv.neg ℝ : V ≃L[ℝ] V).toDiffeomorph.toContMDiffMap) =
      ((-liePoisson e).poissonBracket f g).comp
        (ContinuousLinearEquiv.neg ℝ : V ≃L[ℝ] V).toDiffeomorph.toContMDiffMap := by
  set N : C^∞⟮𝓘(ℝ, V), V; 𝓘(ℝ, V), V⟯ :=
    (ContinuousLinearEquiv.neg ℝ : V ≃L[ℝ] V).toDiffeomorph.toContMDiffMap
  -- The underlying function of `N` is `v ↦ -v` by definition.
  have hN (v : V) : N v = -v := rfl
  have h (u : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (v : V) : fderiv ℝ (u.comp N) v = -fderiv ℝ u (-v) := by
    rw [← fderiv_comp_neg, show ⇑(u.comp N) = fun w ↦ u (-w) from
      funext fun w ↦ by rw [ContMDiffMap.comp_apply, hN]]
  ext v
  rw [ContMDiffMap.comp_apply, hN, neg_poissonBracket, ContMDiffMap.coe_neg, Pi.neg_apply,
    liePoisson_poissonBracket_apply, liePoisson_poissonBracket_apply, h, h, map_neg, map_neg,
    neg_lie, lie_neg, neg_neg, map_neg, LinearMap.neg_apply, neg_neg]

end MultivectorField

end TauCeti
