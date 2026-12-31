/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation
import TauCeti.LinearAlgebra.Eigenspace.Transport

/-!
# The differentiated action is equivariant for the adjoint representation

Let `G = Spec H` be an affine group scheme over a commutative ring `R` whose augmentation
cotangent space is finite projective, so that its Lie algebra `𝔤` is the dual of the cotangent
space with the adjoint comodule, and let `V` be a representation of `G`. The differentiated
action `𝔤 × V → V` satisfies `g · (X · v) = (Ad(g) X) · (g · v)` for every point `g` of `G`:
it is a morphism of representations `𝔤 ⊗ V → V`, where `𝔤 ⊗ V` carries the diagonal action.
This file proves the statement in coordinates, as a morphism of comodules
(`TauCeti.Comodule.differentialHom`).

For a base-valued point `g`, the same equivariance holds with no finiteness of the cotangent space:
`ρ(g) dρ(d) ρ(g)⁻¹ = dρ(Ad(g) d)`, where `Ad(g) d` is the convolution conjugate `g ⋆ d ⋆ g⁻¹`
(`TauCeti.Comodule.basePointsRepresentation_mul_differential_mul`), or equivalently
`ρ(g) dρ(d) = dρ(Ad(g) d) ρ(g)`
(`TauCeti.Comodule.basePointsRepresentation_mul_differential`). Both sides are read in the
convolution algebra of linear maps `H → R`, which acts on `V`.

The coordinate form of the adjoint coaction that the proof uses is the conjugation formula
`Derivation.matrixCoefficient_eval_adjointComodule`: evaluating the adjoint coaction of `x`
at `f ∈ H` gives `∑ f₁ x(f₂) S(f₃)`, the convolution `id ⋆ x ⋆ S` evaluated at `f`.

A morphism of comodules preserves the weight spaces of a diagonalizable subgroup, so the
equivariance is what makes the Lie algebra act on weight spaces by shifting the weights by the
roots.

## Main declarations

* `TauCeti.Comodule.basePointsRepresentation_mul_differential_mul`: conjugating the differentiated
  action by a base-valued point is the adjoint action.
* `TauCeti.Comodule.basePointsRepresentation_mul_differential`: the same relation without inverses.
* `TauCeti.Comodule.finrank_eigenspace_differential_adjointRepresentation`: the eigenspaces of `d`
  and `Ad(g) d` have the same rank.
* `Derivation.matrixCoefficient_eval_adjointComodule`: the adjoint coaction as convolution
  conjugation by the universal point.
* `TauCeti.Comodule.differentialHom`: the differentiated action as a morphism of comodules
  `𝔤 ⊗ V → V`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 10.
* J. C. Jantzen, *Representations of Algebraic Groups*, Part I, Chapter 7.
-/

public section

open TensorProduct WithConv

namespace Derivation

open TauCeti

universe u v

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

attribute [local instance] adjointComodule

/-- **The adjoint coaction in coordinates.** Evaluating the adjoint coaction of `x` in the
cotangent dual at `f ∈ H` gives `∑ f₁ x(f₂) S(f₃)`: the adjoint action of the universal point
is convolution conjugation. -/
theorem matrixCoefficient_eval_adjointComodule
    (x : Module.Dual R (Bialgebra.CotangentSpace R H)) (f : H) :
    Comodule.matrixCoefficient (C := H)
        (Module.Dual.eval R (Bialgebra.CotangentSpace R H) (Bialgebra.cotangentMap R H f)) x =
      (toConv (LinearMap.id : H →ₗ[R] H) *
          toConv (Algebra.linearMap R H ∘ₗ x ∘ₗ Bialgebra.cotangentMap R H) *
          toConv (HopfAlgebra.antipode R : H →ₗ[R] H)).ofConv f := by
  let A := CommAlgCat.of R H
  let g : HopfAlgebra.points (H := H) A := toConv (AlgHom.id R H)
  let e := (Bialgebra.CounitAlgebra.algEquivSelf R H A).toAlgHom
  have h := congrArg (fun d ↦ e (d f))
    (tangentScalarExtensionEquiv_adjointComodule_endOfPoint A g (1 ⊗ₜ[R] x))
  -- The left side is the matrix coefficient, read off the flipped coaction.
  have hl : e (tangentScalarExtensionEquiv (R := R) (A := H) (B := A)
      (Comodule.endOfPoint (Module.Dual R (Bialgebra.CotangentSpace R H)) g.ofConv
        (1 ⊗ₜ[R] x)) f) =
      Comodule.matrixCoefficient (C := H)
        (Module.Dual.eval R (Bialgebra.CotangentSpace R H) (Bialgebra.cotangentMap R H f)) x := by
    rw [Comodule.endOfPoint_tmul, one_smul, Comodule.matrixCoefficient_def]
    induction Comodule.coact (R := R) (C := H) (M := Module.Dual R (Bialgebra.CotangentSpace R H))
      x using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, add_apply, ha, hb]
    | tmul y h =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.comm_tmul, TensorProduct.map_tmul,
        TensorProduct.lid_tmul, tangentScalarExtensionEquiv_tmul_apply, Module.Dual.eval_apply,
        LinearMap.id_apply, Algebra.smul_def]
      exact (Bialgebra.CounitAlgebra.algEquivSelf_apply R H A _).trans (mul_comm _ _)
  rw [hl] at h
  rw [h, adDerivation_apply]
  -- Push the identification of the counit coefficients with `H` through both convolutions.
  have hg : e.toLinearMap ∘ₗ (pointInCounitAlgebra A g).ofConv.toLinearMap = LinearMap.id := by
    ext a
    exact (Bialgebra.CounitAlgebra.algEquivSelf_apply R H A _).trans
      (pointInCounitAlgebra_apply A g a)
  have hd : e.toLinearMap ∘ₗ (tangentScalarExtensionEquiv (R := R) (A := H) (B := A)
      (1 ⊗ₜ[R] x) : H →ₗ[R] Bialgebra.CounitAlgebra R H A) =
      Algebra.linearMap R H ∘ₗ x ∘ₗ Bialgebra.cotangentMap R H := by
    ext a
    simp only [LinearMap.coe_comp, Function.comp_apply, Derivation.coeFn_coe,
      tangentScalarExtensionEquiv_tmul_apply, one_mul, Algebra.linearMap_apply]
    exact Bialgebra.CounitAlgebra.algEquivSelf_apply R H A _
  have hS : e.toLinearMap ∘ₗ (pointInCounitAlgebra A g)⁻¹.ofConv.toLinearMap =
      HopfAlgebra.antipode R := by
    ext a
    exact (Bialgebra.CounitAlgebra.algEquivSelf_apply R H A _).trans
      (WithConv.algHom_inv_apply _ a |>.trans (pointInCounitAlgebra_apply A g _))
  rw [← AlgHom.toLinearMap_apply, ← LinearMap.comp_apply, LinearMap.algHom_comp_convMul_distrib,
    LinearMap.algHom_comp_convMul_distrib, toConv_ofConv, hg, hd, hS]

end Derivation

namespace TauCeti.Comodule

universe u v w

section BasePoints

variable {R H M : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [AddCommGroup M] [Module R M] [Comodule R H M]

/-- **Conjugation by a point is the adjoint action**: `ρ(g) dρ(d) ρ(g)⁻¹ = dρ(Ad(g) d)`. -/
theorem basePointsRepresentation_mul_differential_mul (g : WithConv (H →ₐ[R] R))
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) :
    basePointsRepresentation (H := H) M g * differential (R := R) (H := H) (M := M) d *
        basePointsRepresentation (H := H) M g⁻¹ =
      differential (R := R) (H := H) (M := M)
        (Derivation.adDerivation R ((Bialgebra.CounitAlgebra.pointsMulEquiv R H R).symm g) d) := by
  rw [differential_eq_convolutionAction, differential_eq_convolutionAction,
    Derivation.toConv_algEquivSelf_comp_adDerivation, map_mul, map_mul,
    basePointsRepresentation_eq_convolutionAction, basePointsRepresentation_eq_convolutionAction]

/-- **A point intertwines the differentiated action with its adjoint twist**:
`ρ(g) dρ(d) = dρ(Ad(g) d) ρ(g)`. -/
theorem basePointsRepresentation_mul_differential (g : WithConv (H →ₐ[R] R))
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) :
    basePointsRepresentation (H := H) M g * differential (R := R) (H := H) (M := M) d =
      differential (R := R) (H := H) (M := M)
          (Derivation.adDerivation R ((Bialgebra.CounitAlgebra.pointsMulEquiv R H R).symm g) d) *
        basePointsRepresentation (H := H) M g := by
  rw [← basePointsRepresentation_mul_differential_mul,
    mul_assoc _ _ (basePointsRepresentation M g), ← map_mul, inv_mul_cancel, map_one, mul_one]

/-- The elements `d` and `Ad(g) d` of the Lie algebra have eigenspaces of the same rank on every
representation. -/
@[simp]
theorem finrank_eigenspace_differential_adjointRepresentation (g : WithConv (H →ₐ[R] R))
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) (a : R) :
    Module.finrank R ((differential (R := R) (H := H) (M := M)
        (Derivation.adjointRepresentation R H R g d)).eigenspace a) =
      Module.finrank R ((differential (R := R) (H := H) (M := M) d).eigenspace a) := by
  let e := LinearEquiv.ofBijective _
    (Representation.apply_bijective (basePointsRepresentation (R := R) (H := H) M) g)
  have he (m : M) : e (differential (R := R) (H := H) (M := M) d m) =
      differential (R := R) (H := H) (M := M)
        (Derivation.adjointRepresentation R H R g d) (e m) := by
    rw [← Derivation.adDerivation_pointsMulEquiv_symm]
    simpa only [e, LinearEquiv.ofBijective_apply, mul_apply_eq_comp] using
      LinearMap.congr_fun (basePointsRepresentation_mul_differential g d) m
  rw [eigenspace_eq_comap_of_intertwine he]
  exact (e.ofSubmodule' _).finrank_eq.symm

end BasePoints

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
variable [Module.Projective R (Bialgebra.CotangentSpace R H)]
variable {V : Type w} [AddCommGroup V] [Module R V] [Comodule R H V]

attribute [local instance] Derivation.adjointComodule tensor
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The differentiated action as a bilinear map `𝔤 × V → V`, the Lie algebra being the
cotangent dual. -/
private noncomputable def differentialBilinear :
    Module.Dual R (Bialgebra.CotangentSpace R H) →ₗ[R] V →ₗ[R] V :=
  (differential (R := R) (H := H) (M := V)).toLinearMap ∘ₗ
    (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap

omit [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] in
/-- The action of `y` is contraction of the coaction against `y ∘ cotangentMap`. -/
private theorem differentialBilinear_apply (y : Module.Dual R (Bialgebra.CotangentSpace R H))
    (m : V) :
    differentialBilinear y m =
      coactComponent (R := R) (C := H) (y ∘ₗ Bialgebra.cotangentMap R H) m := by
  rw [differentialBilinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LieHom.coe_toLinearMap, differential_apply, coactComponent_apply]
  congr 1
  ext a
  simp

/-- The pairing `y ⊗ h ↦ (f ↦ y(f) h)` of the cotangent dual and `H`, through which the adjoint
coaction is read off in coordinates: the dual tensor contraction precomposed with the cotangent
map. -/
private noncomputable def coactEval :
    Module.Dual R (Bialgebra.CotangentSpace R H) ⊗[R] H →ₗ[R] H →ₗ[R] H :=
  LinearMap.lcomp R H (Bialgebra.cotangentMap R H) ∘ₗ
    dualTensorHom R (Bialgebra.CotangentSpace R H) H

/-- The adjoint coaction, paired with `H`, is convolution conjugation by the universal point. -/
private theorem coactEval_coact (x : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    coactEval (coact (R := R) (C := H) x) =
      (toConv (LinearMap.id : H →ₗ[R] H) *
          toConv (Algebra.linearMap R H ∘ₗ x ∘ₗ Bialgebra.cotangentMap R H) *
          toConv (HopfAlgebra.antipode R : H →ₗ[R] H)).ofConv := by
  ext f
  rw [← Derivation.matrixCoefficient_eval_adjointComodule, matrixCoefficient_def]
  induction coact (R := R) (C := H) (M := Module.Dual R (Bialgebra.CotangentSpace R H)) x
    using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul y h => simp [coactEval, dualTensorHom_apply]

omit [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] in
/-- Pairing `c` in the cotangent dual tensor `H` with the coaction of `v` through the
differentiated action is the coaction followed by the convolution of `coactEval c` with the
identity. On `y ⊗ h` both sides contract the coaction on the left against `y ∘ cotangentMap`
and multiply by `h`. -/
private theorem map_differentialBilinear_tensorCombine
    (c : Module.Dual R (Bialgebra.CotangentSpace R H) ⊗[R] H) (v : V) :
    TensorProduct.map (TensorProduct.lift differentialBilinear) LinearMap.id
        (tensorCombine (c ⊗ₜ[R] coact (R := R) (C := H) v)) =
      (toConv (coactEval c) * toConv (LinearMap.id : H →ₗ[R] H)).ofConv.lTensor V
        (coact (R := R) (C := H) v) := by
  induction c using TensorProduct.inductionOn with
  | add a b ha hb => simp only [add_tmul, map_add, ha, hb, toConv_add, add_mul, ofConv_add,
      LinearMap.lTensor_add, LinearMap.add_apply]
  | tmul y h =>
    let ξ : H →ₗ[R] R := y ∘ₗ Bialgebra.cotangentMap R H
    have hconv : (toConv (coactEval (y ⊗ₜ[R] h)) * toConv (LinearMap.id : H →ₗ[R] H)).ofConv =
        LinearMap.mulLeft R h ∘ₗ
          (TensorProduct.lid R H ∘ₗ ξ.rTensor H ∘ₗ Coalgebra.comul) := by
      ext f
      simp only [LinearMap.convMul_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearMap.mulLeft_apply]
      induction (Coalgebra.comul (R := R) f : H ⊗[R] H) using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, mul_add, ha, hb]
      | tmul a b => simp [coactEval, dualTensorHom_apply, ξ]
    rw [hconv, LinearMap.lTensor_comp_apply, ← rTensor_coactComponent_coact]
    induction coact (R := R) (C := H) v using TensorProduct.inductionOn with
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul m c => simp [tensorCombine_tmul_tmul, differentialBilinear_apply, ξ]

/-- **The differentiated action is a morphism of comodules** `𝔤 ⊗ V → V`, where the Lie algebra
`𝔤`, the cotangent dual, carries the adjoint comodule and `𝔤 ⊗ V` the diagonal one: it sends
`x ⊗ v` to the action of the tangent vector `x` on `v`. In terms of points,
`g · (X · v) = (Ad(g) X) · (g · v)`. -/
noncomputable def differentialHom :
    Hom R H (Module.Dual R (Bialgebra.CotangentSpace R H) ⊗[R] V) V where
  toLinearMap := TensorProduct.lift differentialBilinear
  map_coact := by
    refine TensorProduct.ext' fun x v ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, tensor_coact, tensorCoact_tmul]
    let ξ : H →ₗ[R] H := Algebra.linearMap R H ∘ₗ x ∘ₗ Bialgebra.cotangentMap R H
    -- The key step: the adjoint coaction of `x`, paired with `H`, is `id ⋆ ξ ⋆ S`, and
    -- convolving with the coaction of `v` (the trailing `⋆ id`) cancels the antipode,
    -- because `S ⋆ id = 1`.
    have hcancel : toConv (coactEval (coact (R := R) (C := H) x)) *
        toConv (LinearMap.id : H →ₗ[R] H) = toConv LinearMap.id * toConv ξ := by
      rw [coactEval_coact, toConv_ofConv, mul_assoc, LinearMap.antipode_mul_id, mul_one]
    -- Both sides are now the contraction of the coaction of `v` against `x ∘ cotangentMap`.
    rw [map_differentialBilinear_tensorCombine, hcancel, LinearMap.id_mul_algebraLinearMap_comp,
      TensorProduct.lift.tmul, differentialBilinear_apply, coact_coactComponent]

/-- The differentiated action, as a morphism of comodules, sends `x ⊗ v` to the action of the
tangent vector `x` on `v`. -/
@[simp]
theorem differentialHom_tmul (x : Module.Dual R (Bialgebra.CotangentSpace R H)) (v : V) :
    differentialHom (x ⊗ₜ[R] v) =
      differential (R := R) (H := H) (M := V)
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R) x) v := by
  simp [differentialHom, differentialBilinear]

end TauCeti.Comodule
