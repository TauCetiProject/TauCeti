/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
public import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.Algebra.Coalgebra.Convolution
import Mathlib.Algebra.Ring.Ext

/-!
# Comodules from natural actions on points

Let `H` be a commutative bialgebra over a commutative semiring `R` and `V` an `R`-module. A
comodule structure on `V` makes each point `g : H →ₐ[R] A` act on the scalar extension
`A ⊗[R] V` by the `A`-linear map `TauCeti.Comodule.endOfPoint V g`; these actions are
multiplicative in `g` and natural in the commutative value semiring `A`. This file proves the
converse, which is the Yoneda lemma for representations: a family of `A`-linear actions of the
convolution monoids `WithConv (H →ₐ[R] A)` on `A ⊗[R] V`, multiplicative and natural in `A`, is
`endOfPoint` for exactly one comodule structure on `V` (`TauCeti.Comodule.ofNaturality`,
`TauCeti.Comodule.endOfPoint_ofNaturality` and `TauCeti.Comodule.eq_ofNaturality`).

The coaction sends `v` to the action of the universal point `AlgHom.id R H` on `1 ⊗ v`, read in
`V ⊗[R] H`. Naturality along a point `g : H →ₐ[R] A` computes the action of `g` from this
universal value. The counit law is the action of the identity point, and coassociativity is
multiplicativity at the two inclusions `H → H ⊗[R] H`, whose convolution product is the
comultiplication.

Thus a linear action of an affine group on a vector group, given on points, is a representation.
For a finite projective module `M`, the points of the vector group `Spec (Sym M)` are the linear
maps `M →ₗ[R] A`, which are the scalar extensions of the dual module of `M`; a natural family of
linear actions on them is a comodule structure on the dual module
(`TauCeti.Comodule.dualOfNaturality`).
This is how a torus acting by conjugation on the centre of the unipotent radical of a group gives
a comodule over its coordinate ring.

## Main declarations

* `TauCeti.Comodule.ofNaturality`: the comodule structure defined by a natural multiplicative
  family of linear actions on points.
* `TauCeti.Comodule.endOfPoint_ofNaturality`: its points act by the given family.
* `TauCeti.Comodule.eq_ofNaturality`: it is the only comodule structure whose points act by the
  given family.
* `TauCeti.Comodule.dualOfNaturality`: the comodule structure on the dual module of `M` defined by a
  natural family of linear actions on the linear maps `M →ₗ[R] A`, with points acting by the given
  family (`TauCeti.Comodule.baseChangeLinearMapEquiv_endOfPoint_dualOfNaturality`).
* `TauCeti.Comodule.eq_dualOfNaturality`: it is the only comodule structure on the dual module whose
  points act by the given family.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part I, 2.8.
* J. S. Milne, *Algebraic Groups* (2017), §4.a.
-/

public section

open scoped TensorProduct
open WithConv

namespace TauCeti.Comodule

universe u v w

variable {R : Type u} [CommSemiring R] {H : Type v} [CommSemiring H] [Bialgebra R H]
  {V : Type w} [AddCommMonoid V] [Module R V]

section Naturality

variable (ρ : ∀ (A : Type v) [CommSemiring A] [Algebra R A],
    WithConv (H →ₐ[R] A) →* Module.End A (A ⊗[R] V))

/-- The coaction defined by a family of actions on points: `v` is sent to the action of the
universal point on `1 ⊗ v`, read in `V ⊗[R] H`. -/
private noncomputable def coactOfNaturality : V →ₗ[R] V ⊗[R] H :=
  (TensorProduct.comm R H V).toLinearMap ∘ₗ
    (ρ H (toConv (AlgHom.id R H))).restrictScalars R ∘ₗ TensorProduct.mk R H V 1

private theorem coactOfNaturality_apply (v : V) :
    coactOfNaturality ρ v =
      TensorProduct.comm R H V (ρ H (toConv (AlgHom.id R H)) (1 ⊗ₜ[R] v)) :=
  rfl

variable {ρ} (hρ : ∀ (A B : Type v) [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B]
    (φ : A →ₐ[R] B) (g : WithConv (H →ₐ[R] A)) (x : A ⊗[R] V),
    LinearMap.rTensor V φ.toLinearMap (ρ A g x) =
      ρ B (AlgHom.mapValue φ g) (LinearMap.rTensor V φ.toLinearMap x))

include hρ in
/-- Naturality computes the action of every point from the action of the universal point. -/
private theorem apply_one_tmul_eq_rTensor {A : Type v} [CommSemiring A] [Algebra R A]
    (g : WithConv (H →ₐ[R] A)) (v : V) :
    ρ A g (1 ⊗ₜ[R] v) =
      LinearMap.rTensor V g.ofConv.toLinearMap (ρ H (toConv (AlgHom.id R H)) (1 ⊗ₜ[R] v)) := by
  rw [hρ H A g.ofConv, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one,
    AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]

include hρ in
/-- The action of a point on a pure tensor, computed from the universal point. -/
private theorem apply_tmul_eq {A : Type v} [CommSemiring A] [Algebra R A]
    (g : WithConv (H →ₐ[R] A)) (a : A) (v : V) :
    ρ A g (a ⊗ₜ[R] v) =
      a • LinearMap.rTensor V g.ofConv.toLinearMap
        (ρ H (toConv (AlgHom.id R H)) (1 ⊗ₜ[R] v)) := by
  rw [← apply_one_tmul_eq_rTensor hρ, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

include hρ in
private theorem counit_coactOfNaturality :
    Coalgebra.counit.lTensor V ∘ₗ coactOfNaturality ρ = (TensorProduct.mk R V R).flip 1 := by
  ext v
  have h := apply_one_tmul_eq_rTensor hρ (1 : WithConv (H →ₐ[R] H)) v
  rw [map_one, one_apply_eq_self] at h
  have h := congrArg (LinearMap.rTensor V (Coalgebra.counit : H →ₗ[R] R)) h
  have hc : (Coalgebra.counit : H →ₗ[R] R) ∘ₗ
      (1 : WithConv (H →ₐ[R] H)).ofConv.toLinearMap = Coalgebra.counit := by
    ext x
    simp [AlgHom.convOne_def]
  simp only [LinearMap.rTensor_tmul, Bialgebra.counit_one,
    ← LinearMap.rTensor_comp_apply, hc] at h
  simp only [LinearMap.coe_comp, Function.comp_apply, coactOfNaturality_apply,
    LinearMap.lTensor_comm, ← h, TensorProduct.comm_tmul, LinearMap.flip_apply,
    TensorProduct.mk_apply]

/-- Reassociating a pure tensor against `1 ⊗ h`: the shape of the left side of coassociativity. -/
private theorem comm_assoc_comm_tmul (y : H ⊗[R] V) (h : H) :
    TensorProduct.comm R V (H ⊗[R] H)
        (TensorProduct.assoc R V H H (TensorProduct.comm R H V y ⊗ₜ[R] h)) =
      ((1 : H) ⊗ₜ[R] h) •
        LinearMap.rTensor V (Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H).toLinearMap
          y := by
  induction y using TensorProduct.inductionOn with
  | tmul h' w =>
    simp [TensorProduct.smul_tmul', Algebra.TensorProduct.tmul_mul_tmul]
  | add y y' hy hy' =>
    rw [map_add, TensorProduct.add_tmul, map_add, map_add, hy, hy', map_add, smul_add]

include hρ in
private theorem coassoc_coactOfNaturality :
    TensorProduct.assoc R V H H ∘ₗ (coactOfNaturality ρ).rTensor H ∘ₗ coactOfNaturality ρ =
      Coalgebra.comul.lTensor V ∘ₗ coactOfNaturality ρ := by
  -- Both sides are compared after swapping the factor `V` to the right.
  ext v
  refine (TensorProduct.comm R V (H ⊗[R] H)).injective ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap]
  -- The right side is the action of the comultiplication, the product of the two inclusions.
  have hright : TensorProduct.comm R V (H ⊗[R] H)
      (Coalgebra.comul.lTensor V (coactOfNaturality ρ v)) =
      ρ (H ⊗[R] H) (toConv Algebra.TensorProduct.includeLeft)
        (LinearMap.rTensor V
          (Algebra.TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H).toLinearMap
          (ρ H (toConv (AlgHom.id R H)) (1 ⊗ₜ[R] v))) := by
    rw [coactOfNaturality_apply, LinearMap.lTensor_comm, TensorProduct.comm_comm,
      ← Bialgebra.toLinearMap_comulAlgHom,
      ← apply_one_tmul_eq_rTensor hρ (toConv (Bialgebra.comulAlgHom R H)) v,
      Bialgebra.comulPoint_eq_include_mul, map_mul, mul_apply_eq_comp,
      apply_one_tmul_eq_rTensor hρ
        (toConv (Algebra.TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H)), ofConv_toConv]
  -- The left side is computed on pure tensors of the universal value.
  have hleft (x : H ⊗[R] V) :
      TensorProduct.comm R V (H ⊗[R] H) (TensorProduct.assoc R V H H
        ((coactOfNaturality ρ).rTensor H (TensorProduct.comm R H V x))) =
      ρ (H ⊗[R] H) (toConv Algebra.TensorProduct.includeLeft)
        (LinearMap.rTensor V
          (Algebra.TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H).toLinearMap x) := by
    induction x using TensorProduct.inductionOn with
    | tmul h w =>
      rw [TensorProduct.comm_tmul, LinearMap.rTensor_tmul, coactOfNaturality_apply,
        comm_assoc_comm_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        Algebra.TensorProduct.includeRight_apply,
        apply_tmul_eq hρ (toConv (Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H)),
        ofConv_toConv]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [hright, ← hleft, coactOfNaturality_apply]

/-- **The comodule structure defined by a natural action on points.** A family `ρ` of
`A`-linear actions of the convolution monoids `WithConv (H →ₐ[R] A)` on the scalar extensions
`A ⊗[R] V`, natural in the commutative value semiring `A` (`hρ`), defines a comodule structure
on `V`:
the coaction of `v` is the action of the universal point `AlgHom.id R H` on `1 ⊗ v`. Its points
act by `ρ` (`TauCeti.Comodule.endOfPoint_ofNaturality`), and it is the only comodule structure
with this property (`TauCeti.Comodule.eq_ofNaturality`). -/
@[instance_reducible]
noncomputable def ofNaturality : Comodule R H V where
  coact := coactOfNaturality ρ
  coassoc := coassoc_coactOfNaturality hρ
  lTensor_counit_comp_coact := counit_coactOfNaturality hρ

/-- The coaction of `TauCeti.Comodule.ofNaturality` sends `v` to the action of the universal
point on `1 ⊗ v`, read in `V ⊗[R] H`. -/
theorem coact_ofNaturality_apply (v : V) :
    letI := ofNaturality hρ
    coact (R := R) (C := H) v =
      TensorProduct.comm R H V (ρ H (toConv (AlgHom.id R H)) (1 ⊗ₜ[R] v)) :=
  (rfl)

/-- **The points of the comodule `TauCeti.Comodule.ofNaturality` act by the given family.** -/
theorem endOfPoint_ofNaturality (A : Type v) [CommSemiring A] [Algebra R A]
    (g : WithConv (H →ₐ[R] A)) :
    letI := ofNaturality hρ
    endOfPoint V g.ofConv = ρ A g := by
  refine TensorProduct.AlgebraTensorModule.ext fun a v ↦ ?_
  rw [endOfPoint_tmul, apply_tmul_eq hρ, ← pointCochain_apply, coact_ofNaturality_apply,
    pointCochain_comm]

/-- **Uniqueness of the comodule structure with given point actions.** A comodule structure on
`V` whose points act by a natural family `ρ` is `TauCeti.Comodule.ofNaturality`. -/
theorem eq_ofNaturality [c : Comodule R H V]
    (hc : ∀ (A : Type v) [CommSemiring A] [Algebra R A] (g : WithConv (H →ₐ[R] A)),
      endOfPoint V g.ofConv = ρ A g) :
    c = ofNaturality hρ := by
  refine Comodule.ext (LinearMap.ext fun v ↦ ?_)
  have h := congrArg (fun f ↦ TensorProduct.comm R H V (f (1 ⊗ₜ[R] v)))
    (hc H (toConv (AlgHom.id R H)))
  simp only [endOfPoint_tmul, one_smul, AlgHom.toLinearMap_id, LinearMap.lTensor_id,
    LinearMap.id_apply, TensorProduct.comm_comm] at h
  exact h.trans (coact_ofNaturality_apply hρ v).symm

end Naturality

section Dual

variable {R : Type u} [CommRing R] {H : Type v} [CommSemiring H] [Bialgebra R H]
  {M : Type w} [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
  (ρ : ∀ (A : Type v) [CommRing A] [Algebra R A],
    WithConv (H →ₐ[R] A) →* Module.End A (M →ₗ[R] A))

/-- The action on the linear maps `M →ₗ[R] A`, read on `A ⊗[R] Module.Dual R M`. -/
private noncomputable def dualAction (A : Type v) [CommSemiring A] [Algebra R A] :
    WithConv (H →ₐ[R] A) →* Module.End A (A ⊗[R] Module.Dual R M) :=
  let : CommRing A := (algebraMap R A).commSemiringToCommRing
  { toFun g := Module.Dual.baseChangeLinearMapEquiv.symm.toLinearMap ∘ₗ ρ A g ∘ₗ
      Module.Dual.baseChangeLinearMapEquiv.toLinearMap
    map_one' := LinearMap.ext fun x ↦ by simp
    map_mul' g h := LinearMap.ext fun x ↦ by simp }

private theorem baseChangeLinearMapEquiv_dualAction (A : Type v) [CommRing A] [Algebra R A]
    (g : WithConv (H →ₐ[R] A)) (x : A ⊗[R] Module.Dual R M) :
    Module.Dual.baseChangeLinearMapEquiv (dualAction ρ A g x) =
      ρ A g (Module.Dual.baseChangeLinearMapEquiv x) := by
  -- `dualAction` takes a commutative semiring `A` and rebuilds its ring structure from the
  -- `R`-algebra structure. Its negation is not definitionally that of the given `CommRing A`, but
  -- the two ring structures have the same addition and multiplication, so they are equal. This
  -- equality is the only goal that `congr!` leaves.
  simp only [dualAction, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  congr! 3
  exact CommRing.ext rfl rfl

variable {ρ} (hρ : ∀ (A B : Type v) [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B) (g : WithConv (H →ₐ[R] A)) (f : M →ₗ[R] A),
    φ.toLinearMap ∘ₗ ρ A g f = ρ B (AlgHom.mapValue φ g) (φ.toLinearMap ∘ₗ f))

include hρ in
private theorem rTensor_dualAction (A B : Type v) [CommSemiring A] [Algebra R A] [CommSemiring B]
    [Algebra R B] (φ : A →ₐ[R] B) (g : WithConv (H →ₐ[R] A)) (x : A ⊗[R] Module.Dual R M) :
    LinearMap.rTensor _ φ.toLinearMap (dualAction ρ A g x) =
      dualAction ρ B (AlgHom.mapValue φ g) (LinearMap.rTensor _ φ.toLinearMap x) := by
  let : CommRing A := (algebraMap R A).commSemiringToCommRing
  let : CommRing B := (algebraMap R B).commSemiringToCommRing
  refine (Module.Dual.baseChangeLinearMapEquiv).injective ?_
  rw [baseChangeLinearMapEquiv_dualAction, AlgHom.baseChangeLinearMapEquiv_rTensor,
    AlgHom.baseChangeLinearMapEquiv_rTensor, baseChangeLinearMapEquiv_dualAction, hρ]

/-- **The representation defined by a natural linear action on a vector group.** Let `M` be a
finite projective module. A family `ρ` of `A`-linear actions of the convolution monoids
`WithConv (H →ₐ[R] A)` on the modules `M →ₗ[R] A`, the points of the vector group `Spec (Sym M)`,
natural in the commutative value algebra `A` (`hρ`), defines a comodule structure on the dual
module of `M`. Its points act by `ρ`
(`TauCeti.Comodule.baseChangeLinearMapEquiv_endOfPoint_dualOfNaturality`). -/
@[instance_reducible]
noncomputable def dualOfNaturality : Comodule R H (Module.Dual R M) :=
  ofNaturality (rTensor_dualAction hρ)

/-- **The points of the comodule `TauCeti.Comodule.dualOfNaturality` act by the given family**,
under the identification of `A ⊗[R] Module.Dual R M` with `M →ₗ[R] A`. -/
theorem baseChangeLinearMapEquiv_endOfPoint_dualOfNaturality (A : Type v) [CommRing A]
    [Algebra R A] (g : WithConv (H →ₐ[R] A)) (x : A ⊗[R] Module.Dual R M) :
    letI := dualOfNaturality hρ
    Module.Dual.baseChangeLinearMapEquiv (endOfPoint (Module.Dual R M) g.ofConv x) =
      ρ A g (Module.Dual.baseChangeLinearMapEquiv x) := by
  rw [dualOfNaturality, endOfPoint_ofNaturality, baseChangeLinearMapEquiv_dualAction]

/-- **Uniqueness of the comodule structure on the dual module with given point actions.** A
comodule structure on the dual module of `M` whose points act by a natural family `ρ`, under the
identification of `A ⊗[R] Module.Dual R M` with `M →ₗ[R] A`, is
`TauCeti.Comodule.dualOfNaturality`. -/
theorem eq_dualOfNaturality [c : Comodule R H (Module.Dual R M)]
    (hc : ∀ (A : Type v) [CommRing A] [Algebra R A] (g : WithConv (H →ₐ[R] A))
      (x : A ⊗[R] Module.Dual R M),
      Module.Dual.baseChangeLinearMapEquiv (endOfPoint (Module.Dual R M) g.ofConv x) =
        ρ A g (Module.Dual.baseChangeLinearMapEquiv x)) :
    c = dualOfNaturality hρ := by
  refine eq_ofNaturality _ fun A _ _ g ↦ LinearMap.ext fun x ↦ ?_
  let : CommRing A := (algebraMap R A).commSemiringToCommRing
  exact Module.Dual.baseChangeLinearMapEquiv.injective
    ((hc A g x).trans (baseChangeLinearMapEquiv_dualAction ρ A g x).symm)

end Dual

end TauCeti.Comodule
