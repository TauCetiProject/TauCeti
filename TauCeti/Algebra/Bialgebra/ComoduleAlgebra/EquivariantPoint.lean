/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct

/-!
# Equivariant points of a comodule algebra

Let `G = Spec H` act on `X = Spec A`, let `G' = Spec H'` be a second affine monoid scheme, and let
`π : G → G'` be a homomorphism. An `A`-point `x` of `G'` is a morphism `x : X → G'`. It is
**equivariant** when `x (p · g) = π(g)⁻¹ * x p * π(g)`, for the action of `G` on `G'` by
conjugation through `π`. The definition here uses no inverse: it says
`π(g) * x (p · g) = x p * π(g)`.

The main example is a space of `1`-cocycles `X = Z¹(W, Ĝ)` for a group `W` that acts on `Ĝ`
through a finite quotient `Q`. The group `G = Ĝ` acts on it by twisted conjugation, `G'` is a power
of `Ĝ ⋊ Q`, and `π` is the diagonal map. Each tuple of elements of `W` gives an equivariant point,
which sends a cocycle to the tuple of values of its homomorphism `W → Ĝ ⋊ Q`.

A representation `V` of `G'` gives the `G`-equivariant module `A ⊗[R] V` on `X`. This file proves
that an equivariant point acts on `A ⊗[R] V` by an endomorphism that respects the coaction of `H`.
So the equivariant points act on the bundle on `X / G` which `V` defines, and on its sections.

## Main definitions

* `TauCeti.ComoduleAlgebra.equivariantPoints π`: the submonoid of equivariant points.

## Main results

* `TauCeti.ComoduleAlgebra.mem_equivariantPoints_iff_forall`: the description on points.
* `TauCeti.ComoduleAlgebra.tensorCoact_endOfPoint`: an equivariant point acts on `A ⊗[R] V` by
  an endomorphism that respects the coaction.
* `TauCeti.ComoduleAlgebra.tensorCoact_endOfPoint_eq_tmul_one`: it preserves the coinvariants.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Chapter X, introduction](https://arxiv.org/abs/2102.13459)
-/

public section

open WithConv
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

open Comodule (coact tensorCoact endOfPoint)

universe v w

section Points

variable {R H' : Type*} {H : Type v} {A : Type w} [CommSemiring R] [CommSemiring H]
  [Bialgebra R H] [CommSemiring H'] [Bialgebra R H'] [CommSemiring A] [Algebra R A]
  [ComoduleAlgebra R H A]

/-- The **equivariant points**: the `A`-points `x` of `Spec H'` with
`π(g) * x (p · g) = x p * π(g)` for the universal pair of a point `p` of `Spec A` and a point `g` of
`Spec H`. Here `π : H' → H` is a morphism of bialgebras. -/
def equivariantPoints (π : H' →ₐc[R] H) : Submonoid (WithConv (H' →ₐ[R] A)) where
  carrier := {x | toConv (includeRight.comp (π : H' →ₐ[R] H)) *
      AlgHom.mapValue (coactAlgHom R H A) x =
    AlgHom.mapValue (includeLeft (R := R) (S := R) (A := A) (B := H)) x *
      toConv (includeRight.comp (π : H' →ₐ[R] H))}
  one_mem' := by simp only [Set.mem_ofPred_eq, map_one, mul_one, one_mul]
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_mul] at hx hy ⊢
    rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]

theorem mem_equivariantPoints {π : H' →ₐc[R] H} {x : WithConv (H' →ₐ[R] A)} :
    x ∈ equivariantPoints π ↔
      toConv (includeRight.comp (π : H' →ₐ[R] H)) * AlgHom.mapValue (coactAlgHom R H A) x =
        AlgHom.mapValue (includeLeft (R := R) (S := R) (A := A) (B := H)) x *
          toConv (includeRight.comp (π : H' →ₐ[R] H)) :=
  Iff.rfl

/-- An equivariant point satisfies `π(g) * x (p · g) = x p * π(g)` for all points `p` of `Spec A`
and `g` of `Spec H` with values in a commutative algebra. -/
theorem mul_comp_coactAlgHom_of_mem_equivariantPoints {S : Type*} [CommSemiring S] [Algebra R S]
    {π : H' →ₐc[R] H} {x : WithConv (H' →ₐ[R] A)} (hx : x ∈ equivariantPoints π)
    (p : A →ₐ[R] S) (g : H →ₐ[R] S) :
    toConv (g.comp (π : H' →ₐ[R] H)) *
        toConv (((Algebra.TensorProduct.lift p g fun _ _ ↦ .all _ _).comp
          (coactAlgHom R H A)).comp x.ofConv) =
      toConv (p.comp x.ofConv) * toConv (g.comp (π : H' →ₐ[R] H)) := by
  have h := congrArg (AlgHom.mapValue (Algebra.TensorProduct.lift p g fun _ _ ↦ .all _ _))
    (mem_equivariantPoints.1 hx)
  have hl : (Algebra.TensorProduct.lift p g fun _ _ ↦ .all _ _).comp includeLeft = p :=
    AlgHom.ext fun a ↦ by simp
  have hr : (Algebra.TensorProduct.lift p g fun _ _ ↦ .all _ _).comp includeRight = g :=
    AlgHom.ext fun a ↦ by simp
  simpa only [map_mul, AlgHom.mapValue_apply, ofConv_toConv, ← AlgHom.comp_assoc, hl, hr] using h

/-- **Equivariance on points.** A point `x` is equivariant exactly when
`π(g) * x (p · g) = x p * π(g)` for all points `p` of `Spec A` and `g` of `Spec H` with values in
the same commutative algebra. -/
theorem mem_equivariantPoints_iff_forall {π : H' →ₐc[R] H} {x : WithConv (H' →ₐ[R] A)} :
    x ∈ equivariantPoints π ↔
      ∀ (S : Type max v w) [CommSemiring S] [Algebra R S] (p : A →ₐ[R] S) (g : H →ₐ[R] S),
        toConv (g.comp (π : H' →ₐ[R] H)) *
            toConv (((Algebra.TensorProduct.lift p g fun _ _ ↦ .all _ _).comp
              (coactAlgHom R H A)).comp x.ofConv) =
          toConv (p.comp x.ofConv) * toConv (g.comp (π : H' →ₐ[R] H)) := by
  refine ⟨fun hx S _ _ p g ↦ mul_comp_coactAlgHom_of_mem_equivariantPoints hx p g, fun h ↦ ?_⟩
  have h := h (A ⊗[R] H) includeLeft includeRight
  rw [Algebra.TensorProduct.lift_includeLeft_includeRight, AlgHom.id_comp] at h
  rwa [mem_equivariantPoints, AlgHom.mapValue_apply, AlgHom.mapValue_apply]

end Points

section Action

variable {R H' H A V : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [CommSemiring H'] [Bialgebra R H'] [CommSemiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- The diagonal coaction on `A ⊗[R] V`, read in `(A ⊗[R] H) ⊗[R] V`: apply the coaction of `A`,
then act with the universal point of `Spec H`. -/
theorem rightComm_tensorCoact (z : A ⊗[R] V) :
    TensorProduct.rightComm R A V H (tensorCoact (R := R) (C := H) z) =
      endOfPoint V (includeRight : H →ₐ[R] A ⊗[R] H)
        ((coactAlgHom R H A).toLinearMap.rTensor V z) := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v =>
    rw [LinearMap.rTensor_tmul, Comodule.endOfPoint_tmul, Comodule.tensorCoact_tmul,
      AlgHom.toLinearMap_apply, coactAlgHom_apply]
    induction coact (R := R) (C := H) a with
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, add_smul, hx, hy]
    | tmul a h =>
      induction coact (R := R) (C := H) v with
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, smul_add, hx, hy]
      | tmul v h' => simp [TensorProduct.smul_tmul']

omit [ComoduleAlgebra R H A] [Comodule R H V] in
/-- Acting with a point on the first factor of `(A ⊗[R] V) ⊗[R] H` is acting with its image in
`A ⊗[R] H`. -/
private theorem rightComm_rTensor_endOfPoint [Comodule R H' V] (x : H' →ₐ[R] A)
    (t : (A ⊗[R] V) ⊗[R] H) :
    TensorProduct.rightComm R A V H (((endOfPoint V x).restrictScalars R).rTensor H t) =
      endOfPoint V ((includeLeft (S := R) (B := H)).comp x)
        (TensorProduct.rightComm R A V H t) := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z h =>
    induction z with
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul a v =>
      rw [LinearMap.rTensor_tmul, TensorProduct.rightComm_tmul, Comodule.endOfPoint_tmul,
        LinearMap.restrictScalars_apply, Comodule.endOfPoint_tmul]
      induction coact (R := R) (C := H') v with
      | add x y hx hy => simp only [map_add, smul_add, TensorProduct.add_tmul, hx, hy]
      | tmul v h' => simp [TensorProduct.smul_tmul']

/-- **An equivariant point respects the coaction of `A ⊗[R] V`.** Here `V` is a comodule over `H'`,
and `H` coacts on `V` through `π : H' → H`, which is the hypothesis `hV`. -/
theorem tensorCoact_endOfPoint [Comodule R H' V] {π : H' →ₐc[R] H}
    (hV : ∀ v : V, coact (R := R) (C := H) v =
      (π : H' →ₐ[R] H).toLinearMap.lTensor V (coact (R := R) (C := H') v))
    {x : WithConv (H' →ₐ[R] A)} (hx : x ∈ equivariantPoints π) (z : A ⊗[R] V) :
    tensorCoact (R := R) (C := H) (endOfPoint V x.ofConv z) =
      ((endOfPoint V x.ofConv).restrictScalars R).rTensor H (tensorCoact (R := R) (C := H) z) := by
  have hπ : endOfPoint V (includeRight : H →ₐ[R] A ⊗[R] H) =
      endOfPoint V (includeRight.comp (π : H' →ₐ[R] H)) := by
    simpa using Comodule.baseChange_comp_endOfPoint_of_coact (LinearMap.id (R := R) (M := V))
      (π : H' →ₐ[R] H) (fun v ↦ by simpa using hV v) (includeRight : H →ₐ[R] A ⊗[R] H)
  have h := congrArg (fun y ↦ endOfPoint V y.ofConv) (mem_equivariantPoints.1 hx)
  simp only [Comodule.endOfPoint_convMul, AlgHom.mapValue_apply] at h
  apply (TensorProduct.rightComm R A V H).injective
  rw [rightComm_rTensor_endOfPoint, rightComm_tensorCoact, rightComm_tensorCoact, hπ]
  have hn := LinearMap.congr_fun (Comodule.rTensor_comp_endOfPoint (V := V) (coactAlgHom R H A)
    x.ofConv) z
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at hn
  rw [hn]
  exact LinearMap.congr_fun h _

/-- An equivariant point preserves the coinvariants of `A ⊗[R] V`, that is, the sections of the
bundle on the quotient. -/
theorem tensorCoact_endOfPoint_eq_tmul_one [Comodule R H' V] {π : H' →ₐc[R] H}
    (hV : ∀ v : V, coact (R := R) (C := H) v =
      (π : H' →ₐ[R] H).toLinearMap.lTensor V (coact (R := R) (C := H') v))
    {x : WithConv (H' →ₐ[R] A)} (hx : x ∈ equivariantPoints π) {z : A ⊗[R] V}
    (hz : tensorCoact (R := R) (C := H) z = z ⊗ₜ[R] 1) :
    tensorCoact (R := R) (C := H) (endOfPoint V x.ofConv z) =
      endOfPoint V x.ofConv z ⊗ₜ[R] 1 := by
  rw [tensorCoact_endOfPoint hV hx, hz, LinearMap.rTensor_tmul, LinearMap.restrictScalars_apply]

end Action

end TauCeti.ComoduleAlgebra
