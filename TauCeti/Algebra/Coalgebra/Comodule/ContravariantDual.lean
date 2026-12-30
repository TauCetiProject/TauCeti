/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Evaluation
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Dual
public import TauCeti.Algebra.HopfAlgebra.Basic

/-!
# Contravariant duals of comodules

Let `G` be an affine group scheme with coordinate Hopf algebra `H` and let `τ` be an
anti-automorphism of `G`, for instance the transpose on `GLₙ`. The *contravariant dual* of a
representation `M` of `G` is the dual space `Hom(M, R)` with the action

```text
(g · φ)(m) = φ(τ(g) m).
```

Unlike the ordinary dual `(g · φ)(m) = φ(g⁻¹ m)`, it does not invert the group element, so when
`τ` fixes a torus pointwise it has the same weights as `M`.

The motivating case is a split reductive group over a field with a pinning, and `τ` the
associated Chevalley anti-involution, which fixes the split maximal torus pointwise and exchanges
the two opposite Borel subgroups; on `GLₙ` it is the transpose. For that particular `τ`, and for
finite-dimensional representations, contravariant duality exchanges the Weyl module and the
induced module of each dominant weight, and every simple module is self-dual (Jantzen, II.2.12
and II.2.13). These statements depend on that choice of `τ`: they are not proved in this file and
do not hold for an arbitrary anti-automorphism.

Writing `σ(g) = τ(g)⁻¹`, a group automorphism, the contravariant dual is the ordinary dual with
its action twisted by `σ`. In coordinates, `σ` is a Hopf algebra automorphism `θ` of `H`, and the
twist is corestriction along `θ`, which only uses that `θ` is a morphism of coalgebras. This file
therefore defines, for a finite projective right comodule `M` over an arbitrary Hopf algebra `H`
and an arbitrary coalgebra endomorphism `θ` of `H`, the comodule structure
`TauCeti.Comodule.contravariantDual M θ` on `Module.Dual R M` whose coaction is characterized by

```text
Σ φ₀(m) φ₁ = θ(S(c(φ, m))),
```

where `c(φ, m)` is the matrix coefficient and `S` the antipode. In the group setting above, the
coordinate map of `τ` is `θ ∘ S`. No commutativity of `H` is assumed, and for `θ` the identity
the construction is the ordinary dual. The group-theoretic readings given in the docstrings below
apply when the Hopf algebras are coordinate Hopf algebras of affine group schemes and the maps
between them are Hopf algebra morphisms; the statements themselves are algebraic.

## Main declarations

* `TauCeti.Comodule.contravariantDual`: the contravariant dual comodule structure, explicit and
  non-global.
* `TauCeti.Comodule.dualTensorHom_contravariantDual_coact_apply`: its characteristic equation.
* `TauCeti.Comodule.matrixCoefficient_contravariantDual_eval`: its matrix coefficients are the
  images under `θ ∘ S` of those of `M`.
* `TauCeti.Comodule.coefficientMatrix_contravariantDual_dualBasis`: in a dual basis, its
  coefficient matrix is the transpose of the entrywise image under `θ ∘ S`.
* `TauCeti.Comodule.corestrict_contravariantDual`: contravariant duality commutes with
  corestriction along a coalgebra morphism `f` with `f ∘ θ ∘ S = θ' ∘ S ∘ f`. For coordinate Hopf
  algebras and Hopf algebra morphisms, this is restriction along a group homomorphism
  intertwining the anti-automorphisms.
* `TauCeti.Comodule.corestrict_dual`: the case of the ordinary dual and a bialgebra morphism,
  that is, restriction of representations along a group homomorphism commutes with duals.
* `TauCeti.Comodule.Hom.contravariantDualMap`: the transpose of a comodule morphism is a morphism
  of contravariant duals, so contravariant duality reverses arrows.
* `TauCeti.Comodule.map_eval_coact_contravariantDual`: when `θ' ∘ S ∘ θ ∘ S` is the identity,
  evaluation is colinear from `M` to the contravariant dual for `θ'` of the one for `θ`.
* `TauCeti.Comodule.contravariantDualEval`: when `θ ∘ S` is an involution, evaluation is a
  bijective comodule morphism from `M` to its double contravariant dual, and
  `TauCeti.Comodule.contravariantDualEval_naturality` is its naturality.
* `TauCeti.Comodule.Hom.contravariantDualFlip`: when `θ ∘ S` is an involution, a morphism from
  `M` to the contravariant dual of `N`, that is, a pairing of `M` with `N`, has a transpose from
  `N` to the contravariant dual of `M`.
* `TauCeti.Comodule.dualEvalOfInvolutive`: if the antipode is an involution, evaluation is a
  comodule morphism from `M` to its double dual, for the dual comodule structures.
* `TauCeti.Comodule.dualEval`: over a commutative Hopf algebra, evaluation is a comodule morphism
  from `M` to its double dual, for the dual comodule structures.
* `TauCeti.Comodule.baseChangeEvaluation_contravariantDual_endOfPoint`: for a bialgebra
  endomorphism `θ`, the action of a point `g` on the contravariant dual is adjoint to the action
  of the inverse of the point `g ∘ θ`, which in the group setting is the image of `g` under `τ`.

## Implementation notes

As for `TauCeti.Comodule.dual`, the structure is a definition rather than an instance, because
`Module.Dual R M` carries several coactions. The underlying linear map of
`TauCeti.Comodule.Hom.contravariantDualMap` is `LinearMap.dualMap`, so the exactness properties
of contravariant duality are those of the transpose of linear maps.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, §§1.16 and
  2.12-2.13.
-/

public section

open scoped TensorProduct
open WithConv

namespace TauCeti.Comodule

universe u v w x

variable {R : Type u} {H : Type v} {M : Type w}
variable [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable [AddCommMonoid M] [Module R M] [Comodule R H M]
variable [Module.Finite R M] [Module.Projective R M]

noncomputable section

variable (M) in
/-- The contravariant dual of a finite projective right comodule `M` over a Hopf algebra `H`,
with respect to a coalgebra endomorphism `θ` of `H`: the dual comodule corestricted along `θ`.

If `θ` is the coordinate map of a group automorphism `σ`, this is the representation
`(g · φ)(m) = φ(τ(g) m)` on the dual space, where `τ(g) = σ(g)⁻¹`. It is deliberately not a
global instance, as `Module.Dual R M` carries several coactions. -/
@[instance_reducible]
def contravariantDual (θ : H →ₗc[R] H) : Comodule R H (Module.Dual R M) :=
  letI : Comodule R H (Module.Dual R M) := dual R H M
  Corestrict θ

/-- The contravariant dual with respect to `θ` is the dual comodule corestricted along `θ`. -/
theorem contravariantDual_def (θ : H →ₗc[R] H) :
    contravariantDual M θ =
      letI : Comodule R H (Module.Dual R M) := dual R H M
      Corestrict θ :=
  (rfl)

/-- The coaction of the contravariant dual is the dual coaction followed by `θ` on the
coefficient leg. -/
theorem contravariantDual_coact (θ : H →ₗc[R] H) :
    (contravariantDual M θ).coact =
      θ.toLinearMap.lTensor (Module.Dual R M) ∘ₗ dualCoact (R := R) (H := H) (M := M) := by
  let _ : Comodule R H (Module.Dual R M) := dual R H M
  exact (corestrictCoact_eq_lTensor θ).trans
    (congrArg (θ.toLinearMap.lTensor (Module.Dual R M) ∘ₗ ·) dual_coact)

/-- Characteristic equation for the contravariant dual coaction:
`Σ φ₀(m) φ₁ = θ(S(c(φ, m)))`. -/
theorem dualTensorHom_contravariantDual_coact_apply (θ : H →ₗc[R] H) (φ : Module.Dual R M)
    (m : M) :
    dualTensorHom R M H ((contravariantDual M θ).coact φ) m =
      θ (HopfAlgebra.antipode R (matrixCoefficient (R := R) (C := H) φ m)) := by
  rw [contravariantDual_coact, LinearMap.comp_apply]
  exact dualTensorHom_lTensor_dualCoact_apply θ.toLinearMap φ m

/-- Pushing the coefficient leg of the contravariant dual coaction along a linear map `f` and
contracting against a vector `m` gives `f (θ(S(c(φ, m))))`. -/
theorem dualTensorHom_lTensor_contravariantDual_coact_apply {N : Type*} [AddCommMonoid N]
    [Module R N] (f : H →ₗ[R] N) (θ : H →ₗc[R] H) (φ : Module.Dual R M) (m : M) :
    dualTensorHom R M N (f.lTensor (Module.Dual R M) ((contravariantDual M θ).coact φ)) m =
      f (θ (HopfAlgebra.antipode R (matrixCoefficient (R := R) (C := H) φ m))) := by
  rw [contravariantDual_coact, LinearMap.comp_apply, ← LinearMap.lTensor_comp_apply]
  exact dualTensorHom_lTensor_dualCoact_apply (f ∘ₗ θ.toLinearMap) φ m

variable (R H M) in
/-- The contravariant dual with respect to the identity is the ordinary dual. -/
@[simp]
theorem contravariantDual_id : contravariantDual M (CoalgHom.id R H) = dual R H M := by
  let _ : Comodule R H (Module.Dual R M) := dual R H M
  exact Comodule.ext corestrictCoact_id

/-- Evaluating against `m` gives a coefficient of the contravariant dual equal to the image under
`θ ∘ S` of the coefficient of `M` indexed by the same functional and vector. -/
theorem matrixCoefficient_contravariantDual_eval (θ : H →ₗc[R] H) (φ : Module.Dual R M)
    (m : M) :
    (letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
     matrixCoefficient (R := R) (C := H) (Module.Dual.eval R M m) φ) =
      θ (HopfAlgebra.antipode R (matrixCoefficient (R := R) (C := H) φ m)) := by
  let _ : Comodule R H (Module.Dual R M) := dual R H M
  exact (θ.matrixCoefficient_corestrict (Module.Dual.eval R M m) φ).trans
    (congrArg θ (matrixCoefficient_dual_eval φ m))

open scoped Matrix in
/-- In the dual basis `b.dualBasis` of a finite free comodule, the coefficient matrix of the
contravariant dual is the transpose of the coefficient matrix of `b` with `θ ∘ S` applied to
every entry. -/
theorem coefficientMatrix_contravariantDual_dualBasis {ι : Type*} [Finite ι] [DecidableEq ι]
    (θ : H →ₗc[R] H) (b : Module.Basis ι R M) :
    (letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
     coefficientMatrix (C := H) b.dualBasis) =
      ((coefficientMatrix (C := H) b).map fun a ↦ θ (HopfAlgebra.antipode R a))ᵀ := by
  let _ : Comodule R H (Module.Dual R M) := dual R H M
  refine (coefficientMatrix_corestrict b.dualBasis θ).trans ?_
  rw [coefficientMatrix_dualBasis, ← Matrix.transpose_map, Matrix.map_map]
  rfl

/-- **Contravariant duality commutes with corestriction.** Let `f : H → K` be a coalgebra
morphism of Hopf algebras, and let `θ` and `θ'` be coalgebra endomorphisms of `H` and `K` with
`f ∘ θ ∘ S = θ' ∘ S ∘ f`. Then corestricting the contravariant dual of `M` along `f` gives the
contravariant dual of the corestriction of `M`.

If `H` and `K` are coordinate Hopf algebras of affine group schemes and `f`, `θ` and `θ'` are
Hopf algebra morphisms, then `f` is the coordinate map of a group homomorphism, corestriction
along `f` is restriction of representations along it, and the hypothesis says that the
homomorphism intertwines the two anti-automorphisms. For `θ` and `θ'` the identity and `f` a
bialgebra morphism, this is the compatibility of the ordinary dual with corestriction. -/
theorem corestrict_contravariantDual {K : Type*} [Semiring K] [HopfAlgebra R K]
    (f : H →ₗc[R] K) (θ : H →ₗc[R] H) (θ' : K →ₗc[R] K)
    (h : ∀ a, f (θ (HopfAlgebra.antipode R a)) = θ' (HopfAlgebra.antipode R (f a))) :
    (letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
     (Corestrict f : Comodule R K (Module.Dual R M))) =
      (letI : Comodule R K M := Corestrict f
       contravariantDual M θ') := by
  let _ : Comodule R K M := Corestrict f
  refine Comodule.ext (LinearMap.ext fun φ ↦ ?_)
  apply (dualTensorHom_bijective (R := R) (M := M) (N := K)).1
  ext m
  rw [dualTensorHom_contravariantDual_coact_apply, f.matrixCoefficient_corestrict, ← h]
  exact dualTensorHom_lTensor_contravariantDual_coact_apply f.toLinearMap θ φ m

/-- **The dual commutes with corestriction along a bialgebra morphism.** For a bialgebra morphism
`f : H → K` of Hopf algebras, corestricting the dual of `M` along `f` gives the dual of the
corestriction of `M`.

If `H` and `K` are coordinate Hopf algebras of affine group schemes, `f` is the coordinate map of
a group homomorphism, and this says that restricting representations along it commutes with
duals. -/
theorem corestrict_dual {K : Type*} [Semiring K] [HopfAlgebra R K] (f : H →ₐc[R] K) :
    (letI : Comodule R H (Module.Dual R M) := dual R H M
     (Corestrict f.toCoalgHom : Comodule R K (Module.Dual R M))) =
      (letI : Comodule R K M := Corestrict f.toCoalgHom
       dual R K M) := by
  let _ : Comodule R K M := Corestrict f.toCoalgHom
  have h := corestrict_contravariantDual (M := M) f.toCoalgHom (CoalgHom.id R H)
    (CoalgHom.id R K) fun a ↦ by simp
  rwa [contravariantDual_id, contravariantDual_id] at h

/-! ### Contravariant duality reverses arrows -/

section Hom

variable {N : Type x} [AddCommMonoid N] [Module R N] [Comodule R H N]
variable [Module.Finite R N] [Module.Projective R N]

/-- The transpose of a morphism `f : M → N` of finite projective comodules, as a morphism from
the contravariant dual of `N` to the contravariant dual of `M`. -/
def Hom.contravariantDualMap (f : Hom R H M N) (θ : H →ₗc[R] H) :
    letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
    letI : Comodule R H (Module.Dual R N) := contravariantDual N θ
    Hom R H (Module.Dual R N) (Module.Dual R M) :=
  letI : Comodule R H (Module.Dual R M) := dual R H M
  letI : Comodule R H (Module.Dual R N) := dual R H N
  corestrictHom θ f.dualMap

/-- The linear map underlying the transpose between contravariant duals is the transpose of the
underlying linear map. -/
@[simp]
theorem Hom.contravariantDualMap_toLinearMap (f : Hom R H M N) (θ : H →ₗc[R] H) :
    letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
    letI : Comodule R H (Module.Dual R N) := contravariantDual N θ
    (f.contravariantDualMap θ).toLinearMap = f.toLinearMap.dualMap := by
  let _ : Comodule R H (Module.Dual R M) := dual R H M
  let _ : Comodule R H (Module.Dual R N) := dual R H N
  exact (corestrictHom_toLinearMap θ f.dualMap).trans (Hom.dualMap_toLinearMap f)

/-- The transpose between contravariant duals precomposes functionals with the morphism. -/
@[simp]
theorem Hom.contravariantDualMap_apply (f : Hom R H M N) (θ : H →ₗc[R] H)
    (ψ : Module.Dual R N) :
    letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
    letI : Comodule R H (Module.Dual R N) := contravariantDual N θ
    f.contravariantDualMap θ ψ = ψ ∘ₗ f.toLinearMap := by
  let _ : Comodule R H (Module.Dual R M) := dual R H M
  let _ : Comodule R H (Module.Dual R N) := dual R H N
  exact (corestrictHom_apply θ f.dualMap ψ).trans (Hom.dualMap_apply f ψ)

variable (M) in
/-- The transpose of the identity is the identity of the contravariant dual. -/
theorem Hom.contravariantDualMap_id (θ : H →ₗc[R] H) :
    letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
    (Hom.id R H M).contravariantDualMap θ = Hom.id R H (Module.Dual R M) := by
  let _ : Comodule R H (Module.Dual R M) := dual R H M
  exact (congrArg (corestrictHom θ) (Hom.dualMap_id R H M)).trans (corestrictHom_id θ)

/-- Transposition between contravariant duals reverses composition. -/
theorem Hom.contravariantDualMap_comp {P : Type*} [AddCommMonoid P] [Module R P]
    [Comodule R H P] [Module.Finite R P] [Module.Projective R P] (g : Hom R H N P)
    (f : Hom R H M N) (θ : H →ₗc[R] H) :
    letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
    letI : Comodule R H (Module.Dual R N) := contravariantDual N θ
    letI : Comodule R H (Module.Dual R P) := contravariantDual P θ
    (g.comp f).contravariantDualMap θ =
      (f.contravariantDualMap θ).comp (g.contravariantDualMap θ) := by
  let _ : Comodule R H (Module.Dual R M) := dual R H M
  let _ : Comodule R H (Module.Dual R N) := dual R H N
  let _ : Comodule R H (Module.Dual R P) := dual R H P
  exact (congrArg (corestrictHom θ) (Hom.dualMap_comp g f)).trans
    (corestrictHom_comp θ g.dualMap f.dualMap)

end Hom

/-! ### Biduality -/

section Eval

variable (M) in
/-- Evaluation from `M` to its double dual commutes with the coactions, if the inner dual is the
contravariant dual for `θ`, the outer dual is the one for `θ'`, and `θ' ∘ S ∘ θ ∘ S` is the
identity of `H`. -/
theorem map_eval_coact_contravariantDual (θ θ' : H →ₗc[R] H)
    (hθ : ∀ a, θ' (HopfAlgebra.antipode R (θ (HopfAlgebra.antipode R a))) = a) :
    TensorProduct.map (Module.Dual.eval R M) LinearMap.id ∘ₗ coact (R := R) (C := H) (M := M) =
      (letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
       (contravariantDual (Module.Dual R M) θ').coact) ∘ₗ Module.Dual.eval R M := by
  let _ : Comodule R H (Module.Dual R M) := contravariantDual M θ
  ext m
  apply (dualTensorHom_bijective (R := R) (M := Module.Dual R M) (N := H)).1
  ext φ
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    dualTensorHom_contravariantDual_coact_apply, matrixCoefficient_contravariantDual_eval,
    hθ, matrixCoefficient_def]
  exact TensorProduct.dualTensorHom_map_eval_apply _ φ

/-- **Biduality for the contravariant dual.** If `θ ∘ S` is an involution of `H`, which in the
group setting says that the anti-automorphism `τ` is an involution, then evaluation is a morphism
of comodules from `M` to its double contravariant dual.

The hypothesis holds when `H` is commutative and `θ` is an involutive bialgebra morphism. -/
def contravariantDualEval (θ : H →ₗc[R] H)
    (hθ : ∀ a, θ (HopfAlgebra.antipode R (θ (HopfAlgebra.antipode R a))) = a) :
    letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
    letI : Comodule R H (Module.Dual R (Module.Dual R M)) :=
      contravariantDual (Module.Dual R M) θ
    Hom R H M (Module.Dual R (Module.Dual R M)) :=
  letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
  letI : Comodule R H (Module.Dual R (Module.Dual R M)) :=
    contravariantDual (Module.Dual R M) θ
  { toLinearMap := Module.Dual.eval R M
    map_coact := map_eval_coact_contravariantDual M θ θ hθ }

variable (θ : H →ₗc[R] H)
  (hθ : ∀ a, θ (HopfAlgebra.antipode R (θ (HopfAlgebra.antipode R a))) = a)

/-- The biduality morphism of the contravariant dual is evaluation. -/
@[simp]
theorem contravariantDualEval_apply (m : M) (φ : Module.Dual R M) :
    contravariantDualEval θ hθ m φ = φ m :=
  (rfl)

/-- The biduality morphism of the contravariant dual is bijective. -/
theorem contravariantDualEval_bijective :
    Function.Bijective (contravariantDualEval (M := M) θ hθ) :=
  Module.bijective_dual_eval R M

/-- **Biduality for the contravariant dual is natural**: the double transpose of a comodule
morphism commutes with the evaluation morphisms. -/
theorem contravariantDualEval_naturality {N : Type x} [AddCommMonoid N] [Module R N]
    [Comodule R H N] [Module.Finite R N] [Module.Projective R N] (f : Hom R H M N) :
    letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
    letI : Comodule R H (Module.Dual R N) := contravariantDual N θ
    letI : Comodule R H (Module.Dual R (Module.Dual R M)) :=
      contravariantDual (Module.Dual R M) θ
    letI : Comodule R H (Module.Dual R (Module.Dual R N)) :=
      contravariantDual (Module.Dual R N) θ
    ((f.contravariantDualMap θ).contravariantDualMap θ).comp (contravariantDualEval θ hθ) =
      (contravariantDualEval θ hθ).comp f := by
  let _ : Comodule R H (Module.Dual R M) := contravariantDual M θ
  let _ : Comodule R H (Module.Dual R N) := contravariantDual N θ
  let _ : Comodule R H (Module.Dual R (Module.Dual R M)) :=
    contravariantDual (Module.Dual R M) θ
  let _ : Comodule R H (Module.Dual R (Module.Dual R N)) :=
    contravariantDual (Module.Dual R N) θ
  refine Hom.ext fun m ↦ LinearMap.ext fun ψ ↦ ?_
  rw [Hom.comp_apply, Hom.comp_apply, Hom.contravariantDualMap_apply, LinearMap.comp_apply,
    Hom.coe_toLinearMap, Hom.contravariantDualMap_apply, contravariantDualEval_apply,
    contravariantDualEval_apply, LinearMap.comp_apply, Hom.coe_toLinearMap]

end Eval

/-! ### Transposing a pairing -/

section Flip

variable {N : Type x} [AddCommMonoid N] [Module R N] [Comodule R H N]
variable [Module.Finite R N] [Module.Projective R N]
variable {θ : H →ₗc[R] H}

/-- **The transpose of a contravariant pairing.** A morphism `φ` from `M` to the contravariant
dual of `N` is a pairing `(m, n) ↦ φ m n` with `(g m, n) = (m, τ(g) n)` in the group setting. If
`θ ∘ S` is an involution, the transposed pairing `(n, m) ↦ φ m n` is a morphism from `N` to the
contravariant dual of `M`: it is the transpose of `φ` composed with the biduality morphism of
`N`. -/
def Hom.contravariantDualFlip
    (φ : letI : Comodule R H (Module.Dual R N) := contravariantDual N θ
      Hom R H M (Module.Dual R N))
    (hθ : ∀ a, θ (HopfAlgebra.antipode R (θ (HopfAlgebra.antipode R a))) = a) :
    letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
    Hom R H N (Module.Dual R M) :=
  letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
  letI : Comodule R H (Module.Dual R N) := contravariantDual N θ
  letI : Comodule R H (Module.Dual R (Module.Dual R N)) :=
    contravariantDual (Module.Dual R N) θ
  (φ.contravariantDualMap θ).comp (contravariantDualEval θ hθ)

variable (hθ : ∀ a, θ (HopfAlgebra.antipode R (θ (HopfAlgebra.antipode R a))) = a)

/-- The transposed pairing exchanges the two arguments. -/
@[simp]
theorem Hom.contravariantDualFlip_apply
    (φ : letI : Comodule R H (Module.Dual R N) := contravariantDual N θ
      Hom R H M (Module.Dual R N)) (n : N) (m : M) :
    φ.contravariantDualFlip hθ n m = φ m n := by
  let _ : Comodule R H (Module.Dual R M) := contravariantDual M θ
  let _ : Comodule R H (Module.Dual R N) := contravariantDual N θ
  let _ : Comodule R H (Module.Dual R (Module.Dual R N)) :=
    contravariantDual (Module.Dual R N) θ
  rw [Hom.contravariantDualFlip, Hom.comp_apply, Hom.contravariantDualMap_apply,
    LinearMap.comp_apply, Hom.coe_toLinearMap, contravariantDualEval_apply]

/-- Transposing a contravariant pairing twice gives back the pairing. -/
@[simp]
theorem Hom.contravariantDualFlip_contravariantDualFlip
    (φ : letI : Comodule R H (Module.Dual R N) := contravariantDual N θ
      Hom R H M (Module.Dual R N)) :
    (φ.contravariantDualFlip hθ).contravariantDualFlip hθ = φ := by
  let _ : Comodule R H (Module.Dual R N) := contravariantDual N θ
  exact Hom.ext fun m ↦ LinearMap.ext fun n ↦ by
    rw [Hom.contravariantDualFlip_apply, Hom.contravariantDualFlip_apply]

end Flip

/-! ### Biduality for the dual comodule -/

section DualEval

attribute [local instance] dual

section Involutive

variable (M) (hS : Function.Involutive (HopfAlgebra.antipode R : H →ₗ[R] H))

/-- **Biduality for the dual comodule.** If the antipode of `H` is an involution, then evaluation is
a morphism of comodules from a finite projective comodule `M` to its double dual. This is
`TauCeti.Comodule.contravariantDualEval` for the identity of `H`, stated for the dual comodules
themselves. The hypothesis holds if `H` is commutative, see `TauCeti.Comodule.dualEval`. -/
def dualEvalOfInvolutive : Hom R H M (Module.Dual R (Module.Dual R M)) where
  toLinearMap := Module.Dual.eval R M
  map_coact := by
    have happ := contravariantDualEval_apply (M := M) (CoalgHom.id R H) fun a ↦ by simpa using hS a
    -- The contravariant dual with respect to the identity is the dual, though not by `rfl`.
    generalize contravariantDualEval (M := M) (CoalgHom.id R H) _ = E at happ
    obtain ⟨f, hf⟩ := E
    obtain rfl : f = Module.Dual.eval R M :=
      LinearMap.ext fun m ↦ LinearMap.ext fun φ ↦ happ m φ
    rwa [contravariantDual_id R H M, contravariantDual_id R H (Module.Dual R M)] at hf

/-- The underlying linear map of the biduality morphism is evaluation. -/
@[simp]
theorem dualEvalOfInvolutive_toLinearMap :
    (dualEvalOfInvolutive M hS).toLinearMap = Module.Dual.eval R M :=
  (rfl)

variable {M} in
/-- The biduality morphism is evaluation. -/
@[simp]
theorem dualEvalOfInvolutive_apply (m : M) (φ : Module.Dual R M) :
    dualEvalOfInvolutive M hS m φ = φ m :=
  (rfl)

end Involutive

variable (R) (H : Type v) [CommSemiring H] [HopfAlgebra R H]
variable (M : Type w) [AddCommMonoid M] [Module R M] [Comodule R H M]
variable [Module.Finite R M] [Module.Projective R M]

/-- **Biduality for the dual comodule.** Over a commutative Hopf algebra, evaluation is a morphism
of comodules from a finite projective comodule `M` to its double dual, because the antipode of a
commutative Hopf algebra is an involution. This is `TauCeti.Comodule.dualEvalOfInvolutive` for a
commutative Hopf algebra. -/
def dualEval : Hom R H M (Module.Dual R (Module.Dual R M)) :=
  dualEvalOfInvolutive M (HopfAlgebra.antipode_antipode (R := R))

/-- The underlying linear map of the biduality morphism of the dual comodule is evaluation. -/
@[simp]
theorem dualEval_toLinearMap : (dualEval R H M).toLinearMap = Module.Dual.eval R M :=
  (rfl)

variable {M} in
/-- The biduality morphism of the dual comodule is evaluation. -/
@[simp]
theorem dualEval_apply (m : M) (φ : Module.Dual R M) : dualEval R H M m φ = φ m :=
  (rfl)

end DualEval

/-! ### The action of points -/

section Points

variable {A : Type x} [CommSemiring A] [Algebra R A]

/-- **The action of a point on the contravariant dual.** For a bialgebra endomorphism `θ` of `H`
and a point `g`, acting by `g` on the contravariant dual is adjoint, under the scalar-extended
evaluation pairing, to acting on `M` by the inverse of the point `g ∘ θ`.

If `H` is the coordinate Hopf algebra of an affine group scheme and `θ` is the coordinate map of
a group automorphism `σ`, the point `g ∘ θ` is `σ(g)`, and its inverse is `τ(g)`: this is the
formula `(g · φ)(m) = φ(τ(g) m)`. -/
theorem baseChangeEvaluation_contravariantDual_endOfPoint (θ : H →ₐc[R] H)
    (g : WithConv (H →ₐ[R] A)) (ξ : A ⊗[R] Module.Dual R M) (z : A ⊗[R] M) :
    (letI : Comodule R H (Module.Dual R M) := contravariantDual M θ.toCoalgHom
     TauCeti.Module.Dual.baseChangeEvaluation (R := R) (M := M) (A := A)
        (endOfPoint (Module.Dual R M) g.ofConv ξ) z) =
      TauCeti.Module.Dual.baseChangeEvaluation (R := R) (M := M) (A := A) ξ
        (endOfPoint M ((toConv (g.ofConv.comp (θ : H →ₐ[R] H)))⁻¹).ofConv z) := by
  let _ : Comodule R H (Module.Dual R M) := dual R H M
  have h : (letI : Comodule R H (Module.Dual R M) := contravariantDual M θ.toCoalgHom
      endOfPoint (Module.Dual R M) g.ofConv) =
      endOfPoint (Module.Dual R M) (g.ofConv.comp (θ : H →ₐ[R] H)) :=
    endOfPoint_corestrict θ g.ofConv
  rw [h]
  exact baseChangeEvaluation_dual_endOfPoint (toConv (g.ofConv.comp (θ : H →ₐ[R] H))) ξ z

end Points

end

end TauCeti.Comodule
