/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Equiv
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.Algebra.Bialgebra.Hom.Convolution
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Functoriality and reflexivity of the finite Hopf dual

Dualizing an algebra morphism between finite projective algebras over a commutative semiring
gives a coalgebra morphism in the opposite direction between their dual coalgebras, and dualizing a
bialgebra morphism gives a bialgebra morphism. Evaluation identifies a finite projective algebra
with the convolution algebra of its dual coalgebra, and a finite projective bialgebra with its
double convolution dual, compatibly with multiplication, comultiplication, unit, and counit.

These are the algebraic functoriality and involutivity statements needed to promote the finite
Hopf dual constructed in `TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic` to Cartier duality. The
scheme-level duality remains a separate step.

## Main declarations

* `TauCeti.ConvolutionDual.coalgMap`: the contravariant coalgebra map on finite projective
  algebras.
* `TauCeti.ConvolutionDual.map`: the contravariant map on finite projective bialgebras.
* `TauCeti.ConvolutionDual.map_id` and `TauCeti.ConvolutionDual.map_comp`: its functoriality laws.
* `TauCeti.ConvolutionDual.mapEquiv`: the contravariant equivalence induced by a bialgebra
  equivalence.
* `TauCeti.ConvolutionDual.ofConv_evalAlgEquiv_comp_coalgMap`: naturality of the algebra
  evaluation `TauCeti.ConvolutionDual.evalAlgEquiv` from
  `TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic`.
* `TauCeti.ConvolutionDual.tensor_eq_of_forall_tensorComponent_evalAlgEquiv_eq`: contractions
  against evaluation at the elements of the algebra detect equality of tensors with its dual.
* `TauCeti.ConvolutionDual.evalBialgEquiv`: evaluation as a bialgebra equivalence with the double
  convolution dual.
* `TauCeti.ConvolutionDual.evalBialgEquiv_naturality`: naturality of evaluation.
* `TauCeti.ConvolutionDual.map_bijective_iff`: a bialgebra morphism is bijective if and only if its
  finite dual is.
* `TauCeti.ConvolutionDual.toConv_map_eq_one_iff`: a bialgebra morphism is trivial if and only if
  its finite dual is.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Chapter 2.
* J. S. Milne, *Algebraic Groups* (2017), Section 11.c, with Aside 11.17 for a base ring.
-/

public section

open scoped TensorProduct

namespace TauCeti.ConvolutionDual

universe u v w

section CoalgMap

variable (k : Type u) [CommSemiring k]
variable {H : Type v} {K : Type w}
variable [Semiring H] [Algebra k H]
variable [Semiring K] [Algebra k K]
variable [Module.Finite k H] [Module.Projective k H]
variable [Module.Finite k K] [Module.Projective k K]

private theorem dualDistribEquiv_tensor_map_apply (f : H →ₐ[k] K)
    (z : ConvolutionDual k K ⊗[k] ConvolutionDual k K) (x y : H) :
    dualDistribEquiv k H
        (TensorProduct.map
          ((WithConv.linearEquiv k _).symm.toLinearMap ∘ₗ f.toLinearMap.dualMap ∘ₗ
            (WithConv.linearEquiv k _).toLinearMap)
          ((WithConv.linearEquiv k _).symm.toLinearMap ∘ₗ f.toLinearMap.dualMap ∘ₗ
            (WithConv.linearEquiv k _).toLinearMap) z)
        (x ⊗ₜ[k] y) =
      dualDistribEquiv k K z (f x ⊗ₜ[k] f y) := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ hz₁ hz₂ =>
      simpa only [map_add, LinearMap.add_apply] using congrArg₂ (fun a b => a + b) hz₁ hz₂
  | tmul phi psi => simp

/-- **The finite dual coalgebra is contravariantly functorial.** An algebra morphism `H → K`
between finite projective algebras induces the coalgebra morphism `K* → H*` given by
precomposition. -/
noncomputable def coalgMap (f : H →ₐ[k] K) :
    ConvolutionDual k K →ₗc[k] ConvolutionDual k H where
  toLinearMap := (WithConv.linearEquiv k _).symm.toLinearMap ∘ₗ f.toLinearMap.dualMap ∘ₗ
    (WithConv.linearEquiv k _).toLinearMap
  counit_comp := by
    ext phi
    simp [counit_apply]
  map_comp_comul := by
    ext phi
    apply (dualDistribEquiv k H).injective
    apply LinearMap.ext
    intro xy
    induction xy using TensorProduct.inductionOn with
    | add xy₁ xy₂ hxy₁ hxy₂ =>
        simpa only [map_add, LinearMap.add_apply] using
          congrArg₂ (fun a b => a + b) hxy₁ hxy₂
    | tmul x y =>
        simp only [LinearMap.comp_apply]
        rw [dualDistribEquiv_tensor_map_apply, dualDistribEquiv_comul_apply,
          dualDistribEquiv_comul_apply]
        simp

/-- The dual coalgebra morphism evaluates by precomposition. -/
@[simp, grind =]
theorem coalgMap_apply_apply (f : H →ₐ[k] K) (phi : ConvolutionDual k K) (x : H) :
    (coalgMap k f phi).ofConv x = phi.ofConv (f x) :=
  (rfl)

/-- Dualizing the identity algebra morphism gives the identity coalgebra morphism. -/
@[simp]
theorem coalgMap_id : coalgMap k (AlgHom.id k H) = CoalgHom.id k (ConvolutionDual k H) := by
  ext phi x
  simp

/-- Dualizing a composite reverses the order of the dual coalgebra morphisms. -/
@[simp]
theorem coalgMap_comp {L : Type*} [Semiring L] [Algebra k L]
    [Module.Finite k L] [Module.Projective k L]
    (g : K →ₐ[k] L) (f : H →ₐ[k] K) :
    coalgMap k (g.comp f) = (coalgMap k f).comp (coalgMap k g) := by
  ext phi x
  simp

end CoalgMap

section Map

variable (k : Type u) [CommSemiring k]
variable {H : Type v} {K : Type w}
variable [Semiring H] [Bialgebra k H]
variable [Semiring K] [Bialgebra k K]
variable [Module.Finite k H] [Module.Projective k H]
variable [Module.Finite k K] [Module.Projective k K]

/-- **The finite dual is contravariantly functorial.** A bialgebra morphism `H → K` induces
the bialgebra morphism `K* → H*` given by precomposition. Its coalgebra morphism is
`coalgMap`. -/
noncomputable def map (f : H →ₐc[k] K) :
    ConvolutionDual k K →ₐc[k] ConvolutionDual k H :=
  { coalgMap k (f : H →ₐ[k] K), f.toCoalgHom.convPrecomp with }

/-- The dual morphism evaluates by precomposition. -/
@[simp, grind =]
theorem map_apply_apply (f : H →ₐc[k] K) (phi : ConvolutionDual k K) (x : H) :
    (map k f phi).ofConv x = phi.ofConv (f x) :=
  (rfl)

/-- The coalgebra morphism underlying the dual of a bialgebra morphism is the dual of its
algebra morphism. -/
theorem toCoalgHom_map (f : H →ₐc[k] K) :
    (map k f).toCoalgHom = coalgMap k (f : H →ₐ[k] K) :=
  (rfl)

/-- Dualizing the identity bialgebra morphism gives the identity. -/
@[simp]
theorem map_id :
    map k (BialgHom.id k H) = BialgHom.id k (ConvolutionDual k H) := by
  ext phi x
  simp

/-- Dualizing a composite reverses the order of the dual morphisms. -/
@[simp]
theorem map_comp {L : Type*} [Semiring L] [Bialgebra k L]
    [Module.Finite k L] [Module.Projective k L]
    (g : K →ₐc[k] L) (f : H →ₐc[k] K) :
    map k (g.comp f) = (map k f).comp (map k g) := by
  ext phi x
  simp

/-- A bialgebra equivalence induces a bialgebra equivalence of finite duals in the opposite
direction. -/
noncomputable def mapEquiv (e : H ≃ₐc[k] K) :
    ConvolutionDual k K ≃ₐc[k] ConvolutionDual k H :=
  BialgEquiv.ofBialgHom (map k e.toBialgHom) (map k e.symm.toBialgHom)
    (by rw [← map_comp, BialgEquiv.symm_comp, map_id])
    (by rw [← map_comp, BialgEquiv.comp_symm, map_id])

/-- The forward map of the dual equivalence is the dual morphism. -/
@[simp]
theorem mapEquiv_apply (e : H ≃ₐc[k] K) (phi : ConvolutionDual k K) :
    mapEquiv k e phi = map k e.toBialgHom phi :=
  (rfl)

/-- The inverse of the dual equivalence is induced by the inverse bialgebra equivalence. -/
@[simp]
theorem mapEquiv_symm (e : H ≃ₐc[k] K) :
    (mapEquiv k e).symm = mapEquiv k e.symm := by
  unfold mapEquiv
  rw [BialgEquiv.ofBialgHom_symm]
  congr 1

end Map

/-- Tensors with a finite projective module's dual are determined by contracting the
dual factor against evaluations at elements of the module. -/
theorem tensor_eq_of_forall_tensorComponent_eval_eq {k H M : Type*} [CommSemiring k]
    [AddCommMonoid H] [Module k H] [Module.Finite k H] [Module.Projective k H]
    [AddCommMonoid M] [Module k M] {x y : M ⊗[k] ConvolutionDual k H}
    (h : ∀ a : H,
      let ev := Module.Dual.eval k H a ∘ₗ (WithConv.linearEquiv k _).toLinearMap
      LinearMap.tensorComponent ev x = LinearMap.tensorComponent ev y) :
    x = y := by
  let e := (Module.evalEquiv k H).trans (WithConv.linearEquiv k (Module.Dual k H)).dualMap
  have he (x : H) : e x = Module.Dual.eval k H x ∘ₗ (WithConv.linearEquiv k _).toLinearMap := by
    ext φ
    simp [e]
  refine TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun φ ↦ ?_
  obtain ⟨a, rfl⟩ := e.surjective φ
  rw [he]
  exact h a

section AlgebraEvaluation

variable (k : Type u) [CommSemiring k]
variable (H : Type v) [Semiring H] [Algebra k H] [Module.Finite k H] [Module.Projective k H]

/-- Evaluation at `x` after the dual coalgebra morphism of `f` is evaluation at `f x`. This is the
naturality of `evalAlgEquiv`. -/
theorem ofConv_evalAlgEquiv_comp_coalgMap {K : Type w} [Semiring K] [Algebra k K]
    [Module.Finite k K] [Module.Projective k K] (f : H →ₐ[k] K) (x : H) :
    (evalAlgEquiv k H x).ofConv ∘ₗ (coalgMap k f).toLinearMap =
      (evalAlgEquiv k K (f x)).ofConv := by
  ext phi
  simp

variable {k H} in
/-- A tensor with the dual coalgebra of a finite projective algebra is determined by its
contractions against evaluation at the elements of the algebra. -/
theorem tensor_eq_of_forall_tensorComponent_evalAlgEquiv_eq {M : Type*} [AddCommMonoid M]
    [Module k M] {x y : M ⊗[k] ConvolutionDual k H}
    (h : ∀ a : H, LinearMap.tensorComponent (evalAlgEquiv k H a).ofConv x =
      LinearMap.tensorComponent (evalAlgEquiv k H a).ofConv y) :
    x = y := by
  apply tensor_eq_of_forall_tensorComponent_eval_eq
  simpa only [ofConv_evalAlgEquiv] using h

end AlgebraEvaluation

open LinearMap (tensorComponent) in
/-- Triple tensors of finite duals are determined by pairing with all triples of elements
of the original module. -/
theorem triple_ext {k H : Type*} [CommSemiring k] [AddCommMonoid H] [Module k H]
    [Module.Finite k H] [Module.Projective k H]
    {s t : ConvolutionDual k H ⊗[k] (ConvolutionDual k H ⊗[k] ConvolutionDual k H)}
    (h : ∀ a b c : H,
      let ev := fun x ↦ Module.Dual.eval k H x ∘ₗ (WithConv.linearEquiv k _).toLinearMap
      let pair := ev a ∘ₗ tensorComponent (ev b) ∘ₗ (tensorComponent (ev c)).lTensor
        (ConvolutionDual k H)
      pair s = pair t) : s = t := by
  apply (TensorProduct.assoc k _ _ _).symm.injective
  refine tensor_eq_of_forall_tensorComponent_eval_eq fun c ↦ ?_
  refine tensor_eq_of_forall_tensorComponent_eval_eq fun b ↦ ?_
  apply WithConv.ofConv_injective
  ext a
  simpa only [LinearMap.comp_apply, Module.Dual.eval_apply, LinearEquiv.coe_toLinearMap,
    WithConv.linearEquiv_apply, LinearMap.tensorComponent_assoc_symm] using h a b c

section Evaluation

variable (k : Type u) [CommSemiring k]
variable (H : Type v) [Semiring H] [Bialgebra k H] [Module.Finite k H]
  [Module.Projective k H]

private theorem dualDistribEquiv_tensor_eval_apply
    (z : H ⊗[k] H) (phi psi : ConvolutionDual k H) :
    dualDistribEquiv k (ConvolutionDual k H)
        (TensorProduct.map (evalAlgEquiv k H).toLinearMap
          (evalAlgEquiv k H).toLinearMap z)
          (phi ⊗ₜ[k] psi) =
      dualDistribEquiv k H (phi ⊗ₜ[k] psi) z := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ hz₁ hz₂ =>
      simpa only [map_add, LinearMap.add_apply, WithConv.ofConv_add] using
        congrArg₂ (fun a b => a + b) hz₁ hz₂
  | tmul x y => simp

/-- Evaluation into the double finite dual as a coalgebra morphism. -/
private noncomputable def evalCoalgHom :
    H →ₗc[k] ConvolutionDual k (ConvolutionDual k H) where
  __ := (evalAlgEquiv k H).toLinearMap
  counit_comp := by
    ext x
    simp [counit_apply]
  map_comp_comul := by
    ext x
    apply (dualDistribEquiv k (ConvolutionDual k H)).injective
    apply LinearMap.ext
    intro phipsi
    induction phipsi using TensorProduct.inductionOn with
    | add z₁ z₂ hz₁ hz₂ =>
        simpa only [map_add, LinearMap.add_apply] using
          congrArg₂ (fun a b => a + b) hz₁ hz₂
    | tmul phi psi =>
        simp only [LinearMap.comp_apply]
        calc
          _ = dualDistribEquiv k H (phi ⊗ₜ[k] psi) (Coalgebra.comul x) := by
            exact dualDistribEquiv_tensor_eval_apply k H (Coalgebra.comul x) phi psi
          _ = (phi * psi).ofConv x :=
            (convMul_apply_eq_dualDistribEquiv k H phi psi x).symm
          _ = _ := (evalAlgEquiv_apply_apply k H x (phi * psi)).symm.trans
            (dualDistribEquiv_comul_apply
              k (ConvolutionDual k H) (evalAlgEquiv k H x) phi psi).symm

/-- Evaluation into the double finite dual as a bialgebra morphism. -/
private noncomputable def evalBialgHom :
    H →ₐc[k] ConvolutionDual k (ConvolutionDual k H) :=
  { evalCoalgHom k H, (evalAlgEquiv k H).toAlgHom with }

/-- **A finite projective bialgebra is canonically isomorphic to its double finite dual.**

The equivalence sends `x` to evaluation at `x`. -/
noncomputable def evalBialgEquiv :
    H ≃ₐc[k] ConvolutionDual k (ConvolutionDual k H) := by
  let bH : Bialgebra k H := inferInstance
  let bHH : Bialgebra k (ConvolutionDual k (ConvolutionDual k H)) := inferInstance
  -- `ofBijective` selects coalgebra structures through these bialgebra parent instances.
  -- Make the definitionally equal structures explicit to avoid the finite-dual instance diamond.
  change @BialgEquiv k _ H (ConvolutionDual k (ConvolutionDual k H)) _ _
    bH.toAlgebra bHH.toAlgebra bH.toCoalgebra.toCoalgebraStruct
      bHH.toCoalgebra.toCoalgebraStruct
  have hbij : Function.Bijective (evalBialgHom k H) := by
    -- The bundled bialgebra morphism was built with `evalAlgEquiv` as its underlying function.
    change Function.Bijective (evalAlgEquiv k H)
    exact (evalAlgEquiv k H).bijective
  exact @BialgEquiv.ofBijective k H (ConvolutionDual k (ConvolutionDual k H)) _ _ _
    bH bHH (evalBialgHom k H) hbij

private theorem evalBialgEquiv_apply (x : H) :
    evalBialgEquiv k H x = evalBialgHom k H x := by
  simp only [evalBialgEquiv, id_eq, BialgEquiv.ofBijective_apply]

/-- The double-dual equivalence evaluates a functional at the original element. -/
@[simp, grind =]
theorem evalBialgEquiv_apply_apply (x : H) (phi : ConvolutionDual k H) :
    (evalBialgEquiv k H x).ofConv phi = phi.ofConv x :=
  by
    rw [evalBialgEquiv_apply]
    exact evalAlgEquiv_apply_apply k H x phi

/-- The inverse double-dual equivalence is characterized by evaluation. -/
@[simp, grind =]
theorem evalBialgEquiv_symm_apply_apply
    (Phi : ConvolutionDual k (ConvolutionDual k H)) (phi : ConvolutionDual k H) :
    phi.ofConv ((evalBialgEquiv k H).symm Phi) = Phi.ofConv phi := by
  rw [← evalBialgEquiv_apply_apply]
  simp

/-- Evaluation into the double dual is natural in finite projective bialgebras. -/
theorem evalBialgEquiv_naturality {K : Type w} [Semiring K] [Bialgebra k K]
    [Module.Finite k K] [Module.Projective k K] (f : H →ₐc[k] K) :
    (evalBialgEquiv k K).toBialgHom.comp f =
      (map k (map k f)).comp (evalBialgEquiv k H).toBialgHom := by
  ext x phi
  simp

private theorem map_bijective {H K : Type*} [Semiring H] [Bialgebra k H] [Semiring K]
    [Bialgebra k K] [Module.Finite k H] [Module.Projective k H] [Module.Finite k K]
    [Module.Projective k K] {f : H →ₐc[k] K} (hf : Function.Bijective f) :
    Function.Bijective (map k f) := by
  have h : ⇑(mapEquiv k (BialgEquiv.ofBijective f hf)) = map k f := by
    ext φ x
    simp
  exact h ▸ EquivLike.bijective _

/-- The finite dual of a bialgebra morphism `f` is bijective if and only if `f` is. -/
@[simp]
theorem map_bijective_iff {K : Type w} [Semiring K] [Bialgebra k K]
    [Module.Finite k K] [Module.Projective k K] {f : H →ₐc[k] K} :
    Function.Bijective (map k f) ↔ Function.Bijective f := by
  refine ⟨fun h ↦ ?_, map_bijective k⟩
  have h' : Function.Bijective ((evalBialgEquiv k K).toBialgHom.comp f) := by
    rw [evalBialgEquiv_naturality, BialgHom.coe_comp, BialgEquiv.coe_toBialgHom]
    exact (map_bijective k h).comp (EquivLike.bijective _)
  rwa [BialgHom.coe_comp, BialgEquiv.coe_toBialgHom, EquivLike.comp_bijective] at h'

end Evaluation

section Trivial

open WithConv

variable (k : Type u) [CommSemiring k]

private theorem toConv_map_eq_one {H K : Type*} [Semiring H] [Bialgebra k H]
    [Coalgebra.IsCocomm k H] [Module.Finite k H] [Module.Projective k H] [CommSemiring K]
    [Bialgebra k K] [Module.Finite k K] [Module.Projective k K]
    {f : H →ₐc[k] K} (h : toConv f = 1) : toConv (map k f) = 1 := by
  rw [BialgHom.toConv_eq_one_iff] at h ⊢
  intro φ
  ext x
  simp [h, Algebra.algebraMap_eq_smul_one, mul_comm]

/-- **The finite dual of a bialgebra morphism `f` is trivial if and only if `f` is**, where the
trivial morphism is the unit of the convolution monoid. -/
@[simp]
theorem toConv_map_eq_one_iff {H : Type v} {K : Type w} [Semiring H] [Bialgebra k H]
    [Coalgebra.IsCocomm k H] [Module.Finite k H] [Module.Projective k H] [CommSemiring K]
    [Bialgebra k K] [Module.Finite k K] [Module.Projective k K]
    {f : H →ₐc[k] K} : toConv (map k f) = 1 ↔ toConv f = 1 := by
  refine ⟨fun h ↦ ?_, toConv_map_eq_one k⟩
  have h2 := BialgHom.toConv_eq_one_iff.1 (toConv_map_eq_one k h)
  refine BialgHom.toConv_eq_one_iff.2 fun x ↦ EquivLike.injective (evalBialgEquiv k K) ?_
  have hx := congr($(evalBialgEquiv_naturality k H f) x)
  simp only [BialgHom.comp_apply, BialgEquiv.coe_toBialgHom, h2,
    CoalgHomClass.counit_comp_apply] at hx
  exact hx.trans (AlgHomClass.commutes (evalBialgEquiv k K) _).symm

end Trivial

end TauCeti.ConvolutionDual
