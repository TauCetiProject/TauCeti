/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Dimension
public import TauCeti.Algebra.AlgebraicGroup.Tangent.InvariantDerivation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Cotangent
public import TauCeti.Algebra.Lie.Killing.BaseChange
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import TauCeti.Algebra.Bialgebra.BaseChange
public import TauCeti.RingTheory.Derivation.BaseChange
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.Algebra.AlgebraicGroup.Tangent.Evaluation
import TauCeti.Algebra.Lie.BaseChange.Cancel
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Derivation.LocallyNilpotent

/-!
# Base change of the tangent Lie algebra

For a commutative bialgebra `H` over `R` and a commutative `R`-algebra `K`, restriction
along `h ↦ 1 ⊗ h` identifies the tangent Lie algebra of `K ⊗[R] H` over `K` with the
`K`-valued tangent derivations of `H`. The inverse sends `d` to `a ⊗ h ↦ a * d h`.
This comparison requires neither flatness nor finiteness. It connects geometric base
change to the coefficient-valued tangent space and its convolution bracket. For an extension
of fields, `finrank_lie_baseChange` deduces invariance of Lie dimension, and
`isKilling_lie_baseChange_iff` shows that the Lie algebra has nondegenerate Killing form exactly
when its base change does.

The comparison is compatible with invariant vector fields: the left-invariant derivation of the
`K`-linear extension of a tangent vector `d` of `H` is the scalar extension `Derivation.baseChange`
of the left-invariant derivation of `d`. It is natural in the monoid, and the left-invariant
derivations of the extensions of coefficient-valued tangent vectors are natural in the
coefficient algebra.

When the augmentation cotangent space of `H` is finite projective, the Lie algebra of
`Spec H` is the dual of that space. For a commutative `R`-algebra `S`,
`Derivation.cotangentDualBaseChangeEquiv` composes the comparison above with scalar extension of
tangent vectors and cotangent duality, identifying the scalar extension of this dual with the
dual for `S ⊗[R] H`, again with no flatness assumption.

## Main declarations

* `TauCeti.tangentBaseChangeLieEquiv`: tangent vectors of `K ⊗[R] H` over `K` are the
  `K`-valued tangent vectors of `H`.
* `TauCeti.sum_basis_smul_tangentBaseChangeLieEquiv`: for a finite basis of `K` over `R`, a tangent
  vector of `K ⊗[R] H` in terms of tangent vectors of `H`.
* `Derivation.tangentBaseChangeScalarLieEquiv`: if the cotangent space at the identity is finite
  projective, the Lie algebra of `Spec (K ⊗[R] H)` is the extension of scalars of the Lie algebra
  of `Spec H`, both as Lie algebras of derivations.
* `TauCeti.Bialgebra.leftInvariantDerivation_tangentBaseChangeLieEquiv_tmul`: the left-invariant
  vector field of the extension of a `K`-valued tangent vector, on `s ⊗ h`.
* `TauCeti.Bialgebra.leftInvariantDerivation_tangentBaseChangeLieEquiv_mapValue`: the
  left-invariant vector field of the extended tangent vector is the scalar extension
  `Derivation.baseChange` of that of `d`.
* `BialgHom.tangentBaseChangeLieEquiv_derivationComp`: the comparison commutes with pullback of
  tangent vectors along a bialgebra morphism and its base change.
* `AlgHom.map_leftInvariantDerivation_tangentBaseChangeLieEquiv`: a homomorphism of coefficient
  algebras intertwines the left-invariant vector fields of the extended tangent vectors.
* `AlgHom.exists_iterate_leftInvariantDerivation_mapValue_eq_zero`: local nilpotence of these
  vector fields passes along a homomorphism of coefficient algebras.
* `Derivation.isNilpotent_ad_of_forall_exists_iterate_leftInvariantDerivation_baseChange_eq_zero`:
  coefficient-valued tangent vectors with locally nilpotent left-invariant derivation are
  `ad`-nilpotent if the cotangent space at the identity is finite.
* `Derivation.cotangentDualBaseChangeEquiv`: the Lie algebra of `Spec (S ⊗[R] H)` is the scalar
  extension of the Lie algebra of `Spec H`.
* `Derivation.cotangentDualBaseChangeEquiv_bracket`: the comparison is a homomorphism of Lie
  algebras. `Derivation.lie_cotangentDualBaseChangeEquiv_tmul` computes the bracket of `s ⊗ x` and
  `t ⊗ y`.
* `Derivation.cotangentDualBaseChangeLieEquiv`: the comparison as an isomorphism of Lie algebras.
* `Derivation.cotangentDualTowerEquiv`: for an `S`-algebra `A`, the scalar extension to `A` of the
  Lie algebra of `Spec H` is that of the Lie algebra of `Spec (S ⊗[R] H)`. By
  `Derivation.tangentScalarExtensionEquiv_cotangentDualTowerEquiv` it is, for `A = S`, the extension
  of tangent vectors.
* `Derivation.cotangentDualBaseChangeEquiv_one_tmul_eq_zero_iff`: scalar extension along an
  injective map sends nonzero tangent vectors to nonzero tangent vectors.
* `Derivation.cotangentDualBaseChangeEquiv_tmul_apply_cotangentMap`: its value on the cotangent
  class of `1 ⊗ h`, which determines it (`TauCeti.Bialgebra.dual_ext_cotangentMap_one_tmul`).
* `Derivation.cotangentDualBaseChangeEquiv_tmul_apply_cotangentSpaceBaseChangeEquiv`: under the
  base change of cotangent spaces, `s ⊗ x` becomes `s` times the scalar extension of `x`.
* `Derivation.dualCotangentMap_map_cotangentDualBaseChangeEquiv_tmul`,
  `Derivation.dualCotangentMap_lid_symm_cotangentDualBaseChangeEquiv` and
  `Derivation.dualCotangentMap_baseChangeTowerBialgEquiv_cotangentDualBaseChangeEquiv_tmul`: the
  comparison is natural in `H`, trivial along the identity of `R`, and composes in stages.
* `Derivation.dualCotangentMap_map_cotangentDualBaseChangeEquiv_tmul_congr`: morphisms whose
  differentials agree at a tangent vector still do so after base change.
* `Derivation.dualCotangentMap_baseChangeTowerBialgEquiv_symm_cotangentDualBaseChangeEquiv`: along
  the inverse tower identification, base change maps the coefficients of `z`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §10.a.

The tensor calculation for compatibility with convolution follows the point comparison in
`TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic`.
-/

public section

namespace TauCeti

open TensorProduct

noncomputable section

variable {R K H : Type*} [CommRing R] [CommRing K] [CommRing H]
  [Algebra R K] [Bialgebra R H]

/-- The `K`-linear extension of a tangent vector, with its coefficient type transported. -/
private def extendTangentLinear (d : Derivation R H (Bialgebra.CounitAlgebra R H K)) :
    K ⊗[R] H →ₗ[K] Bialgebra.CounitAlgebra K (K ⊗[R] H) K :=
  (Bialgebra.CounitAlgebra.algEquivSelf K (K ⊗[R] H) K).symm.toLinearMap.comp
    (AlgebraTensorModule.lift (LinearMap.toSpanSingleton K (H →ₗ[R] K)
      ((Bialgebra.CounitAlgebra.algEquivSelf R H K).toLinearMap.comp d.toLinearMap)))

private theorem extendTangentLinear_tmul
    (d : Derivation R H (Bialgebra.CounitAlgebra R H K)) (a : K) (h : H) :
    Bialgebra.CounitAlgebra.algEquivSelf K (K ⊗[R] H) K
      (extendTangentLinear d (a ⊗ₜ[R] h)) =
      a * Bialgebra.CounitAlgebra.algEquivSelf R H K (d h) := by
  simp only [extendTangentLinear, LinearMap.comp_apply, AlgebraTensorModule.lift_tmul,
    LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.apply_symm_apply, smul_eq_mul, Derivation.coeFn_coe]

/-- Extend a counit-valued derivation to the base-changed coordinate algebra. -/
private def extendTangent (d : Derivation R H (Bialgebra.CounitAlgebra R H K)) :
    Derivation K (K ⊗[R] H) (Bialgebra.CounitAlgebra K (K ⊗[R] H) K) :=
  Derivation.mk' (extendTangentLinear d) fun x y ↦ by
    induction x using TensorProduct.inductionOn with
    | add x z hx hz => simp [add_mul, map_add, hx, hz, add_smul, smul_add]; abel
    | tmul a h =>
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => simp [mul_add, map_add, hy, hz, add_smul, smul_add]; abel
      | tmul b j =>
        apply (Bialgebra.CounitAlgebra.algEquivSelf K (K ⊗[R] H) K).injective
        simp only [Algebra.TensorProduct.tmul_mul_tmul, map_add,
          Bialgebra.CounitAlgebra.algEquivSelf_smul, extendTangentLinear_tmul,
          TensorProduct.counit_tmul, CommSemiring.counit_apply, d.leibniz]
        simp only [Algebra.algebraMap_self, RingHom.id_apply, Algebra.smul_def]
        ring

private theorem extendTangent_tmul
    (d : Derivation R H (Bialgebra.CounitAlgebra R H K)) (a : K) (h : H) :
    Bialgebra.CounitAlgebra.algEquivSelf K (K ⊗[R] H) K
      (extendTangent d (a ⊗ₜ[R] h)) = a * Bialgebra.CounitAlgebra.algEquivSelf R H K (d h) := by
  rw [extendTangent, Derivation.coe_mk']
  exact extendTangentLinear_tmul d a h

section

variable {R K H : Type*} [CommSemiring R] [CommSemiring K] [CommSemiring H]
  [Algebra R K] [Bialgebra R H]

/-- Restrict a tangent vector along the inclusion of the original coordinate algebra. -/
private def restrictTangent
    (d : Derivation K (K ⊗[R] H) (Bialgebra.CounitAlgebra K (K ⊗[R] H) K)) :
    Derivation R H (Bialgebra.CounitAlgebra R H K) :=
  -- Give the coefficient synonym the R-action through K. This is the action used
  -- both to restrict the derivation and to read its values in K.
  letI : Algebra R (Bialgebra.CounitAlgebra K (K ⊗[R] H) K) :=
    ((algebraMap K _).comp (algebraMap R K)).toAlgebra
  letI : IsScalarTower R K (Bialgebra.CounitAlgebra K (K ⊗[R] H) K) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : SMulCommClass R (K ⊗[R] H) (Bialgebra.CounitAlgebra K (K ⊗[R] H) K) :=
    SMulCommClass.of_commMonoid _ _ _
  Algebra.TensorProduct.includeRight.tangentAtCounit
    ((Bialgebra.CounitAlgebra.algEquivSelf K (K ⊗[R] H) K).toLinearMap.restrictScalars R)
    (by
      intro h x
      simp only [LinearMap.restrictScalars_apply, AlgEquiv.toLinearMap_apply,
        Bialgebra.CounitAlgebra.algEquivSelf_smul, Algebra.TensorProduct.includeRight_apply]
      simp only [TensorProduct.counit_tmul, CommSemiring.counit_apply, Algebra.smul_def, mul_one,
        Algebra.algebraMap_self, RingHom.id_apply]) (d.restrictScalars R)

private theorem restrictTangent_apply
    (d : Derivation K (K ⊗[R] H) (Bialgebra.CounitAlgebra K (K ⊗[R] H) K)) (h : H) :
    Bialgebra.CounitAlgebra.algEquivSelf R H K (restrictTangent d h) =
      Bialgebra.CounitAlgebra.algEquivSelf K (K ⊗[R] H) K (d (1 ⊗ₜ[R] h)) := by
  simp only [restrictTangent, AlgHom.algEquivSelf_tangentAtCounit_apply,
    LinearMap.restrictScalars_apply, AlgEquiv.toLinearMap_apply,
    Derivation.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply]

end

private theorem restrictTangent_extendTangent
    (d : Derivation R H (Bialgebra.CounitAlgebra R H K)) :
    restrictTangent (extendTangent d) = d := by
  ext h
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H K).injective
  rw [restrictTangent_apply, extendTangent_tmul, one_mul]

private theorem extendTangent_restrictTangent
    (d : Derivation K (K ⊗[R] H) (Bialgebra.CounitAlgebra K (K ⊗[R] H) K)) :
    extendTangent (restrictTangent d) = d := by
  ext h
  apply (Bialgebra.CounitAlgebra.algEquivSelf K (K ⊗[R] H) K).injective
  rw [extendTangent_tmul, restrictTangent_apply, one_mul]

/-- Restriction and extension identify coefficient-valued tangent vectors with tangent vectors
of the base-changed coordinate algebra. -/
private def tangentBaseChangeLinearEquiv :
    Derivation R H (Bialgebra.CounitAlgebra R H K) ≃ₗ[K]
      Derivation K (K ⊗[R] H) (Bialgebra.CounitAlgebra K (K ⊗[R] H) K) where
  toFun := extendTangent
  invFun := restrictTangent
  left_inv := restrictTangent_extendTangent
  right_inv := extendTangent_restrictTangent
  map_add' d e := by
    ext h
    apply (Bialgebra.CounitAlgebra.algEquivSelf K (K ⊗[R] H) K).injective
    simp only [_root_.add_apply, map_add, extendTangent_tmul, mul_add]
  map_smul' a d := by
    ext h
    apply (Bialgebra.CounitAlgebra.algEquivSelf K (K ⊗[R] H) K).injective
    simp only [RingHom.id_apply, algEquivSelf_derivation_smul_apply, extendTangent_tmul]
    ring

/-- The linear comparison applies by extending the tangent vector. -/
private theorem tangentBaseChangeLinearEquiv_apply
    (d : Derivation R H (Bialgebra.CounitAlgebra R H K)) :
    tangentBaseChangeLinearEquiv d = extendTangent d := rfl

/-- The inverse linear comparison applies by restricting the tangent vector. -/
private theorem tangentBaseChangeLinearEquiv_symm_apply
    (d : Derivation K (K ⊗[R] H) (Bialgebra.CounitAlgebra K (K ⊗[R] H) K)) :
    tangentBaseChangeLinearEquiv.symm d = restrictTangent d := rfl

private theorem restrictTangent_lie
    (d e : Derivation K (K ⊗[R] H) (Bialgebra.CounitAlgebra K (K ⊗[R] H) K)) :
    restrictTangent ⁅d, e⁆ = ⁅restrictTangent d, restrictTangent e⁆ := by
  ext h
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H K).injective
  rw [restrictTangent_apply, Derivation.bracket_apply, Derivation.bracket_apply]
  simp only [map_sub, TensorProduct.comul_tmul, CommSemiring.comul_apply]
  induction Coalgebra.comul (R := R) h using TensorProduct.inductionOn with
  | add x y hx hy =>
    simpa only [tmul_add, map_add, add_sub_add_comm] using congrArg₂ (· + ·) hx hy
  | tmul x y =>
    simp only [AlgebraTensorModule.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
      LinearMap.mul'_apply, Derivation.coeFn_coe, map_mul, restrictTangent_apply]

/-- The Lie algebra of a base-changed affine monoid is its coefficient-valued tangent Lie
algebra. The comparison preserves the convolution bracket and needs no flatness assumption. -/
def tangentBaseChangeLieEquiv :
    Derivation R H (Bialgebra.CounitAlgebra R H K) ≃ₗ⁅K⁆
      Derivation K (K ⊗[R] H) (Bialgebra.CounitAlgebra K (K ⊗[R] H) K) :=
  { tangentBaseChangeLinearEquiv with
    map_lie' := fun {d e} ↦ by
      apply tangentBaseChangeLinearEquiv.symm.injective
      exact (restrictTangent_extendTangent ⁅d, e⁆).trans
        ((congrArg₂ (fun x y ↦ ⁅x, y⁆)
          (restrictTangent_extendTangent d) (restrictTangent_extendTangent e)).symm.trans
            (restrictTangent_lie (extendTangent d) (extendTangent e)).symm) }

/-- Base change extends a tangent vector by `K`-linearity. -/
@[simp]
theorem tangentBaseChangeLieEquiv_tmul
    (d : Derivation R H (Bialgebra.CounitAlgebra R H K)) (a : K) (h : H) :
    tangentBaseChangeLieEquiv d (a ⊗ₜ[R] h) =
      (Bialgebra.CounitAlgebra.algEquivSelf K (K ⊗[R] H) K).symm
        (a * Bialgebra.CounitAlgebra.algEquivSelf R H K (d h)) := by
  apply (Bialgebra.CounitAlgebra.algEquivSelf K (K ⊗[R] H) K).injective
  rw [AlgEquiv.apply_symm_apply]
  -- The Lie comparison retains the underlying linear equivalence.
  change Bialgebra.CounitAlgebra.algEquivSelf K (K ⊗[R] H) K
    (tangentBaseChangeLinearEquiv d (a ⊗ₜ[R] h)) = _
  rw [tangentBaseChangeLinearEquiv_apply]
  exact extendTangent_tmul d a h

/-- The inverse Lie comparison restricts along `h ↦ 1 ⊗ h`. -/
@[simp]
theorem tangentBaseChangeLieEquiv_symm_apply
    (d : Derivation K (K ⊗[R] H) (Bialgebra.CounitAlgebra K (K ⊗[R] H) K)) (h : H) :
    tangentBaseChangeLieEquiv.symm d h =
      (Bialgebra.CounitAlgebra.algEquivSelf R H K).symm
        (Bialgebra.CounitAlgebra.algEquivSelf K (K ⊗[R] H) K (d (1 ⊗ₜ[R] h))) := by
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H K).injective
  rw [AlgEquiv.apply_symm_apply]
  -- The inverse Lie comparison retains the inverse linear equivalence.
  change Bialgebra.CounitAlgebra.algEquivSelf R H K
    (tangentBaseChangeLinearEquiv.symm d h) = _
  rw [tangentBaseChangeLinearEquiv_symm_apply]
  exact restrictTangent_apply d h

/-- **Real and imaginary parts of a tangent vector, for any basis.** If `K` has a finite basis `b`
over `R`, then a tangent vector of `K ⊗[R] H` over `K` is the combination with coefficients `b i` of
the extensions of tangent vectors of `H` over `R`, namely of its coordinates for `b`. For `ℂ` over
`ℝ` and the basis `1, i`, these are its real and imaginary part. -/
theorem sum_basis_smul_tangentBaseChangeLieEquiv {ι : Type*} [Fintype ι] (b : Module.Basis ι R K)
    (D : Derivation K (K ⊗[R] H) (Bialgebra.CounitAlgebra K (K ⊗[R] H) K)) :
    ∑ i, b i • tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId R K)
      (Derivation.mapValueLinear (b.coord i) (tangentBaseChangeLieEquiv.symm D))) = D := by
  have h : ∑ i, b i • Derivation.mapValue (Algebra.ofId R K)
      (Derivation.mapValueLinear (b.coord i) (tangentBaseChangeLieEquiv.symm D)) =
        tangentBaseChangeLieEquiv.symm D := by
    refine Derivation.ext fun h ↦ (Bialgebra.CounitAlgebra.algEquivSelf R H K).injective ?_
    rw [_root_.sum_apply, map_sum]
    simp only [algEquivSelf_derivation_smul_apply, Derivation.mapValue_apply,
      Bialgebra.CounitAlgebra.algEquivSelf_map, Derivation.algEquivSelf_mapValueLinear_apply,
      Algebra.ofId_apply, Module.Basis.coord_apply, mul_comm (b _), ← Algebra.smul_def, b.sum_repr]
  let e := (tangentBaseChangeLieEquiv (R := R) (K := K) (H := H)).toLinearEquiv
  -- `e` is linear for the scalar action in the Lie algebra structure of the tangent vectors. It is
  -- the action on derivations only after unfolding instances, so `map_smul` does not rewrite here.
  refine (Finset.sum_congr rfl fun i _ ↦ (e.map_smul (b i) _).symm).trans ?_
  rw [← map_sum, h, LieEquiv.coe_toLinearEquiv, LieEquiv.apply_symm_apply]

/-- **The comparison of tangent vectors is natural in the monoid**: for a bialgebra morphism
`φ : H →ₐc[R] L`, extending the pullback of a `K`-valued tangent vector `d` of `L` along `φ`
gives the pullback of the extension of `d` along the base change `id ⊗ φ`. -/
theorem _root_.BialgHom.tangentBaseChangeLieEquiv_derivationComp {L : Type*} [CommRing L]
    [Bialgebra R L] (φ : H →ₐc[R] L) (d : Derivation R L (Bialgebra.CounitAlgebra R L K)) :
    tangentBaseChangeLieEquiv (derivationComp φ d) =
      derivationComp (Bialgebra.TensorProduct.map (BialgHom.id K K) φ)
        (tangentBaseChangeLieEquiv d) := by
  rw [← LieEquiv.eq_symm_apply]
  ext h
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H K).injective
  -- The simp set is explicit: the default set erases the coefficient synonyms through
  -- `Bialgebra.CounitAlgebra.algEquivSelf_apply`, after which the two sides no longer match.
  simp only [tangentBaseChangeLieEquiv_symm_apply, tangentBaseChangeLieEquiv_tmul,
    algEquivSelf_derivationComp_apply, AlgEquiv.apply_symm_apply, BialgHom.coe_toAlgHom,
    Bialgebra.TensorProduct.map_tmul, BialgHom.id_apply, one_mul]

end

section ScalarExtension

variable (R K H : Type*) [CommRing R] [CommRing K] [CommRing H] [Algebra R K] [Bialgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- **The Lie algebra of a base change is the extension of scalars of the Lie algebra**, if the
cotangent space at the identity is finite projective. Both sides are Lie algebras of counit-valued
derivations; `Derivation.cotangentDualBaseChangeLieEquiv` is the version for the duals of the
cotangent spaces. -/
noncomputable def _root_.Derivation.tangentBaseChangeScalarLieEquiv :
    K ⊗[R] Derivation R H (Bialgebra.CounitAlgebra R H R) ≃ₗ⁅K⁆
      Derivation K (K ⊗[R] H) (Bialgebra.CounitAlgebra K (K ⊗[R] H) K) :=
  (LieEquiv.baseChange K Derivation.cotangentDualLieEquiv.symm).trans
    (Derivation.tangentScalarExtensionLieEquiv.trans tangentBaseChangeLieEquiv)

variable {R K H} in
/-- The tensor `a ⊗ d` corresponds to `a` times the `K`-linear extension of the tangent vector
`d`. -/
@[simp]
theorem _root_.Derivation.tangentBaseChangeScalarLieEquiv_tmul (a : K)
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) :
    Derivation.tangentBaseChangeScalarLieEquiv R K H (a ⊗ₜ d) =
      a • tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId R K) d) := by
  rw [Derivation.tangentBaseChangeScalarLieEquiv, LieEquiv.trans_apply, LieEquiv.trans_apply,
    LieEquiv.baseChange_tmul, Derivation.tangentScalarExtensionLieEquiv_apply,
    Derivation.tangentScalarExtensionEquiv_tmul, map_smul, ← Derivation.cotangentDualLieEquiv_apply,
    LieEquiv.apply_symm_apply]

variable {R K H} in
/-- **The two models of the Lie algebra are compatible with extension of scalars.** Under cotangent
duality, `Derivation.tangentBaseChangeScalarLieEquiv` corresponds to
`Derivation.tangentScalarExtensionEquiv`, followed by the extension of `K`-valued tangent vectors of
`H` to `K ⊗[R] H`. By `Derivation.cotangentLinearEquiv_cotangentDualBaseChangeEquiv` this is the
comparison `Derivation.cotangentDualBaseChangeEquiv` of the duals of the cotangent spaces. -/
theorem _root_.Derivation.tangentBaseChangeScalarLieEquiv_baseChange_cotangentLinearEquiv
    (x : K ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    Derivation.tangentBaseChangeScalarLieEquiv R K H
        ((Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).baseChange R K _ _ x) =
      tangentBaseChangeLieEquiv (Derivation.tangentScalarExtensionEquiv x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    rw [LinearEquiv.baseChange_tmul, Derivation.tangentBaseChangeScalarLieEquiv_tmul,
      Derivation.tangentScalarExtensionEquiv_tmul, map_smul]

end ScalarExtension

/-- Extension of the ground field preserves the dimension of the Lie algebra of an affine
monoid. This compares the Lie algebras of the original and base-changed coordinate rings, not
merely their coefficient spaces. Without finiteness of the augmentation cotangent space, this is
an equality in Mathlib's finite-rank convention, where infinite-dimensional spaces have `finrank`
zero. -/
theorem finrank_lie_baseChange {k K H : Type*} [Field k] [Field K] [Algebra k K]
    [CommRing H] [Bialgebra k H] :
    Module.finrank K
        (Derivation K (K ⊗[k] H) (Bialgebra.CounitAlgebra K (K ⊗[k] H) K)) =
      Module.finrank k (Derivation k H (Bialgebra.CounitAlgebra k H k)) :=
  (tangentBaseChangeLieEquiv (R := k) (K := K) (H := H)).toLinearEquiv.finrank_eq.symm.trans
    Derivation.finrank_tangent_baseChange

/-- Extension of the ground field preserves and reflects nondegeneracy of the Killing form of the
Lie algebra of an affine monoid: the Lie algebra of `K ⊗[k] H` has nondegenerate Killing form
exactly when `Lie(G)` does. When the augmentation cotangent space is infinite-dimensional, neither
Lie algebra is Killing in Mathlib's convention, where the trace on a module without a finite
basis is zero. -/
theorem isKilling_lie_baseChange_iff {k K H : Type*} [Field k] [Field K] [Algebra k K]
    [CommRing H] [Bialgebra k H] :
    LieAlgebra.IsKilling K
        (Derivation K (K ⊗[k] H) (Bialgebra.CounitAlgebra K (K ⊗[k] H) K)) ↔
      LieAlgebra.IsKilling k (Derivation k H (Bialgebra.CounitAlgebra k H k)) := by
  by_cases hV : Module.Finite k (Bialgebra.CotangentSpace k H)
  · let e := Derivation.tangentBaseChangeScalarLieEquiv k K H
    constructor
    · intro
      exact (isKilling_baseChange_iff k K _).1 (LieAlgebra.isKilling_of_equiv e.symm)
    · intro hk
      have := (isKilling_baseChange_iff k K _).2 hk
      exact LieAlgebra.isKilling_of_equiv e
  · refine iff_of_false (fun hK ↦ hV ?_) (fun hk ↦ hV ?_)
    · have := finite_of_isKilling (R := K)
        (L := Derivation K (K ⊗[k] H) (Bialgebra.CounitAlgebra K (K ⊗[k] H) K))
      have hdual : Module.Finite K (K ⊗[k] Bialgebra.CotangentSpace k H →ₗ[K] K) :=
        Module.Finite.equiv
          ((tangentBaseChangeLieEquiv (R := k) (K := K) (H := H)).toLinearEquiv.symm.trans
            ((Derivation.cotangentLinearEquiv (R := k) (A := H) (B := K)).symm.trans
              (LinearMap.liftBaseChangeEquiv K)))
      have : Module.Finite K (K ⊗[k] Bialgebra.CotangentSpace k H) :=
        (Module.finite_dual_iff K).1 hdual
      exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat K
    · have := finite_of_isKilling (R := k) (L := Derivation k H (Bialgebra.CounitAlgebra k H k))
      exact (Module.finite_dual_iff k).1
        (Module.Finite.equiv Derivation.cotangentDualLieEquiv.symm.toLinearEquiv)

end TauCeti

namespace TauCeti.Bialgebra

open scoped _root_.TensorProduct

variable {R S H : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing H] [Bialgebra R H]

/-- The cotangent class of `s ⊗ h` in the cotangent space of `S ⊗[R] H` over `S` is `s` times the
class of `1 ⊗ h`. -/
theorem cotangentMap_tmul (s : S) (h : H) :
    Bialgebra.cotangentMap S (S ⊗[R] H) (s ⊗ₜ h) =
      s • Bialgebra.cotangentMap S (S ⊗[R] H) (1 ⊗ₜ h) := by
  rw [← LinearMap.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- **A tangent vector of `Spec (S ⊗[R] H)` is determined by its values on `1 ⊗ H`**: two linear
functionals on the cotangent space of `S ⊗[R] H` over `S` agree once they agree on the cotangent
classes of the elements `1 ⊗ h`. -/
theorem dual_ext_cotangentMap_one_tmul
    {f g : Module.Dual S (Bialgebra.CotangentSpace S (S ⊗[R] H))}
    (hfg : ∀ h : H, f (Bialgebra.cotangentMap S (S ⊗[R] H) (1 ⊗ₜ h)) =
      g (Bialgebra.cotangentMap S (S ⊗[R] H) (1 ⊗ₜ h))) :
    f = g := by
  ext c
  obtain ⟨y, rfl⟩ := Bialgebra.cotangentMap_surjective S (S ⊗[R] H) c
  induction y using TensorProduct.inductionOn with
  | tmul s h => rw [cotangentMap_tmul, LinearMap.map_smul, LinearMap.map_smul, hfg]
  | add y z hy hz => simp only [map_add, hy, hz]

/-- **The invariant vector field of an extended tangent vector, in coordinates.** For an `S`-valued
tangent vector `d` of `H`, the left-invariant derivation of its extension to `S ⊗[R] H` sends
`s ⊗ h` to `s • ∑ d(h₍₂₎) ⊗ h₍₁₎`. -/
theorem leftInvariantDerivation_tangentBaseChangeLieEquiv_tmul
    (d : Derivation R H (CounitAlgebra R H S)) (s : S) (h : H) :
    leftInvariantDerivation (tangentBaseChangeLieEquiv d) (s ⊗ₜ[R] h) =
      s • _root_.TensorProduct.comm R H S (((CounitAlgebra.algEquivSelf R H S).toLinearMap ∘ₗ
        d.toLinearMap).lTensor H (Coalgebra.comul h)) := by
  rw [leftInvariantDerivation_apply]
  simp only [TensorProduct.comul_tmul, CommSemiring.comul_apply]
  induction Coalgebra.comul (R := R) h using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, smul_add, hx, hy]
  | tmul x y =>
    -- The simp set is explicit: the general simp set would erase the coefficient synonyms.
    simp only [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
      LinearMap.tensorComponent_tmul, LinearMap.comp_apply, Derivation.coeFn_coe,
      AlgEquiv.toLinearMap_apply, tangentBaseChangeLieEquiv_tmul, AlgEquiv.apply_symm_apply,
      LinearMap.lTensor_tmul, TensorProduct.comm_tmul, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one, mul_comm s]

/-- **The invariant vector field of a base-changed tangent vector is the scalar extension of the
invariant vector field**: if `D` is the left-invariant derivation of `d`, the left-invariant
derivation of the `S`-linear extension of `d` to `S ⊗[R] H` is `Derivation.baseChange` of `D`,
which sends `s ⊗ h` to `s ⊗ D h`. -/
@[simp]
theorem leftInvariantDerivation_tangentBaseChangeLieEquiv_mapValue
    (d : Derivation R H (CounitAlgebra R H R)) :
    leftInvariantDerivation
        (tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId R S) d)) =
      (leftInvariantDerivation d).baseChange S := by
  refine Derivation.baseChange_ext fun h ↦ ?_
  rw [Derivation.baseChange_tmul, leftInvariantDerivation_tangentBaseChangeLieEquiv_tmul,
    leftInvariantDerivation_apply, one_smul]
  induction Coalgebra.comul (R := R) h using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul x y =>
    -- The simp set is explicit: the general simp set would erase the coefficient synonyms.
    simp only [LinearMap.lTensor_tmul, TensorProduct.comm_tmul, LinearMap.tensorComponent_tmul,
      LinearMap.comp_apply, Derivation.coeFn_coe, AlgEquiv.toLinearMap_apply]
    rw [Derivation.mapValue_apply, CounitAlgebra.algEquivSelf_map, Algebra.ofId_apply,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]

/-- **Invariant vector fields are natural in the value algebra**: for a homomorphism
`φ : A →ₐ[R] B` of commutative `R`-algebras and an `A`-valued tangent vector `d` of `H`, the ring
homomorphism `φ ⊗ id : A ⊗[R] H → B ⊗[R] H` intertwines the left-invariant derivation of the
extension of `d` with that of the extension of `φ ∘ d`. -/
theorem _root_.AlgHom.map_leftInvariantDerivation_tangentBaseChangeLieEquiv {A B : Type*}
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (d : Derivation R H (CounitAlgebra R H A)) (x : A ⊗[R] H) :
    Algebra.TensorProduct.map φ (AlgHom.id R H)
        (leftInvariantDerivation (tangentBaseChangeLieEquiv d) x) =
      leftInvariantDerivation (tangentBaseChangeLieEquiv (Derivation.mapValue φ d))
        (Algebra.TensorProduct.map φ (AlgHom.id R H) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a h =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
      leftInvariantDerivation_tangentBaseChangeLieEquiv_tmul,
      leftInvariantDerivation_tangentBaseChangeLieEquiv_tmul]
    have hd : (CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        (Derivation.mapValue φ d).toLinearMap =
          φ.toLinearMap ∘ₗ (CounitAlgebra.algEquivSelf R H A).toLinearMap ∘ₗ d.toLinearMap := by
      rw [← Derivation.mapValueLinear_toLinearMap]
      exact LinearMap.ext (Derivation.algEquivSelf_mapValueLinear_apply φ.toLinearMap d)
    rw [← AlgHom.coe_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
      TensorProduct.AlgebraTensorModule.map_eq, AlgHom.tensorProduct_map_smul,
      AlgHom.toLinearMap_id, ← LinearMap.rTensor_def, LinearMap.rTensor_comm,
      ← LinearMap.lTensor_comp_apply, hd]

/-- The iterated left-invariant derivations of the extensions of coefficient-valued tangent
vectors are natural in the value algebra. -/
theorem _root_.AlgHom.map_iterate_leftInvariantDerivation_tangentBaseChangeLieEquiv
    {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (d : Derivation R H (CounitAlgebra R H A)) (n : ℕ) (x : A ⊗[R] H) :
    Algebra.TensorProduct.map φ (AlgHom.id R H)
        ((leftInvariantDerivation (tangentBaseChangeLieEquiv d))^[n] x) =
      (leftInvariantDerivation (tangentBaseChangeLieEquiv (Derivation.mapValue φ d)))^[n]
        (Algebra.TensorProduct.map φ (AlgHom.id R H) x) :=
  Function.Semiconj.iterate_right
    (φ.map_leftInvariantDerivation_tangentBaseChangeLieEquiv d) n x

/-- **Local nilpotence of invariant vector fields passes along a homomorphism of value
algebras.** Let `φ : A →ₐ[R] B` be a homomorphism of commutative `R`-algebras and `d` an
`A`-valued tangent vector of `H`. If the left-invariant derivation of the extension of `d` to
`A ⊗[R] H` is locally nilpotent, so is that of the extension of `φ ∘ d` to `B ⊗[R] H`. -/
theorem _root_.AlgHom.exists_iterate_leftInvariantDerivation_mapValue_eq_zero {A B : Type*}
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    {d : Derivation R H (CounitAlgebra R H A)}
    (hd : ∀ x : A ⊗[R] H, ∃ n,
      (leftInvariantDerivation (tangentBaseChangeLieEquiv d))^[n] x = 0) (y : B ⊗[R] H) :
    ∃ n, (leftInvariantDerivation
      (tangentBaseChangeLieEquiv (Derivation.mapValue φ d)))^[n] y = 0 := by
  -- Over `B` the algebra `B ⊗[R] H` is generated by the elements `1 ⊗ h`, and these are the
  -- images under `φ ⊗ id` of elements killed by an iterate.
  refine Derivation.exists_iterate_eq_zero_of_adjoin_eq_top _
    (Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (R := R) (A := B) Set.univ
      (Algebra.adjoin_univ R H)) ?_ y
  rintro _ ⟨h, -, rfl⟩
  obtain ⟨n, hn⟩ := hd (1 ⊗ₜ[R] h)
  have hφ := φ.map_iterate_leftInvariantDerivation_tangentBaseChangeLieEquiv d n (1 ⊗ₜ[R] h)
  rw [hn, map_zero, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply] at hφ
  exact ⟨n, hφ.symm⟩

end TauCeti.Bialgebra

namespace Derivation

open TauCeti
open scoped TensorProduct

variable {R S H : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing H] [Bialgebra R H]

variable [Module.Finite R (Bialgebra.CotangentSpace R H)]

/-- **Coefficient-valued tangent vectors with locally nilpotent vector fields are `ad`-nilpotent.**
Let the cotangent space at the identity of `H` be a finite module, and let `d` be an `S`-valued
tangent vector of `H`. If the left-invariant derivation of the extension of `d` to `S ⊗[R] H` is
locally nilpotent, then `ad d` is nilpotent. -/
theorem isNilpotent_ad_of_forall_exists_iterate_leftInvariantDerivation_baseChange_eq_zero
    {d : Derivation R H (Bialgebra.CounitAlgebra R H S)}
    (hd : ∀ x, ∃ n, (Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv d))^[n] x = 0) :
    IsNilpotent (LieAlgebra.ad R _ d) := by
  have := Module.Finite.equiv (Bialgebra.cotangentSpaceBaseChangeEquiv R S H)
  obtain ⟨n, hn⟩ := (tangentBaseChangeLieEquiv.isNilpotent_ad_apply_iff d).1
    (isNilpotent_ad_of_forall_exists_iterate_leftInvariantDerivation_eq_zero hd)
  exact ⟨n, LinearMap.ext fun e ↦ by
    rw [ad_pow_apply_eq_ad_pow_apply R S, hn, LinearMap.zero_apply, LinearMap.zero_apply]⟩

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

variable (R S H) in
/-- **Base change of the Lie algebra.** The Lie algebra of `Spec (S ⊗[R] H)` over `S` is the
scalar extension of the Lie algebra of `Spec H`. The comparison extends a tangent vector of `H`
`S`-linearly to `S ⊗[R] H`, through coefficient-valued tangent vectors. -/
noncomputable def cotangentDualBaseChangeEquiv :
    S ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H) ≃ₗ[S]
      Module.Dual S (Bialgebra.CotangentSpace S (S ⊗[R] H)) :=
  (tangentScalarExtensionEquiv (R := R) (A := H) (B := S)).trans
    ((tangentBaseChangeLieEquiv (R := R) (K := S) (H := H)).toLinearEquiv.trans
      (cotangentLinearEquiv (R := S) (A := S ⊗[R] H) (B := S)).symm)

/-- Under cotangent duality, the comparison of Lie algebras is the extension of tangent vectors
from `H` to `S ⊗[R] H`. -/
@[simp]
theorem cotangentLinearEquiv_cotangentDualBaseChangeEquiv
    (z : S ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    cotangentLinearEquiv (R := S) (A := S ⊗[R] H) (B := S) (cotangentDualBaseChangeEquiv R S H z) =
      tangentBaseChangeLieEquiv (R := R) (K := S) (H := H)
        (tangentScalarExtensionEquiv (R := R) (A := H) (B := S) z) := by
  simp only [cotangentDualBaseChangeEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LieEquiv.coe_toLinearEquiv]

/-- The comparison of Lie algebras is a homomorphism of Lie algebras, for the bracket of the scalar
extension on its source. -/
@[simp]
theorem cotangentDualBaseChangeEquiv_bracket
    (y z : S ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    cotangentDualBaseChangeEquiv R S H ⁅y, z⁆ =
      ⁅cotangentDualBaseChangeEquiv R S H y, cotangentDualBaseChangeEquiv R S H z⁆ := by
  apply (cotangentLinearEquiv (B := S)).injective
  simp only [cotangentLinearEquiv_cotangentDualBaseChangeEquiv, cotangentLinearEquiv_bracket,
    tangentScalarExtensionEquiv_bracket, LieEquiv.map_lie]

variable (R S H) in
/-- **Base change of the Lie algebra**, as an isomorphism of Lie algebras: the linear equivalence
`Derivation.cotangentDualBaseChangeEquiv` with its compatibility with the brackets. -/
noncomputable def cotangentDualBaseChangeLieEquiv :
    S ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H) ≃ₗ⁅S⁆
      Module.Dual S (Bialgebra.CotangentSpace S (S ⊗[R] H)) :=
  { cotangentDualBaseChangeEquiv R S H with
    map_lie' := fun {y z} ↦ cotangentDualBaseChangeEquiv_bracket y z }

/-- The isomorphism of Lie algebras has the linear equivalence `cotangentDualBaseChangeEquiv` as its
underlying map. -/
@[simp]
theorem cotangentDualBaseChangeLieEquiv_apply
    (z : S ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    cotangentDualBaseChangeLieEquiv R S H z = cotangentDualBaseChangeEquiv R S H z :=
  (rfl)

/-- The inverse isomorphism of Lie algebras has the inverse of `cotangentDualBaseChangeEquiv` as its
underlying map. -/
@[simp]
theorem cotangentDualBaseChangeLieEquiv_symm_apply
    (x : Module.Dual S (Bialgebra.CotangentSpace S (S ⊗[R] H))) :
    (cotangentDualBaseChangeLieEquiv R S H).symm x =
      (cotangentDualBaseChangeEquiv R S H).symm x := by
  rw [LieEquiv.symm_apply_eq, cotangentDualBaseChangeLieEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The bracket of the scalar extensions `s ⊗ x` and `t ⊗ y` of two tangent vectors is
`(s * t) ⊗ ⁅x, y⁆`. -/
@[simp]
theorem lie_cotangentDualBaseChangeEquiv_tmul (s t : S)
    (x y : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    ⁅cotangentDualBaseChangeEquiv R S H (s ⊗ₜ x), cotangentDualBaseChangeEquiv R S H (t ⊗ₜ y)⁆ =
      cotangentDualBaseChangeEquiv R S H ((s * t) ⊗ₜ ⁅x, y⁆) := by
  rw [← cotangentDualBaseChangeEquiv_bracket, LieAlgebra.ExtendScalars.bracket_tmul]

variable (R S H) in
/-- **The Lie algebra of a base change, with coefficients.** For an `S`-algebra `A`, the scalar
extension `A ⊗[R] 𝔤` of the Lie algebra of `Spec H` is the scalar extension `A ⊗[S] 𝔤_S` of the Lie
algebra of `Spec (S ⊗[R] H)`. -/
noncomputable def cotangentDualTowerEquiv (A : Type*) [CommRing A] [Algebra S A] [Algebra R A]
    [IsScalarTower R S A] :
    A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H) ≃ₗ⁅A⁆
      A ⊗[S] Module.Dual S (Bialgebra.CotangentSpace S (S ⊗[R] H)) :=
  (LieAlgebra.ExtendScalars.cancelBaseChange R S A _).symm.trans
    (LieEquiv.baseChange A
      { cotangentDualBaseChangeEquiv R S H with
        map_lie' := cotangentDualBaseChangeEquiv_bracket _ _ })

section Tower

variable {A : Type*} [CommRing A] [Algebra S A] [Algebra R A] [IsScalarTower R S A]

/-- The underlying map of `cotangentDualTowerEquiv` is the identification of `A ⊗[R] 𝔤` with
`A ⊗[S] (S ⊗[R] 𝔤)`, followed by the scalar extension of `cotangentDualBaseChangeEquiv`. -/
theorem cotangentDualTowerEquiv_apply (z : A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    cotangentDualTowerEquiv R S H A z = (cotangentDualBaseChangeEquiv R S H).baseChange S A _ _
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange R S A A _).symm z) := by
  have hz : (TensorProduct.AlgebraTensorModule.cancelBaseChange R S A A _).symm z =
      (LieAlgebra.ExtendScalars.cancelBaseChange R S A _).symm z := by
    rw [LinearEquiv.symm_apply_eq, ← LieAlgebra.ExtendScalars.cancelBaseChange_apply,
      LieEquiv.apply_symm_apply]
  rw [cotangentDualTowerEquiv, LieEquiv.trans_apply, LieEquiv.baseChange_apply, hz]
  -- The linear map of the Lie equivalence is `cotangentDualBaseChangeEquiv` by definition.
  rfl

/-- The comparison sends `a ⊗ x` to `a ⊗ x_S`, where `x_S` is the scalar extension of the tangent
vector `x`. -/
@[simp]
theorem cotangentDualTowerEquiv_tmul (a : A) (x : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    cotangentDualTowerEquiv R S H A (a ⊗ₜ x) =
      a ⊗ₜ cotangentDualBaseChangeEquiv R S H (1 ⊗ₜ x) := by
  rw [cotangentDualTowerEquiv_apply, TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    LinearEquiv.baseChange_tmul]

/-- The inverse of the comparison sends `a ⊗ (s ⊗ x)`, for a tangent vector `s ⊗ x` of the base
change, to `(s • a) ⊗ x`. -/
@[simp]
theorem cotangentDualTowerEquiv_symm_tmul (a : A) (s : S)
    (x : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    (cotangentDualTowerEquiv R S H A).symm (a ⊗ₜ cotangentDualBaseChangeEquiv R S H (s ⊗ₜ x)) =
      (s • a) ⊗ₜ x := by
  rw [LieEquiv.symm_apply_eq, cotangentDualTowerEquiv_tmul, TensorProduct.smul_tmul,
    ← _root_.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The comparison is natural in the coefficient algebra `A`. -/
theorem rTensor_cotangentDualTowerEquiv {B : Type*} [CommRing B] [Algebra S B] [Algebra R B]
    [IsScalarTower R S B] (f : A →ₐ[S] B)
    (z : A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    f.toLinearMap.rTensor _ (cotangentDualTowerEquiv R S H A z) =
      cotangentDualTowerEquiv R S H B ((f.restrictScalars R).toLinearMap.rTensor _ z) := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x => simp

end Tower

/-- Along an injective scalar map, the scalar extension of a tangent vector vanishes exactly
when the vector does. -/
@[simp↓]
theorem cotangentDualBaseChangeEquiv_one_tmul_eq_zero_iff [FaithfulSMul R S]
    {x : Module.Dual R (Bialgebra.CotangentSpace R H)} :
    cotangentDualBaseChangeEquiv R S H (1 ⊗ₜ x) = 0 ↔ x = 0 := by
  rw [LinearEquiv.map_eq_zero_iff, ← TensorProduct.mk_apply]
  exact map_eq_zero_iff _ (Module.Flat.tensorProduct_mk_injective R _ S)

/-- The base-changed functional `s ⊗ x` takes the value `s * x (dh)` on the cotangent class of
`1 ⊗ h`. These classes span the cotangent space of `S ⊗[R] H` over `S`, so this determines the
comparison. -/
@[simp]
theorem cotangentDualBaseChangeEquiv_tmul_apply_cotangentMap (s : S)
    (x : Module.Dual R (Bialgebra.CotangentSpace R H)) (h : H) :
    cotangentDualBaseChangeEquiv R S H (s ⊗ₜ x)
        (Bialgebra.cotangentMap S (S ⊗[R] H) (1 ⊗ₜ h)) =
      s * algebraMap R S (x (Bialgebra.cotangentMap R H h)) := by
  rw [← cotangentLinearEquiv_apply_apply, ← algEquivSelf_tangentScalarExtensionEquiv_tmul_apply]
  simp only [cotangentDualBaseChangeEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LieEquiv.coe_toLinearEquiv, tangentBaseChangeLieEquiv_tmul, one_mul,
    Bialgebra.CounitAlgebra.algEquivSelf_symm_apply]

section Tower

variable {A : Type*} [CommRing A] [Algebra S A] [Algebra R A] [IsScalarTower R S A]

/-- Transported through the base-change comparison, an `A`-valued tangent vector of `H` becomes the
`A`-valued tangent vector of `S ⊗[R] H` whose value on `1 ⊗ h` is its value on `h`. -/
theorem algEquivSelf_tangentScalarExtensionEquiv_cotangentDualTowerEquiv_apply_one_tmul
    (z : A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) (h : H) :
    Bialgebra.CounitAlgebra.algEquivSelf S (S ⊗[R] H) A
        (tangentScalarExtensionEquiv (R := S) (A := S ⊗[R] H) (B := A)
          (cotangentDualTowerEquiv R S H A z) (1 ⊗ₜ h)) =
      Bialgebra.CounitAlgebra.algEquivSelf R H A
        (tangentScalarExtensionEquiv (R := R) (A := H) (B := A) z h) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, _root_.add_apply, hx, hy]
  | tmul a x =>
    rw [cotangentDualTowerEquiv_tmul, algEquivSelf_tangentScalarExtensionEquiv_tmul_apply,
      cotangentDualBaseChangeEquiv_tmul_apply_cotangentMap,
      algEquivSelf_tangentScalarExtensionEquiv_tmul_apply, one_mul,
      ← IsScalarTower.algebraMap_apply]

/-- For `A = S`, the comparison `cotangentDualTowerEquiv` is the extension of tangent vectors from
`H` to `S ⊗[R] H`. -/
theorem tangentScalarExtensionEquiv_cotangentDualTowerEquiv
    (z : S ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    tangentScalarExtensionEquiv (R := S) (A := S ⊗[R] H) (B := S)
        (cotangentDualTowerEquiv R S H S z) =
      tangentBaseChangeLieEquiv (tangentScalarExtensionEquiv (R := R) (A := H) (B := S) z) := by
  rw [← LieEquiv.symm_apply_eq]
  ext h
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H S).injective
  rw [tangentBaseChangeLieEquiv_symm_apply, AlgEquiv.apply_symm_apply,
    algEquivSelf_tangentScalarExtensionEquiv_cotangentDualTowerEquiv_apply_one_tmul]

end Tower

/-- If the cotangent space of `H` is finite projective, then the functional that `s ⊗ x` gives on
the cotangent space of `S ⊗[R] H`, evaluated at the image of `c`, is `s` times the scalar extension
of `x` at `c`. -/
@[simp]
theorem cotangentDualBaseChangeEquiv_tmul_apply_cotangentSpaceBaseChangeEquiv (s : S)
    (x : Module.Dual R (Bialgebra.CotangentSpace R H))
    (c : S ⊗[R] Bialgebra.CotangentSpace R H) :
    cotangentDualBaseChangeEquiv R S H (s ⊗ₜ x) (Bialgebra.cotangentSpaceBaseChangeEquiv R S H c) =
      s * x.baseChange S c := by
  induction c with
  | tmul t v =>
    obtain ⟨h, rfl⟩ := Bialgebra.cotangentMap_surjective R H v
    rw [Bialgebra.cotangentSpaceBaseChangeEquiv_tmul_cotangentMap, LinearMap.map_smul,
      cotangentDualBaseChangeEquiv_tmul_apply_cotangentMap, Module.Dual.baseChange_apply_tmul,
      smul_eq_mul, Algebra.smul_def]
    ring
  | add c c' hc hc' => simp only [map_add, hc, hc', mul_add]

/-- The tangent vector of `Spec (S ⊗[R] H)` attached to the scalar extension `s ⊗ x` takes the
value `s * x (dh)` on `1 ⊗ h`, after identifying counit-valued coefficients with `S`. -/
theorem algEquivSelf_cotangentLinearEquiv_cotangentDualBaseChangeEquiv_tmul_apply (s : S)
    (x : Module.Dual R (Bialgebra.CotangentSpace R H)) (h : H) :
    Bialgebra.CounitAlgebra.algEquivSelf S (S ⊗[R] H) S
        (cotangentLinearEquiv (B := S) (cotangentDualBaseChangeEquiv R S H (s ⊗ₜ x)) (1 ⊗ₜ h)) =
      s * algebraMap R S (x (Bialgebra.cotangentMap R H h)) := by
  rw [algEquivSelf_cotangentLinearEquiv_apply, cotangentDualBaseChangeEquiv_tmul_apply_cotangentMap]

/-- **The comparison of Lie algebras is natural**: for a bialgebra morphism `φ : H →ₐc[R] L`, the
differential of its base change `id ⊗ φ` corresponds to the scalar extension of the differential
of `φ`. -/
theorem dualCotangentMap_map_cotangentDualBaseChangeEquiv_tmul {L : Type*} [CommRing L]
    [Bialgebra R L] [Module.Finite R (Bialgebra.CotangentSpace R L)]
    [Module.Projective R (Bialgebra.CotangentSpace R L)] (φ : H →ₐc[R] L) (s : S)
    (x : Module.Dual R (Bialgebra.CotangentSpace R L)) :
    dualCotangentMap (Bialgebra.TensorProduct.map (BialgHom.id S S) φ)
        (cotangentDualBaseChangeEquiv R S L (s ⊗ₜ x)) =
      cotangentDualBaseChangeEquiv R S H (s ⊗ₜ dualCotangentMap φ x) := by
  refine Bialgebra.dual_ext_cotangentMap_one_tmul fun h ↦ ?_
  rw [dualCotangentMap_apply_cotangentMap, Bialgebra.TensorProduct.map_tmul, BialgHom.id_apply,
    cotangentDualBaseChangeEquiv_tmul_apply_cotangentMap,
    cotangentDualBaseChangeEquiv_tmul_apply_cotangentMap, dualCotangentMap_apply_cotangentMap]

/-- If the differentials of two bialgebra morphisms `φ` and `ψ` agree at a tangent vector `x`, then
the differentials of their base changes agree at every multiple `s ⊗ x` of its scalar extension.
Unlike `dualCotangentMap_map_cotangentDualBaseChangeEquiv_tmul`, this requires no finiteness of the
source `L` of the morphisms. -/
theorem dualCotangentMap_map_cotangentDualBaseChangeEquiv_tmul_congr {L : Type*} [CommRing L]
    [Bialgebra R L] {φ ψ : L →ₐc[R] H} {x : Module.Dual R (Bialgebra.CotangentSpace R H)}
    (h : dualCotangentMap φ x = dualCotangentMap ψ x) (s : S) :
    dualCotangentMap (Bialgebra.TensorProduct.map (BialgHom.id S S) φ)
        (cotangentDualBaseChangeEquiv R S H (s ⊗ₜ x)) =
      dualCotangentMap (Bialgebra.TensorProduct.map (BialgHom.id S S) ψ)
        (cotangentDualBaseChangeEquiv R S H (s ⊗ₜ x)) := by
  refine Bialgebra.dual_ext_cotangentMap_one_tmul fun y ↦ ?_
  have hy := DFunLike.congr_fun h (Bialgebra.cotangentMap R L y)
  rw [dualCotangentMap_apply_cotangentMap, dualCotangentMap_apply_cotangentMap] at hy
  simp only [dualCotangentMap_apply_cotangentMap, Bialgebra.TensorProduct.map_tmul,
    BialgHom.id_apply, cotangentDualBaseChangeEquiv_tmul_apply_cotangentMap, hy]

/-- **Base change along the identity is trivial on Lie algebras**: across the identification
`H ≃ R ⊗[R] H`, the comparison of Lie algebras is the identification
`R ⊗[R] Lie(G) ≃ Lie(G)`. -/
theorem dualCotangentMap_lid_symm_cotangentDualBaseChangeEquiv
    (z : R ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    dualCotangentMap (Bialgebra.TensorProduct.lid R H).symm.toBialgHom
        (cotangentDualBaseChangeEquiv R R H z) =
      TensorProduct.lid R _ z := by
  induction z using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul c x =>
    ext v
    obtain ⟨h, rfl⟩ := Bialgebra.cotangentMap_surjective R H v
    rw [dualCotangentMap_apply_cotangentMap, BialgEquiv.coe_toBialgHom,
      Bialgebra.TensorProduct.lid_symm_apply, cotangentDualBaseChangeEquiv_tmul_apply_cotangentMap,
      TensorProduct.lid_tmul, LinearMap.smul_apply, smul_eq_mul, Algebra.algebraMap_self,
      RingHom.id_apply]

/-- **The comparison of Lie algebras composes in stages.** For a tower `R → S → T`, extending a
tangent vector of `Spec H` to `Spec (S ⊗[R] H)` and then to `Spec (T ⊗[S] (S ⊗[R] H))` agrees,
across the tower identification `T ⊗[S] (S ⊗[R] H) ≃ T ⊗[R] H`, with extending it to
`Spec (T ⊗[R] H)` in one step. -/
theorem dualCotangentMap_baseChangeTowerBialgEquiv_cotangentDualBaseChangeEquiv_tmul
    {T : Type*} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (t : T) (x : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    dualCotangentMap (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R S H T).toBialgHom
        (cotangentDualBaseChangeEquiv R T H (t ⊗ₜ x)) =
      cotangentDualBaseChangeEquiv S T (S ⊗[R] H)
        (t ⊗ₜ cotangentDualBaseChangeEquiv R S H (1 ⊗ₜ x)) := by
  refine Bialgebra.dual_ext_cotangentMap_one_tmul fun y ↦ ?_
  rw [dualCotangentMap_apply_cotangentMap, cotangentDualBaseChangeEquiv_tmul_apply_cotangentMap]
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, mul_add, hy, hz]
  | tmul s h =>
    rw [BialgEquiv.coe_toBialgHom, TensorProduct.baseChangeTowerBialgEquiv_one_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.cotangentMap_tmul,
      LinearMap.map_smul, cotangentDualBaseChangeEquiv_tmul_apply_cotangentMap,
      Bialgebra.cotangentMap_tmul, LinearMap.map_smul,
      cotangentDualBaseChangeEquiv_tmul_apply_cotangentMap, smul_eq_mul, smul_eq_mul, one_mul,
      map_mul, IsScalarTower.coe_toAlgHom', IsScalarTower.algebraMap_apply R S T]
    ring

/-- **The comparison of Lie algebras composes in stages, along the inverse tower identification.**
For a tower `R → S → T`, let `z` be an element of the scalar extension to `S` of the Lie algebra of
`Spec H`. Extending the corresponding tangent vector of `Spec (S ⊗[R] H)` to
`Spec (T ⊗[S] (S ⊗[R] H))` agrees, across `T ⊗[R] H ≃ T ⊗[S] (S ⊗[R] H)`, with mapping the
coefficients of `z` to `T`. -/
theorem dualCotangentMap_baseChangeTowerBialgEquiv_symm_cotangentDualBaseChangeEquiv
    {T : Type*} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Module.Finite S (Bialgebra.CotangentSpace S (S ⊗[R] H))]
    [Module.Projective S (Bialgebra.CotangentSpace S (S ⊗[R] H))]
    (z : S ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    dualCotangentMap (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R S H T).symm.toBialgHom
        (cotangentDualBaseChangeEquiv S T (S ⊗[R] H)
          (1 ⊗ₜ cotangentDualBaseChangeEquiv R S H z)) =
      cotangentDualBaseChangeEquiv R T H
        (TensorProduct.map (IsScalarTower.toAlgHom R S T).toLinearMap .id z) := by
  refine Bialgebra.dual_ext_cotangentMap_one_tmul fun y ↦ ?_
  rw [dualCotangentMap_apply_cotangentMap, BialgEquiv.coe_toBialgHom,
    Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_symm_tmul,
    cotangentDualBaseChangeEquiv_tmul_apply_cotangentMap, one_mul]
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
  | tmul s x =>
    rw [TensorProduct.map_tmul, cotangentDualBaseChangeEquiv_tmul_apply_cotangentMap,
      cotangentDualBaseChangeEquiv_tmul_apply_cotangentMap, map_mul,
      ← IsScalarTower.algebraMap_apply]
    simp

end Derivation
