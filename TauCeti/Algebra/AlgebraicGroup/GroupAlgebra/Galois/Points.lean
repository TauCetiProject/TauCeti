/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Defs
public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Map
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.HomEquiv
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
import TauCeti.RingTheory.TensorProduct.LiftEquiv

/-!
# Points of a descended group algebra

Let `L/k` be a finite Galois extension, `M` an abelian group with Galois action `ρ`, and
`A` a commutative `L`-algebra with compatible `k`-algebra structure.
`Representation.groupAlgebraInvariantsPointsMulEquiv` identifies the `A`-valued points of
the descended group with homomorphisms from `M` to `Aˣ`. At `A = L` this gives the
identification in Kottwitz, *B(G) for all local and global fields*, §9.1, p. 43, where
the exponent group is torsion-free. Here `M` can have torsion.

Under these hypotheses,
`Representation.IntertwiningMap.groupAlgebraInvariantsPointsMulEquiv_mapDomain`
describes precomposition on exponents. `AlgHom.groupAlgebraInvariantsPointsMulEquiv_mapValue_apply`
describes a change of value algebra compatible with a Galois automorphism.
It specializes to `AlgHom.groupAlgebraInvariantsPointsMulEquiv_mapValue` for `L`-algebra maps
and `AlgEquiv.groupAlgebraInvariantsPointsMulEquiv_mapValue_algEquiv` for the action on `L`-points.

## References

* R. E. Kottwitz, *B(G) for all local and global fields*, §§2.2 and 9.1.
* The construction uses `TauCeti.MultiplicativeType.splitPointsMulEquiv` and
  `TauCeti.GaloisDescent.groupAlgebraInvariantsCharacterEquiv`.
-/

public section

open TauCeti.GaloisDescent TauCeti.MultiplicativeType WithConv

variable {k L M : Type*} [Field k] [Field L] [Algebra k L] [AddCommGroup M]
  [FiniteDimensional k L] [IsGalois k L] (ρ : Representation ℤ (L ≃ₐ[k] L) M)
  (A : Type*) [CommSemiring A] [Algebra k A] [Algebra L A] [IsScalarTower k L A]

namespace Representation

/-- For a commutative `L`-algebra `A` with compatible `k`-algebra structure, convolution
of `A`-valued points corresponds to pointwise multiplication of characters of `M`. -/
noncomputable def groupAlgebraInvariantsPointsMulEquiv :
    WithConv (groupAlgebraInvariants ρ →ₐ[k] A) ≃* (Multiplicative M →* Aˣ) :=
  (splitPointsMulEquiv A ρ.groupAlgebraInvariants_splitsOver).trans
    (groupAlgebraInvariantsCharacterEquiv ρ).monoidHomCongrLeft

/-- Evaluation at `m` is evaluation of the extended point on the inverse image of `X^m`. -/
@[simp]
theorem val_groupAlgebraInvariantsPointsMulEquiv_apply
    (b : WithConv (groupAlgebraInvariants ρ →ₐ[k] A)) (m : Multiplicative M) :
    (ρ.groupAlgebraInvariantsPointsMulEquiv A b m : A) =
      AlgHom.liftEquiv k L (groupAlgebraInvariants ρ) A b.ofConv
        ((groupAlgebraInvariantsBaseChangeBialgEquiv ρ).symm (MonoidAlgebra.single m 1)) := by
  simp [groupAlgebraInvariantsPointsMulEquiv]

/-- The point of a character evaluates the underlying group-algebra element. -/
@[simp]
theorem groupAlgebraInvariantsPointsMulEquiv_symm_apply
    (t : Multiplicative M →* Aˣ) (x : groupAlgebraInvariants ρ) :
    ((ρ.groupAlgebraInvariantsPointsMulEquiv A).symm t).ofConv x =
      TauCeti.DiagonalizableGroup.point (R := L) t x.val := by
  obtain ⟨b, rfl⟩ := (ρ.groupAlgebraInvariantsPointsMulEquiv A).surjective t
  let f := (AlgHom.liftEquiv k L (groupAlgebraInvariants ρ) A b.ofConv).comp
    (groupAlgebraInvariantsBaseChangeBialgEquiv ρ).symm.toAlgEquiv.toAlgHom
  have ht : ρ.groupAlgebraInvariantsPointsMulEquiv A b =
      TauCeti.DiagonalizableGroup.charOfPoint f := by
    refine MonoidHom.ext fun m ↦ Units.ext ?_
    simp [f]
  rw [MulEquiv.symm_apply_apply, ht, TauCeti.DiagonalizableGroup.point_charOfPoint]
  simp [f]

variable {A ρ} {N : Type*} [AddCommGroup N] {τ : Representation ℤ (L ≃ₐ[k] L) N}

/-- The map of points induced by an intertwiner is precomposition on characters. -/
@[simp↓]
theorem IntertwiningMap.groupAlgebraInvariantsPointsMulEquiv_mapDomain
    (f : IntertwiningMap ρ τ) (b : WithConv (groupAlgebraInvariants τ →ₐ[k] A)) :
    ρ.groupAlgebraInvariantsPointsMulEquiv A
        (BialgHom.mapDomain f.groupAlgebraInvariantsBialgHom b) =
      (τ.groupAlgebraInvariantsPointsMulEquiv A b).comp
        f.toLinearMap.toAddMonoidHom.toMultiplicative := by
  refine MonoidHom.ext fun m ↦ ?_
  simp only [groupAlgebraInvariantsPointsMulEquiv, MulEquiv.trans_apply,
    splitPointsMulEquiv_mapDomain A _ τ.groupAlgebraInvariants_splitsOver,
    MulEquiv.monoidHomCongrLeft_apply, MonoidHom.comp_apply]
  apply congrArg (splitPointsMulEquiv A τ.groupAlgebraInvariants_splitsOver b)
  apply (groupAlgebraInvariantsCharacterEquiv τ).injective
  simp [characterMap_def, f.groupAlgebraInvariantsCharacterEquiv_map]

end Representation

variable {A ρ} {B : Type*} [CommSemiring B] [Algebra k B] [Algebra L B] [IsScalarTower k L B]

/-- A coefficient map over `σ` transports characters by the inverse action on exponents.
The compatibility hypothesis depends on `σ`, so this is not a simplification rule. -/
theorem AlgHom.groupAlgebraInvariantsPointsMulEquiv_mapValue_apply
    (q : A →ₐ[k] B) (σ : L ≃ₐ[k] L)
    (hq : ∀ a, q (algebraMap L A a) = algebraMap L B (σ a))
    (b : WithConv (groupAlgebraInvariants ρ →ₐ[k] A)) (m : Multiplicative M) :
    ρ.groupAlgebraInvariantsPointsMulEquiv B (AlgHom.mapValue q b) m =
      Units.map (q : A →* B) (ρ.groupAlgebraInvariantsPointsMulEquiv A b
        (.ofAdd (ρ σ⁻¹ m.toAdd))) := by
  apply Units.ext
  have h := AlgHom.liftEquiv_rTensor_apply b.ofConv (σ : L →ₐ[k] L) q hq
    (σ⁻¹ • (groupAlgebraInvariantsCharacterEquiv ρ).symm m).val
  rw [TauCeti.ScalarAut.algebraTensorProductMap_eq_smul, ← TauCeti.ScalarAut.val_smul,
    smul_inv_smul, smul_groupAlgebraInvariantsCharacterEquiv_symm_apply] at h
  simpa only [Representation.val_groupAlgebraInvariantsPointsMulEquiv_apply,
    groupAlgebraInvariantsCharacterEquiv_symm_apply_val, Units.coe_map, MonoidHom.coe_ofClass,
    AlgHom.mapValue_apply, ofConv_toConv] using h

/-- An `L`-algebra map acts by postcomposition on characters. -/
@[simp↓]
theorem AlgHom.groupAlgebraInvariantsPointsMulEquiv_mapValue
    (f : A →ₐ[L] B) (b : WithConv (groupAlgebraInvariants ρ →ₐ[k] A)) :
    ρ.groupAlgebraInvariantsPointsMulEquiv B (AlgHom.mapValue (f.restrictScalars k) b) =
      (Units.map (f : A →* B)).comp (ρ.groupAlgebraInvariantsPointsMulEquiv A b) := by
  refine MonoidHom.ext fun m ↦ Units.ext ?_
  rw [AlgHom.groupAlgebraInvariantsPointsMulEquiv_mapValue_apply (f.restrictScalars k)
    (1 : L ≃ₐ[k] L) (fun a ↦ by simp)]
  simp [Units.coe_map]

/-- On `L`-valued points the comparison intertwines the prescribed Galois actions. -/
@[simp↓]
theorem AlgEquiv.groupAlgebraInvariantsPointsMulEquiv_mapValue_algEquiv
    (σ : L ≃ₐ[k] L) (b : WithConv (groupAlgebraInvariants ρ →ₐ[k] L)) :
    ρ.groupAlgebraInvariantsPointsMulEquiv L (AlgHom.mapValue (σ : L →ₐ[k] L) b) =
      ρ.diagonalizablePointsAction σ (ρ.groupAlgebraInvariantsPointsMulEquiv L b) := by
  refine MonoidHom.ext fun m ↦ Units.ext ?_
  rw [Representation.coe_diagonalizablePointsAction_apply,
    AlgHom.groupAlgebraInvariantsPointsMulEquiv_mapValue_apply (σ : L →ₐ[k] L) σ
      (fun a ↦ by simp), Units.coe_map, MonoidHom.coe_ofClass, AlgEquiv.coe_toAlgHom]
