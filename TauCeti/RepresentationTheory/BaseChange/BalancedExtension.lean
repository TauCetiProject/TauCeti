/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.OfModule
import Mathlib.RingTheory.Flat.Stability
import TauCeti.LinearAlgebra.TensorProduct.Balanced.IsTensorProduct
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RingTheory.TensorProduct.MonoidAlgebra

/-!
# Extension of scalars of a group-algebra module is scalar extension of the representation

Let `k → K` be a homomorphism of commutative rings, `G` a monoid, and `M` a `k[G]`-module.
Extension of scalars of `M` along the induced ring homomorphism `k[G] →+* K[G]` is the
balanced extension `BalancedExtension (MonoidAlgebra.mapRingHom G (algebraMap k K)) M`, and
the corresponding representation of `G` on `M` scalar-extends to the representation on
`K ⊗[k] M` with `G` acting on the second factor. This file identifies the two
`K[G]`-modules:

* `TauCeti.balancedExtensionMonoidAlgebraEquiv`: the identification itself.
* `TauCeti.balancedExtensionMonoidAlgebraEquiv_tmul`: the forward map on pure tensors,
  `s ⊗ p ↦ s • (1 ⊗ₜ p)`.
* `TauCeti.balancedExtensionMonoidAlgebraEquiv_one_tmul`: the forward map on `1 ⊗ p`.
* `TauCeti.balancedExtensionMonoidAlgebraEquiv_symm_tmul`: the inverse map on pure
  tensors, `c ⊗ₜ p ↦ (single 1 c) ⊗ p`.

For a commutative monoid, this identification transfers flatness over the monoid algebra
to the extended representation (`Representation.flat_asModule_baseChange`).

The forward map is `BalancedExtension.lift` of the semilinear map `m ↦ 1 ⊗ₜ m`. It is
bijective because `K[G]` is the tensor product `K ⊗[k] k[G]`
(`TauCeti.MonoidAlgebra.isTensorProduct_mul_mapAlgHom`), so that
`IsTensorProduct.tensorEquivBalancedExtension` identifies the balanced extension with `K ⊗[k] M`.
-/

public section

open TensorProduct
open scoped MonoidAlgebra

namespace TauCeti

universe uG uk uK uM

variable {G : Type uG} [Monoid G]

section

variable {k : Type uk} (K : Type uK) [CommRing k] [CommRing K] [Algebra k K]
variable {M : Type uM} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]

-- The `k`-module structure on a balanced extension used by
-- `IsTensorProduct.tensorEquivBalancedExtension` is `BalancedExtension.moduleBase`
-- (restriction of the `K[G]`-action); it is only a local instance in its home file, so
-- activate it here too.
attribute [local instance low] BalancedExtension.moduleBase

private noncomputable def baseChangeOneTmul :
    M →ₛₗ[(MonoidAlgebra.mapRingHom G (algebraMap k K))]
      ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asModule where
  toFun m := 1 ⊗ₜ[k] m
  map_add' _ _ := TensorProduct.tmul_add _ _ _
  map_smul' r m := by
    induction r using MonoidAlgebra.induction_linear with
    | zero =>
        -- Both sides are the action of `0` read through the wrapper type `asModule`;
        -- the `change` unfolds that wrapper's scalar action to the algebra homomorphism.
        change (1 : K) ⊗ₜ[k] ((0 : k[G]) • m) =
          ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asAlgebraHom
            ((MonoidAlgebra.mapRingHom G (algebraMap k K)) 0) (1 ⊗ₜ[k] m)
        simp
    | add a b ha hb =>
        -- The induction hypotheses are restated through the `asModule` wrapper's action
        -- (the `asAlgebraHom` form), which is how the goal reads after the `change`
        -- below; there is no rewrite lemma for the wrapper's action on a sum.
        have ha' : (1 : K) ⊗ₜ[k] (a • m) =
            ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asAlgebraHom
              ((MonoidAlgebra.mapRingHom G (algebraMap k K)) a) (1 ⊗ₜ[k] m) := ha
        have hb' : (1 : K) ⊗ₜ[k] (b • m) =
            ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asAlgebraHom
              ((MonoidAlgebra.mapRingHom G (algebraMap k K)) b) (1 ⊗ₜ[k] m) := hb
        -- As in the zero case, the `change` unfolds the `asModule` wrapper's scalar
        -- action to the algebra homomorphism; no rewrite lemma names it.
        change (1 : K) ⊗ₜ[k] ((a + b) • m) =
          ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asAlgebraHom
            ((MonoidAlgebra.mapRingHom G (algebraMap k K)) (a + b)) (1 ⊗ₜ[k] m)
        rw [add_smul, TensorProduct.tmul_add, ha', hb', map_add, map_add, LinearMap.add_apply]
    | single g c =>
        have hact : (MonoidAlgebra.single g c : k[G]) • m =
            c • ((MonoidAlgebra.single g (1 : k) : k[G]) • m) := by
          rw [show (MonoidAlgebra.single g c : k[G]) =
            (MonoidAlgebra.single (1 : G) c : k[G]) * (MonoidAlgebra.single g (1 : k) : k[G]) by
              rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]]
          have hsc : algebraMap k k[G] c = (MonoidAlgebra.single (1 : G) c : k[G]) := by
            simp [MonoidAlgebra.coe_algebraMap]
          rw [mul_smul, ← hsc]
          exact IsScalarTower.algebraMap_smul k[G] _ _
        -- As in the zero case, the `change` unfolds the `asModule` wrapper's scalar
        -- action to the algebra homomorphism; no rewrite lemma names it.
        change (1 : K) ⊗ₜ[k] ((MonoidAlgebra.single g c : k[G]) • m) =
          ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asAlgebraHom
            ((MonoidAlgebra.mapRingHom G (algebraMap k K)) (MonoidAlgebra.single g c)) (1 ⊗ₜ[k] m)
        rw [MonoidAlgebra.mapRingHom_single,
          Representation.asAlgebraHom_baseChange_single_tmul,
          Representation.ofModule'_apply, hact, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul', Algebra.smul_def, mul_one]

/-- The semilinear map `baseChangeOneTmul` sends `m` to the pure tensor `1 ⊗ₜ m`, read in
the `asModule` type of the scalar-extended representation. (The `show` form is needed:
the plain equation between the `asModule` type and the tensor product does not
elaborate as a standalone statement.) -/
private theorem baseChangeOneTmul_apply (m : M) :
    baseChangeOneTmul K m =
      (show ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asModule from
        (1 : K) ⊗ₜ[k] m) :=
  rfl

/-- The forward map of the balanced-extension identification: extension of scalars of a
`k[G]`-module, viewed through the balanced tensor product, maps to the scalar extension
of the corresponding representation. -/
private noncomputable def baseChangeFwd :
    BalancedExtension (MonoidAlgebra.mapRingHom G (algebraMap k K)) M →ₗ[K[G]]
      ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asModule where
  toFun := BalancedExtension.lift (baseChangeOneTmul K)
  map_add' := by
    intro x y
    exact _root_.map_add _ _ _
  map_smul' := by
    intro s x
    exact _root_.map_smul _ _ _

/-- The forward map of the balanced-extension identification, on pure tensors. -/
private theorem baseChangeFwd_tmul (s : K[G]) (p : M) :
    baseChangeFwd K
        (BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K)) s p) =
      s • (baseChangeOneTmul K) p := by
  exact BalancedExtension.lift_tmul _ _ _

/-- `baseChangeOneTmul` read in `K ⊗[k] M`. -/
private theorem asModuleEquiv_baseChangeOneTmul (m : M) :
    Representation.asModuleEquiv _ (baseChangeOneTmul (G := G) K m) = (1 : K) ⊗ₜ[k] m :=
  (rfl)

/-- The forward map sends `single 1 c ⊗ m` to `c ⊗ m`. -/
private theorem baseChangeFwd_single_one_tmul (c : K) (m : M) :
    baseChangeFwd K (BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
        (MonoidAlgebra.single (1 : G) c) m) =
      (Representation.asModuleEquiv _).symm (c ⊗ₜ[k] m) := by
  rw [baseChangeFwd_tmul, LinearEquiv.eq_symm_apply, Representation.asModuleEquiv_map_smul,
    asModuleEquiv_baseChangeOneTmul, Representation.asAlgebraHom_baseChange_single_tmul,
    mul_one, map_one, one_apply_eq_self]

/-- The equivalence `K ⊗[k] M ≃ K[G] ⊗_{k[G]} M`, `c ⊗ m ↦ single 1 c ⊗ m`. -/
private noncomputable def tensorEquiv :
    K ⊗[k] M ≃ₗ[k] BalancedExtension (MonoidAlgebra.mapRingHom G (algebraMap k K)) M :=
  (TauCeti.MonoidAlgebra.isTensorProduct_mul_mapAlgHom k K G).tensorEquivBalancedExtension M

/-- `tensorEquiv` on pure tensors. -/
private theorem tensorEquiv_tmul (c : K) (m : M) :
    tensorEquiv (G := G) K (c ⊗ₜ m) =
      BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
        (MonoidAlgebra.single (1 : G) c) m :=
  (TauCeti.MonoidAlgebra.isTensorProduct_mul_mapAlgHom k K G).tensorEquivBalancedExtension_tmul c m

/-- The forward map undoes `tensorEquiv`. -/
private theorem baseChangeFwd_tensorEquiv (t : K ⊗[k] M) :
    baseChangeFwd K (tensorEquiv (G := G) K t) = (Representation.asModuleEquiv _).symm t := by
  induction t with
  | tmul c m => rw [tensorEquiv_tmul, baseChangeFwd_single_one_tmul]
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- The forward map is bijective, with inverse `tensorEquiv` read on `K ⊗[k] M`. -/
private theorem baseChangeFwd_bijective :
    Function.Bijective (baseChangeFwd (k := k) (G := G) (M := M) K) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun y ↦ tensorEquiv K (Representation.asModuleEquiv _ y), fun x ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := (tensorEquiv (G := G) K).surjective x
    simp only [baseChangeFwd_tensorEquiv, LinearEquiv.apply_symm_apply]
  · simp only [baseChangeFwd_tensorEquiv, LinearEquiv.symm_apply_apply]

/-- **Extension of scalars of a group-algebra module is scalar extension of the
representation.** For a `k[G]`-module `M`, extension of scalars along the coefficient
extension `k[G] →+* K[G]` is the scalar extension `K ⊗[k] M` of the representation of `G`
on `M`, as a `K[G]`-module. -/
noncomputable def balancedExtensionMonoidAlgebraEquiv :
    BalancedExtension (MonoidAlgebra.mapRingHom G (algebraMap k K)) M ≃ₗ[K[G]]
      ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asModule :=
  .ofBijective (baseChangeFwd K) (baseChangeFwd_bijective K)

/-- The inverse identification, on pure tensors: `c ⊗ₜ p` maps back to the balanced tensor
of `p` against the basis element `single 1 c`. -/
@[simp]
theorem balancedExtensionMonoidAlgebraEquiv_symm_tmul (c : K) (p : M) :
    (balancedExtensionMonoidAlgebraEquiv K).symm (c ⊗ₜ[k] p) =
      BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
        (MonoidAlgebra.single (1 : G) c) p :=
  -- `c ⊗ₜ p` is read in the `asModule` type, where it is `(asModuleEquiv _).symm (c ⊗ₜ p)`.
  (LinearEquiv.symm_apply_eq _).2 (baseChangeFwd_single_one_tmul K c p).symm

/-- The identification of extension of scalars with scalar extension of the
representation, on pure tensors: the balanced tensor `s ⊗ p` maps to the action of `s`
on `1 ⊗ₜ p`. -/
@[simp]
theorem balancedExtensionMonoidAlgebraEquiv_tmul (s : K[G]) (p : M) :
    balancedExtensionMonoidAlgebraEquiv K
        (BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K)) s p) =
      s • (show ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asModule from
        (1 : K) ⊗ₜ[k] p) := by
  rw [balancedExtensionMonoidAlgebraEquiv, LinearEquiv.ofBijective_apply, baseChangeFwd_tmul,
    baseChangeOneTmul_apply]

/-- The identification of extension of scalars with scalar extension of the
representation, on the pure tensor `1 ⊗ p`: the balanced tensor `1 ⊗ p` maps to
`1 ⊗ₜ p`. This is the `s = 1` case of `balancedExtensionMonoidAlgebraEquiv_tmul`; it is
deliberately not `@[simp]`, since that rule already rewrites its left-hand side. -/
theorem balancedExtensionMonoidAlgebraEquiv_one_tmul (p : M) :
    balancedExtensionMonoidAlgebraEquiv K
        (BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K)) (1 : K[G]) p) =
      (1 : K) ⊗ₜ[k] p := by
  rw [balancedExtensionMonoidAlgebraEquiv_tmul, one_smul]

end

end TauCeti

namespace Representation

variable {R G V : Type*} [CommRing R] [CommMonoid G] [AddCommGroup V] [Module R V]
  (ρ : Representation R G V) [Module.Flat R[G] ρ.asModule]

/-- Flatness over the monoid algebra is preserved under extension of coefficients. -/
theorem flat_asModule_baseChange (S : Type*) [CommRing S] [Algebra R S] :
    Module.Flat S[G] (ρ.baseChange S).asModule := by
  let : Algebra R[G] S[G] := (MonoidAlgebra.mapRingHom G (algebraMap R S)).toAlgebra
  let e : (ofModule' (k := R) (G := G) ρ.asModule).Equiv ρ :=
    TauCeti.Representation.equivOfAsModuleLinearEquiv
      (TauCeti.Representation.ofModule'AsModuleEquiv ρ.asModule)
  let t := (TauCeti.BalancedExtension.tensorProductEquiv R[G] S[G] ρ.asModule).symm ≪≫ₗ
    TauCeti.balancedExtensionMonoidAlgebraEquiv (G := G) (k := R) S (M := ρ.asModule) ≪≫ₗ
    TauCeti.Representation.asModuleLinearEquivOfEquiv (e.baseChange S)
  exact (Module.Flat.equiv_iff t).mp inferInstance

end Representation
