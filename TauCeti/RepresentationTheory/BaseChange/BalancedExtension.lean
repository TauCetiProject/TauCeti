/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.OfModule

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

The forward map is `BalancedExtension.lift` of the semilinear map `m ↦ 1 ⊗ₜ m`; the
inverse is the `TensorProduct.lift` of the curried map
`c ↦ (m ↦ (single 1 c) ⊗ m)`.
-/

public section

open TensorProduct
open scoped MonoidAlgebra

namespace TauCeti

universe uG uk uK uM

variable {G : Type uG} [Monoid G] [Finite G]

section

variable {k : Type uk} (K : Type uK) [CommRing k] [CommRing K] [Algebra k K]
variable {M : Type uM} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]

-- The action of a subring of scalars on a balanced extension, used for the `k`-module
-- structure in `baseChangeTmulInner`'s type, is `BalancedExtension.moduleBase`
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

omit [Finite G] in
/-- The semilinear map `baseChangeOneTmul` sends `m` to the pure tensor `1 ⊗ₜ m`, read in
the `asModule` type of the scalar-extended representation. (The `show` form is needed:
the plain equation between the `asModule` type and the tensor product does not
elaborate as a standalone statement.) -/
private theorem baseChangeOneTmul_apply (m : M) :
    baseChangeOneTmul K m =
      (show ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asModule from
        (1 : K) ⊗ₜ[k] m) :=
  rfl

/-- The curried inner map of the inverse identification: `c ↦ (m ↦ (single 1 c) ⊗ m)`,
as a `k`-linear map `K →ₗ[k] M →ₗ[k] BalancedExtension (mapRingHom G (algebraMap k K)) M`.
Its `TensorProduct.lift` is the inverse map. The `k`-module structure on the balanced
extension used here is `BalancedExtension.moduleBase`, pinned by the `letI` (the same
device as in `TauCeti.BalancedExtension.includeRightBase`). -/
private noncomputable def baseChangeTmulInner :
    K →ₗ[k] M →ₗ[k] BalancedExtension (MonoidAlgebra.mapRingHom G (algebraMap k K)) M :=
  letI : Module k (BalancedExtension (MonoidAlgebra.mapRingHom G (algebraMap k K)) M) :=
    BalancedExtension.moduleBase (MonoidAlgebra.mapRingHom G (algebraMap k K)) M k
  { toFun := fun c =>
      { toFun := fun m =>
          BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
            (MonoidAlgebra.single (1 : G) c) m
        map_add' := fun _ _ => BalancedExtension.tmul_add _ _ _
        map_smul' := fun r m => by
          have e1 : BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
                (MonoidAlgebra.single (1 : G) c)
                ((algebraMap k k[G] r) • m) =
              BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
                (MonoidAlgebra.single (1 : G) (c * algebraMap k K r)) m := by
            have hr : (algebraMap k k[G] r) = (MonoidAlgebra.single (1 : G) r : k[G]) := by
              simp [MonoidAlgebra.coe_algebraMap]
            rw [hr, BalancedExtension.tmul_smul,
              MonoidAlgebra.mapRingHom_single, MonoidAlgebra.single_mul_single, mul_one]
          -- The scalar action on the right is `BalancedExtension.moduleBase`, so `r`
          -- acts through `algebraMap k K[G] r`; the `change` unfolds that instance,
          -- which no rewrite lemma names.
          change BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
              (MonoidAlgebra.single (1 : G) c) (r • m) =
            (algebraMap k K[G] r) •
              BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
                (MonoidAlgebra.single (1 : G) c) m
          have hr : (algebraMap k K[G] r) =
              (MonoidAlgebra.single (1 : G) (algebraMap k K r) : K[G]) := by
            simp only [MonoidAlgebra.coe_algebraMap, Function.comp_apply]
          rw [← IsScalarTower.algebraMap_smul k[G] r m, e1, BalancedExtension.smul_tmul,
            hr, MonoidAlgebra.single_mul_single, mul_one,
            mul_comm c (algebraMap k K r)] }
    map_add' := fun _ _ => by
      apply LinearMap.ext
      intro m
      simp [← BalancedExtension.add_tmul]
    map_smul' := fun r c => by
      apply LinearMap.ext
      intro m
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
      have e2 : r •
            BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
              (MonoidAlgebra.single (1 : G) c) m =
          BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
            (MonoidAlgebra.single (1 : G) (algebraMap k K r * c)) m := by
        -- As in the inner `map_smul'`, the `change` unfolds the `moduleBase` action.
        change (algebraMap k K[G] r) •
            BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
              (MonoidAlgebra.single (1 : G) c) m = _
        have hr : (algebraMap k K[G] r) =
            (MonoidAlgebra.single (1 : G) (algebraMap k K r) : K[G]) := by
          simp only [MonoidAlgebra.coe_algebraMap, Function.comp_apply]
        rw [BalancedExtension.smul_tmul, hr,
          MonoidAlgebra.single_mul_single, mul_one]
      -- Restate the goal through the `moduleBase` action (the `change` unfolds that
      -- instance) so that `Algebra.smul_def` and `e2` apply.
      change BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
          (MonoidAlgebra.single (1 : G) (r • c)) m =
        r •
          BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
            (MonoidAlgebra.single (1 : G) c) m
      rw [Algebra.smul_def, e2] }

omit [Finite G] in
/-- The curried inner map of the inverse identification, on elements. -/
private theorem baseChangeTmulInner_apply (c : K) (m : M) :
    baseChangeTmulInner K c m =
      BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
        (MonoidAlgebra.single (1 : G) c) m :=
  rfl

omit [Finite G] [Module k M] [IsScalarTower k k[G] M] in
/-- The balanced-extension computation behind the pure-tensor `single g b` case of the
inverse identification's `K[G]`-linearity: balancing moves the `k[G]`-action across the
tensor, and the two basis elements then multiply. (Stated on the balanced-extension side
only: the corresponding statement about the lifted map itself, whose domain is the
`asModule` type, does not elaborate as a standalone statement.) -/
private theorem tmul_single_one_smul (g : G) (b c : K) (m : M) :
    BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
        (MonoidAlgebra.single (1 : G) (b * c)) ((MonoidAlgebra.single g (1 : k)) • m) =
      (MonoidAlgebra.single g b) •
        BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
          (MonoidAlgebra.single (1 : G) c) m := by
  rw [BalancedExtension.tmul_smul, BalancedExtension.smul_tmul]
  congr 1
  rw [show (MonoidAlgebra.mapRingHom G (algebraMap k K))
        (MonoidAlgebra.single g (1 : k) : k[G]) =
      (MonoidAlgebra.single g (1 : K) : K[G]) by
    rw [MonoidAlgebra.mapRingHom_single]
    simp]
  simp only [MonoidAlgebra.single_mul_single, mul_one, one_mul]

/-- The `K[G]`-linear map from the scalar extension of a representation back to the
extension of scalars of the module, `c ⊗ m ↦ (single 1 c) ⊗ m`: the `TensorProduct.lift`
of `baseChangeTmulInner`, with `K[G]`-linearity checked by induction on the tensor and
then on the algebra element (the basis-element case reduces, via
`TensorProduct.lift.tmul`, to `tmul_single_one_smul`). It is built with
`TensorProduct.lift` rather than `LinearMap.liftBaseChange`: the domain here is the
`asModule` type of the base-changed representation, which is only definitionally the
tensor product, and the
`K[G]`-linearity induction over pure tensors does not elaborate against the
raw-tensor-typed `liftBaseChange`. -/
private noncomputable def baseChangeTmulInv :
    ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asModule →ₗ[K[G]]
      BalancedExtension (MonoidAlgebra.mapRingHom G (algebraMap k K)) M :=
  { toFun := TensorProduct.lift (baseChangeTmulInner K)
    map_add' := map_add _
    map_smul' := fun a x => by
      induction x using TensorProduct.inductionOn with
      | add x y hx hy =>
          rw [map_add, smul_add, ← hx, ← hy]
          exact (congrArg _
            (smul_add
              (A := ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asModule)
              a x y)).trans (map_add _ _ _)
      | tmul c m =>
          set t : ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asModule :=
            c ⊗ₜ[k] m with ht
          -- The action on the underlying module is the algebra homomorphism's:
          -- Mathlib's `Representation.asModuleEquiv_map_smul`, read through the
          -- refl equiv `asModuleEquiv`.
          have hsm : a • t =
              ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asAlgebraHom
                a t :=
            Representation.asModuleEquiv_map_smul _ a t
          rw [hsm]
          clear hsm
          induction a using MonoidAlgebra.induction_linear with
          | zero =>
              have h0 : ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asAlgebraHom
                  (0 : K[G]) t = 0 := by
                rw [map_zero]
                exact LinearMap.zero_apply t
              rw [h0, map_zero]
              exact (zero_smul K[G] _).symm
          | add a b ha hb =>
              rw [map_add, LinearMap.add_apply]
              refine (map_add _ _ _).trans ?_
              rw [ha, hb, ← add_smul]
              congr 1
          | single g b =>
              rw [ht, Representation.asAlgebraHom_baseChange_single_tmul,
                Representation.ofModule'_apply]
              simp only [TensorProduct.lift.tmul, baseChangeTmulInner_apply,
                RingHom.id_apply]
              exact tmul_single_one_smul K g b c m }

omit [Finite G] in
/-- The inverse map of the balanced-extension identification, on pure tensors. -/
private theorem baseChangeTmulInv_tmul (c : K) (m : M) :
    baseChangeTmulInv K (c ⊗ₜ[k] m) =
      BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
        (MonoidAlgebra.single (1 : G) c) m := by
  -- The inverse map is definitionally the lift of the inner map; the `change`
  -- unfolds the structure literal's coercion to that lift, which no rewrite
  -- lemma names.
  change (TensorProduct.lift (baseChangeTmulInner K)) (c ⊗ₜ[k] m) = _
  rw [TensorProduct.lift.tmul, baseChangeTmulInner_apply]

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

omit [Finite G] in
/-- The forward map of the balanced-extension identification, on pure tensors. -/
private theorem baseChangeFwd_tmul (s : K[G]) (p : M) :
    baseChangeFwd K
        (BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K)) s p) =
      s • (baseChangeOneTmul K) p := by
  exact BalancedExtension.lift_tmul _ _ _

/-- **Extension of scalars of a group-algebra module is scalar extension of the
representation.** For a `k[G]`-module `M`, extension of scalars along the coefficient
extension `k[G] →+* K[G]` is the scalar extension `K ⊗[k] M` of the representation of `G`
on `M`, as a `K[G]`-module. -/
noncomputable def balancedExtensionMonoidAlgebraEquiv :
    BalancedExtension (MonoidAlgebra.mapRingHom G (algebraMap k K)) M ≃ₗ[K[G]]
      ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asModule :=
  LinearEquiv.ofLinearMap (baseChangeFwd K) (baseChangeTmulInv K)
    (by
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy =>
          refine (map_add _ _ _).trans ?_
          rw [hx, hy]
          exact (map_add _ _ _).symm
      | tmul c m =>
          -- The goal is the composite linear map applied to a pure tensor; the
          -- `change` exposes that application (the coercion of the composite) so
          -- the two computation rules can rewrite it.
          change baseChangeFwd K (baseChangeTmulInv K (c ⊗ₜ[k] m)) = c ⊗ₜ[k] m
          rw [baseChangeTmulInv_tmul, baseChangeFwd_tmul, baseChangeOneTmul_apply]
          have h1 : ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asAlgebraHom
                (MonoidAlgebra.single (1 : G) c) ((1 : K) ⊗ₜ[k] m) = c ⊗ₜ[k] m := by
            rw [Representation.asAlgebraHom_baseChange_single_tmul, mul_one,
              Representation.ofModule'_apply, ← MonoidAlgebra.one_def, one_smul]
          -- The action on the underlying module is, by the definition of the
          -- `asModule` module structure (`Module.compHom` of `asAlgebraHom`), the
          -- algebra homomorphism's action; the `change` unfolds that definition,
          -- which no rewrite lemma names in this unapplied form.
          change ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asAlgebraHom
              (MonoidAlgebra.single (1 : G) c)
              (show ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asModule
                from (1 : K) ⊗ₜ[k] m) = c ⊗ₜ[k] m
          exact h1)
    (by
      apply BalancedExtension.hom_ext
      intro m
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply]
      rw [baseChangeFwd_tmul, one_smul, baseChangeOneTmul_apply, baseChangeTmulInv_tmul,
        ← MonoidAlgebra.one_def])

omit [Finite G] in
/-- The inverse identification, on pure tensors: `c ⊗ₜ p` maps back to the balanced tensor
of `p` against the basis element `single 1 c`. -/
@[simp]
theorem balancedExtensionMonoidAlgebraEquiv_symm_tmul (c : K) (p : M) :
    (balancedExtensionMonoidAlgebraEquiv K).symm (c ⊗ₜ[k] p) =
      BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
        (MonoidAlgebra.single (1 : G) c) p := by
  simp only [balancedExtensionMonoidAlgebraEquiv, LinearEquiv.symm_ofLinearMap,
    LinearEquiv.coe_ofLinearMap]
  exact baseChangeTmulInv_tmul K c p

omit [Finite G] in
/-- The identification of extension of scalars with scalar extension of the
representation, on pure tensors: the balanced tensor `s ⊗ p` maps to the action of `s`
on `1 ⊗ₜ p`. -/
@[simp]
theorem balancedExtensionMonoidAlgebraEquiv_tmul (s : K[G]) (p : M) :
    balancedExtensionMonoidAlgebraEquiv K
        (BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K)) s p) =
      s • (show ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asModule from
        (1 : K) ⊗ₜ[k] p) := by
  simp only [balancedExtensionMonoidAlgebraEquiv, LinearEquiv.coe_ofLinearMap]
  rw [baseChangeFwd_tmul, baseChangeOneTmul_apply]

omit [Finite G] in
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
