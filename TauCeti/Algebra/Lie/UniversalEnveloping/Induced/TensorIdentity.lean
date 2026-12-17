/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Induced.FrobeniusReciprocity
public import TauCeti.Algebra.Lie.TensorProduct.Comm

/-!
# The tensor identity for induced Lie modules

Let `H` be a Lie subalgebra of a Lie algebra `L` over a commutative ring `R`, let `V` be a Lie
module over `L` and `W` a Lie module over `H`. The **tensor identity** is the isomorphism of Lie
modules over `L`
`U(L) ⊗_{U(H)} (V ⊗ W) ≃ V ⊗ (U(L) ⊗_{U(H)} W)`, `1 ⊗ (v ⊗ w) ↦ v ⊗ (1 ⊗ w)`,
where `H` acts on `V ⊗ W` diagonally, through the restriction of `V` to `H`, and `L` acts diagonally
on the right-hand side. So inducing from `H` commutes with tensoring with a Lie module over `L`.

By Frobenius reciprocity (`LieSubalgebra.balancedExtensionLieHomEquiv`) and the tensor-hom
adjunction, the homomorphisms from either side to a Lie module `M` over `L` are the homomorphisms
of Lie `H`-modules `W → Hom(V, M)`. The proof writes down the two homomorphisms this gives, so
nothing is assumed on `V` and `W`.

The module over `L` is the left factor because an instance on the left factor of a tensor product
is also one on the tensor product: the action of `U(H)` on `W` alone would compete with the diagonal
action on `W ⊗ V`.

## Main definitions

* `LieSubalgebra.balancedExtensionTensorEquiv`: the tensor identity.

## References

* H. Garland and J. Lepowsky, *Lie algebra homology and the Macdonald–Kac formulas*, Invent. Math.
  34 (1976), 37–76, Proposition 1.7.
* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category `O`*, GSM 94,
  §3.6.
-/

public section

open TauCeti TensorProduct

open scoped BalancedExtension.LieAction

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (H : LieSubalgebra R L)

local notation "U" => _root_.UniversalEnvelopingAlgebra R L
local notation "Φ" => RingHomClass.toRingHom (UniversalEnvelopingAlgebra.map R H.incl)

variable (V : Type*) [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
  {W : Type*} [AddCommGroup W] [Module R W] [LieRingModule H W] [LieModule R H W]
  [Module (_root_.UniversalEnvelopingAlgebra R H) W]
  [IsScalarTower R (_root_.UniversalEnvelopingAlgebra R H) W]
  [Module (_root_.UniversalEnvelopingAlgebra R H) (V ⊗[R] W)]
  [IsScalarTower R (_root_.UniversalEnvelopingAlgebra R H) (V ⊗[R] W)]

/-- The homomorphism of Lie `L`-modules `U(L) ⊗_{U(H)} (V ⊗ W) → V ⊗ (U(L) ⊗_{U(H)} W)` with
`1 ⊗ (v ⊗ w) ↦ v ⊗ (1 ⊗ w)`. -/
private noncomputable def tensorHom
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆)
    (hVW : ∀ (y : H) (t : V ⊗[R] W), _root_.UniversalEnvelopingAlgebra.ι R y • t = ⁅y, t⁆) :
    BalancedExtension Φ (V ⊗[R] W) →ₗ⁅R,L⁆ V ⊗[R] BalancedExtension Φ W :=
  (H.balancedExtensionLieHomEquiv hVW).symm
    (TensorProduct.LieModule.map .id (H.balancedExtensionLieHomEquiv hW .id))

private theorem tensorHom_tmul_tmul
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆)
    (hVW : ∀ (y : H) (t : V ⊗[R] W), _root_.UniversalEnvelopingAlgebra.ι R y • t = ⁅y, t⁆)
    (u : U) (v : V) (w : W) :
    tensorHom H V hW hVW (BalancedExtension.tmul Φ u (v ⊗ₜ w)) =
      UniversalEnvelopingAlgebra.representation R L (V ⊗[R] BalancedExtension Φ W) u
        (v ⊗ₜ BalancedExtension.tmul Φ 1 w) := by
  refine (balancedExtensionLieHomEquiv_symm_apply_tmul hVW _ u (v ⊗ₜ w)).trans <| congrArg _ <|
    (TensorProduct.LieModule.map_tmul _ _ v w).trans ?_
  rw [LieModuleHom.id_apply, balancedExtensionLieHomEquiv_apply, LieModuleHom.id_apply]

/-- The homomorphism of Lie `L`-modules `V ⊗ (U(L) ⊗_{U(H)} W) → U(L) ⊗_{U(H)} (V ⊗ W)` with
`v ⊗ (1 ⊗ w) ↦ 1 ⊗ (v ⊗ w)`. -/
private noncomputable def tensorInv
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆)
    (hVW : ∀ (y : H) (t : V ⊗[R] W), _root_.UniversalEnvelopingAlgebra.ι R y • t = ⁅y, t⁆) :
    V ⊗[R] BalancedExtension Φ W →ₗ⁅R,L⁆ BalancedExtension Φ (V ⊗[R] W) :=
  (TensorProduct.LieModule.liftLie R L _ V _ <| (H.balancedExtensionLieHomEquiv hW).symm <|
    (TensorProduct.LieModule.liftLie R H W V _).symm <|
      (H.balancedExtensionLieHomEquiv hVW .id).comp
        (TensorProduct.LieModule.comm R H W V).toLieModuleHom).comp
    (TensorProduct.LieModule.comm R L V _).toLieModuleHom

private theorem tensorInv_tmul_one_tmul
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆)
    (hVW : ∀ (y : H) (t : V ⊗[R] W), _root_.UniversalEnvelopingAlgebra.ι R y • t = ⁅y, t⁆)
    (v : V) (w : W) :
    tensorInv H V hW hVW (v ⊗ₜ BalancedExtension.tmul Φ 1 w) =
      BalancedExtension.tmul Φ 1 (v ⊗ₜ w) := by
  rw [tensorInv, LieModuleHom.comp_apply, LieModuleEquiv.coe_toLieModuleHom,
    TensorProduct.LieModule.comm_tmul, TensorProduct.LieModule.liftLie_apply,
    balancedExtensionLieHomEquiv_symm_apply_tmul, map_one, one_apply_eq_self,
    ← TensorProduct.LieModule.liftLie_apply, LinearEquiv.apply_symm_apply, LieModuleHom.comp_apply,
    LieModuleEquiv.coe_toLieModuleHom, TensorProduct.LieModule.comm_tmul,
    balancedExtensionLieHomEquiv_apply, LieModuleHom.id_apply]

private theorem tensorInv_comp_tensorHom
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆)
    (hVW : ∀ (y : H) (t : V ⊗[R] W), _root_.UniversalEnvelopingAlgebra.ι R y • t = ⁅y, t⁆) :
    (tensorInv H V hW hVW).comp (tensorHom H V hW hVW) = .id :=
  BalancedExtension.LieAction.hom_ext fun t ↦ by
    induction t with
    | tmul v w =>
      rw [LieModuleHom.comp_apply, tensorHom_tmul_tmul, map_one, one_apply_eq_self,
        tensorInv_tmul_one_tmul, LieModuleHom.id_apply]
    | add s t hs ht => rw [BalancedExtension.tmul_add, map_add, hs, ht, map_add]

private theorem tensorHom_comp_tensorInv
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆)
    (hVW : ∀ (y : H) (t : V ⊗[R] W), _root_.UniversalEnvelopingAlgebra.ι R y • t = ⁅y, t⁆) :
    (tensorHom H V hW hVW).comp (tensorInv H V hW hVW) = .id := by
  -- By the tensor-hom adjunction, compare homomorphisms `U(L) ⊗_{U(H)} W → Hom(V, -)`.
  have h : (TensorProduct.LieModule.liftLie R L _ V _).symm
        (((tensorHom H V hW hVW).comp (tensorInv H V hW hVW)).comp
          (TensorProduct.LieModule.comm R L _ V).toLieModuleHom) =
      (TensorProduct.LieModule.liftLie R L _ V _).symm
        (TensorProduct.LieModule.comm R L _ V).toLieModuleHom :=
    BalancedExtension.LieAction.hom_ext fun w ↦ LinearMap.ext fun v ↦ by
      rw [← TensorProduct.LieModule.liftLie_apply, ← TensorProduct.LieModule.liftLie_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LieModuleHom.comp_apply,
        LieModuleEquiv.coe_toLieModuleHom, TensorProduct.LieModule.comm_tmul,
        LieModuleHom.comp_apply, tensorInv_tmul_one_tmul, tensorHom_tmul_tmul, map_one,
        one_apply_eq_self]
  refine LieModuleHom.ext fun t ↦ ?_
  simpa using LieModuleHom.congr_fun (LinearEquiv.injective _ h)
    (TensorProduct.LieModule.comm R L V _ t)

/-- **The tensor identity.** For a Lie module `V` over `L` and a Lie module `W` over a Lie
subalgebra `H` of `L`, the module induced from `V ⊗ W` is the tensor product of `V` with the module
induced from `W`: `U(L) ⊗_{U(H)} (V ⊗ W) ≃ V ⊗ (U(L) ⊗_{U(H)} W)`, `1 ⊗ (v ⊗ w) ↦ v ⊗ (1 ⊗ w)`, as
Lie modules over `L`. Here `H` acts on `V ⊗ W` diagonally, through the restriction of `V` to
`H`. -/
noncomputable def balancedExtensionTensorEquiv
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆)
    (hVW : ∀ (y : H) (t : V ⊗[R] W), _root_.UniversalEnvelopingAlgebra.ι R y • t = ⁅y, t⁆) :
    BalancedExtension Φ (V ⊗[R] W) ≃ₗ⁅R,L⁆ V ⊗[R] BalancedExtension Φ W :=
  { tensorHom H V hW hVW with
    invFun := tensorInv H V hW hVW
    left_inv := LieModuleHom.congr_fun (tensorInv_comp_tensorHom H V hW hVW)
    right_inv := LieModuleHom.congr_fun (tensorHom_comp_tensorInv H V hW hVW) }

variable {H V}

/-- The tensor identity sends `u ⊗ (v ⊗ w)` to `u • (v ⊗ (1 ⊗ w))`, where `U(L)` acts on the tensor
product of Lie modules through `TauCeti.UniversalEnvelopingAlgebra.representation`. -/
@[simp]
theorem balancedExtensionTensorEquiv_tmul_tmul
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆)
    (hVW : ∀ (y : H) (t : V ⊗[R] W), _root_.UniversalEnvelopingAlgebra.ι R y • t = ⁅y, t⁆)
    (u : U) (v : V) (w : W) :
    H.balancedExtensionTensorEquiv V hW hVW (BalancedExtension.tmul Φ u (v ⊗ₜ w)) =
      UniversalEnvelopingAlgebra.representation R L (V ⊗[R] BalancedExtension Φ W) u
        (v ⊗ₜ BalancedExtension.tmul Φ 1 w) :=
  tensorHom_tmul_tmul H V hW hVW u v w

/-- The inverse of the tensor identity sends `v ⊗ (1 ⊗ w)` to `1 ⊗ (v ⊗ w)`. -/
@[simp]
theorem balancedExtensionTensorEquiv_symm_tmul_tmul
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆)
    (hVW : ∀ (y : H) (t : V ⊗[R] W), _root_.UniversalEnvelopingAlgebra.ι R y • t = ⁅y, t⁆)
    (v : V) (w : W) :
    (H.balancedExtensionTensorEquiv V hW hVW).symm (v ⊗ₜ BalancedExtension.tmul Φ 1 w) =
      BalancedExtension.tmul Φ 1 (v ⊗ₜ w) :=
  tensorInv_tmul_one_tmul H V hW hVW v w

end LieSubalgebra
