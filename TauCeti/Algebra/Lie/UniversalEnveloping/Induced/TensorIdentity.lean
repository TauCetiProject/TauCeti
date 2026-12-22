/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Induced.FrobeniusReciprocity
public import TauCeti.Algebra.Lie.TensorProduct.LieModule
import TauCeti.Algebra.Lie.Basic

/-!
# The tensor identity for induced Lie modules

Let `H` be a Lie subalgebra of a Lie algebra `L` over a commutative ring `R`, let `V` be a Lie
module over `L` and `W` a Lie module over `H`. The **tensor identity** is the isomorphism of Lie
modules over `L`
`U(L) ⊗_{U(H)} (V ⊗ W) ≃ V ⊗ (U(L) ⊗_{U(H)} W)`, `1 ⊗ (v ⊗ w) ↦ v ⊗ (1 ⊗ w)`,
where `H` acts on `V ⊗ W` diagonally, through the restriction of `V` to `H`, and `L` acts diagonally
on the right-hand side. So inducing from `H` commutes with tensoring with a Lie module over `L`.

By Frobenius reciprocity (`LieSubalgebra.balancedExtensionLieHomEquiv`) and the tensor-hom
adjunction, the homomorphisms from either side to a Lie module `P` over `L` are the homomorphisms
of Lie `H`-modules `W → Hom(V, P)`. The tensor identity is the isomorphism that induces this
bijection for every `P`, so nothing is assumed on `V` and `W`.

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

open TensorProduct.LieModule in
/-- The homomorphisms of Lie `L`-modules from `U(L) ⊗_{U(H)} (V ⊗ W)` to `P` are the homomorphisms
from `V ⊗ (U(L) ⊗_{U(H)} W)` to `P`: by Frobenius reciprocity and the tensor-hom adjunction, both
are the homomorphisms of Lie `H`-modules `W → Hom(V, P)`. -/
private noncomputable def tensorHomEquiv
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆)
    (hVW : ∀ (y : H) (t : V ⊗[R] W), _root_.UniversalEnvelopingAlgebra.ι R y • t = ⁅y, t⁆)
    (P : Type*) [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P] :
    (BalancedExtension Φ (V ⊗[R] W) →ₗ⁅R,L⁆ P) ≃ₗ[R] (V ⊗[R] BalancedExtension Φ W →ₗ⁅R,L⁆ P) :=
  H.balancedExtensionLieHomEquiv hVW ≪≫ₗ (comm R H V W).congrLeft ≪≫ₗ
    (liftLie R H W V P).symm ≪≫ₗ (H.balancedExtensionLieHomEquiv hW).symm ≪≫ₗ
    liftLie R L _ V P ≪≫ₗ (comm R L _ V).congrLeft

variable {P : Type*} [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]

private theorem tensorHomEquiv_apply_tmul
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆)
    (hVW : ∀ (y : H) (t : V ⊗[R] W), _root_.UniversalEnvelopingAlgebra.ι R y • t = ⁅y, t⁆)
    (f : BalancedExtension Φ (V ⊗[R] W) →ₗ⁅R,L⁆ P) (v : V) (w : W) :
    tensorHomEquiv H V hW hVW P f (v ⊗ₜ BalancedExtension.tmul Φ 1 w) =
      f (BalancedExtension.tmul Φ 1 (v ⊗ₜ w)) := by
  simp [tensorHomEquiv]

private theorem tensorHomEquiv_symm_apply_tmul
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆)
    (hVW : ∀ (y : H) (t : V ⊗[R] W), _root_.UniversalEnvelopingAlgebra.ι R y • t = ⁅y, t⁆)
    (g : V ⊗[R] BalancedExtension Φ W →ₗ⁅R,L⁆ P) (u : U) (v : V) (w : W) :
    (tensorHomEquiv H V hW hVW P).symm g (BalancedExtension.tmul Φ u (v ⊗ₜ w)) =
      UniversalEnvelopingAlgebra.representation R L P u
        (g (v ⊗ₜ BalancedExtension.tmul Φ 1 w)) := by
  simp [tensorHomEquiv]

private theorem tensorHomEquiv_id_comp_symm_id
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆)
    (hVW : ∀ (y : H) (t : V ⊗[R] W), _root_.UniversalEnvelopingAlgebra.ι R y • t = ⁅y, t⁆) :
    (tensorHomEquiv H V hW hVW _ .id).comp ((tensorHomEquiv H V hW hVW _).symm .id) = .id := by
  ext v w
  simp [tensorHomEquiv_apply_tmul, tensorHomEquiv_symm_apply_tmul]

private theorem tensorHomEquiv_symm_id_comp_id
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆)
    (hVW : ∀ (y : H) (t : V ⊗[R] W), _root_.UniversalEnvelopingAlgebra.ι R y • t = ⁅y, t⁆) :
    ((tensorHomEquiv H V hW hVW _).symm .id).comp (tensorHomEquiv H V hW hVW _ .id) = .id := by
  apply (tensorHomEquiv H V hW hVW _).symm.injective
  ext v w
  simp [tensorHomEquiv_apply_tmul, tensorHomEquiv_symm_apply_tmul]

/-- **The tensor identity.** For a Lie module `V` over `L` and a Lie module `W` over a Lie
subalgebra `H` of `L`, the module induced from `V ⊗ W` is the tensor product of `V` with the module
induced from `W`: `U(L) ⊗_{U(H)} (V ⊗ W) ≃ V ⊗ (U(L) ⊗_{U(H)} W)`, `1 ⊗ (v ⊗ w) ↦ v ⊗ (1 ⊗ w)`, as
Lie modules over `L`. Here `H` acts on `V ⊗ W` diagonally, through the restriction of `V` to
`H`. -/
noncomputable def balancedExtensionTensorEquiv
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆)
    (hVW : ∀ (y : H) (t : V ⊗[R] W), _root_.UniversalEnvelopingAlgebra.ι R y • t = ⁅y, t⁆) :
    BalancedExtension Φ (V ⊗[R] W) ≃ₗ⁅R,L⁆ V ⊗[R] BalancedExtension Φ W :=
  { (tensorHomEquiv H V hW hVW _).symm .id with
    invFun := tensorHomEquiv H V hW hVW _ .id
    left_inv := fun t ↦ by
      simpa using LieModuleHom.congr_fun (tensorHomEquiv_id_comp_symm_id H V hW hVW) t
    right_inv := fun t ↦ by
      simpa using LieModuleHom.congr_fun (tensorHomEquiv_symm_id_comp_id H V hW hVW) t }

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
        (v ⊗ₜ BalancedExtension.tmul Φ 1 w) := by
  simp [balancedExtensionTensorEquiv, tensorHomEquiv_symm_apply_tmul]

/-- The inverse of the tensor identity sends `v ⊗ (1 ⊗ w)` to `1 ⊗ (v ⊗ w)`. -/
@[simp]
theorem balancedExtensionTensorEquiv_symm_tmul_tmul
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆)
    (hVW : ∀ (y : H) (t : V ⊗[R] W), _root_.UniversalEnvelopingAlgebra.ι R y • t = ⁅y, t⁆)
    (v : V) (w : W) :
    (H.balancedExtensionTensorEquiv V hW hVW).symm (v ⊗ₜ BalancedExtension.tmul Φ 1 w) =
      BalancedExtension.tmul Φ 1 (v ⊗ₜ w) := by
  simp [LieModuleEquiv.symm_apply_eq]

end LieSubalgebra
