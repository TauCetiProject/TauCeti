/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.LinearAlgebra.PiTensorProduct.TensorProduct
public import TauCeti.LinearAlgebra.SymmetricPower.Basic
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic

/-!
# Symmetric powers of a tensor product from pairs of tensor powers

For modules `M` and `N` over a commutative semiring `R` and a finite index type `ι`, multiplying
the tensor factors in pairs is a linear map

`SymmetricPower.tmulTensorPower : (⨂_ι M) ⊗ (⨂_ι N) → Sym_ι (M ⊗ N)`,
`(⨂ᵢ xᵢ) ⊗ (⨂ᵢ yᵢ) ↦ ⨂ₛᵢ (xᵢ ⊗ yᵢ)`.

Permuting the factors of both tensor powers by the same permutation does not change the image
(`SymmetricPower.tmulTensorPower_reindex_tmul_reindex`). Consequently an element `a` of the group
algebra `R[S_ι]`, acting on the first tensor power, moves across the pairing as its antipode
`S(a)`, the linear extension of `σ ↦ σ⁻¹` (`SymmetricPower.tmulTensorPower_asAlgebraHom_tmul`).
The map is natural in `M` and `N` (`SymmetricPower.tmulTensorPower_map_tmul_map`), and it is onto
(`SymmetricPower.tmulTensorPower_surjective`).

For `M = kᵐ`, `N = kⁿ` and `ι = Fin d`, the target is the space of degree-`d` forms in the
entries of an `m × n` matrix, and the map sends `(⨂ᵢ vᵢ) ⊗ (⨂ᵢ wᵢ)` to the form
`Z ↦ ∏ᵢ vᵢᵀ Z wᵢ`. Restricted to pairs of Weyl modules of the same shape it gives the summands
of the Cauchy decomposition (`TauCeti.cauchyDecomposition`).
-/

public section

open scoped TensorProduct

namespace SymmetricPower

variable (R : Type*) [CommSemiring R] (ι : Type*) (M N : Type*) [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Multiplying tensor factors in pairs: the linear map
`(⨂ᵢ xᵢ) ⊗ (⨂ᵢ yᵢ) ↦ ⨂ₛᵢ (xᵢ ⊗ yᵢ)` from the tensor product of two tensor powers to the
symmetric power of the tensor product. It is the inverse of the distributivity equivalence
`PiTensorProduct.tensorDistribEquiv` followed by the quotient map onto the symmetric power. -/
noncomputable def tmulTensorPower [Finite ι] :
    (⨂[R] (_ : ι), M) ⊗[R] (⨂[R] (_ : ι), N) →ₗ[R] Sym[R] ι (M ⊗[R] N) :=
  mk R ι (M ⊗[R] N) ∘ₗ
    (PiTensorProduct.tensorDistribEquiv R (fun _ : ι => M) (fun _ : ι => N)).symm.toLinearMap

variable {R ι M N} [Finite ι]

/-- The pairing multiplies the tensor factors of two pure tensors in pairs. -/
@[simp]
theorem tmulTensorPower_tprod_tmul_tprod (x : ι → M) (y : ι → N) :
    tmulTensorPower R ι M N ((⨂ₜ[R] i, x i) ⊗ₜ (⨂ₜ[R] i, y i)) = ⨂ₛ[R] i, x i ⊗ₜ[R] y i := by
  simp only [tmulTensorPower, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    PiTensorProduct.tensorDistribEquiv_symm_tmul, tprod, LinearMap.compMultilinearMap_apply]

omit [Finite ι] in
/-- Two linear maps out of `(⨂_ι M) ⊗ (⨂_ι N)` agree once they agree on the tensor products of
pure tensors. -/
private theorem ext_tprod_tmul_tprod {P : Type*} [AddCommMonoid P] [Module R P]
    {f g : (⨂[R] (_ : ι), M) ⊗[R] (⨂[R] (_ : ι), N) →ₗ[R] P}
    (h : ∀ (x : ι → M) (y : ι → N), f ((⨂ₜ[R] i, x i) ⊗ₜ (⨂ₜ[R] i, y i)) =
      g ((⨂ₜ[R] i, x i) ⊗ₜ (⨂ₜ[R] i, y i))) : f = g :=
  TensorProduct.ext <| PiTensorProduct.ext <| MultilinearMap.ext fun x =>
    PiTensorProduct.ext <| MultilinearMap.ext fun y => h x y

/-- **Simultaneous permutation invariance**: permuting the factors of both tensor powers by the
same permutation does not change the product. -/
theorem tmulTensorPower_reindex_tmul_reindex (σ : Equiv.Perm ι) (x : ⨂[R] (_ : ι), M)
    (y : ⨂[R] (_ : ι), N) :
    tmulTensorPower R ι M N
        (PiTensorProduct.reindex R (fun _ => M) σ x ⊗ₜ PiTensorProduct.reindex R (fun _ => N) σ y) =
      tmulTensorPower R ι M N (x ⊗ₜ y) := by
  have h : tmulTensorPower R ι M N ∘ₗ
      TensorProduct.map (PiTensorProduct.reindex R (fun _ => M) σ).toLinearMap
        (PiTensorProduct.reindex R (fun _ => N) σ).toLinearMap = tmulTensorPower R ι M N :=
    ext_tprod_tmul_tprod fun x y => by
      simpa [PiTensorProduct.reindex_tprod] using
        tprod_equiv (R := R) σ.symm fun i => x i ⊗ₜ[R] y i
  exact LinearMap.congr_fun h (x ⊗ₜ y)

/-- **Naturality**: applying linear maps in every factor before multiplying is applying their
tensor product in every factor of the symmetric power. -/
theorem tmulTensorPower_map_tmul_map {M' N' : Type*} [AddCommMonoid M'] [Module R M']
    [AddCommMonoid N'] [Module R N'] (f : M →ₗ[R] M') (g : N →ₗ[R] N') (x : ⨂[R] (_ : ι), M)
    (y : ⨂[R] (_ : ι), N) :
    tmulTensorPower R ι M' N'
        (PiTensorProduct.map (fun _ => f) x ⊗ₜ PiTensorProduct.map (fun _ => g) y) =
      map (TensorProduct.map f g) (tmulTensorPower R ι M N (x ⊗ₜ y)) := by
  have h : tmulTensorPower R ι M' N' ∘ₗ
      TensorProduct.map (PiTensorProduct.map fun _ => f) (PiTensorProduct.map fun _ => g) =
        map (TensorProduct.map f g) ∘ₗ tmulTensorPower R ι M N :=
    ext_tprod_tmul_tprod fun x y => by simp
  exact LinearMap.congr_fun h (x ⊗ₜ y)

/-- The product of tensor factors in pairs is onto: every symmetric tensor is a sum of symmetric
tensors of pure tensors. -/
theorem tmulTensorPower_surjective : Function.Surjective (tmulTensorPower R ι M N) :=
  (LinearMap.range_eq_top.mp (range_mk R ι (M ⊗[R] N))).comp (LinearEquiv.surjective _)

/-- **An element of `R[S_ι]` moves across the pairing as its antipode**: acting by `a` on the
first tensor power is acting by `S(a)`, the linear extension of `σ ↦ σ⁻¹`, on the second. -/
theorem tmulTensorPower_asAlgebraHom_tmul (a : MonoidAlgebra R (Equiv.Perm ι))
    (x : ⨂[R] (_ : ι), M) (y : ⨂[R] (_ : ι), N) :
    tmulTensorPower R ι M N
        ((PiTensorProduct.reindexRepresentation R M ι).asAlgebraHom a x ⊗ₜ y) =
      tmulTensorPower R ι M N
        (x ⊗ₜ (PiTensorProduct.reindexRepresentation R N ι).asAlgebraHom
          (HopfAlgebra.antipode R a) y) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, TensorProduct.tmul_add, ha,
      hb]
  | single σ r =>
    have hy : y = PiTensorProduct.reindexRepresentation R N ι σ
        (PiTensorProduct.reindexRepresentation R N ι σ⁻¹ y) := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    rw [MonoidAlgebra.antipode_single, Representation.asAlgebraHom_single,
      Representation.asAlgebraHom_single, LinearMap.smul_apply, LinearMap.smul_apply,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul,
      CommSemiring.antipode_eq_id, LinearMap.id_apply]
    conv_lhs => rw [hy]
    simp only [PiTensorProduct.reindexRepresentation_apply, LinearEquiv.coe_toLinearMap,
      tmulTensorPower_reindex_tmul_reindex]

end SymmetricPower
