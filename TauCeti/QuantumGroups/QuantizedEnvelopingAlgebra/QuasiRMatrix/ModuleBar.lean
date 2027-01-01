/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.QuasiRMatrix.Action
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Bar.Module

/-!
# The bar involution of a tensor product of modules

Let `ψ` be Lusztig's bar involution of `U = QuantizedEnvelopingAlgebra D q`, semilinear for an
involution `σ` of the field with `σ q = q⁻¹`. Let `ψ_M` and `ψ_N` be `σ`-semilinear involutions of
the `U`-modules `M` and `N` with `ψ_M (u m) = ψ(u) ψ_M m` and `ψ_N (u n) = ψ(u) ψ_N n`. The map
`ψ_M ⊗ ψ_N` of `M ⊗ N` is in general not compatible with the action of `U` through the coproduct.
If Lusztig's quasi-R-matrix `Θ^L` acts on `M ⊗ N`, then `Ψ = Θ^L ∘ (ψ_M ⊗ ψ_N)` is an involution
with `Ψ (u x) = ψ(u) Ψ x`.

The construction and the compatibility with `U` are given for semilinear maps `g : M → N` and
`g' : M' → N'` between modules. They need the finiteness condition on `N ⊗ N'` only.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.tensorBarMap`: the map `Θ^L ∘ (g ⊗ g')`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.tensorBarMap_smul`: `Ψ (u x) = ψ(u) Ψ x`.
* `TauCeti.QuantizedEnvelopingAlgebra.tensorBarMap_tensorBarMap`,
  `TauCeti.QuantizedEnvelopingAlgebra.involutive_tensorBarMap`: the maps of inverse pairs are
  inverse to each other, and `Ψ` is an involution if `ψ_M` and `ψ_N` are.
* `TauCeti.QuantizedEnvelopingAlgebra.map_lusztigQuasiROperator`,
  `TauCeti.QuantizedEnvelopingAlgebra.map_quasiROperator`: `ψ_M ⊗ ψ_N` exchanges the operators `Θ^L`
  and `Θ`.
* `TauCeti.QuantizedEnvelopingAlgebra.tensorBarMap_tmul_sub_mem`: `Ψ (m ⊗ n) - ψ_M m ⊗ ψ_N n` lies
  in each subspace that contains the `x⁻ ψ_M m ⊗ y⁺ ψ_N n` for `x` and `y` of the same nonzero
  degree.
* `TauCeti.QuantizedEnvelopingAlgebra.tensorBarMap_tmul_of_e_smul_eq_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.tensorBarMap_tmul_of_f_smul_eq_zero`:
  `Ψ (m ⊗ n) = ψ_M m ⊗ ψ_N n` if every `Eᵢ` kills `ψ_N n`, or if every `Fᵢ` kills `ψ_M m`.
* `TauCeti.QuantizedEnvelopingAlgebra.tensorBarMap_tmul_of_e_smul_e_smul_eq_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.tensorBarMap_tmul_of_f_smul_f_smul_eq_zero`: the values with
  one correction term.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §4.1 and §27.3.1.
* H. Bao and W. Wang, *Canonical bases in tensor products revisited*, Amer. J. Math. 138 (2016),
  §2.3.
-/

public section

open TensorProduct TauCeti.BialgebraModule

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {σ : K →+* K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  {M' : Type*} [AddCommGroup M'] [Module K M'] [Module (QuantizedEnvelopingAlgebra D q) M']
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M']
  {N : Type*} [AddCommGroup N] [Module K N] [Module (QuantizedEnvelopingAlgebra D q) N]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]
  {N' : Type*} [AddCommGroup N'] [Module K N'] [Module (QuantizedEnvelopingAlgebra D q) N']
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N']

local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "ℋ" => halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q)

variable (hq : q ≠ 0) (hq2 : ∀ i, (q ^ D.symmetrizer i) ^ 2 ≠ 1)

/-- The map `Θ^L ∘ (g ⊗ g')` from `M ⊗ M'` to `N ⊗ N'`, for semilinear maps `g : M → N` and
`g' : M' → N'`, where `Θ^L` is Lusztig's quasi-R-matrix. If `g = ψ_M` and `g' = ψ_(M')` are bar
involutions, this is the bar involution `Ψ` of `M ⊗ M'`. -/
noncomputable def tensorBarMap (g : M →ₛₗ[σ] N) (g' : M' →ₛₗ[σ] N')
    (h : IsQuasiRFinite D q N N') : Tensor K U M M' →ₛₗ[σ] Tensor K U N N' :=
  (tensorEquiv K U N N').symm.toLinearMap ∘ₛₗ lusztigQuasiROperator hq hq2 h ∘ₛₗ
    TensorProduct.map g g' ∘ₛₗ (tensorEquiv K U M M').toLinearMap

variable (g : M →ₛₗ[σ] N) (g' : M' →ₛₗ[σ] N') (h : IsQuasiRFinite D q N N')

/-- The defining formula of `tensorBarMap`, on the underlying tensor products. -/
theorem tensorEquiv_tensorBarMap (x : Tensor K U M M') :
    tensorEquiv K U N N' (tensorBarMap hq hq2 g g' h x) =
      lusztigQuasiROperator hq hq2 h (TensorProduct.map g g' (tensorEquiv K U M M' x)) := by
  simp [tensorBarMap]

/-- `Ψ (m ⊗ m') = Θ^L (g m ⊗ g' m')`. -/
theorem tensorBarMap_tmul (m : M) (m' : M') :
    tensorBarMap hq hq2 g g' h (tmul K U m m') =
      (tensorEquiv K U N N').symm (lusztigQuasiROperator hq hq2 h (g m ⊗ₜ g' m')) := by
  rw [LinearEquiv.eq_symm_apply, tensorEquiv_tensorBarMap, tensorEquiv_tmul, TensorProduct.map_tmul]

/-! ### Values on pure tensors -/

variable {g g'}

/-- `Ψ (m ⊗ m') = g m ⊗ g' m'` if `Eᵢ` kills `g' m'` for all `i`. -/
theorem tensorBarMap_tmul_of_e_smul_eq_zero (m : M) {m' : M'} (hm' : ∀ i, e D q i • g' m' = 0) :
    tensorBarMap hq hq2 g g' h (tmul K U m m') = tmul K U (g m) (g' m') := by
  rw [tensorBarMap_tmul, lusztigQuasiROperator_tmul_of_e_smul_eq_zero hq hq2 h _ hm',
    tensorEquiv_symm_tmul]

/-- `Ψ (m ⊗ m') = g m ⊗ g' m'` if `Fᵢ` kills `g m` for all `i`. -/
theorem tensorBarMap_tmul_of_f_smul_eq_zero {m : M} (m' : M') (hm : ∀ i, f D q i • g m = 0) :
    tensorBarMap hq hq2 g g' h (tmul K U m m') = tmul K U (g m) (g' m') := by
  rw [tensorBarMap_tmul, lusztigQuasiROperator_tmul_of_f_smul_eq_zero hq hq2 h _ hm,
    tensorEquiv_symm_tmul]

/-- `Ψ (m ⊗ m') = g m ⊗ g' m' - (qᵢ - qᵢ⁻¹) Fᵢ g m ⊗ Eᵢ g' m'` if `Eⱼ g' m' = 0` for `j ≠ i` and
`Eⱼ Eᵢ g' m' = 0` for all `j`. -/
theorem tensorBarMap_tmul_of_e_smul_e_smul_eq_zero (m : M) {m' : M'} {i : ι}
    (h1 : ∀ j ≠ i, e D q j • g' m' = 0) (h2 : ∀ j, e D q j • e D q i • g' m' = 0) :
    tensorBarMap hq hq2 g g' h (tmul K U m m') = tmul K U (g m) (g' m') -
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹) •
        tmul K U (f D q i • g m) (e D q i • g' m') := by
  rw [tensorBarMap_tmul, lusztigQuasiROperator_tmul_of_e_smul_e_smul_eq_zero hq hq2 h _ h1 h2,
    map_sub, map_smul, tensorEquiv_symm_tmul, tensorEquiv_symm_tmul]

/-- `Ψ (m ⊗ m') = g m ⊗ g' m' - (qᵢ - qᵢ⁻¹) Fᵢ g m ⊗ Eᵢ g' m'` if `Fⱼ g m = 0` for `j ≠ i` and
`Fⱼ Fᵢ g m = 0` for all `j`. -/
theorem tensorBarMap_tmul_of_f_smul_f_smul_eq_zero {m : M} (m' : M') {i : ι}
    (h1 : ∀ j ≠ i, f D q j • g m = 0) (h2 : ∀ j, f D q j • f D q i • g m = 0) :
    tensorBarMap hq hq2 g g' h (tmul K U m m') = tmul K U (g m) (g' m') -
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹) •
        tmul K U (f D q i • g m) (e D q i • g' m') := by
  rw [tensorBarMap_tmul, lusztigQuasiROperator_tmul_of_f_smul_f_smul_eq_zero hq hq2 h _ h1 h2,
    map_sub, map_smul, tensorEquiv_symm_tmul, tensorEquiv_symm_tmul]

/-- **Triangularity.** The vector `Ψ (m ⊗ m') - g m ⊗ g' m'` lies in each subspace `W` that contains
`x⁻ g m ⊗ y⁺ g' m'` for all `x` and `y` of the same nonzero degree. -/
theorem tensorBarMap_tmul_sub_mem {m : M} {m' : M'} {W : Submodule K (Tensor K U N N')}
    (hW : ∀ ν ≠ 0, ∀ x ∈ ℋ ν, ∀ y ∈ ℋ ν,
      tmul K U (negativeHalf D q x • g m) (positiveHalf D q y • g' m') ∈ W) :
    tensorBarMap hq hq2 g g' h (tmul K U m m') - tmul K U (g m) (g' m') ∈ W := by
  rw [tensorBarMap_tmul, ← tensorEquiv_symm_tmul, ← map_sub]
  refine lusztigQuasiROperator_tmul_sub_mem hq hq2 h
    (W := W.comap (tensorEquiv K U N N').symm.toLinearMap) fun ν hν x hx y hy => ?_
  rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, tensorEquiv_symm_tmul]
  exact hW ν hν x hx y hy

/-! ### Compatibility with the bar involution of `U` -/

section Bar

variable (hσ : σ q = q⁻¹) (hσ₂ : Function.Involutive σ)
  (hg : ∀ (u : QuantizedEnvelopingAlgebra D q) m, g (u • m) = lusztigBar D hq hσ hσ₂ u • g m)
  (hg' : ∀ (u : QuantizedEnvelopingAlgebra D q) m, g' (u • m) = lusztigBar D hq hσ hσ₂ u • g' m)
include hg hg'

/-- **`Ψ (u x) = ψ(u) Ψ x`** for `u ∈ U`, acting on the tensor products through the coproduct. -/
theorem tensorBarMap_smul (u : U) (x : Tensor K U M M') :
    tensorBarMap hq hq2 g g' h (u • x) =
      lusztigBar D hq hσ hσ₂ u • tensorBarMap hq hq2 g g' h x := by
  apply (tensorEquiv K U N N').injective
  rw [tensorEquiv_tensorBarMap, tensorEquiv_smul, tensorEquiv_smul, tensorEquiv_tensorBarMap,
    tensorAction_lusztigQuasiROperator hq hq2 h hσ hσ₂, lusztigBar_lusztigBar, tensorAction_apply,
    map_tensorPairAction_eq_tensorBar hq hσ hσ₂ hg hg', ← Bialgebra.comulAlgHom_apply,
    bialgebra_comulAlgHom]

/-- `(g ⊗ g') Θ^L = Θ (g ⊗ g')`, since `ψ ⊗ ψ` exchanges the components of `Θ^L` and of its inverse
`Θ`. -/
theorem map_lusztigQuasiROperator (h' : IsQuasiRFinite D q M M') (x : M ⊗[K] M') :
    TensorProduct.map g g' (lusztigQuasiROperator hq hq2 h' x) =
      quasiROperator hq hq2 h (TensorProduct.map g g' x) := by
  rw [lusztigQuasiROperator_apply, quasiROperator_apply]
  refine ((TensorProduct.map g g').toAddMonoidHom.map_finsum
    ((isQuasiRFinite_iff.mp h' x).subset fun ν hν =>
      ⟨_, lusztigQuasiRComponent_mem_tensorHalfPiece hq hq2 ν, hν⟩)).trans
        (finsum_congr fun ν => ?_)
  rw [LinearMap.toAddMonoidHom_coe, map_tensorPairAction_eq_tensorBar hq hσ hσ₂ hg hg',
    tensorBar_lusztigQuasiRComponent]

/-- `(g ⊗ g') Θ = Θ^L (g ⊗ g')`, as `ψ ⊗ ψ` exchanges the components of Lusztig's `Θ^L` and of its
inverse `Θ`. -/
theorem map_quasiROperator (h' : IsQuasiRFinite D q M M') (x : M ⊗[K] M') :
    TensorProduct.map g g' (quasiROperator hq hq2 h' x) =
      lusztigQuasiROperator hq hq2 h (TensorProduct.map g g' x) := by
  rw [← lusztigQuasiROperator_quasiROperator hq hq2 h (TensorProduct.map g g' _),
    ← map_lusztigQuasiROperator hq hq2 h hσ hσ₂ hg hg' h', lusztigQuasiROperator_quasiROperator]

/-- If `g₁` and `g₁'` are left inverse to `g` and `g'`, then the map of `g₁` and `g₁'` is left
inverse to that of `g` and `g'`. -/
theorem tensorBarMap_tensorBarMap {g₁ : N →ₛₗ[σ] M} {g₁' : N' →ₛₗ[σ] M'}
    (h' : IsQuasiRFinite D q M M') (h₁ : Function.LeftInverse g₁ g)
    (h₁' : Function.LeftInverse g₁' g') (x : Tensor K U M M') :
    tensorBarMap hq hq2 g₁ g₁' h' (tensorBarMap hq hq2 g g' h x) = x := by
  have hinv (y : M ⊗[K] M') : TensorProduct.map g₁ g₁' (TensorProduct.map g g' y) = y := by
    induction y with
    | add y z hy hz => rw [map_add, map_add, hy, hz]
    | tmul m m' => rw [TensorProduct.map_tmul, TensorProduct.map_tmul, h₁, h₁']
  apply (tensorEquiv K U M M').injective
  rw [tensorEquiv_tensorBarMap, tensorEquiv_tensorBarMap,
    ← map_quasiROperator hq hq2 h hσ hσ₂ hg hg' h', hinv, lusztigQuasiROperator_quasiROperator]

omit hg hg' in
/-- **`Ψ` is an involution** of `M ⊗ M'` if `ψ_M` and `ψ_(M')` are, and both are compatible with
Lusztig's bar involution of `U`. -/
theorem involutive_tensorBarMap {φ : M →ₛₗ[σ] M} {φ' : M' →ₛₗ[σ] M'}
    (h' : IsQuasiRFinite D q M M')
    (hφ : ∀ (u : U) m, φ (u • m) = lusztigBar D hq hσ hσ₂ u • φ m)
    (hφ' : ∀ (u : U) m, φ' (u • m) = lusztigBar D hq hσ hσ₂ u • φ' m)
    (hi : Function.Involutive φ) (hi' : Function.Involutive φ') :
    Function.Involutive (tensorBarMap hq hq2 φ φ' h') :=
  tensorBarMap_tensorBarMap hq hq2 h' hσ hσ₂ hφ hφ' h' hi.leftInverse hi'.leftInverse

end Bar

end TauCeti.QuantizedEnvelopingAlgebra
