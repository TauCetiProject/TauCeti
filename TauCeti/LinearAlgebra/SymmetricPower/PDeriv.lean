/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.PDeriv
public import TauCeti.LinearAlgebra.SymmetricPower.Algebra
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.RingTheory.Derivation.Basic

/-!
# Splitting one factor off a symmetric tensor, and partial derivatives

Splitting one factor off a symmetric tensor in all possible ways is the linear map

`Symⁿ⁺¹ M → M ⊗ Symⁿ M`, `v₀ ⋯ vₙ ↦ ∑ᵢ vᵢ ⊗ v₀ ⋯ v̂ᵢ ⋯ vₙ`.

In terms of the comultiplication of the symmetric algebra, for which every `v` in `M` is primitive,
it is the component of bidegree `(1, n)`, whence its name `comulLeft`. It is defined over every
commutative semiring and is natural for semilinear maps, so it commutes with extension of scalars.
Applying a linear form `φ` to the split factor gives the derivative `∂_φ : Symⁿ⁺¹ M → Symⁿ M`, the
restriction of `SymmetricAlgebra.pderiv φ` to degree `n + 1`. In a finite basis `b` of `M` with
coordinate derivatives `∂ᵢ`, a symmetric tensor `x` splits as `∑ᵢ bᵢ ⊗ ∂ᵢ x`.

## Main definitions

* `SymmetricPower.comulLeft`: the map `Symⁿ⁺¹ M → M ⊗ Symⁿ M`.
* `SymmetricPower.pderiv`: the derivative `Symⁿ⁺¹ M → Symⁿ M` along a linear form.

## Main results

* `SymmetricPower.comulLeft_tprod`: the formula on pure symmetric tensors.
* `SymmetricPower.comulLeft_consMul`, `SymmetricPower.comulLeft_consMul_zero`: the Leibniz rule, in
  positive degree and in degree zero.
* `SymmetricPower.comulLeft_tprod_const`: the splitting of `xⁿ⁺¹`.
* `SymmetricPower.comulLeft_mapₛₗ`, `SymmetricPower.comulLeft_map`: naturality.
* `SymmetricPower.comulLeft_eq_sum`: the splitting in a finite basis.
* `SymmetricPower.toSymmetricAlgebra_pderiv`: the derivative is `SymmetricAlgebra.pderiv`.
* `SymmetricPower.pderiv_consMul`, `SymmetricPower.pderiv_consMul_zero`: the Leibniz rule for
  derivatives, in positive degree and in degree zero.
* `SymmetricPower.pderiv_tprod_const`: the derivative of `xⁿ⁺¹`.
* `SymmetricPower.pderiv_map`, `SymmetricPower.pderiv_comm`: the chain rule and the commutation of
  derivatives.
-/

public section

open scoped TensorProduct

namespace SymmetricPower

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {n : ℕ}

/-! ### Splitting off one factor -/

variable (R M) in
/-- **Splitting off one factor**: the linear map `Symⁿ⁺¹ M → M ⊗ Symⁿ M`,
`v₀ ⋯ vₙ ↦ ∑ᵢ vᵢ ⊗ v₀ ⋯ v̂ᵢ ⋯ vₙ` (`SymmetricPower.comulLeft_tprod`). -/
noncomputable def comulLeft (n : ℕ) : Sym[R]^(n + 1)M →ₗ[R] M ⊗[R] Sym[R]^n M :=
  lift (∑ i, LinearMap.uncurryMid i
      { toFun m := (TensorProduct.mk R M (Sym[R]^n M) m).compMultilinearMap (tprod R)
        map_add' _ _ := by ext; simp
        map_smul' _ _ := by ext; simp }) fun σ ↦ by
    ext v
    simp only [MultilinearMap.domDomCongr_apply, sum_apply]
    refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
    simpa using congrArg (v (σ i) ⊗ₜ[R] ·) (tprod_removeNth_comp_perm σ v i)

/-- Splitting a pure symmetric tensor: each factor in turn is split off. -/
@[simp]
theorem comulLeft_tprod (v : Fin (n + 1) → M) :
    comulLeft R M n (⨂ₛ[R] i, v i) = ∑ i, v i ⊗ₜ[R] (⨂ₛ[R] j, i.removeNth v j) := by
  simp [comulLeft]

/-- **The Leibniz rule**: splitting a factor off `m x` splits off `m`, or splits a factor off
`x`. -/
@[simp]
theorem comulLeft_consMul (m : M) (x : Sym[R]^(n + 1)M) :
    comulLeft R M (n + 1) (consMul R M (n + 1) m x) =
      m ⊗ₜ[R] x + (consMul R M n m).lTensor M (comulLeft R M n x) := by
  suffices h : comulLeft R M (n + 1) ∘ₗ consMul R M (n + 1) m =
      TensorProduct.mk R M _ m + (consMul R M n m).lTensor M ∘ₗ comulLeft R M n from
    LinearMap.congr_fun h x
  refine SymmetricPower.ext fun v ↦ ?_
  simp [Fin.sum_univ_succ (n := n + 1), Fin.removeNth_succ_cons]

/-- **The Leibniz rule in degree zero**: for `x` of degree zero, the only factor to split off `m x`
is `m`. -/
@[simp]
theorem comulLeft_consMul_zero (m : M) (x : Sym[R]^0M) :
    comulLeft R M 0 (consMul R M 0 m x) = m ⊗ₜ[R] x := by
  suffices h : comulLeft R M 0 ∘ₗ consMul R M 0 m = TensorProduct.mk R M _ m from
    LinearMap.congr_fun h x
  refine SymmetricPower.ext fun v ↦ ?_
  simp [Subsingleton.elim _ v]

/-- Splitting a factor off an `(n + 1)`-st power. This closed form is preferred to the sum of
`SymmetricPower.comulLeft_tprod`. -/
@[simp high]
theorem comulLeft_tprod_const (u : M) :
    comulLeft R M n (⨂ₛ[R] _, u) = (n + 1) • (u ⊗ₜ[R] (⨂ₛ[R] _, u)) := by
  simp [comulLeft_tprod, Fin.removeNth]

/-- **Naturality of splitting** for semilinear maps. -/
@[simp]
theorem comulLeft_mapₛₗ {R' M' : Type*} [CommSemiring R'] [AddCommMonoid M'] [Module R' M']
    {a : R →+* R'} (f : M →ₛₗ[a] M') (x : Sym[R]^(n + 1)M) :
    comulLeft R' M' n (mapₛₗ f x) = TensorProduct.map f (mapₛₗ f) (comulLeft R M n x) := by
  suffices h : comulLeft R' M' n ∘ₛₗ mapₛₗ f =
      TensorProduct.map f (mapₛₗ f) ∘ₛₗ comulLeft R M n from LinearMap.congr_fun h x
  exact LinearMap.ext_on_range (span_tprod_eq_top R _ M) fun v ↦ by
    simp [Fin.removeNth_apply]

/-- **Naturality of splitting** for linear maps. -/
@[simp]
theorem comulLeft_map {N : Type*} [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N)
    (x : Sym[R]^(n + 1)M) :
    comulLeft R N n (map f x) = TensorProduct.map f (map f) (comulLeft R M n x) := by
  simpa using comulLeft_mapₛₗ f x

/-! ### Partial derivatives -/

/-- **The derivative along a linear form** `φ`, `v₀ ⋯ vₙ ↦ ∑ᵢ φ vᵢ • v₀ ⋯ v̂ᵢ ⋯ vₙ`
(`SymmetricPower.pderiv_tprod`): a factor is split off and `φ` is applied to it. -/
noncomputable def pderiv (n : ℕ) : Module.Dual R M →ₗ[R] Sym[R]^(n + 1)M →ₗ[R] Sym[R]^n M :=
  (TensorProduct.lid R (Sym[R]^n M)).toLinearMap.compRight R ∘ₗ
    (comulLeft R M n).lcomp R _ ∘ₗ LinearMap.rTensorHom (Sym[R]^n M)

/-- The derivative along `φ` applies `φ` to the factor that is split off. -/
theorem pderiv_apply (φ : Module.Dual R M) (x : Sym[R]^(n + 1)M) :
    pderiv n φ x = TensorProduct.lid R _ (φ.rTensor _ (comulLeft R M n x)) :=
  (rfl)

/-- The derivative of a pure symmetric tensor along a linear form. -/
@[simp]
theorem pderiv_tprod (φ : Module.Dual R M) (v : Fin (n + 1) → M) :
    pderiv n φ (⨂ₛ[R] i, v i) = ∑ i, φ (v i) • ⨂ₛ[R] j, i.removeNth v j := by
  simp [pderiv_apply]

/-- The derivative of an `(n + 1)`-st power along a linear form. This closed form is preferred to
the sum of `SymmetricPower.pderiv_tprod`. -/
@[simp high]
theorem pderiv_tprod_const (φ : Module.Dual R M) (u : M) :
    pderiv n φ (⨂ₛ[R] _, u) = (n + 1) • φ u • (⨂ₛ[R] _, u) := by
  simp [pderiv_apply]

/-- **The Leibniz rule** for the derivative along `φ`. -/
@[simp]
theorem pderiv_consMul (φ : Module.Dual R M) (m : M) (x : Sym[R]^(n + 1)M) :
    pderiv (n + 1) φ (consMul R M (n + 1) m x) =
      φ m • x + consMul R M n m (pderiv n φ x) := by
  simp [pderiv_apply, ← LinearMap.lTensor_rTensor_comm]

/-- **The Leibniz rule in degree zero** for the derivative along `φ`. -/
@[simp]
theorem pderiv_consMul_zero (φ : Module.Dual R M) (m : M) (x : Sym[R]^0M) :
    pderiv 0 φ (consMul R M 0 m x) = φ m • x := by
  simp [pderiv_apply]

/-- In the symmetric algebra, the derivative along `φ` is `SymmetricAlgebra.pderiv φ`. -/
@[simp]
theorem toSymmetricAlgebra_pderiv (φ : Module.Dual R M) (x : Sym[R]^(n + 1)M) :
    toSymmetricAlgebra R M n (pderiv n φ x) =
      SymmetricAlgebra.pderiv φ (toSymmetricAlgebra R M (n + 1) x) := by
  suffices h : toSymmetricAlgebra R M n ∘ₗ pderiv n φ =
      (SymmetricAlgebra.pderiv φ).toLinearMap ∘ₗ toSymmetricAlgebra R M (n + 1) from
    LinearMap.congr_fun h x
  refine SymmetricPower.ext fun v ↦ ?_
  simp only [LinearMap.comp_apply, pderiv_tprod, map_sum, map_smul, toSymmetricAlgebra_tprod,
    Derivation.coeFn_coe, Derivation.leibniz_prod, Fin.removeNth_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.prod_univ_succAbove_eq_erase (fun k ↦ SymmetricAlgebra.ι R M (v k)) i,
    SymmetricAlgebra.pderiv_ι, smul_eq_mul, mul_comm, Algebra.smul_def]

/-- **The chain rule**: differentiating the image of `x` under the map induced by `f` along `φ`
is the image of the derivative of `x` along `φ ∘ f`. -/
theorem pderiv_map {N : Type*} [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N)
    (φ : Module.Dual R N) (x : Sym[R]^(n + 1)M) :
    pderiv n φ (map f x) = map f (pderiv n (φ ∘ₗ f) x) :=
  toSymmetricAlgebra_injective n <| by simp [SymmetricAlgebra.pderiv_map]

/-- Derivatives along two linear forms commute. -/
theorem pderiv_comm (φ ψ : Module.Dual R M) (x : Sym[R]^(n + 2)M) :
    pderiv n φ (pderiv (n + 1) ψ x) = pderiv n ψ (pderiv (n + 1) φ x) :=
  toSymmetricAlgebra_injective n <| by
    simp only [toSymmetricAlgebra_pderiv, SymmetricAlgebra.pderiv_comm φ ψ]

/-- **Splitting in a finite basis**: `x ↦ ∑ᵢ bᵢ ⊗ ∂ᵢ x`, where `∂ᵢ` is the derivative along the
`i`-th coordinate form. -/
theorem comulLeft_eq_sum {κ : Type*} [Fintype κ] (b : Module.Basis κ R M)
    (x : Sym[R]^(n + 1)M) :
    comulLeft R M n x = ∑ i, b i ⊗ₜ[R] pderiv n (b.coord i) x := by
  classical
  rw [← (TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply (comulLeft R M n x),
    TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [TensorProduct.equivFinsuppOfBasisLeft_apply, pderiv_apply]

end SymmetricPower
