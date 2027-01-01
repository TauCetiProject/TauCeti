/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.PDeriv
public import TauCeti.LinearAlgebra.SymmetricPower.Semilinear
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Data.Fin.Tuple.Basic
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
* `SymmetricPower.comulLeft_consMul`: the Leibniz rule.
* `SymmetricPower.comulLeft_mapₛₗ`, `SymmetricPower.comulLeft_map`: naturality.
* `SymmetricPower.comulLeft_eq_sum`: the splitting in a finite basis.
* `SymmetricPower.toSymmetricAlgebra_pderiv`: the derivative is `SymmetricAlgebra.pderiv`.
* `SymmetricPower.pderiv_consMul`, `SymmetricPower.pderiv_map`, `SymmetricPower.pderiv_comm`: the
  Leibniz rule, the chain rule and the commutation of derivatives.
-/

public section

open scoped TensorProduct

namespace SymmetricPower

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {n : ℕ}

/-! ### Splitting off one factor -/

/-- Omitting the `i`-th factor of a reordered product omits the `σ i`-th factor of the product. -/
private theorem tprod_removeNth_comp_perm (σ : Equiv.Perm (Fin (n + 1))) (v : Fin (n + 1) → M)
    (i : Fin (n + 1)) :
    (⨂ₛ[R] j, i.removeNth (fun k ↦ v (σ k)) j) = ⨂ₛ[R] j, (σ i).removeNth v j := by
  apply toSymmetricAlgebra_injective n
  simp only [toSymmetricAlgebra_tprod, Fin.removeNth_apply]
  rw [Fin.prod_univ_succAbove_eq_erase (fun k ↦ SymmetricAlgebra.ι R M (v (σ k))) i,
    Fin.prod_univ_succAbove_eq_erase (fun k ↦ SymmetricAlgebra.ι R M (v k)) (σ i)]
  exact Finset.prod_equiv σ (by simp) fun _ _ ↦ rfl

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

/-- Splitting a factor off an `(n + 1)`-st power. -/
theorem comulLeft_tprod_const (u : M) :
    comulLeft R M n (⨂ₛ[R] _, u) = (n + 1) • (u ⊗ₜ[R] (⨂ₛ[R] _, u)) := by
  simp [Fin.removeNth]

/-- **Naturality of splitting** for semilinear maps. -/
@[simp]
theorem comulLeft_mapₛₗ {R' M' : Type*} [CommSemiring R'] [AddCommMonoid M'] [Module R' M']
    {a : R →+* R'} (f : M →ₛₗ[a] M') (x : Sym[R]^(n + 1)M) :
    comulLeft R' M' n (mapₛₗ (n + 1) f x) =
      TensorProduct.map f (mapₛₗ n f) (comulLeft R M n x) := by
  suffices h : comulLeft R' M' n ∘ₛₗ mapₛₗ (n + 1) f =
      TensorProduct.map f (mapₛₗ n f) ∘ₛₗ comulLeft R M n from LinearMap.congr_fun h x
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

/-- **The Leibniz rule** for the derivative along `φ`. -/
@[simp]
theorem pderiv_consMul (φ : Module.Dual R M) (m : M) (x : Sym[R]^(n + 1)M) :
    pderiv (n + 1) φ (consMul R M (n + 1) m x) =
      φ m • x + consMul R M n m (pderiv n φ x) := by
  suffices h : ∀ t : M ⊗[R] Sym[R]^n M, TensorProduct.lid R _ (φ.rTensor _
      ((consMul R M n m).lTensor M t)) = consMul R M n m (TensorProduct.lid R _ (φ.rTensor _ t)) by
    simp [pderiv_apply, h]
  intro t
  induction t with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul u y => simp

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
  suffices h : comulLeft R M n = ∑ i, TensorProduct.mk R M _ (b i) ∘ₗ pderiv n (b.coord i) by
    simp [h]
  refine SymmetricPower.ext fun v ↦ ?_
  simp only [comulLeft_tprod, LinearMap.sum_apply, LinearMap.comp_apply, pderiv_tprod, map_sum,
    TensorProduct.mk_apply, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [TensorProduct.smul_tmul', ← TensorProduct.sum_tmul, Module.Basis.coord_apply,
    b.sum_repr]

end SymmetricPower
