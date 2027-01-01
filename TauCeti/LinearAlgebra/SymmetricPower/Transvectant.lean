/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Semilinear
public import TauCeti.LinearAlgebra.ExteriorPower.Square
public import TauCeti.LinearAlgebra.SymmetricPower.Mul
public import TauCeti.LinearAlgebra.SymmetricPower.PDeriv
import TauCeti.Data.Fin.VecNotation
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# The second transvectant on symmetric powers

Write `Symⁿ M` for the symmetric powers of a module `M` over a commutative ring `R`. Cayley's Omega
process is the linear map

`Symⁿ⁺¹ M ⊗ Symᵐ⁺¹ M → ⋀² M ⊗ (Symⁿ M ⊗ Symᵐ M)`

that splits one factor off each argument and takes the wedge of the two split factors. Applying it
twice and multiplying the remaining symmetric tensors gives the **second transvectant**

`Symⁿ⁺² M ⊗ Symᵐ⁺² M → Symⁿ⁺ᵐ M ⊗ (⋀² M ⊗ ⋀² M)`.

Neither construction uses a basis or a condition on `R`. In a frame `x, y` of a module of rank two,
the second transvectant of `f` and `g` is the classical

`(f_xx g_yy - 2 f_xy g_xy + f_yy g_xx) (x ∧ y)²`.

Both maps are natural for semilinear maps, hence equivariant for linear maps and compatible with
extension of scalars. In particular, on a module of rank two the second transvectant intertwines
the action of an endomorphism `f` with its action on `Symⁿ⁺ᵐ M` twisted by `(det f)²`.

For `m = 0`, the case of a quadratic form `g ∈ Sym² M`, set `d = n + 2`. The vector
`xᵈ ⊗ y² - 2 xᵈ⁻¹ y ⊗ x y + xᵈ⁻² y² ⊗ x²` is the highest-weight vector of the copy of
`Symᵈ⁻² M ⊗ (⋀² M)²` in `Symᵈ M ⊗ Sym² M`, and its second transvectant is
`2 d (d + 1) xᵈ⁻² ⊗ (x ∧ y)²`. When `2 d (d + 1)` is a unit, dividing by it gives the **normalized
transvectant** `Symᵈ M ⊗ Sym² M → Symᵈ⁻² M ⊗ (⋀² M)²`, which sends this vector to
`xᵈ⁻² ⊗ (x ∧ y)²`. In characteristic `p` the condition holds for `p > d + 1`, and fails for
`p = d + 1`, where the factor is zero. The normalized transvectant can be nonzero on `f ⊗ g` when
`g` has rank one: for `d = 2` it sends `x² ⊗ y²` to `(x ∧ y)² / 3`. A vector-valued theta operator
on genus-two Siegel modular forms modulo `p` acts on Fourier coefficients through this map, applied
to a coefficient and its index, a binary quadratic form.

## Main definitions

* `SymmetricPower.cayleyOmega`: Cayley's Omega process.
* `SymmetricPower.secondTransvectant`: the second transvectant.
* `SymmetricPower.normalizedTransvectant`: the second transvectant with a quadratic form, divided by
  `2 d (d + 1)`.

## Main results

* `SymmetricPower.cayleyOmega_tprod_tmul_tprod`, `SymmetricPower.cayleyOmega_tmul_eq_of_basis`: the
  Omega process on pure symmetric tensors and in a frame.
* `SymmetricPower.secondTransvectant_tmul_eq_of_basis`,
  `SymmetricPower.normalizedTransvectant_tmul_eq_of_basis`: the formulas in a frame.
* `SymmetricPower.secondTransvectant_mapₛₗ`, `SymmetricPower.normalizedTransvectant_mapₛₗ`:
  naturality for semilinear maps, including extension of scalars.
* `SymmetricPower.secondTransvectant_map_self`, `SymmetricPower.normalizedTransvectant_map_self`:
  the twist by `(det f)²` in rank two.
* `SymmetricPower.secondTransvectant_highestWeight`,
  `SymmetricPower.normalizedTransvectant_highestWeight`: the values on the highest-weight vector.
* `SymmetricPower.isUnit_two_mul_add_two_mul_add_three_of_lt`: the condition in characteristic `p`.

## References

* P. J. Olver, *Classical Invariant Theory*, London Mathematical Society Student Texts 44 (1999),
  Chapter 5, for the Omega process and transvectants.
* T. Yamauchi, *The weight reduction of mod p Siegel modular forms for GSp₄*, arXiv:1410.7894v5, the
  decomposition (3.31) and Proposition 3.12, for the normalized projection.
* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020), Proposition 8.9(2).
-/

public section

open scoped TensorProduct
open exteriorPower (ιMulti wedgeTwo semilinearMap)

namespace SymmetricPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-! ### Cayley's Omega process -/

variable (R M) in
/-- **Cayley's Omega process**: the linear map
`Symⁿ⁺¹ M ⊗ Symᵐ⁺¹ M → ⋀² M ⊗ (Symⁿ M ⊗ Symᵐ M)` which splits one factor off each argument and
takes the wedge of the two split factors
(`SymmetricPower.cayleyOmega_tprod_tmul_tprod`). -/
noncomputable def cayleyOmega (n m : ℕ) :
    Sym[R]^(n + 1) M ⊗[R] Sym[R]^(m + 1) M →ₗ[R] ⋀[R]^2 M ⊗[R] (Sym[R]^n M ⊗[R] Sym[R]^m M) :=
  wedgeTwo.rTensor _ ∘ₗ (TensorProduct.tensorTensorTensorComm R M _ M _).toLinearMap ∘ₗ
    TensorProduct.map (comulLeft R M n) (comulLeft R M m)

variable {n m : ℕ}

/-- The Omega process in terms of the split factors. -/
theorem cayleyOmega_tmul (x : Sym[R]^(n + 1)M) (y : Sym[R]^(m + 1)M) :
    cayleyOmega R M n m (x ⊗ₜ y) =
      wedgeTwo.rTensor _ (TensorProduct.tensorTensorTensorComm R M _ M _
        (comulLeft R M n x ⊗ₜ comulLeft R M m y)) :=
  (rfl)

/-- The Omega process on pure symmetric tensors sums over the pairs of split factors. -/
@[simp]
theorem cayleyOmega_tprod_tmul_tprod (v : Fin (n + 1) → M) (w : Fin (m + 1) → M) :
    cayleyOmega R M n m ((⨂ₛ[R] i, v i) ⊗ₜ (⨂ₛ[R] j, w j)) =
      ∑ i, ∑ j, ιMulti R 2 ![v i, w j] ⊗ₜ
        ((⨂ₛ[R] k, i.removeNth v k) ⊗ₜ (⨂ₛ[R] k, j.removeNth w k)) := by
  simp only [cayleyOmega_tmul, comulLeft_tprod, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    map_sum, TensorProduct.tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul,
    exteriorPower.wedgeTwo_tmul]
  exact Finset.sum_comm

/-- **Naturality of the Omega process** for semilinear maps. -/
@[simp]
theorem cayleyOmega_mapₛₗ {R' M' : Type*} [CommRing R'] [AddCommGroup M'] [Module R' M']
    {a : R →+* R'} (f : M →ₛₗ[a] M') (z : Sym[R]^(n + 1)M ⊗[R] Sym[R]^(m + 1)M) :
    cayleyOmega R' M' n m (TensorProduct.map (mapₛₗ (n + 1) f) (mapₛₗ (m + 1) f) z) =
      TensorProduct.map (semilinearMap 2 f) (TensorProduct.map (mapₛₗ n f) (mapₛₗ m f))
        (cayleyOmega R M n m z) := by
  have h (s : M ⊗[R] Sym[R]^n M) (t : M ⊗[R] Sym[R]^m M) :
      wedgeTwo.rTensor _ (TensorProduct.tensorTensorTensorComm R' M' _ M' _
          (TensorProduct.map f (mapₛₗ n f) s ⊗ₜ TensorProduct.map f (mapₛₗ m f) t)) =
        TensorProduct.map (semilinearMap 2 f) (TensorProduct.map (mapₛₗ n f) (mapₛₗ m f))
          (wedgeTwo.rTensor _ (TensorProduct.tensorTensorTensorComm R M _ M _ (s ⊗ₜ t))) := by
    induction s with
    | add s₁ s₂ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
    | tmul u x =>
      induction t with
      | add t₁ t₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
      | tmul w y =>
        simp [Matrix.comp_vec2]
  induction z with
  | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul x y =>
    rw [TensorProduct.map_tmul, cayleyOmega_tmul, cayleyOmega_tmul, comulLeft_mapₛₗ,
      comulLeft_mapₛₗ, h]

/-- **Naturality of the Omega process** for linear maps. -/
@[simp]
theorem cayleyOmega_map {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (z : Sym[R]^(n + 1)M ⊗[R] Sym[R]^(m + 1)M) :
    cayleyOmega R N n m (TensorProduct.map (map f) (map f) z) =
      TensorProduct.map (exteriorPower.map 2 f) (TensorProduct.map (map f) (map f))
        (cayleyOmega R M n m z) := by
  simpa using cayleyOmega_mapₛₗ f z

/-- The Omega process on two powers. -/
theorem cayleyOmega_tprod_const_tmul_tprod_const (u w : M) :
    cayleyOmega R M n m ((⨂ₛ[R] _, u) ⊗ₜ (⨂ₛ[R] _, w)) =
      ((n + 1) * (m + 1)) • ιMulti R 2 ![u, w] ⊗ₜ ((⨂ₛ[R] _, u) ⊗ₜ (⨂ₛ[R] _, w)) := by
  simp [Fin.removeNth, mul_smul]

/-- **The Omega process in a frame**: in a basis `x, y` of a module of rank two it is
`∂ₓ ⊗ ∂_y - ∂_y ⊗ ∂ₓ`, with values in the line of `x ∧ y`. -/
theorem cayleyOmega_tmul_eq_of_basis (b : Module.Basis (Fin 2) R M) (x : Sym[R]^(n + 1)M)
    (y : Sym[R]^(m + 1)M) :
    cayleyOmega R M n m (x ⊗ₜ y) =
      ιMulti R 2 ![b 0, b 1] ⊗ₜ (pderiv n (b.coord 0) x ⊗ₜ pderiv m (b.coord 1) y -
        pderiv n (b.coord 1) x ⊗ₜ pderiv m (b.coord 0) y) := by
  simp only [cayleyOmega_tmul, comulLeft_eq_sum b, Fin.sum_univ_two, TensorProduct.add_tmul,
    TensorProduct.tmul_add, map_add, TensorProduct.tensorTensorTensorComm_tmul,
    LinearMap.rTensor_tmul, exteriorPower.wedgeTwo_tmul, exteriorPower.ιMulti_two_self,
    exteriorPower.ιMulti_two_swap (b 0) (b 1), TensorProduct.neg_tmul, TensorProduct.zero_tmul,
    TensorProduct.tmul_sub]
  abel

/-! ### The second transvectant -/

variable (R M) in
/-- Collect the two wedges and multiply the two symmetric tensors:
`w ⊗ (w' ⊗ (x ⊗ y)) ↦ x y ⊗ (w ⊗ w')`. -/
private noncomputable def collect (n m : ℕ) :
    ⋀[R]^2 M ⊗[R] (⋀[R]^2 M ⊗[R] (Sym[R]^n M ⊗[R] Sym[R]^m M)) →ₗ[R]
      Sym[R]^(n + m) M ⊗[R] (⋀[R]^2 M ⊗[R] ⋀[R]^2 M) :=
  (mul R M n m).rTensor _ ∘ₗ (TensorProduct.comm R _ _).toLinearMap ∘ₗ
    (TensorProduct.assoc R _ _ _).symm.toLinearMap

private theorem collect_tmul_tmul (w w' : ⋀[R]^2 M) (t : Sym[R]^n M ⊗[R] Sym[R]^m M) :
    collect R M n m (w ⊗ₜ (w' ⊗ₜ t)) = mul R M n m t ⊗ₜ (w ⊗ₜ w') := by
  simp [collect]

variable (R M) in
/-- **The second transvectant**: the linear map
`Symⁿ⁺² M ⊗ Symᵐ⁺² M → Symⁿ⁺ᵐ M ⊗ (⋀² M ⊗ ⋀² M)` which applies the Omega process twice and then
multiplies the two symmetric tensors. In a frame `x, y` it is `f_xx g_yy - 2 f_xy g_xy + f_yy g_xx`
times `(x ∧ y)²` (`SymmetricPower.secondTransvectant_tmul_eq_of_basis`). -/
noncomputable def secondTransvectant (n m : ℕ) :
    Sym[R]^(n + 2) M ⊗[R] Sym[R]^(m + 2) M →ₗ[R] Sym[R]^(n + m) M ⊗[R] (⋀[R]^2 M ⊗[R] ⋀[R]^2 M) :=
  collect R M n m ∘ₗ (cayleyOmega R M n m).lTensor _ ∘ₗ cayleyOmega R M (n + 1) (m + 1)

/-- The second transvectant in terms of the Omega process. -/
theorem secondTransvectant_apply (z : Sym[R]^(n + 2)M ⊗[R] Sym[R]^(m + 2)M) :
    secondTransvectant R M n m z =
      (mul R M n m).rTensor _ (TensorProduct.comm R _ _ ((TensorProduct.assoc R _ _ _).symm
        ((cayleyOmega R M n m).lTensor _ (cayleyOmega R M (n + 1) (m + 1) z)))) :=
  (rfl)

private theorem secondTransvectant_eq_collect (z : Sym[R]^(n + 2)M ⊗[R] Sym[R]^(m + 2)M) :
    secondTransvectant R M n m z =
      collect R M n m ((cayleyOmega R M n m).lTensor _ (cayleyOmega R M (n + 1) (m + 1) z)) :=
  (rfl)

/-- **Naturality of the second transvectant** for semilinear maps. -/
@[simp]
theorem secondTransvectant_mapₛₗ {R' M' : Type*} [CommRing R'] [AddCommGroup M'] [Module R' M']
    {a : R →+* R'} (f : M →ₛₗ[a] M') (z : Sym[R]^(n + 2)M ⊗[R] Sym[R]^(m + 2)M) :
    secondTransvectant R' M' n m (TensorProduct.map (mapₛₗ (n + 2) f) (mapₛₗ (m + 2) f) z) =
      TensorProduct.map (mapₛₗ (n + m) f)
        (TensorProduct.map (semilinearMap 2 f) (semilinearMap 2 f))
        (secondTransvectant R M n m z) := by
  have hmul (t : Sym[R]^n M ⊗[R] Sym[R]^m M) :
      mul R' M' n m (TensorProduct.map (mapₛₗ n f) (mapₛₗ m f) t) =
        mapₛₗ (n + m) f (mul R M n m t) := by
    induction t with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul x y => rw [TensorProduct.map_tmul, mapₛₗ_mul]
  have h (s : ⋀[R]^2 M ⊗[R] (⋀[R]^2 M ⊗[R] (Sym[R]^n M ⊗[R] Sym[R]^m M))) :
      collect R' M' n m (TensorProduct.map (semilinearMap 2 f) (TensorProduct.map
          (semilinearMap 2 f) (TensorProduct.map (mapₛₗ n f) (mapₛₗ m f))) s) =
        TensorProduct.map (mapₛₗ (n + m) f)
          (TensorProduct.map (semilinearMap 2 f) (semilinearMap 2 f)) (collect R M n m s) := by
    induction s with
    | add s₁ s₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul w s =>
      induction s with
      | add s₁ s₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
      | tmul w' t => simp only [TensorProduct.map_tmul, collect_tmul_tmul, hmul]
  have hΩ (s : ⋀[R]^2 M ⊗[R] (Sym[R]^(n + 1) M ⊗[R] Sym[R]^(m + 1) M)) :
      (cayleyOmega R' M' n m).lTensor _ (TensorProduct.map (semilinearMap 2 f)
          (TensorProduct.map (mapₛₗ (n + 1) f) (mapₛₗ (m + 1) f)) s) =
        TensorProduct.map (semilinearMap 2 f) (TensorProduct.map (semilinearMap 2 f)
          (TensorProduct.map (mapₛₗ n f) (mapₛₗ m f))) ((cayleyOmega R M n m).lTensor _ s) := by
    induction s with
    | add s₁ s₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul w t => simp [cayleyOmega_mapₛₗ]
  rw [secondTransvectant_eq_collect, cayleyOmega_mapₛₗ, hΩ, h, secondTransvectant_eq_collect]

/-- **Naturality of the second transvectant** for linear maps. -/
@[simp]
theorem secondTransvectant_map {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (z : Sym[R]^(n + 2)M ⊗[R] Sym[R]^(m + 2)M) :
    secondTransvectant R N n m (TensorProduct.map (map f) (map f) z) =
      TensorProduct.map (map f)
        (TensorProduct.map (exteriorPower.map 2 f) (exteriorPower.map 2 f))
        (secondTransvectant R M n m z) := by
  simpa using secondTransvectant_mapₛₗ f z

/-- **The determinant square**: on a module of rank two, the second transvectant intertwines the
action of an endomorphism `f` with its action on `Symⁿ⁺ᵐ M` twisted by `(det f)²`. -/
theorem secondTransvectant_map_self (hM : Nonempty (Module.Basis (Fin 2) R M)) (f : M →ₗ[R] M)
    (z : Sym[R]^(n + 2)M ⊗[R] Sym[R]^(m + 2)M) :
    secondTransvectant R M n m (TensorProduct.map (map f) (map f) z) =
      LinearMap.det f ^ 2 • (map f).rTensor _ (secondTransvectant R M n m z) := by
  rw [secondTransvectant_map, hM.some.map_exteriorPower_top_eq_det_smul,
    TensorProduct.map_smul_left, TensorProduct.map_smul_right, TensorProduct.map_smul_right,
    TensorProduct.map_smul_right, TensorProduct.map_id, smul_smul, LinearMap.smul_apply,
    ← pow_two, LinearMap.rTensor]

/-- The second transvectant of two powers. -/
@[simp]
theorem secondTransvectant_tprod_const_tmul_tprod_const (u w : M) :
    secondTransvectant R M n m ((⨂ₛ[R] _, u) ⊗ₜ (⨂ₛ[R] _, w)) =
      ((n + 1) * (n + 2) * ((m + 1) * (m + 2))) •
        mul R M n m ((⨂ₛ[R] _, u) ⊗ₜ (⨂ₛ[R] _, w)) ⊗ₜ
          (ιMulti R 2 ![u, w] ⊗ₜ ιMulti R 2 ![u, w]) := by
  rw [secondTransvectant_eq_collect, cayleyOmega_tprod_const_tmul_tprod_const, map_nsmul,
    LinearMap.lTensor_tmul, cayleyOmega_tprod_const_tmul_tprod_const, TensorProduct.tmul_smul,
    map_nsmul, map_nsmul, collect_tmul_tmul, smul_smul]
  congr 1
  ring

/-- **The second transvectant in a frame** `x, y`: it is
`f_xx g_yy - 2 f_xy g_xy + f_yy g_xx`, with values in the line of `(x ∧ y)²`. -/
theorem secondTransvectant_tmul_eq_of_basis (b : Module.Basis (Fin 2) R M) (f : Sym[R]^(n + 2)M)
    (g : Sym[R]^(m + 2)M) :
    secondTransvectant R M n m (f ⊗ₜ g) =
      (mul R M n m (pderiv n (b.coord 0) (pderiv (n + 1) (b.coord 0) f) ⊗ₜ
            pderiv m (b.coord 1) (pderiv (m + 1) (b.coord 1) g)) -
          2 • mul R M n m (pderiv n (b.coord 0) (pderiv (n + 1) (b.coord 1) f) ⊗ₜ
            pderiv m (b.coord 0) (pderiv (m + 1) (b.coord 1) g)) +
          mul R M n m (pderiv n (b.coord 1) (pderiv (n + 1) (b.coord 1) f) ⊗ₜ
            pderiv m (b.coord 0) (pderiv (m + 1) (b.coord 0) g))) ⊗ₜ
        (ιMulti R 2 ![b 0, b 1] ⊗ₜ ιMulti R 2 ![b 0, b 1]) := by
  rw [secondTransvectant_eq_collect, cayleyOmega_tmul_eq_of_basis b, LinearMap.lTensor_tmul,
    map_sub, cayleyOmega_tmul_eq_of_basis b, cayleyOmega_tmul_eq_of_basis b,
    ← TensorProduct.tmul_sub, collect_tmul_tmul]
  congr 1
  simp only [map_sub, pderiv_comm (b.coord 1) (b.coord 0)]
  abel

/-! ### The highest-weight vector -/

/-- Splitting a factor off `y xᵏ` splits off `y`, or splits off `x`. -/
private theorem exists_comulLeft_consMul_tprod_const (x y : M) (k : ℕ) :
    ∃ t : Sym[R]^k M, comulLeft R M k (consMul R M k y (⨂ₛ[R] _, x)) =
      y ⊗ₜ[R] (⨂ₛ[R] _, x) + x ⊗ₜ[R] t := by
  cases k with
  | zero =>
    refine ⟨0, ?_⟩
    rw [consMul_tprod, comulLeft_tprod, Fin.sum_univ_one, Fin.cons_zero, TensorProduct.tmul_zero,
      add_zero]
    congr 2
  | succ k =>
    refine ⟨(k + 1) • consMul R M k y (⨂ₛ[R] _, x), ?_⟩
    rw [comulLeft_consMul, comulLeft_tprod_const, map_nsmul, LinearMap.lTensor_tmul,
      TensorProduct.tmul_smul]

/-- The Omega process on `y xᵏ ⊗ xʲ⁺¹`. -/
private theorem cayleyOmega_consMul_tmul_tprod_const (x y : M) (k j : ℕ) :
    cayleyOmega R M k j (consMul R M k y (⨂ₛ[R] _, x) ⊗ₜ (⨂ₛ[R] _, x)) =
      ιMulti R 2 ![x, y] ⊗ₜ (-(j + 1 : R) • (⨂ₛ[R] _, x) ⊗ₜ (⨂ₛ[R] _, x)) := by
  obtain ⟨t, ht⟩ := exists_comulLeft_consMul_tprod_const (R := R) x y k
  simp only [cayleyOmega_tmul, ht, comulLeft_tprod_const, TensorProduct.add_tmul,
    TensorProduct.tmul_smul, map_add, map_nsmul, TensorProduct.tensorTensorTensorComm_tmul,
    LinearMap.rTensor_tmul, exteriorPower.wedgeTwo_tmul, exteriorPower.ιMulti_two_self,
    exteriorPower.ιMulti_two_swap x y, TensorProduct.neg_tmul, TensorProduct.zero_tmul, add_zero]
  module

/-- The Omega process on `xᵏ⁺¹ ⊗ y xʲ`. -/
private theorem cayleyOmega_tprod_const_tmul_consMul (x y : M) (k j : ℕ) :
    cayleyOmega R M k j ((⨂ₛ[R] _, x) ⊗ₜ consMul R M j y (⨂ₛ[R] _, x)) =
      (k + 1) • ιMulti R 2 ![x, y] ⊗ₜ ((⨂ₛ[R] _, x) ⊗ₜ (⨂ₛ[R] _, x)) := by
  obtain ⟨t, ht⟩ := exists_comulLeft_consMul_tprod_const (R := R) x y j
  simp only [cayleyOmega_tmul, ht, comulLeft_tprod_const, TensorProduct.tmul_add,
    ← TensorProduct.smul_tmul', map_add, map_nsmul, TensorProduct.tensorTensorTensorComm_tmul,
    LinearMap.rTensor_tmul, exteriorPower.wedgeTwo_tmul, exteriorPower.ιMulti_two_self,
    TensorProduct.zero_tmul, smul_zero, add_zero]

/-- The Omega process on `y² xᵏ ⊗ xʲ⁺¹`. -/
private theorem cayleyOmega_consMul_consMul_tmul_tprod_const (x y : M) (k j : ℕ) :
    cayleyOmega R M (k + 1) j
        (consMul R M (k + 1) y (consMul R M k y (⨂ₛ[R] _, x)) ⊗ₜ (⨂ₛ[R] _, x)) =
      ιMulti R 2 ![x, y] ⊗ₜ
        (-(2 * (j + 1) : R) • consMul R M k y (⨂ₛ[R] _, x) ⊗ₜ (⨂ₛ[R] _, x)) := by
  obtain ⟨t, ht⟩ := exists_comulLeft_consMul_tprod_const (R := R) x y k
  simp only [cayleyOmega_tmul, comulLeft_consMul, ht, comulLeft_tprod_const, map_add,
    LinearMap.lTensor_tmul, TensorProduct.add_tmul, TensorProduct.tmul_smul, map_nsmul,
    TensorProduct.tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul,
    exteriorPower.wedgeTwo_tmul, exteriorPower.ιMulti_two_self,
    exteriorPower.ιMulti_two_swap x y, TensorProduct.neg_tmul,
    TensorProduct.zero_tmul, add_zero]
  module

/-- The Omega process on `y xᵏ⁺¹ ⊗ y xʲ⁺¹`. -/
private theorem cayleyOmega_consMul_tmul_consMul (x y : M) (k j : ℕ) :
    cayleyOmega R M (k + 1) (j + 1)
        (consMul R M (k + 1) y (⨂ₛ[R] _, x) ⊗ₜ consMul R M (j + 1) y (⨂ₛ[R] _, x)) =
      ιMulti R 2 ![x, y] ⊗ₜ ((k + 1 : R) • consMul R M k y (⨂ₛ[R] _, x) ⊗ₜ (⨂ₛ[R] _, x) +
        (-(j + 1) : R) • (⨂ₛ[R] _, x) ⊗ₜ consMul R M j y (⨂ₛ[R] _, x)) := by
  simp only [cayleyOmega_tmul, comulLeft_consMul, comulLeft_tprod_const, map_add, map_nsmul,
    LinearMap.lTensor_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
    TensorProduct.tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul,
    exteriorPower.wedgeTwo_tmul, exteriorPower.ιMulti_two_self,
    exteriorPower.ιMulti_two_swap x y, TensorProduct.neg_tmul,
    TensorProduct.zero_tmul, zero_add, smul_zero, add_zero]
  module

/-- **The second transvectant of the highest-weight vector**: for `d = n + 2` it sends
`xᵈ ⊗ y² - 2 xᵈ⁻¹ y ⊗ x y + xᵈ⁻² y² ⊗ x²` to `2 d (d + 1) xᵈ⁻² ⊗ (x ∧ y)²`. -/
theorem secondTransvectant_highestWeight (x y : M) :
    secondTransvectant R M n 0 ((⨂ₛ[R] _, x) ⊗ₜ (⨂ₛ[R] _, y) -
        2 • consMul R M (n + 1) y (⨂ₛ[R] _, x) ⊗ₜ consMul R M 1 y (⨂ₛ[R] _, x) +
        consMul R M (n + 1) y (consMul R M n y (⨂ₛ[R] _, x)) ⊗ₜ (⨂ₛ[R] _, x)) =
      (2 * (n + 2) * (n + 3)) • (⨂ₛ[R] (_ : Fin n), x) ⊗ₜ[R]
        (ιMulti R 2 ![x, y] ⊗ₜ[R] ιMulti R 2 ![x, y]) := by
  -- the three terms contribute `2 (n + 1) (n + 2)`, `4 (n + 1)` and `4`
  have h₁ : secondTransvectant R M n 0 ((⨂ₛ[R] _, x) ⊗ₜ (⨂ₛ[R] _, y)) =
      (2 * (n + 1) * (n + 2)) • (⨂ₛ[R] (_ : Fin n), x) ⊗ₜ[R]
        (ιMulti R 2 ![x, y] ⊗ₜ[R] ιMulti R 2 ![x, y]) := by
    rw [secondTransvectant_tprod_const_tmul_tprod_const, mul_tmul_tprod_zero]
    congr 1
    ring
  have h₂ : secondTransvectant R M n 0
      (consMul R M (n + 1) y (⨂ₛ[R] _, x) ⊗ₜ consMul R M 1 y (⨂ₛ[R] _, x)) =
      (-(2 * (n + 1)) : R) • (⨂ₛ[R] (_ : Fin n), x) ⊗ₜ[R]
        (ιMulti R 2 ![x, y] ⊗ₜ[R] ιMulti R 2 ![x, y]) := by
    simp only [secondTransvectant_eq_collect, cayleyOmega_consMul_tmul_consMul,
      LinearMap.lTensor_tmul, map_add, map_smul, cayleyOmega_consMul_tmul_tprod_const,
      cayleyOmega_tprod_const_tmul_consMul, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      map_nsmul, collect_tmul_tmul, mul_tmul_tprod_zero, Nat.cast_zero]
    module
  have h₃ : secondTransvectant R M n 0
      (consMul R M (n + 1) y (consMul R M n y (⨂ₛ[R] _, x)) ⊗ₜ (⨂ₛ[R] _, x)) =
      4 • (⨂ₛ[R] (_ : Fin n), x) ⊗ₜ[R] (ιMulti R 2 ![x, y] ⊗ₜ[R] ιMulti R 2 ![x, y]) := by
    simp only [secondTransvectant_eq_collect, cayleyOmega_consMul_consMul_tmul_tprod_const,
      LinearMap.lTensor_tmul, map_smul, cayleyOmega_consMul_tmul_tprod_const,
      TensorProduct.tmul_smul, collect_tmul_tmul, mul_tmul_tprod_zero, Nat.cast_zero,
      Nat.cast_add, Nat.cast_one]
    module
  rw [map_add, map_sub, map_nsmul, h₁, h₂, h₃]
  module

/-! ### The normalized contraction against a quadratic form -/

variable (R M) in
/-- **The normalized second transvectant**, for `d = n + 2`: the linear map
`Symᵈ M ⊗ Sym² M → Symᵈ⁻² M ⊗ (⋀² M ⊗ ⋀² M)` given in a frame `x, y` by
`f ⊗ g ↦ (f_xx g_yy - 2 f_xy g_xy + f_yy g_xx) / (2 d (d + 1))` times `(x ∧ y)²`
(`SymmetricPower.normalizedTransvectant_tmul_eq_of_basis`). It is meant for rings in which
`2 d (d + 1)` is a unit, and it is zero otherwise
(`SymmetricPower.normalizedTransvectant_eq_zero_of_not_isUnit`). -/
noncomputable def normalizedTransvectant (n : ℕ) :
    Sym[R]^(n + 2) M ⊗[R] Sym[R]^2 M →ₗ[R] Sym[R]^n M ⊗[R] (⋀[R]^2 M ⊗[R] ⋀[R]^2 M) :=
  Ring.inverse (2 * (n + 2) * (n + 3) : R) • secondTransvectant R M n 0

/-- The normalized transvectant is the second transvectant divided by `2 d (d + 1)`. -/
theorem normalizedTransvectant_apply (z : Sym[R]^(n + 2)M ⊗[R] Sym[R]^2M) :
    normalizedTransvectant R M n z =
      Ring.inverse (2 * (n + 2) * (n + 3) : R) • secondTransvectant R M n 0 z :=
  (rfl)

/-- The normalized transvectant is zero when `2 d (d + 1)` is not a unit. -/
theorem normalizedTransvectant_eq_zero_of_not_isUnit
    (hn : ¬ IsUnit (2 * (n + 2) * (n + 3) : R)) : normalizedTransvectant R M n = 0 := by
  rw [normalizedTransvectant, Ring.inverse_non_unit _ hn, zero_smul]

/-- Multiplying the normalized transvectant by `2 d (d + 1)` gives the second transvectant. -/
theorem smul_normalizedTransvectant (hn : IsUnit (2 * (n + 2) * (n + 3) : R))
    (z : Sym[R]^(n + 2)M ⊗[R] Sym[R]^2M) :
    (2 * (n + 2) * (n + 3) : R) • normalizedTransvectant R M n z =
      secondTransvectant R M n 0 z := by
  rw [normalizedTransvectant_apply, smul_smul, Ring.mul_inverse_cancel _ hn, one_smul]

/-- In characteristic `p` the normalizing factor `2 d (d + 1)`, for `d = n + 2`, is a unit as soon
as `p > d + 1`. -/
theorem isUnit_two_mul_add_two_mul_add_three_of_lt (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    (h : n + 3 < p) : IsUnit (2 * (n + 2) * (n + 3) : R) := by
  have hu (k : ℕ) (hk : 0 < k) (hkp : k < p) : IsUnit (k : R) :=
    (CharP.isUnit_natCast_iff hp.out).mpr (Nat.not_dvd_of_pos_of_lt hk hkp)
  have h₂ := hu 2 (by omega) (by omega)
  have h₃ := hu (n + 2) (by omega) (by omega)
  have h₄ := hu (n + 3) (by omega) h
  push_cast at h₂ h₃ h₄
  exact (h₂.mul h₃).mul h₄

/-- **The normalized transvectant in a frame** `x, y`: for `d = n + 2` it is
`(f_xx g_yy - 2 f_xy g_xy + f_yy g_xx) / (2 d (d + 1))`, with values in the line of `(x ∧ y)²`.
The derivatives of `g` along two coordinates are scalars, in `Sym⁰ M`. -/
theorem normalizedTransvectant_tmul_eq_of_basis (b : Module.Basis (Fin 2) R M)
    (f : Sym[R]^(n + 2)M) (g : Sym[R]^2M) :
    normalizedTransvectant R M n (f ⊗ₜ g) =
      Ring.inverse (2 * (n + 2) * (n + 3) : R) •
        (mul R M n 0 (pderiv n (b.coord 0) (pderiv (n + 1) (b.coord 0) f) ⊗ₜ
              pderiv 0 (b.coord 1) (pderiv 1 (b.coord 1) g)) -
            2 • mul R M n 0 (pderiv n (b.coord 0) (pderiv (n + 1) (b.coord 1) f) ⊗ₜ
              pderiv 0 (b.coord 0) (pderiv 1 (b.coord 1) g)) +
            mul R M n 0 (pderiv n (b.coord 1) (pderiv (n + 1) (b.coord 1) f) ⊗ₜ
              pderiv 0 (b.coord 0) (pderiv 1 (b.coord 0) g))) ⊗ₜ
          (ιMulti R 2 ![b 0, b 1] ⊗ₜ ιMulti R 2 ![b 0, b 1]) := by
  rw [normalizedTransvectant_apply, secondTransvectant_tmul_eq_of_basis b]

/-- **Naturality of the normalized transvectant** for semilinear maps `f : M → M'` over a ring
homomorphism `a : R → R'`, when `2 d (d + 1)` is a unit in `R`. For `f : M → S ⊗[R] M`,
`m ↦ 1 ⊗ₜ m` (`TensorProduct.mkSemilinear R S`), this is compatibility with extension of scalars. -/
theorem normalizedTransvectant_mapₛₗ {R' M' : Type*} [CommRing R'] [AddCommGroup M']
    [Module R' M'] {a : R →+* R'} (hn : IsUnit (2 * (n + 2) * (n + 3) : R)) (f : M →ₛₗ[a] M')
    (z : Sym[R]^(n + 2)M ⊗[R] Sym[R]^2M) :
    normalizedTransvectant R' M' n (TensorProduct.map (mapₛₗ (n + 2) f) (mapₛₗ 2 f) z) =
      TensorProduct.map (mapₛₗ n f) (TensorProduct.map (semilinearMap 2 f) (semilinearMap 2 f))
        (normalizedTransvectant R M n z) := by
  have ha : a (2 * (n + 2) * (n + 3)) = 2 * (n + 2) * (n + 3) := by
    exact_mod_cast map_natCast a (2 * (n + 2) * (n + 3))
  have hn' : IsUnit (2 * (n + 2) * (n + 3) : R') := ha ▸ hn.map a
  apply hn'.smul_left_cancel.mp
  rw [smul_normalizedTransvectant hn', ← ha, ← LinearMap.map_smulₛₗ,
    smul_normalizedTransvectant hn]
  exact secondTransvectant_mapₛₗ f z

/-- **Naturality of the normalized transvectant** for linear maps. -/
@[simp]
theorem normalizedTransvectant_map {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (z : Sym[R]^(n + 2)M ⊗[R] Sym[R]^2M) :
    normalizedTransvectant R N n (TensorProduct.map (map f) (map f) z) =
      TensorProduct.map (map f)
        (TensorProduct.map (exteriorPower.map 2 f) (exteriorPower.map 2 f))
        (normalizedTransvectant R M n z) := by
  rw [normalizedTransvectant_apply, normalizedTransvectant_apply, map_smul]
  exact congrArg _ (secondTransvectant_map f z)

/-- **The determinant square**: on a module of rank two, the normalized transvectant intertwines
the action of an endomorphism `f` on `Symᵈ M ⊗ Sym² M` with its action on `Symᵈ⁻² M` twisted by
`(det f)²`. In particular it is equivariant for `GL₂`. -/
theorem normalizedTransvectant_map_self (hM : Nonempty (Module.Basis (Fin 2) R M)) (f : M →ₗ[R] M)
    (z : Sym[R]^(n + 2)M ⊗[R] Sym[R]^2M) :
    normalizedTransvectant R M n (TensorProduct.map (map f) (map f) z) =
      LinearMap.det f ^ 2 • (map f).rTensor _ (normalizedTransvectant R M n z) := by
  rw [normalizedTransvectant_apply, normalizedTransvectant_apply, map_smul, smul_comm]
  exact congrArg _ (secondTransvectant_map_self hM f z)

/-- The normalized transvectant of `uᵈ ⊗ w²` is `(d - 1) / (d + 1)` times `uᵈ⁻² ⊗ (u ∧ w)²`, here
for `d = n + 2` and without the denominator. It is `1 / 3` times `(u ∧ w)²` for `d = 2`. -/
theorem smul_normalizedTransvectant_tprod_const_tmul_tprod_const
    (hn : IsUnit (2 * (n + 2) * (n + 3) : R)) (u w : M) :
    (n + 3 : R) • normalizedTransvectant R M n ((⨂ₛ[R] _, u) ⊗ₜ (⨂ₛ[R] _, w)) =
      (n + 1 : R) • (⨂ₛ[R] (_ : Fin n), u) ⊗ₜ[R] (ιMulti R 2 ![u, w] ⊗ₜ[R] ιMulti R 2 ![u, w]) := by
  have h₂ : IsUnit (2 * (n + 2) : R) := isUnit_of_mul_isUnit_left hn
  apply h₂.smul_left_cancel.mp
  rw [smul_smul, smul_normalizedTransvectant hn, secondTransvectant_tprod_const_tmul_tprod_const,
    mul_tmul_tprod_zero]
  module

/-- **The highest-weight vector.** For `d = n + 2` the normalized transvectant sends
`xᵈ ⊗ y² - 2 xᵈ⁻¹ y ⊗ x y + xᵈ⁻² y² ⊗ x²` to `xᵈ⁻² ⊗ (x ∧ y)²`. This is what the factor
`2 d (d + 1)` normalizes. -/
theorem normalizedTransvectant_highestWeight (hn : IsUnit (2 * (n + 2) * (n + 3) : R)) (x y : M) :
    normalizedTransvectant R M n ((⨂ₛ[R] _, x) ⊗ₜ (⨂ₛ[R] _, y) -
        2 • consMul R M (n + 1) y (⨂ₛ[R] _, x) ⊗ₜ consMul R M 1 y (⨂ₛ[R] _, x) +
        consMul R M (n + 1) y (consMul R M n y (⨂ₛ[R] _, x)) ⊗ₜ (⨂ₛ[R] _, x)) =
      (⨂ₛ[R] (_ : Fin n), x) ⊗ₜ[R] (ιMulti R 2 ![x, y] ⊗ₜ[R] ιMulti R 2 ![x, y]) := by
  apply hn.smul_left_cancel.mp
  rw [smul_normalizedTransvectant hn]
  refine (secondTransvectant_highestWeight x y).trans ?_
  module

end SymmetricPower
