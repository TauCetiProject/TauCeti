/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.LinearAlgebra.TensorPower.DeterminantPairing
public import TauCeti.LinearAlgebra.TensorPower.Symmetric.Comparison
import TauCeti.LinearAlgebra.SymmetricPower.Coordinates

/-!
# Self-duality of the symmetric powers of a rank-two module

Let `M` be free of rank two over a commutative ring `R`, with a basis `b`. The determinant
pairing `TensorPower.symmetricDeterminantPairingEquiv` identifies the symmetric tensors of
degree `n` with the linear maps from `Sym[R]^n M` to `Sym[R]^n(⋀[R]^2 M)`. The basis
trivialises the determinant line `⋀[R]^2 M`, hence its symmetric powers
(`Module.Basis.symmetricPowerExteriorPowerTopEquiv`), and when every binomial coefficient
`n.choose i` is a unit the natural map from symmetric tensors to the symmetric power is bijective
(`TensorPower.symmetricTensorsToSymmetricPower_bijective_iff_isUnit_choose`). Composing the three
gives an `R`-linear equivalence

`Sym[R]^n M ≃ Dual R (Sym[R]^n M)`,

`TensorPower.symmetricPowerDualEquiv`. It pairs the power `vⁿ` with `w₁ ⋯ wₙ` by the product of
the determinants `det (v, wᵢ)` against `b` (`TensorPower.symmetricPowerDualEquiv_tprod_const`),
and every endomorphism `f` of `M` multiplies the pairing by `det f ^ n`
(`TensorPower.symmetricPowerDualEquiv_map_map`). So for `M = R²` the symmetric powers of the
standard representation are self-dual under `SL₂(R)`, and under `GL₂(R)` the pairing is
equivariant up to the character `det ^ n`; over a field of characteristic zero every `n`
qualifies.

## Main definitions

* `Module.Basis.symmetricPowerExteriorPowerTopEquiv`: the trivialisation of
  `Sym[R]^n(⋀[R]^m M)` given by a basis of `M` indexed by `Fin m`.
* `TensorPower.symmetricPowerDualEquiv`: the self-duality of `Sym[R]^n M` for `M` free of rank
  two, when the binomial coefficients `n.choose i` are units.

## Main results

* `Module.Basis.symmetricPowerExteriorPowerTopEquiv_tprod`: the trivialisation multiplies the
  determinants of the factors.
* `Module.Basis.symmetricPowerExteriorPowerTopEquiv_map`: an endomorphism `f` of `M` acts on the
  trivialised line by `det f ^ n`.
* `TensorPower.symmetricPowerDualEquiv_symmetricTensorsToSymmetricPower`: the self-duality is the
  determinant pairing of a symmetric tensor, read in the trivialisation.
* `TensorPower.symmetricPowerDualEquiv_tprod_const`: the `n`-th power of `v` pairs with
  `w₁ ⋯ wₙ` by the product of the determinants `det (v, wᵢ)`.
* `TensorPower.symmetricPowerDualEquiv_map_map`: the self-duality is equivariant up to
  `det f ^ n`.

## References

* G. Kings, D. Loeffler and S. L. Zerbes, *Rankin–Eisenstein classes for modular forms*,
  Amer. J. Math. 142 (2020), §5.1, for the determinant pairing.
* W. Fu, *Sharp bounds for multiplicities of Bianchi modular forms*, Ann. of Math. (2) 200
  (2024), §6, where the self-duality of these representations is used.
-/

public section

open Module
open scoped TensorProduct

namespace Module.Basis

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {m : ℕ}

/-- A basis of `M` indexed by `Fin m` trivialises every symmetric power of the top exterior power
`⋀[R]^m M`: the pure tensor of `ω₁, …, ωₙ` goes to the product of their determinants against the
basis (`Module.Basis.symmetricPowerExteriorPowerTopEquiv_tprod`). -/
noncomputable def symmetricPowerExteriorPowerTopEquiv (b : Basis (Fin m) R M) (n : ℕ) :
    Sym[R]^n(⋀[R]^m M) ≃ₗ[R] R :=
  (((Basis.singleton Unit R).map b.exteriorPowerTopEquiv.symm).symmetricPower n).equivFun ≪≫ₗ
    LinearEquiv.funUnique (Sym Unit n) R R

/-- The trivialisation of `Sym[R]^n(⋀[R]^m M)` multiplies the determinants of the factors. -/
@[simp]
theorem symmetricPowerExteriorPowerTopEquiv_tprod (b : Basis (Fin m) R M) {n : ℕ}
    (ω : Fin n → ⋀[R]^m M) :
    b.symmetricPowerExteriorPowerTopEquiv n (⨂ₛ[R] i, ω i) =
      ∏ i, b.exteriorPowerTopEquiv (ω i) := by
  have h : (default : Sym Unit n) = Sym.ofFn fun _ ↦ () := Subsingleton.elim _ _
  simp only [symmetricPowerExteriorPowerTopEquiv, LinearEquiv.trans_apply,
    LinearEquiv.funUnique_apply, Function.eval, Basis.equivFun_apply, h,
    Basis.symmetricPower_repr_tprod_apply_ofFn_const, Basis.map_repr, LinearEquiv.symm_symm,
    Basis.singleton_repr]

/-- An endomorphism `f` of `M` acts on the trivialised line `Sym[R]^n(⋀[R]^m M)` by
`det f ^ n`. -/
theorem symmetricPowerExteriorPowerTopEquiv_map (b : Basis (Fin m) R M) {n : ℕ}
    (f : M →ₗ[R] M) (x : Sym[R]^n(⋀[R]^m M)) :
    b.symmetricPowerExteriorPowerTopEquiv n (SymmetricPower.map (exteriorPower.map m f) x) =
      LinearMap.det f ^ n * b.symmetricPowerExteriorPowerTopEquiv n x := by
  have h : (b.symmetricPowerExteriorPowerTopEquiv n).toLinearMap ∘ₗ
      SymmetricPower.map (exteriorPower.map m f) =
      LinearMap.det f ^ n • (b.symmetricPowerExteriorPowerTopEquiv n).toLinearMap := by
    ext ω
    simp [SymmetricPower.map_tprod, b.exteriorPowerTopEquiv_map, Finset.prod_mul_distrib]
  simpa using LinearMap.congr_fun h x

end Module.Basis

namespace TensorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

/-- **The symmetric powers of a rank-two module are self-dual.** For a basis `b` of `M` indexed
by `Fin 2`, and when every binomial coefficient `n.choose i` is a unit in `R`, the determinant
pairing of symmetric tensors with `Sym[R]^n M`, read in the trivialisation of
`Sym[R]^n(⋀[R]^2 M)` given by `b`, identifies `Sym[R]^n M` with its dual. -/
noncomputable def symmetricPowerDualEquiv (b : Basis (Fin 2) R M)
    (h : ∀ i ≤ n, IsUnit (n.choose i : R)) :
    Sym[R]^n M ≃ₗ[R] Dual R (Sym[R]^n M) :=
  (LinearEquiv.ofBijective (symmetricTensorsToSymmetricPower R M n)
      ((symmetricTensorsToSymmetricPower_bijective_iff_isUnit_choose b).2 h)).symm ≪≫ₗ
    symmetricDeterminantPairingEquiv ⟨b⟩ ≪≫ₗ
    LinearEquiv.congrRight (b.symmetricPowerExteriorPowerTopEquiv n)

/-- The self-duality pairs the class of a symmetric tensor `x` with `y` by the determinant
pairing of `x` and `y`, read in the trivialisation of `Sym[R]^n(⋀[R]^2 M)`. -/
theorem symmetricPowerDualEquiv_symmetricTensorsToSymmetricPower (b : Basis (Fin 2) R M)
    (h : ∀ i ≤ n, IsUnit (n.choose i : R)) (x : symmetricTensors R M n) (y : Sym[R]^n M) :
    symmetricPowerDualEquiv b h (symmetricTensorsToSymmetricPower R M n x) y =
      b.symmetricPowerExteriorPowerTopEquiv n (symmetricDeterminantPairing x y) := by
  have hx : (LinearEquiv.ofBijective (symmetricTensorsToSymmetricPower R M n)
      ((symmetricTensorsToSymmetricPower_bijective_iff_isUnit_choose b).2 h)).symm
        (symmetricTensorsToSymmetricPower R M n x) = x :=
    (LinearEquiv.ofBijective _ _).symm_apply_apply x
  simp only [symmetricPowerDualEquiv, LinearEquiv.trans_apply, hx,
    symmetricDeterminantPairingEquiv_apply, LinearEquiv.congrRight_apply_apply]

/-- **The self-duality on powers.** The `n`-th power of `v` pairs with `w₁ ⋯ wₙ` by the product
of the determinants `det (v, wᵢ)` against `b`. In particular `vⁿ` pairs with `wⁿ` by
`det (v, w) ^ n`. -/
@[simp]
theorem symmetricPowerDualEquiv_tprod_const (b : Basis (Fin 2) R M)
    (h : ∀ i ≤ n, IsUnit (n.choose i : R)) (v : M) (w : Fin n → M) :
    symmetricPowerDualEquiv b h (⨂ₛ[R] _ : Fin n, v) (⨂ₛ[R] i, w i) = ∏ i, b.det ![v, w i] := by
  have hv : (⨂ₛ[R] _ : Fin n, v) = symmetricTensorsToSymmetricPower R M n
      ⟨PiTensorProduct.tprod R fun _ ↦ v, tprod_const_mem_symmetricTensors v⟩ := by
    rw [symmetricTensorsToSymmetricPower_apply, SymmetricPower.mk_tprod]
  rw [hv, symmetricPowerDualEquiv_symmetricTensorsToSymmetricPower,
    symmetricDeterminantPairing_tprod_const, b.symmetricPowerExteriorPowerTopEquiv_tprod]
  simp only [b.exteriorPowerTopEquiv_apply_ιMulti]

/-- **The self-duality is equivariant up to the determinant.** For every endomorphism `f` of
`M`, pairing `Symⁿ f x` with `Symⁿ f y` multiplies the pairing of `x` and `y` by `det f ^ n`. In
particular the pairing is invariant under every `f` of determinant one. -/
theorem symmetricPowerDualEquiv_map_map (b : Basis (Fin 2) R M)
    (h : ∀ i ≤ n, IsUnit (n.choose i : R)) (f : M →ₗ[R] M) (x y : Sym[R]^n M) :
    symmetricPowerDualEquiv b h (SymmetricPower.map f x) (SymmetricPower.map f y) =
      LinearMap.det f ^ n * symmetricPowerDualEquiv b h x y := by
  obtain ⟨x, rfl⟩ := ((symmetricTensorsToSymmetricPower_bijective_iff_isUnit_choose b).2 h).2 x
  rw [← symmetricTensorsToSymmetricPower_mapSymmetricTensors,
    symmetricPowerDualEquiv_symmetricTensorsToSymmetricPower,
    symmetricPowerDualEquiv_symmetricTensorsToSymmetricPower, symmetricDeterminantPairing_map,
    b.symmetricPowerExteriorPowerTopEquiv_map]

end TensorPower
