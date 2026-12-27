/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.LinearAlgebra.SymmetricPower.Coordinates
public import TauCeti.LinearAlgebra.TensorPower.DeterminantPairing
public import TauCeti.LinearAlgebra.TensorPower.Symmetric.Comparison

/-!
# Self-duality of the symmetric powers of a rank-two module

Let `M` be free of rank two over a commutative ring `R`, with a basis `b`. The determinant
pairing `TensorPower.symmetricDeterminantPairingEquiv` identifies the symmetric tensors of
degree `n` with the linear maps from `Sym[R]^n M` to `Sym[R]^n(⋀[R]^2 M)`. The basis
trivialises the determinant line `⋀[R]^2 M` (`Module.Basis.exteriorPowerTopEquiv`), hence its
symmetric powers (`SymmetricPower.equivBaseRingOfEquiv`), and when every binomial coefficient
`n.choose i` is a unit the natural map from symmetric tensors to the symmetric power is bijective
(`TensorPower.symmetricTensorsToSymmetricPower_bijective_iff_isUnit_choose`). Composing the three
gives an `R`-linear equivalence

`Sym[R]^n M ≃ Dual R (Sym[R]^n M)`,

`Module.Basis.symmetricPowerEquivDual`. It pairs the power `vⁿ` with `w₁ ⋯ wₙ` by the product
of the determinants `det (v, wᵢ)` against `b` (`Module.Basis.symmetricPowerEquivDual_tprod_const`),
and every endomorphism `f` of `M` multiplies the pairing by `det f ^ n`
(`Module.Basis.symmetricPowerEquivDual_map_map`). So for `M = R²` the symmetric powers of the
standard representation are self-dual under `SL₂(R)`, and under `GL₂(R)` the pairing is
equivariant up to the character `det ^ n`; over a field of characteristic zero every `n`
qualifies.

For `M = R²` with its standard basis, `TauCeti.binaryFormDetPairing` is the analogous pairing in
the model of binary forms: it also pairs the `n`-th powers of two linear forms by the `n`-th
power of their determinant, under the same hypothesis on binomial coefficients, and it satisfies
`⟨P ∣ adj g, Q⟩ = ⟨P, Q ∣ g⟩` for integral matrices `g`.

## Main definitions

* `Module.Basis.symmetricPowerEquivDual`: the self-duality of `Sym[R]^n M` for `M` free of rank
  two, when the binomial coefficients `n.choose i` are units.

## Main results

* `Module.Basis.symmetricPowerEquivDual_symmetricTensorsToSymmetricPower`: the self-duality is the
  determinant pairing of a symmetric tensor, read in the trivialisation.
* `Module.Basis.symmetricPowerEquivDual_tprod_const`: the `n`-th power of `v` pairs with
  `w₁ ⋯ wₙ` by the product of the determinants `det (v, wᵢ)`.
* `Module.Basis.symmetricPowerEquivDual_map_map`: the self-duality is equivariant up to
  `det f ^ n`.

## References

* G. Kings, D. Loeffler and S. L. Zerbes, *Rankin–Eisenstein classes for modular forms*,
  Amer. J. Math. 142 (2020), §5.1, for the determinant pairing.
* W. Fu, *Sharp bounds for multiplicities of Bianchi modular forms*, Ann. of Math. (2) 200
  (2024), §6, where the self-duality of these representations is used.
-/

public section

open Module TensorPower
open scoped TensorProduct

namespace Module.Basis

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

/-- **The symmetric powers of a rank-two module are self-dual.** For a basis `b` of `M` indexed
by `Fin 2`, and when every binomial coefficient `n.choose i` is a unit in `R`, the determinant
pairing of symmetric tensors with `Sym[R]^n M`, read in the trivialisation of
`Sym[R]^n(⋀[R]^2 M)` given by `b`, identifies `Sym[R]^n M` with its dual. -/
noncomputable def symmetricPowerEquivDual (b : Basis (Fin 2) R M)
    (h : ∀ i ≤ n, IsUnit (n.choose i : R)) :
    Sym[R]^n M ≃ₗ[R] Dual R (Sym[R]^n M) :=
  (LinearEquiv.ofBijective (symmetricTensorsToSymmetricPower R M n)
      ((symmetricTensorsToSymmetricPower_bijective_iff_isUnit_choose b).2 h)).symm ≪≫ₗ
    symmetricDeterminantPairingEquiv ⟨b⟩ ≪≫ₗ
    LinearEquiv.congrRight (SymmetricPower.equivBaseRingOfEquiv b.exteriorPowerTopEquiv n)

/-- The self-duality pairs the class of a symmetric tensor `x` with `y` by the determinant
pairing of `x` and `y`, read in the trivialisation of `Sym[R]^n(⋀[R]^2 M)`. -/
theorem symmetricPowerEquivDual_symmetricTensorsToSymmetricPower (b : Basis (Fin 2) R M)
    (h : ∀ i ≤ n, IsUnit (n.choose i : R)) (x : symmetricTensors R M n) (y : Sym[R]^n M) :
    b.symmetricPowerEquivDual h (symmetricTensorsToSymmetricPower R M n x) y =
      SymmetricPower.equivBaseRingOfEquiv b.exteriorPowerTopEquiv n
        (symmetricDeterminantPairing x y) := by
  simp only [symmetricPowerEquivDual, LinearEquiv.trans_apply,
    LinearEquiv.ofBijective_symm_apply_apply, symmetricDeterminantPairingEquiv_apply,
    LinearEquiv.congrRight_apply_apply]

/-- **The self-duality on powers.** The `n`-th power of `v` pairs with `w₁ ⋯ wₙ` by the product
of the determinants `det (v, wᵢ)` against `b`. In particular `vⁿ` pairs with `wⁿ` by
`det (v, w) ^ n`. -/
@[simp]
theorem symmetricPowerEquivDual_tprod_const (b : Basis (Fin 2) R M)
    (h : ∀ i ≤ n, IsUnit (n.choose i : R)) (v : M) (w : Fin n → M) :
    b.symmetricPowerEquivDual h (⨂ₛ[R] _ : Fin n, v) (⨂ₛ[R] i, w i) = ∏ i, b.det ![v, w i] := by
  have hv : (⨂ₛ[R] _ : Fin n, v) = symmetricTensorsToSymmetricPower R M n
      ⟨PiTensorProduct.tprod R fun _ ↦ v, tprod_const_mem_symmetricTensors v⟩ := by
    rw [symmetricTensorsToSymmetricPower_apply, SymmetricPower.mk_tprod]
  rw [hv, symmetricPowerEquivDual_symmetricTensorsToSymmetricPower,
    symmetricDeterminantPairing_tprod_const, SymmetricPower.equivBaseRingOfEquiv_tprod]
  simp only [b.exteriorPowerTopEquiv_apply_ιMulti]

/-- **The self-duality is equivariant up to the determinant.** For every endomorphism `f` of
`M`, pairing `Symⁿ f x` with `Symⁿ f y` multiplies the pairing of `x` and `y` by `det f ^ n`. In
particular the pairing is invariant under every `f` of determinant one. -/
theorem symmetricPowerEquivDual_map_map (b : Basis (Fin 2) R M)
    (h : ∀ i ≤ n, IsUnit (n.choose i : R)) (f : M →ₗ[R] M) (x y : Sym[R]^n M) :
    b.symmetricPowerEquivDual h (SymmetricPower.map f x) (SymmetricPower.map f y) =
      LinearMap.det f ^ n * b.symmetricPowerEquivDual h x y := by
  obtain ⟨x, rfl⟩ := ((symmetricTensorsToSymmetricPower_bijective_iff_isUnit_choose b).2 h).2 x
  rw [← symmetricTensorsToSymmetricPower_mapSymmetricTensors,
    symmetricPowerEquivDual_symmetricTensorsToSymmetricPower,
    symmetricPowerEquivDual_symmetricTensorsToSymmetricPower, symmetricDeterminantPairing_map,
    SymmetricPower.equivBaseRingOfEquiv_map _ (b.exteriorPowerTopEquiv_map f)]

end Module.Basis
