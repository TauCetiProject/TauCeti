/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Hom
import TauCeti.Algebra.Field.Basic

/-!
# Generators and toral scalars of a quantized enveloping algebra

Given a symmetrizable Cartan datum `D : CartanDatum ι X Y` and `q` in a field `K`, this file
collects the data shared by every presentation of the quantized enveloping algebra: the generator
alphabet `Eᵢ`, `Fᵢ`, `K_y`, the bicharacter `χ i j = qᵢ^(aᵢⱼ)` on the simple roots, and the
scalars `q^(-⟨αⱼ, y⟩)` by which `K_y` conjugates the lowering generators.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.Generator`: the generator alphabet.
* `TauCeti.cartanBraiding`: the symmetric bicharacter `χ i j = qᵢ^(aᵢⱼ)` on the simple roots.
* `TauCeti.QuantizedEnvelopingAlgebra.torusScale`: the coefficients `j ↦ q^(-⟨αⱼ, y⟩)` of the
  diagonal scaling through which `K_y` acts on the negative part.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.zpow_pairing_simpleTorus_eq`: `q^⟨x, dᵢhᵢ⟩ = qᵢ^⟨x, hᵢ⟩`.
* `TauCeti.QuantizedEnvelopingAlgebra.zpow_pairing_simpleTorus`: `q^⟨αⱼ, dᵢhᵢ⟩ = qᵢ^(aᵢⱼ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.isUnit_inv_pow_symmetrizer_sub_inv`: the generator norms
  `(qᵢ - qᵢ⁻¹)⁻¹` are units if `q ≠ 0` and `qᵢ² ≠ 1`.
* `TauCeti.QuantizedEnvelopingAlgebra.torusScale_add`: for `q ≠ 0`, the scalings form an action
  of `Y`.
* `TauCeti.QuantizedEnvelopingAlgebra.cartanBraiding_mul_torusScale_simpleTorus`: the scalings of
  `Kᵢ` and `Kᵢ⁻¹` are mutually inverse.
-/

public section

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

/-- The generator alphabet of a quantized enveloping algebra: raising generators `Eᵢ`, lowering
generators `Fᵢ`, and a toral generator `K_y` for every `y ∈ Y`. -/
inductive Generator (ι Y : Type*)
  | e (i : ι)
  | f (i : ι)
  | k (y : Y)

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
  (D : CartanDatum ι X Y) (q : K)

/-- Symmetrizability in exponent form: `qᵢ^(aᵢⱼ) = qⱼ^(aⱼᵢ)`. -/
theorem zpow_symmetrizer_cartan_comm (i j : ι) :
    (q ^ D.symmetrizer i) ^ D.cartan i j = (q ^ D.symmetrizer j) ^ D.cartan j i := by
  simp only [← zpow_natCast, ← zpow_mul, D.symmetrizer_mul_cartan]

/-- The toral direction `Kᵢ = K_(dᵢhᵢ)` acts on a vector of weight `x` by
`q^⟨x, dᵢhᵢ⟩ = qᵢ^⟨x, hᵢ⟩`. -/
theorem zpow_pairing_simpleTorus_eq (x : X) (i : ι) :
    q ^ D.pairing x (D.simpleTorus i) = (q ^ D.symmetrizer i) ^ D.pairing x (D.coroot i) := by
  rw [D.simpleTorus_def, map_nsmul, nsmul_eq_mul, zpow_mul, zpow_natCast]

/-- The toral direction `Kᵢ = K_(dᵢhᵢ)` scales `Eⱼ` by `q^⟨αⱼ, dᵢhᵢ⟩ = qᵢ^(aᵢⱼ)`. -/
theorem zpow_pairing_simpleTorus (i j : ι) :
    q ^ D.pairing (D.root j) (D.simpleTorus i) = (q ^ D.symmetrizer i) ^ D.cartan i j := by
  rw [zpow_pairing_simpleTorus_eq, D.pairing_root_coroot]

/-- The toral direction `Kᵢ = K_(dᵢhᵢ)` scales `Fⱼ` by `q^(-⟨αⱼ, dᵢhᵢ⟩) = qᵢ^(-aᵢⱼ)`. -/
theorem zpow_neg_pairing_simpleTorus (i j : ι) :
    q ^ (-D.pairing (D.root j) (D.simpleTorus i)) = (q ^ D.symmetrizer i) ^ (-D.cartan i j) := by
  rw [zpow_neg, zpow_pairing_simpleTorus, ← zpow_neg]

/-- `q^⟨αᵢ, dⱼhⱼ + s dᵢhᵢ⟩ = qᵢ^(aᵢⱼ + 2s)` for every integer `s`. -/
theorem zpow_pairing_simpleTorus_add_zsmul (i j : ι) (s : ℤ) :
    q ^ D.pairing (D.root i) (D.simpleTorus j + s • D.simpleTorus i) =
      (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * s) := by
  rw [map_add, map_zsmul, D.pairing_root_simpleTorus, D.pairing_root_simpleTorus_self,
    ← zpow_natCast, ← zpow_mul]
  congr 1; simp only [smul_eq_mul]; ring

variable {D q} in
/-- The generator norms `(qᵢ - qᵢ⁻¹)⁻¹` are units if `q ≠ 0` and `qᵢ² ≠ 1`. -/
theorem isUnit_inv_pow_symmetrizer_sub_inv (hq : q ≠ 0)
    (hq2 : ∀ i, (q ^ D.symmetrizer i) ^ 2 ≠ 1) (i : ι) :
    IsUnit (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ :=
  (inv_ne_zero ((sub_inv_eq_zero_iff (pow_ne_zero _ hq)).not.mpr (hq2 i))).isUnit

end QuantizedEnvelopingAlgebra

/-! ### The bicharacter of a Cartan datum -/

section CartanBraiding

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]

/-- The bicharacter `χ(αᵢ, αⱼ) = qᵢ^(aᵢⱼ) = q^(dᵢ aᵢⱼ)` on the simple roots of a Cartan datum.
It is symmetric by symmetrizability (`TauCeti.cartanBraiding_symm`), and the positive part of the
quantized enveloping algebra is the free algebra modulo the radical of Lusztig's form for it. -/
def cartanBraiding (D : CartanDatum ι X Y) (q : K) (i j : ι) : K :=
  (q ^ D.symmetrizer i) ^ D.cartan i j

@[simp]
theorem cartanBraiding_apply (D : CartanDatum ι X Y) (q : K) (i j : ι) :
    cartanBraiding D q i j = (q ^ D.symmetrizer i) ^ D.cartan i j := (rfl)

/-- The bicharacter at `q⁻¹` is `qᵢ^(-aᵢⱼ)`. -/
theorem cartanBraiding_inv_apply (D : CartanDatum ι X Y) (q : K) (i j : ι) :
    cartanBraiding D q⁻¹ i j = (q ^ D.symmetrizer i) ^ (-D.cartan i j) := by
  rw [cartanBraiding_apply, inv_pow, inv_zpow']

/-- The bicharacter of a Cartan datum is symmetric: `qᵢ^(aᵢⱼ) = qⱼ^(aⱼᵢ)`. -/
theorem cartanBraiding_symm (D : CartanDatum ι X Y) (q : K) (i j : ι) :
    cartanBraiding D q i j = cartanBraiding D q j i :=
  QuantizedEnvelopingAlgebra.zpow_symmetrizer_cartan_comm D q i j

/-- On the diagonal, the bicharacter of a Cartan datum is `qᵢ²`. -/
theorem cartanBraiding_self (D : CartanDatum ι X Y) (q : K) (i : ι) :
    cartanBraiding D q i i = (q ^ D.symmetrizer i) ^ 2 := by
  simp

/-- For `q ≠ 0`, the bicharacter at `q⁻¹` is the pointwise inverse of the bicharacter at `q`. -/
theorem cartanBraiding_inv_mul_cancel (D : CartanDatum ι X Y) {q : K} (hq : q ≠ 0) (i j : ι) :
    cartanBraiding D q⁻¹ i j * cartanBraiding D q i j = 1 := by
  rw [cartanBraiding_apply, cartanBraiding_apply, inv_pow, inv_zpow]
  exact inv_mul_cancel₀ (zpow_ne_zero _ (pow_ne_zero _ hq))

/-- For a Cartan datum at `q ≠ 0`, the bicharacter `χᵢⱼ = qᵢ^(aᵢⱼ)` satisfies `χᵢᵢⁿ χᵢⱼ² = 1` for
`j ≠ i` and `n = -aᵢⱼ`. -/
theorem cartanBraiding_self_pow_mul_sq (D : CartanDatum ι X Y) {q : K} (hq : q ≠ 0) {i j : ι}
    (hij : i ≠ j) :
    cartanBraiding D q i i ^ (-D.cartan i j).toNat * cartanBraiding D q i j ^ 2 = 1 := by
  rw [cartanBraiding_self, pow_right_comm, ← zpow_natCast (q ^ D.symmetrizer i),
    D.natCast_toNat_neg_cartan hij, ← cartanBraiding_inv_apply, ← mul_pow,
    cartanBraiding_inv_mul_cancel D hq, one_pow]

/-- A homomorphism of fields maps the bicharacter at `q` to the bicharacter at the image of `q`. -/
theorem map_cartanBraiding (D : CartanDatum ι X Y) {L : Type*} [Field L] (φ : K →+* L) (q : K)
    (i j : ι) : φ (cartanBraiding D q i j) = cartanBraiding D (φ q) i j := by
  rw [cartanBraiding_apply, cartanBraiding_apply, map_zpow₀, map_pow]

/-- An endomorphism of `K` that inverts `q ≠ 0` inverts the bicharacter at `q`. -/
theorem map_cartanBraiding_mul_cartanBraiding (D : CartanDatum ι X Y) {q : K} {σ : K →+* K}
    (hq : q ≠ 0) (hσ : σ q = q⁻¹) (i j : ι) :
    σ (cartanBraiding D q i j) * cartanBraiding D q i j = 1 := by
  rw [map_cartanBraiding, hσ, cartanBraiding_inv_mul_cancel D hq]

variable {X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y']
  {D : CartanDatum ι X Y} {D' : CartanDatum ι X' Y'}

/-- A morphism of Cartan data preserves the bicharacter. -/
theorem _root_.TauCeti.CartanDatum.Hom.cartanBraiding_eq (φ : CartanDatum.Hom D D') (q : K) :
    cartanBraiding D' q = cartanBraiding D q := by
  ext i j
  rw [cartanBraiding_apply, cartanBraiding_apply, φ.symmetrizer_eq, φ.cartan_eq]

end CartanBraiding

namespace QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
  (D : CartanDatum ι X Y) (q : K)

/-! ### The torus scalings -/

/-- The coefficients `j ↦ q^(-⟨αⱼ, y⟩)` of the diagonal scaling by which `K_y` acts on the
negative half. -/
def torusScale (y : Y) : ι → K := fun j => q ^ (-D.pairing (D.root j) y)

@[simp]
theorem torusScale_apply (y : Y) (j : ι) : torusScale D q y j = q ^ (-D.pairing (D.root j) y) :=
  (rfl)

@[simp]
theorem torusScale_zero : torusScale D q 0 = 1 := by
  ext; simp

variable {q} in
/-- For `q ≠ 0`, the torus scalings form a group action: `s_(y + z) = sᵧ s_z`. -/
theorem torusScale_add (hq : q ≠ 0) (y z : Y) :
    torusScale D q (y + z) = torusScale D q y * torusScale D q z := by
  ext; simp [zpow_add₀ hq, mul_comm]

/-- The scaling `s_(-dᵢhᵢ)` of `Kᵢ⁻¹` is the scaling `θⱼ ↦ χ i j θⱼ` of the skew Leibniz rules. -/
theorem torusScale_neg_simpleTorus (i : ι) :
    torusScale D q (-D.simpleTorus i) = cartanBraiding D q i := by
  ext j
  rw [torusScale_apply, map_neg, neg_neg, zpow_pairing_simpleTorus, cartanBraiding_apply]

/-- The scaling `θⱼ ↦ q^⟨αⱼ, dᵢhᵢ⟩ θⱼ` by which `Kᵢ` acts on the positive half is the scaling
`θⱼ ↦ χ i j θⱼ` of the skew Leibniz rules. -/
theorem zpow_pairing_root_simpleTorus_eq_cartanBraiding (i : ι) :
    (fun j => q ^ D.pairing (D.root j) (D.simpleTorus i)) = cartanBraiding D q i :=
  funext fun j => by rw [cartanBraiding_apply, zpow_pairing_simpleTorus]

variable {q} in
/-- The scalings of `Kᵢ` and `Kᵢ⁻¹` are mutually inverse. -/
theorem cartanBraiding_mul_torusScale_simpleTorus (hq : q ≠ 0) (i : ι) :
    cartanBraiding D q i * torusScale D q (D.simpleTorus i) = 1 := by
  rw [← torusScale_neg_simpleTorus, ← torusScale_add D hq, neg_add_cancel, torusScale_zero]

end QuantizedEnvelopingAlgebra

end TauCeti
