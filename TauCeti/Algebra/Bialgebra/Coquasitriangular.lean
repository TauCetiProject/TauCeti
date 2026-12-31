/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Tensor.Product
public import TauCeti.Algebra.HopfAlgebra.SkewHopfPairing

import TauCeti.Algebra.Coalgebra.Basic

/-!
# Coquasitriangular structures on bialgebras

A coquasitriangular structure on a bialgebra `H` over a commutative semiring `k` is a linear form
`r : H ⊗[k] H → k`, invertible for the convolution product, with

* `r(x y, z) = Σ r(x, z₁) r(y, z₂)`;
* `r(x, y z) = Σ r(x₂, y) r(x₁, z)`;
* `Σ r(x₁, y₁) x₂ y₂ = Σ y₁ x₁ r(x₂, y₂)`.

It is the dual notion of an R-matrix (`TauCeti.RMatrix`), and it does not need `H` to be finite. It
is the datum that braids the comodules of `H`. The structure is cotriangular when
`Σ r(y₁, x₁) r(x₂, y₂) = ε(x) ε(y)`.

The three laws are stated as identities in convolution algebras. The lemmas `r_mul_tmul`,
`r_tmul_mul` and `sum_r_smul_mul` give them in any representation of the coproducts.

## Main definitions

* `TauCeti.CoquasitriangularStructure k H`: the coquasitriangular structures on `H`.
* `TauCeti.CoquasitriangularStructure.IsCotriangular`: the cotriangular ones.
* `TauCeti.CoquasitriangularStructure.skewHopfPairing`: the skew-Hopf pairing `(x, y) ↦ r(y, x)`
  of `H` with itself.

## Main statements

* `TauCeti.CoquasitriangularStructure.r_one_tmul` and
  `TauCeti.CoquasitriangularStructure.r_tmul_one`: `r(1, x) = ε(x) = r(x, 1)`.
* `TauCeti.CoquasitriangularStructure.yang_baxter`: the Yang-Baxter equation
  `r₁₂ * r₁₃ * r₂₃ = r₂₃ * r₁₃ * r₁₂` in the convolution algebra of forms on `(H ⊗[k] H) ⊗[k] H`.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, Chapter VIII.5
  (cobraided bialgebras).
* S. Majid, *Foundations of Quantum Group Theory*, Cambridge University Press, 1995
  (dual quasitriangular structures).
-/

public noncomputable section

open Coalgebra TensorProduct WithConv

namespace TauCeti

/-- A coquasitriangular structure on a bialgebra `H` over `k`: a convolution-invertible linear form
`r` on `H ⊗[k] H` with `r(x y, z) = Σ r(x, z₁) r(y, z₂)`, `r(x, y z) = Σ r(x₂, y) r(x₁, z)` and
`Σ r(x₁, y₁) x₂ y₂ = Σ y₁ x₁ r(x₂, y₂)`. -/
@[ext]
structure CoquasitriangularStructure (k H : Type*) [CommSemiring k] [Semiring H]
    [Bialgebra k H] where
  /-- The linear form on `H ⊗[k] H`. -/
  r : H ⊗[k] H →ₗ[k] k
  /-- The form is invertible for the convolution product. -/
  isUnit_toConv : IsUnit (toConv r)
  /-- `r(x y, ·)` is the convolution product of `r(x, ·)` and `r(y, ·)`. -/
  mul_left (x y : H) : toConv (r ∘ₗ TensorProduct.mk k H H (x * y)) =
    toConv (r ∘ₗ TensorProduct.mk k H H x) * toConv (r ∘ₗ TensorProduct.mk k H H y)
  /-- `r(·, y z)` is the convolution product of `r(·, z)` and `r(·, y)`. -/
  mul_right (y z : H) : toConv (r ∘ₗ (TensorProduct.mk k H H).flip (y * z)) =
    toConv (r ∘ₗ (TensorProduct.mk k H H).flip z) * toConv (r ∘ₗ (TensorProduct.mk k H H).flip y)
  /-- The multiplication and the opposite multiplication are conjugate under `r` in the convolution
  algebra of linear maps `H ⊗[k] H → H`. -/
  comm : toConv (Algebra.linearMap k H ∘ₗ r) * toConv (LinearMap.mul' k H) =
    toConv (LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap) *
      toConv (Algebra.linearMap k H ∘ₗ r)

namespace CoquasitriangularStructure

variable {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  (ρ : CoquasitriangularStructure k H) {ι κ : Type*}

/-- `r(x y, z) = Σ r(x, z₁) r(y, z₂)` in any representation of `Δ z`. -/
theorem r_mul_tmul (x y : H) {z : H} (rz : Repr k z ι) :
    ρ.r ((x * y) ⊗ₜ z) = ∑ i ∈ rz.index, ρ.r (x ⊗ₜ rz.left i) * ρ.r (y ⊗ₜ rz.right i) := by
  have h := congr($(ρ.mul_left x y) z)
  rw [rz.convMul_apply] at h
  simpa using h

/-- `r(x, y z) = Σ r(x₂, y) r(x₁, z)` in any representation of `Δ x`. -/
theorem r_tmul_mul {x : H} (rx : Repr k x ι) (y z : H) :
    ρ.r (x ⊗ₜ (y * z)) = ∑ i ∈ rx.index, ρ.r (rx.right i ⊗ₜ y) * ρ.r (rx.left i ⊗ₜ z) := by
  have h := congr($(ρ.mul_right y z) x)
  rw [rx.convMul_apply] at h
  simpa [mul_comm] using h

/-- `Σ r(x₁, y₁) x₂ y₂ = Σ r(x₂, y₂) y₁ x₁` in any representations of `Δ x` and `Δ y`. -/
theorem sum_r_smul_mul {x y : H} (rx : Repr k x ι) (ry : Repr k y κ) :
    ∑ i ∈ rx.index, ∑ j ∈ ry.index,
        ρ.r (rx.left i ⊗ₜ ry.left j) • (rx.right i * ry.right j) =
      ∑ i ∈ rx.index, ∑ j ∈ ry.index,
        ρ.r (rx.right i ⊗ₜ ry.right j) • (ry.left j * rx.left i) := by
  have h := congr($(ρ.comm) (x ⊗ₜ y))
  rw [(rx.tmul ry).convMul_apply, (rx.tmul ry).convMul_apply] at h
  simpa [Finset.sum_product, Algebra.smul_def, Algebra.commutes] using h

/-! ### The unit laws -/

/-- `r(1, x) = ε(x)`. -/
@[simp]
theorem r_one_tmul (x : H) : ρ.r (1 ⊗ₜ x) = counit x := by
  have hu : IsUnit (toConv (ρ.r ∘ₗ TensorProduct.mk k H H 1)) := by
    convert ρ.isUnit_toConv.map (CoalgHom.convPrecomp (A := k)
      (Bialgebra.TensorProduct.includeRight : H →ₐc[k] H ⊗[k] H).toCoalgHom) using 1
    ext y
    simp
  have h := ρ.mul_left 1 1
  rw [mul_one] at h
  simpa using congr($(hu.mul_eq_right.1 h.symm) x)

/-- `r(x, 1) = ε(x)`. -/
@[simp]
theorem r_tmul_one (x : H) : ρ.r (x ⊗ₜ 1) = counit x := by
  have hu : IsUnit (toConv (ρ.r ∘ₗ (TensorProduct.mk k H H).flip 1)) := by
    convert ρ.isUnit_toConv.map (CoalgHom.convPrecomp (A := k)
      (Bialgebra.TensorProduct.includeLeft : H →ₐc[k] H ⊗[k] H).toCoalgHom) using 1
    ext y
    simp
  have h := ρ.mul_right 1 1
  rw [mul_one] at h
  simpa using congr($(hu.mul_eq_right.1 h.symm) x)

/-- The form `(x, y) ↦ r(y, x)` of a coquasitriangular structure is a skew-Hopf pairing of `H` with
itself. -/
def skewHopfPairing : SkewHopfPairing k H H where
  toLinearMap := (TensorProduct.mk k H H).flip.compr₂ ρ.r
  one_left := by simp
  one_right := by simp
  -- The flipped tensor constructor gives the same partial maps as composition with r.
  -- The product of these maps is the convolution in the skew pairing.
  mul_left x y z := congr($(ρ.mul_right x y) z)
  mul_right x y z := congr($(ρ.mul_left y z) x)

/-- The skew Hopf pairing evaluates the form in reversed order. -/
@[simp]
theorem skewHopfPairing_apply (x y : H) : ρ.skewHopfPairing x y = ρ.r (y ⊗ₜ x) :=
  (rfl)

/-! ### The Yang-Baxter equation -/

/-- The product `r₁₃ * r₂₃` is the pullback of `r` along `μ ⊗ id`. -/
private theorem mul_eq_toConv_mul'_rTensor {f g : WithConv ((H ⊗[k] H) ⊗[k] H →ₗ[k] k)}
    (hf : ∀ x y z, f (x ⊗ₜ y ⊗ₜ z) = counit y * ρ.r (x ⊗ₜ z))
    (hg : ∀ x y z, g (x ⊗ₜ y ⊗ₜ z) = counit x * ρ.r (y ⊗ₜ z)) :
    f * g = toConv (ρ.r ∘ₗ (LinearMap.mul' k H).rTensor H) := by
  refine WithConv.ext <| TensorProduct.ext_threefold fun x y z ↦ ?_
  rw [(((ℛ k x).tmul (ℛ k y)).tmul (ℛ k z)).convMul_apply]
  simp only [Repr.tmul_index, Repr.tmul_left, Repr.tmul_right, Finset.sum_product, hf, hg]
  rw [Finset.sum_comm_cycle]
  simpa [ρ.r_mul_tmul x y (ℛ k z)] using Finset.sum_congr rfl fun l _ ↦
    sum_counit_mul_map_mul_counit_mul_map (ℛ k x) (ℛ k y)
      (ρ.r ∘ₗ (TensorProduct.mk k H H).flip ((ℛ k z).left l))
      (ρ.r ∘ₗ (TensorProduct.mk k H H).flip ((ℛ k z).right l))

/-- The product `r₂₃ * r₁₃` is the pullback of `r` along `μᵒᵖ ⊗ id`. -/
private theorem mul_eq_toConv_mul'_comm_rTensor {f g : WithConv ((H ⊗[k] H) ⊗[k] H →ₗ[k] k)}
    (hf : ∀ x y z, f (x ⊗ₜ y ⊗ₜ z) = counit y * ρ.r (x ⊗ₜ z))
    (hg : ∀ x y z, g (x ⊗ₜ y ⊗ₜ z) = counit x * ρ.r (y ⊗ₜ z)) :
    g * f = toConv (ρ.r ∘ₗ
      (LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap).rTensor H) := by
  -- Pull the identity for `r₁₃ * r₂₃` back along the exchange of the first two factors.
  let σ := Coalgebra.TensorProduct.map
    (_root_.Bialgebra.TensorProduct.comm k H H).toBialgHom.toCoalgHom (CoalgHom.id k H)
  have hσ (x y z : H) : σ (x ⊗ₜ y ⊗ₜ z) = y ⊗ₜ x ⊗ₜ z := by
    simp [σ, _root_.Bialgebra.TensorProduct.comm]
  have hσf : σ.convPrecomp f = g := by
    ext x y z
    simp [hσ, hf, hg]
  have hσg : σ.convPrecomp g = f := by
    ext x y z
    simp [hσ, hf, hg]
  have h := congrArg σ.convPrecomp (ρ.mul_eq_toConv_mul'_rTensor hf hg)
  rw [map_mul, hσf, hσg] at h
  rw [h]
  ext x y z
  simp [hσ]

/-- The form `r₁₂` exchanges the pullbacks of `r` along `μ ⊗ id` and `μᵒᵖ ⊗ id`. -/
private theorem mul_toConv_mul'_rTensor {f : WithConv ((H ⊗[k] H) ⊗[k] H →ₗ[k] k)}
    (hf : ∀ x y z, f (x ⊗ₜ y ⊗ₜ z) = counit z * ρ.r (x ⊗ₜ y)) :
    f * toConv (ρ.r ∘ₗ (LinearMap.mul' k H).rTensor H) =
      toConv (ρ.r ∘ₗ (LinearMap.mul' k H ∘ₗ
        (TensorProduct.comm k H H).toLinearMap).rTensor H) * f := by
  refine WithConv.ext <| TensorProduct.ext_threefold fun x y z ↦ ?_
  have h := congr(ρ.r ($(ρ.sum_r_smul_mul (ℛ k x) (ℛ k y)) ⊗ₜ[k] z))
  simp only [TensorProduct.sum_tmul, map_sum, ← TensorProduct.smul_tmul', map_smul,
    smul_eq_mul] at h
  have hl (c : k) (u : H) : ∑ l ∈ (ℛ k z).index,
      counit (R := k) ((ℛ k z).left l) * c * ρ.r (u ⊗ₜ (ℛ k z).right l) = c * ρ.r (u ⊗ₜ z) := by
    conv_rhs => rw [← sum_counit_smul (ℛ k z)]
    simp [TensorProduct.tmul_sum, Finset.mul_sum, mul_assoc, mul_left_comm]
  have hr (c : k) (u : H) : ∑ l ∈ (ℛ k z).index,
      ρ.r (u ⊗ₜ (ℛ k z).left l) * (counit (R := k) ((ℛ k z).right l) * c) = c * ρ.r (u ⊗ₜ z) := by
    conv_rhs => rw [← sum_smul_counit (ℛ k z)]
    simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [(((ℛ k x).tmul (ℛ k y)).tmul (ℛ k z)).convMul_apply,
    (((ℛ k x).tmul (ℛ k y)).tmul (ℛ k z)).convMul_apply]
  simpa [Finset.sum_product, hf, hl, hr] using h

open _root_.TauCeti.Bialgebra.TensorProduct in
/-- The Yang-Baxter equation `r₁₂ * r₁₃ * r₂₃ = r₂₃ * r₁₃ * r₁₂` in the convolution algebra of
linear forms on `(H ⊗[k] H) ⊗[k] H`. The three factors are the pullbacks of `r` along the
projections of `(H ⊗[k] H) ⊗[k] H` to two of its tensor factors: `r₁₂(x ⊗ y ⊗ z) = r(x, y) ε(z)`,
`r₁₃(x ⊗ y ⊗ z) = r(x, z) ε(y)` and `r₂₃(x ⊗ y ⊗ z) = r(y, z) ε(x)`. -/
theorem yang_baxter :
    (projectLeft : (H ⊗[k] H) ⊗[k] H →ₐc[k] H ⊗[k] H).toCoalgHom.convPrecomp (toConv ρ.r) *
        (Coalgebra.TensorProduct.map (projectLeft : H ⊗[k] H →ₐc[k] H).toCoalgHom
          (CoalgHom.id k H)).convPrecomp (toConv ρ.r) *
        (Coalgebra.TensorProduct.map (projectRight : H ⊗[k] H →ₐc[k] H).toCoalgHom
          (CoalgHom.id k H)).convPrecomp (toConv ρ.r) =
      (Coalgebra.TensorProduct.map (projectRight : H ⊗[k] H →ₐc[k] H).toCoalgHom
          (CoalgHom.id k H)).convPrecomp (toConv ρ.r) *
        (Coalgebra.TensorProduct.map (projectLeft : H ⊗[k] H →ₐc[k] H).toCoalgHom
          (CoalgHom.id k H)).convPrecomp (toConv ρ.r) *
        (projectLeft : (H ⊗[k] H) ⊗[k] H →ₐc[k] H ⊗[k] H).toCoalgHom.convPrecomp (toConv ρ.r) := by
  -- By the first law, `r₁₃ * r₂₃` and `r₂₃ * r₁₃` are the pullbacks of `r` along `μ ⊗ id` and
  -- `μᵒᵖ ⊗ id`. The third law then moves `r₁₂` to the other side.
  have h₁₃ (x y z : H) : (Coalgebra.TensorProduct.map (projectLeft : H ⊗[k] H →ₐc[k] H).toCoalgHom
      (CoalgHom.id k H)).convPrecomp (toConv ρ.r) (x ⊗ₜ y ⊗ₜ z) = counit y * ρ.r (x ⊗ₜ z) := by
    simp [← TensorProduct.smul_tmul']
  have h₂₃ (x y z : H) : (Coalgebra.TensorProduct.map (projectRight : H ⊗[k] H →ₐc[k] H).toCoalgHom
      (CoalgHom.id k H)).convPrecomp (toConv ρ.r) (x ⊗ₜ y ⊗ₜ z) = counit x * ρ.r (y ⊗ₜ z) := by
    simp [← TensorProduct.smul_tmul']
  rw [mul_assoc, ρ.mul_eq_toConv_mul'_rTensor h₁₃ h₂₃,
    ρ.mul_eq_toConv_mul'_comm_rTensor h₁₃ h₂₃]
  exact ρ.mul_toConv_mul'_rTensor fun x y z ↦ by simp

/-! ### Cotriangular structures -/

/-- A coquasitriangular structure is cotriangular when the form `(x, y) ↦ r(y, x)` is a left
convolution inverse of `r`. -/
def IsCotriangular : Prop :=
  toConv (ρ.r ∘ₗ (TensorProduct.comm k H H).toLinearMap) * toConv ρ.r = 1

/-- The defining identity of a cotriangular structure. -/
theorem isCotriangular_def :
    ρ.IsCotriangular ↔ toConv (ρ.r ∘ₗ (TensorProduct.comm k H H).toLinearMap) * toConv ρ.r = 1 :=
  .rfl

/-- The cotriangular identity in any representations of the two coproducts. -/
theorem IsCotriangular.sum_r_mul_r (h : ρ.IsCotriangular) {x y : H}
    (rx : Repr k x ι) (ry : Repr k y κ) :
    ∑ i ∈ rx.index, ∑ j ∈ ry.index, ρ.r (ry.left j ⊗ₜ rx.left i) *
      ρ.r (rx.right i ⊗ₜ ry.right j) = counit x * counit y := by
  have he := congr($((isCotriangular_def ρ).mp h) (x ⊗ₜ y))
  rw [(rx.tmul ry).convMul_apply] at he
  rw [Finset.sum_comm, mul_comm (counit x)]
  simpa [Finset.sum_product_right] using he

/-- The elementwise identity characterizes cotriangularity. -/
theorem isCotriangular_iff :
    ρ.IsCotriangular ↔ ∀ x y : H, ∑ i ∈ (ℛ k x).index, ∑ j ∈ (ℛ k y).index,
      ρ.r ((ℛ k y).left j ⊗ₜ (ℛ k x).left i) *
        ρ.r ((ℛ k x).right i ⊗ₜ (ℛ k y).right j) = counit x * counit y := by
  refine ⟨fun h x y ↦ IsCotriangular.sum_r_mul_r ρ h (ℛ k x) (ℛ k y), fun h ↦ ?_⟩
  refine WithConv.ext <| TensorProduct.ext' fun x y ↦ ?_
  rw [((ℛ k x).tmul (ℛ k y)).convMul_apply]
  have he := h x y
  rw [Finset.sum_comm, mul_comm (counit x)] at he
  simpa [Finset.sum_product_right] using he

end CoquasitriangularStructure

end TauCeti
