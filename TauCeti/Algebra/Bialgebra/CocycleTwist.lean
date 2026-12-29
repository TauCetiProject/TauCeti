/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.Convolution.Conjugation
import Mathlib.RingTheory.Bialgebra.GroupLike

/-!
# The cocycle twist of a bialgebra

A 2-cocycle on a bialgebra `H` over `R` is a convolution-invertible functional `σ : H ⊗ H → R`
with `σ(1, x) = ε(x) = σ(x, 1)` and `σ(x₁, y₁) σ(x₂ y₂, z) = σ(y₁, z₁) σ(x, y₂ z₂)`. The coalgebra
`H` with the product `x ·_σ y = Σ σ(x₁, y₁) x₂ y₂ σ⁻¹(x₃, y₃)` is again a bialgebra, the cocycle
twist `H_σ`. Gauge equivalent cocycles have isomorphic twists.

## Main definitions and results

* `TauCeti.Bialgebra.TwoCocycle R H`: the 2-cocycles on `H`.
* `TauCeti.Bialgebra.TwoCocycle.Twist σ`: the twist `H_σ`, with its instance of a bialgebra. Its
  coalgebra is that of `H` (`Twist.equiv`).
* `TauCeti.Bialgebra.TwoCocycle.mulCoalgHom_tmul_eq_sum`: the formula for the twisted product.
* `TauCeti.Bialgebra.TwoCocycle.IsGauge σ τ v`: the relation
  `τ(x, y) = v(x₁) v(y₁) σ(x₂, y₂) v⁻¹(x₃ y₃)` for a convolution-invertible `v : H → R`.
* `TauCeti.Bialgebra.TwoCocycle.IsGauge.twistEquiv`: under this relation, the isomorphism of
  bialgebras `H_τ ≃ H_σ`, `x ↦ Σ v(x₁) x₂ v⁻¹(x₃)`.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, §5.14 (the dual statements).
* Y. Doi, *Braided bialgebras and quadratic bialgebras*, Comm. Algebra 21 (1993), 1731–1749.
-/

public section

open Coalgebra WithConv
open Units (coe_mulTensorUnits mulTensorUnits_mul mulTensorUnits_inv)

open scoped TensorProduct

namespace TauCeti.Bialgebra

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]

variable (R H) in
/-- A normalized 2-cocycle on a bialgebra `H`: a convolution-invertible functional `σ` on `H ⊗ H`
with `σ(1, x) = ε(x) = σ(x, 1)` and `σ(x₁, y₁) σ(x₂ y₂, z) = σ(y₁, z₁) σ(x, y₂ z₂)`. -/
@[ext]
structure TwoCocycle where
  /-- The underlying convolution-invertible functional. -/
  toUnits : (WithConv (H ⊗[R] H →ₗ[R] R))ˣ
  /-- The normalization `σ(1, x) = ε(x)`. -/
  one_tmul (x : H) : (toUnits : WithConv (H ⊗[R] H →ₗ[R] R)) (1 ⊗ₜ x) = counit (R := R) x
  /-- The normalization `σ(x, 1) = ε(x)`. -/
  tmul_one (x : H) : (toUnits : WithConv (H ⊗[R] H →ₗ[R] R)) (x ⊗ₜ 1) = counit (R := R) x
  /-- The cocycle identity `σ(x₁, y₁) σ(x₂ y₂, z) = σ(y₁, z₁) σ(x, y₂ z₂)`, as an equality of
  functionals on `(H ⊗ H) ⊗ H`. -/
  cocycle :
    mulTensor (toUnits : WithConv (H ⊗[R] H →ₗ[R] R)) (1 : WithConv (H →ₗ[R] R)) *
        (Coalgebra.TensorProduct.map (Bialgebra.mulCoalgHom R H) (.id R H)).convPrecomp
          (toUnits : WithConv (H ⊗[R] H →ₗ[R] R)) =
      (Coalgebra.TensorProduct.assoc R R H H H).toCoalgHom.convPrecomp
        (mulTensor (1 : WithConv (H →ₗ[R] R)) (toUnits : WithConv (H ⊗[R] H →ₗ[R] R)) *
          (Coalgebra.TensorProduct.map (.id R H) (Bialgebra.mulCoalgHom R H)).convPrecomp
            (toUnits : WithConv (H ⊗[R] H →ₗ[R] R)))

namespace TwoCocycle

attribute [simp] one_tmul tmul_one

variable (σ τ : TwoCocycle R H)

/-- The twisted product `x ⊗ y ↦ Σ σ(x₁, y₁) x₂ y₂ σ⁻¹(x₃, y₃)`, as a coalgebra homomorphism. -/
noncomputable def mulCoalgHom : H ⊗[R] H →ₗc[R] H :=
  (Bialgebra.mulCoalgHom R H).convConj σ.toUnits

theorem mulCoalgHom_def :
    σ.mulCoalgHom = (Bialgebra.mulCoalgHom R H).convConj σ.toUnits := (rfl)

/-- The formula `Σ σ(x₁, y₁) σ⁻¹(x₃, y₃) x₂ y₂` for the twisted product. -/
theorem mulCoalgHom_tmul_eq_sum {x y : H} {ι κ : Type*} (r : Repr R x ι) (s : Repr R y κ)
    {ι' : ι → Type*} {κ' : κ → Type*} (r' : ∀ i, Repr R (r.right i) (ι' i))
    (s' : ∀ j, Repr R (s.right j) (κ' j)) :
    σ.mulCoalgHom (x ⊗ₜ y) = ∑ i ∈ r.index, ∑ j ∈ s.index,
      ∑ k ∈ (r' i).index, ∑ l ∈ (s' j).index,
        ((σ.toUnits : WithConv (H ⊗[R] H →ₗ[R] R)) (r.left i ⊗ₜ s.left j) *
          (↑σ.toUnits⁻¹ : WithConv (H ⊗[R] H →ₗ[R] R)) ((r' i).right k ⊗ₜ (s' j).right l)) •
            ((r' i).left k * (s' j).left l) := by
  have h := CoalgHom.convConj_apply_eq_sum σ.toUnits (Bialgebra.mulCoalgHom R H)
    (Repr.tensorRepr r s) fun p ↦ Repr.tensorRepr (r' p.1) (s' p.2)
  rw [mulCoalgHom_def]
  simpa [Finset.sum_product] using h

private theorem precomp_eq_one (j : H →ₗc[R] H ⊗[R] H)
    (hσ : ∀ x, (σ.toUnits : WithConv (H ⊗[R] H →ₗ[R] R)) (j x) = counit (R := R) x) :
    Units.map (j.convPrecomp (A := R) :
      WithConv (H ⊗[R] H →ₗ[R] R) →* WithConv (H →ₗ[R] R)) σ.toUnits = 1 := by
  ext x
  simpa using hσ x

private theorem inv_precomp (j : H →ₗc[R] H ⊗[R] H)
    (hσ : ∀ x, (σ.toUnits : WithConv (H ⊗[R] H →ₗ[R] R)) (j x) = counit (R := R) x)
    (x : H) : (↑σ.toUnits⁻¹ : WithConv (H ⊗[R] H →ₗ[R] R)) (j x) = counit (R := R) x := by
  have h := congrArg (fun u ↦ (u : (WithConv (H →ₗ[R] R))ˣ)⁻¹) (σ.precomp_eq_one j hσ)
  rw [← map_inv, inv_one] at h
  simpa using congrArg (fun w : WithConv (H →ₗ[R] R) ↦ w x) (congrArg Units.val h)

/-- The inverse cocycle is normalized on the left. -/
@[simp]
theorem inv_one_tmul (x : H) :
    (↑σ.toUnits⁻¹ : WithConv (H ⊗[R] H →ₗ[R] R)) (1 ⊗ₜ x) = counit (R := R) x := by
  simpa using σ.inv_precomp TensorProduct.includeRight.toCoalgHom (by simp) x

/-- The inverse cocycle is normalized on the right. -/
@[simp]
theorem inv_tmul_one (x : H) :
    (↑σ.toUnits⁻¹ : WithConv (H ⊗[R] H →ₗ[R] R)) (x ⊗ₜ 1) = counit (R := R) x := by
  simpa using σ.inv_precomp TensorProduct.includeLeft.toCoalgHom (by simp) x

private theorem mulCoalgHom_comp_eq_id (j : H →ₗc[R] H ⊗[R] H)
    (hσ : ∀ x, (σ.toUnits : WithConv (H ⊗[R] H →ₗ[R] R)) (j x) = counit (R := R) x)
    (hj : ∀ x, LinearMap.mul' R H (j x) = x) : σ.mulCoalgHom.comp j = .id R H := by
  have hu := σ.precomp_eq_one j hσ
  rw [mulCoalgHom, CoalgHom.convConj_comp, hu, CoalgHom.convConj_one]
  exact CoalgHom.ext fun x ↦ by simpa using hj x

@[simp]
theorem mulCoalgHom_one_tmul (x : H) : σ.mulCoalgHom (1 ⊗ₜ x) = x := by
  simpa using DFunLike.congr_fun (σ.mulCoalgHom_comp_eq_id
    TensorProduct.includeRight.toCoalgHom (by simp) (by simp)) x

@[simp]
theorem mulCoalgHom_tmul_one (x : H) : σ.mulCoalgHom (x ⊗ₜ 1) = x := by
  simpa using DFunLike.congr_fun (σ.mulCoalgHom_comp_eq_id
    TensorProduct.includeLeft.toCoalgHom (by simp) (by simp)) x

/-- The twisted product is associative. -/
theorem mulCoalgHom_assoc (x y z : H) :
    σ.mulCoalgHom (σ.mulCoalgHom (x ⊗ₜ y) ⊗ₜ z) = σ.mulCoalgHom (x ⊗ₜ σ.mulCoalgHom (y ⊗ₜ z)) := by
  have h : σ.mulCoalgHom.comp (Coalgebra.TensorProduct.map σ.mulCoalgHom (.id R H)) =
      (σ.mulCoalgHom.comp (Coalgebra.TensorProduct.map (.id R H) σ.mulCoalgHom)).comp
        (Coalgebra.TensorProduct.assoc R R H H H).toCoalgHom := by
    simp only [mulCoalgHom, Coalgebra.TensorProduct.map_convConj_left,
      Coalgebra.TensorProduct.map_convConj_right, CoalgHom.convConj_comp_convConj]
    rw [CoalgHom.convConj_comp]
    congr 1
    · ext1
      simpa using σ.cocycle
    · exact CoalgHom.linearMapOfClass_injective (TensorProduct.ext_threefold fun a b c ↦ by
        simp [mul_assoc])
  simpa using DFunLike.congr_fun h ((x ⊗ₜ y) ⊗ₜ z)

/-- The cocycle twist `H_σ` of a bialgebra `H`: the coalgebra `H` with the product
`x ·_σ y = Σ σ(x₁, y₁) x₂ y₂ σ⁻¹(x₃, y₃)`. -/
@[nolint unusedArguments]
def Twist (_σ : TwoCocycle R H) : Type _ := H

namespace Twist

noncomputable instance : AddCommMonoid σ.Twist := inferInstanceAs (AddCommMonoid H)

noncomputable instance : Module R σ.Twist := inferInstanceAs (Module R H)

noncomputable instance : Coalgebra R σ.Twist := inferInstanceAs (Coalgebra R H)

/-- The twist `H_σ` has the same underlying coalgebra as `H`. -/
noncomputable def equiv : σ.Twist ≃ₗc[R] H := CoalgEquiv.refl R H

noncomputable instance : Mul σ.Twist :=
  ⟨fun x y ↦ (equiv σ).symm (σ.mulCoalgHom (equiv σ x ⊗ₜ equiv σ y))⟩

noncomputable instance : One σ.Twist := ⟨(equiv σ).symm 1⟩

variable {σ}

@[simp]
theorem equiv_mul (x y : σ.Twist) :
    equiv σ (x * y) = σ.mulCoalgHom (equiv σ x ⊗ₜ equiv σ y) :=
  (equiv σ).apply_symm_apply _

@[simp]
theorem equiv_one : equiv σ (1 : σ.Twist) = 1 := (equiv σ).apply_symm_apply _

@[simp]
theorem equiv_symm_one : (equiv σ).symm 1 = 1 :=
  (equiv σ).injective (((equiv σ).apply_symm_apply 1).trans (equiv_one (σ := σ)).symm)

noncomputable instance : Semiring σ.Twist where
  left_distrib x y z := (equiv σ).injective (by simp [equiv_mul, TensorProduct.tmul_add])
  right_distrib x y z := (equiv σ).injective (by simp [equiv_mul, TensorProduct.add_tmul])
  zero_mul x := (equiv σ).injective (by simp [equiv_mul])
  mul_zero x := (equiv σ).injective (by simp [equiv_mul])
  one_mul x := (equiv σ).injective (by simp [equiv_mul])
  mul_one x := (equiv σ).injective (by simp [equiv_mul])
  mul_assoc x y z := (equiv σ).injective (by simp [equiv_mul, mulCoalgHom_assoc])

noncomputable instance : Algebra R σ.Twist :=
  .ofModule (fun r x y ↦ (equiv σ).injective (by simp [equiv_mul, ← TensorProduct.smul_tmul']))
    fun r x y ↦ (equiv σ).injective (by simp [equiv_mul])

/-- The product of the twist, as a coalgebra homomorphism of the twist. -/
private noncomputable def mulHom : σ.Twist ⊗[R] σ.Twist →ₗc[R] σ.Twist :=
  (equiv σ).symm.toCoalgHom.comp (σ.mulCoalgHom.comp
    (Coalgebra.TensorProduct.map (equiv σ).toCoalgHom (equiv σ).toCoalgHom))

private theorem mulHom_tmul (x y : σ.Twist) : mulHom (x ⊗ₜ[R] y) = x * y := rfl

/-- The cocycle twist of a bialgebra is a bialgebra. -/
noncomputable instance : Bialgebra R σ.Twist :=
  have h : IsGroupLikeElem R (1 : σ.Twist) := by
    simpa only [equiv_symm_one] using (IsGroupLikeElem.one (R := R) (A := H)).map (equiv σ).symm
  .mk' R σ.Twist h.counit_eq_one
    (fun {a b} ↦ by
      rw [← mulHom_tmul, CoalgHomClass.counit_comp_apply, TensorProduct.counit_tmul, smul_eq_mul,
        mul_comm])
    (by rw [h.comul_eq_tmul_self, Algebra.TensorProduct.one_def])
    (fun {a b} ↦ by
      have hm : (mulHom (σ := σ) : σ.Twist ⊗[R] σ.Twist →ₗ[R] σ.Twist) =
          LinearMap.mul' R σ.Twist :=
        TensorProduct.ext' fun x y ↦ (mulHom_tmul x y).trans LinearMap.mul'_apply.symm
      rw [← mulHom_tmul, ← CoalgHomClass.map_comp_comul_apply, TensorProduct.comul_tmul, hm,
        TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_eq]
      exact (DFunLike.congr_fun
        (LinearMap.mul'_tensor (R := R) (A := σ.Twist) (B := σ.Twist))
        (comul a ⊗ₜ[R] comul b)).symm.trans LinearMap.mul'_apply)

section Ring

variable {R H : Type*} [CommSemiring R] [Ring H] [Bialgebra R H] (σ : TwoCocycle R H)

noncomputable instance : AddCommGroup σ.Twist := inferInstanceAs (AddCommGroup H)

noncomputable instance : Ring σ.Twist where
  __ := (inferInstance : AddCommGroup σ.Twist)
  __ := (inferInstance : Semiring σ.Twist)

end Ring

end Twist

/-- The gauge relation `τ(x, y) = v(x₁) v(y₁) σ(x₂, y₂) v⁻¹(x₃ y₃)` between two 2-cocycles, for a
convolution-invertible functional `v`. -/
def IsGauge (v : (WithConv (H →ₗ[R] R))ˣ) : Prop :=
  (τ.toUnits : WithConv (H ⊗[R] H →ₗ[R] R)) =
    mulTensor (v : WithConv (H →ₗ[R] R)) (v : WithConv (H →ₗ[R] R)) * σ.toUnits *
      (Bialgebra.mulCoalgHom R H).convPrecomp (↑v⁻¹ : WithConv (H →ₗ[R] R))

variable {σ τ} {v : (WithConv (H →ₗ[R] R))ˣ}

theorem isGauge_iff : IsGauge σ τ v ↔ (τ.toUnits : WithConv (H ⊗[R] H →ₗ[R] R)) =
    mulTensor (v : WithConv (H →ₗ[R] R)) (v : WithConv (H →ₗ[R] R)) * σ.toUnits *
      (Bialgebra.mulCoalgHom R H).convPrecomp (↑v⁻¹ : WithConv (H →ₗ[R] R)) := Iff.rfl

private theorem gauge_units :
    IsGauge σ τ v ↔ τ.toUnits = v.mulTensorUnits v * σ.toUnits *
      (Units.map ((Bialgebra.mulCoalgHom R H).convPrecomp (A := R) : _ →* _) v)⁻¹ := by
  rw [isGauge_iff, ← Units.val_inj]
  simp only [Units.val_mul, coe_mulTensorUnits, ← map_inv, Units.coe_map, MonoidHom.coe_ofClass]

/-- The convolution unit fixes each cocycle. -/
theorem IsGauge.refl (σ : TwoCocycle R H) : IsGauge σ σ 1 := by
  simp [isGauge_iff]

/-- Inverting a gauge reverses the transformation. -/
theorem IsGauge.symm (h : IsGauge σ τ v) : IsGauge τ σ v⁻¹ := by
  rw [gauge_units] at h ⊢
  rw [h, mulTensorUnits_inv, map_inv, inv_inv]
  simp [mul_assoc]

/-- Composition multiplies gauge functionals in reverse chronological order. -/
theorem IsGauge.trans {ρ : TwoCocycle R H} {w : (WithConv (H →ₗ[R] R))ˣ}
    (h : IsGauge σ τ v) (k : IsGauge τ ρ w) : IsGauge σ ρ (w * v) := by
  rw [gauge_units] at h k ⊢
  rw [k, h, mulTensorUnits_mul, map_mul, mul_inv_rev]
  simp only [mul_assoc]

/-- The gauge equation forces the functional to be normalized at the unit. -/
theorem IsGauge.apply_one (h : IsGauge σ τ v) : (v : WithConv (H →ₗ[R] R)) 1 = 1 := by
  have ho : IsGroupLikeElem R (1 : H) := .one
  have ht : IsGroupLikeElem R ((1 : H) ⊗ₜ[R] (1 : H)) := by
    rw [← Algebra.TensorProduct.one_def]
    exact .one
  have hv : (v : WithConv (H →ₗ[R] R)) 1 * (↑v⁻¹ : WithConv (H →ₗ[R] R)) 1 = 1 := by
    rw [← ho.ofConv_convMul_apply, Units.mul_inv]
    simp
  have he := congrArg (fun w : WithConv (H ⊗[R] H →ₗ[R] R) ↦ w (1 ⊗ₜ 1)) (isGauge_iff.1 h)
  simpa [ht.ofConv_convMul_apply, mulTensor_apply_tmul, mul_assoc, hv] using he.symm

/-- Conjugation by `v` carries the product twisted by `τ` to the product twisted by `σ`. -/
theorem IsGauge.convConj_mulCoalgHom (h : IsGauge σ τ v) (x y : H) :
    (CoalgHom.id R H).convConj v (τ.mulCoalgHom (x ⊗ₜ y)) =
      σ.mulCoalgHom ((CoalgHom.id R H).convConj v x ⊗ₜ (CoalgHom.id R H).convConj v y) := by
  have hc : ((CoalgHom.id R H).convConj v).comp τ.mulCoalgHom = σ.mulCoalgHom.comp
      (Coalgebra.TensorProduct.map ((CoalgHom.id R H).convConj v)
        ((CoalgHom.id R H).convConj v)) := by
    have hid : Coalgebra.TensorProduct.map (CoalgHom.id R H) (CoalgHom.id R H) = .id R _ :=
      by
        apply CoalgHom.linearMapOfClass_injective
        simp only [Coalgebra.TensorProduct.map_toLinearMap, CoalgHom.id_toLinearMap,
          TensorProduct.AlgebraTensorModule.map_id]
    simp only [mulCoalgHom, Coalgebra.TensorProduct.map_convConj,
      CoalgHom.convConj_comp_convConj, hid]
    congr 1
    ext1
    simp [isGauge_iff.1 h, mul_assoc, ← map_mul]
  simpa using DFunLike.congr_fun hc (x ⊗ₜ y)

/-- Gauge equivalent 2-cocycles have isomorphic twists: if `τ` is the gauge transform of `σ` by
`v`, then `x ↦ Σ v(x₁) x₂ v⁻¹(x₃)` is an isomorphism of bialgebras `H_τ ≃ H_σ`. -/
noncomputable def IsGauge.twistEquiv (h : IsGauge σ τ v) : τ.Twist ≃ₐc[R] σ.Twist where
  __ := ((Twist.equiv τ).trans (CoalgEquiv.ofCoalgHom ((CoalgHom.id R H).convConj v)
    ((CoalgHom.id R H).convConj v⁻¹)
    (by simp [CoalgHom.id_convConj_comp_id_convConj])
    (by simp [CoalgHom.id_convConj_comp_id_convConj]))).trans (Twist.equiv σ).symm
  map_mul' x y := (Twist.equiv σ).injective (by
    have he (z : H) : (CoalgHom.id R H).convConj v z =
        LinearMap.convConj v (CoalgHom.id R H : H →ₗ[R] H) z :=
      DFunLike.congr_fun (CoalgHom.convConj_toLinearMap v (CoalgHom.id R H)) z
    simpa [he] using
      h.convConj_mulCoalgHom (Twist.equiv τ x) (Twist.equiv τ y))

@[simp]
theorem IsGauge.equiv_twistEquiv (h : IsGauge σ τ v) (x : τ.Twist) :
    Twist.equiv σ (h.twistEquiv x) = (CoalgHom.id R H).convConj v (Twist.equiv τ x) :=
  (Twist.equiv σ).apply_symm_apply _

@[simp]
theorem IsGauge.equiv_twistEquiv_symm (h : IsGauge σ τ v) (x : σ.Twist) :
    Twist.equiv τ (h.twistEquiv.symm x) =
      (CoalgHom.id R H).convConj v⁻¹ (Twist.equiv σ x) :=
  (Twist.equiv τ).apply_symm_apply _

end TwoCocycle

end TauCeti.Bialgebra
