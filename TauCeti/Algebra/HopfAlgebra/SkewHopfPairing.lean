/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Coop
public import TauCeti.Algebra.Bialgebra.ModuleAlgebra.TensorProduct
public import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.Algebra.Coalgebra.Basic

/-!
# Skew-Hopf pairings

A skew-Hopf pairing of bialgebras `A` and `B` over `R` is a bilinear form `φ : A × B → R` with

* `φ(1, b) = ε(b)` and `φ(a, 1) = ε(a)`;
* `φ(a a', b) = Σ φ(a', b₁) φ(a, b₂)`;
* `φ(a, b b') = Σ φ(a₁, b) φ(a₂, b')`.

Equivalently, `φ` is a Hopf pairing of `A` with the co-opposite of `B`. This is the datum along
which the Drinfeld double of `A` and `B` is formed (Heckenberger, §4.1, following Joseph's book).
Heckenberger also lists `φ(S a, b) = φ(a, S⁻¹ b)` among the axioms; the double does not use it,
and it is not required here.

When `B` is a Hopf algebra, `(a, b) ↦ φ(a, S b)` is a two-sided convolution inverse of `φ`
(`SkewHopfPairing.sum_apply_mul_apply_antipode`, `SkewHopfPairing.sum_apply_antipode_mul_apply`).

The pairing makes `A` a module algebra in two ways, by contracting one leg of the coproduct of
`A` against `B`:

* `b ⇀ a = Σ a₁ φ(a₂, b)`, a module algebra over the co-opposite of `B`
  (`SkewHopfPairing.contractRight`);
* `b · a = Σ φ(a₁, S b) a₂`, a module algebra over `B` when `B` is a Hopf algebra
  (`SkewHopfPairing.contractLeft`).

The two actions commute, so together they make `A` a module algebra over `B ⊗ Bᶜᵒᵖ`
(`SkewHopfPairing.contractBoth`), with `(x ⊗ z) · a = Σ φ(a₁, S x) a₂ φ(a₃, z)`. This is the
action through which the double of `A` and `B` embeds in a smash product.

## Main definitions

* `TauCeti.SkewHopfPairing R A B`: skew-Hopf pairings of `A` and `B`.
* `TauCeti.SkewHopfPairing.contractRight`, `TauCeti.SkewHopfPairing.contractLeft` and
  `TauCeti.SkewHopfPairing.contractBoth`: the module algebra structures on `A` described above.

## References

* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), arXiv:0710.4521, §4.1.
-/

public section

open scoped TensorProduct Coalgebra
open Coalgebra

namespace TauCeti

section

variable (R A B : Type*) [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring B]
  [Bialgebra R B]

/-- A skew-Hopf pairing of bialgebras `A` and `B`: a bilinear form `φ` with
`φ(1, b) = ε(b)`, `φ(a, 1) = ε(a)`, `φ(a a', b) = Σ φ(a', b₁) φ(a, b₂)` and
`φ(a, b b') = Σ φ(a₁, b) φ(a₂, b')`. -/
structure SkewHopfPairing where
  /-- The underlying bilinear form. -/
  toLinearMap : A →ₗ[R] B →ₗ[R] R
  /-- Pairing with the unit of `A` is the counit of `B`. -/
  one_left : ∀ b, toLinearMap 1 b = counit b
  /-- Pairing with the unit of `B` is the counit of `A`. -/
  one_right : ∀ a, toLinearMap a 1 = counit a
  /-- A product in `A` pairs with the reversed coproduct of `B`. -/
  mul_left : ∀ a a' b, toLinearMap (a * a') b =
    LinearMap.mul' R R (TensorProduct.map (toLinearMap a') (toLinearMap a) (comul b))
  /-- A product in `B` pairs with the coproduct of `A`. -/
  mul_right : ∀ a b b', toLinearMap a (b * b') =
    LinearMap.mul' R R (TensorProduct.map (toLinearMap.flip b) (toLinearMap.flip b') (comul a))

end

namespace SkewHopfPairing

/-- Reversing the order of a triple sum. -/
private theorem sum_sum_sum_rev {α β γ M : Type*} [AddCommMonoid M] (s : Finset α)
    (t : Finset β) (u : Finset γ) (f : α → β → γ → M) :
    ∑ x ∈ s, ∑ y ∈ t, ∑ z ∈ u, f x y z = ∑ z ∈ u, ∑ y ∈ t, ∑ x ∈ s, f x y z :=
  calc ∑ x ∈ s, ∑ y ∈ t, ∑ z ∈ u, f x y z = ∑ x ∈ s, ∑ z ∈ u, ∑ y ∈ t, f x y z :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ z ∈ u, ∑ x ∈ s, ∑ y ∈ t, f x y z := Finset.sum_comm
    _ = ∑ z ∈ u, ∑ y ∈ t, ∑ x ∈ s, f x y z := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

section Bialgebra

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring B]
  [Bialgebra R B]

instance : FunLike (SkewHopfPairing R A B) A (B →ₗ[R] R) where
  coe φ := φ.toLinearMap
  coe_injective φ ψ h := by
    obtain ⟨φ, _⟩ := φ
    obtain ⟨ψ, _⟩ := ψ
    congr
    exact LinearMap.ext fun a ↦ congrFun h a

variable (φ : SkewHopfPairing R A B)

@[simp]
theorem toLinearMap_apply (a : A) : φ.toLinearMap a = φ a :=
  rfl

/-- Two skew-Hopf pairings are equal when they agree on all pairs. -/
@[ext]
theorem ext {ψ : SkewHopfPairing R A B} (h : ∀ a b, φ a b = ψ a b) : φ = ψ :=
  DFunLike.coe_injective (funext fun a ↦ LinearMap.ext (h a))

@[simp]
theorem apply_one_left (b : B) : φ 1 b = counit b :=
  φ.one_left b

@[simp]
theorem apply_one_right (a : A) : φ a 1 = counit a :=
  φ.one_right a

/-- `φ(a a', b) = Σ φ(a', b₁) φ(a, b₂)` in any representation of `Δ b`. -/
theorem apply_mul_left {b : B} {ι : Type*} (r : Repr R b ι) (a a' : A) :
    φ (a * a') b = ∑ i ∈ r.index, φ a' (r.left i) * φ a (r.right i) := by
  rw [← toLinearMap_apply, φ.mul_left, ← r.eq]
  simp [map_sum]

/-- `φ(a, b b') = Σ φ(a₁, b) φ(a₂, b')` in any representation of `Δ a`. -/
theorem apply_mul_right {a : A} {ι : Type*} (r : Repr R a ι) (b b' : B) :
    φ a (b * b') = ∑ i ∈ r.index, φ (r.left i) b * φ (r.right i) b' := by
  rw [← toLinearMap_apply, φ.mul_right, ← r.eq]
  simp [map_sum]

/-! ### Contracting the right leg -/

/-- The bilinear map `(b, a) ↦ Σ a₁ φ(a₂, b)`. -/
private noncomputable def contractRightₗ : B →ₗ[R] Module.End R A :=
  LinearMap.mk₂ R (fun b a ↦ TensorProduct.rid R A ((φ.toLinearMap.flip b).lTensor A (comul a)))
    (fun b b' a ↦ by simp [LinearMap.lTensor_add])
    (fun c b a ↦ by simp [LinearMap.lTensor_smul])
    (fun b a a' ↦ by simp)
    (fun c b a ↦ by simp)

private theorem contractRightₗ_apply {a : A} {ι : Type*} (r : Repr R a ι) (b : B) :
    φ.contractRightₗ b a = ∑ i ∈ r.index, φ (r.right i) b • r.left i := by
  simp [contractRightₗ, ← r.eq, map_sum]

private theorem contractRightₗ_mul (b b' : B) :
    φ.contractRightₗ (b * b') = φ.contractRightₗ b * φ.contractRightₗ b' := by
  ext a
  let r := ℛ R a
  let r₁ := fun i ↦ ℛ R (r.left i)
  let r₂ := fun i ↦ ℛ R (r.right i)
  let Φ : A ⊗[R] (A ⊗[R] A) →ₗ[R] A := TensorProduct.rid R A ∘ₗ
    (LinearMap.mul' R R ∘ₗ TensorProduct.map (φ.toLinearMap.flip b)
      (φ.toLinearMap.flip b')).lTensor A
  have hco := congrArg Φ (Coalgebra.sum_tmul_tmul_eq r r₁ r₂)
  simp only [Φ, map_sum, LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
    LinearMap.mul'_apply, LinearMap.flip_apply, toLinearMap_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.rid_tmul] at hco
  rw [mul_apply_eq_comp, φ.contractRightₗ_apply r, φ.contractRightₗ_apply r, map_sum]
  simp only [φ.apply_mul_right (r₂ _), map_smul, φ.contractRightₗ_apply (r₁ _), Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [← hco]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]

private theorem contractRightₗ_one : φ.contractRightₗ 1 = 1 := by
  ext a
  simp [φ.contractRightₗ_apply (ℛ R a), sum_smul_counit]

/-- The module algebra structure `b ⇀ a = Σ a₁ φ(a₂, b)` on `A` over the co-opposite of `B`. -/
noncomputable def contractRight : LeftModuleAlgebra R (Coop B) A where
  action := AlgHom.ofLinearMap (φ.contractRightₗ ∘ₗ (Coop.linearEquiv R B).toLinearMap)
    (by simp [φ.contractRightₗ_one]) fun x y ↦ by simpa using φ.contractRightₗ_mul x.val y.val
  action_one b := by
    simp [contractRightₗ, Bialgebra.comul_one, Algebra.TensorProduct.one_def, Coop.counit_apply]
  action_mul b a a' := by
    induction b with | mk b =>
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ← ((ℛ R b).coop).eq]
    simp only [map_sum, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
      LinearMap.sum_apply, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.mul'_apply,
      Repr.coop_index, Repr.coop_left, Repr.coop_right, AlgHom.ofLinearMap_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Coop.linearEquiv_apply,
      φ.contractRightₗ_apply ((ℛ R a).mul (ℛ R a')),
      φ.contractRightₗ_apply (ℛ R a), φ.contractRightₗ_apply (ℛ R a'), Repr.mul_index,
      Repr.mul_left, Repr.mul_right, φ.apply_mul_left (ℛ R b), Finset.sum_smul, Finset.sum_mul,
      Finset.mul_sum, smul_mul_smul_comm, Finset.sum_product]
    rw [sum_sum_sum_rev]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]

/-- `b ⇀ a = Σ a₁ φ(a₂, b)` in any representation of `Δ a`. -/
theorem contractRight_action {a : A} {ι : Type*} (r : Repr R a ι) (b : B) :
    φ.contractRight.action (Coop.mk b) a = ∑ i ∈ r.index, φ (r.right i) b • r.left i := by
  simp [contractRight, φ.contractRightₗ_apply r]

end Bialgebra

section Antipode

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring B]
  [HopfAlgebra R B] (φ : SkewHopfPairing R A B)

/-! ### Convolution inverse -/

/-- `Σ φ(a₁, b₁) φ(a₂, S b₂) = ε(a) ε(b)`: the form `(a, b) ↦ φ(a, S b)` is a right convolution
inverse of `φ`. -/
theorem sum_apply_mul_apply_antipode {a : A} {b : B} {ι κ : Type*} (ra : Repr R a ι)
    (rb : Repr R b κ) :
    ∑ i ∈ ra.index, ∑ j ∈ rb.index,
      φ (ra.left i) (rb.left j) * φ (ra.right i) (HopfAlgebra.antipode R (rb.right j)) =
      counit a * counit b := by
  rw [Finset.sum_comm]
  simp_rw [← φ.apply_mul_right ra, ← map_sum, HopfAlgebra.sum_mul_antipode_eq_smul rb]
  simp [mul_comm]

/-- `Σ φ(a₁, S b₁) φ(a₂, b₂) = ε(a) ε(b)`: the form `(a, b) ↦ φ(a, S b)` is a left convolution
inverse of `φ`. -/
theorem sum_apply_antipode_mul_apply {a : A} {b : B} {ι κ : Type*} (ra : Repr R a ι)
    (rb : Repr R b κ) :
    ∑ i ∈ ra.index, ∑ j ∈ rb.index,
      φ (ra.left i) (HopfAlgebra.antipode R (rb.left j)) * φ (ra.right i) (rb.right j) =
      counit a * counit b := by
  rw [Finset.sum_comm]
  simp_rw [← φ.apply_mul_right ra, ← map_sum, HopfAlgebra.sum_antipode_mul_eq_smul rb]
  simp [mul_comm]


/-! ### Contracting the left leg against the antipode -/

/-- The bilinear map `(b, a) ↦ Σ φ(a₁, S b) a₂`. -/
private noncomputable def contractLeftₗ : B →ₗ[R] Module.End R A :=
  LinearMap.mk₂ R (fun b a ↦ TensorProduct.lid R A
      ((φ.toLinearMap.flip (HopfAlgebra.antipode R b)).rTensor A (comul a)))
    (fun b b' a ↦ by simp [LinearMap.rTensor_add])
    (fun c b a ↦ by simp [LinearMap.rTensor_smul])
    (fun b a a' ↦ by simp)
    (fun c b a ↦ by simp)

private theorem contractLeftₗ_apply {a : A} {ι : Type*} (r : Repr R a ι) (b : B) :
    φ.contractLeftₗ b a = ∑ i ∈ r.index, φ (r.left i) (HopfAlgebra.antipode R b) • r.right i := by
  simp [contractLeftₗ, ← r.eq, map_sum]

private theorem contractLeftₗ_mul (b b' : B) :
    φ.contractLeftₗ (b * b') = φ.contractLeftₗ b * φ.contractLeftₗ b' := by
  ext a
  let r := ℛ R a
  let r₁ := fun i ↦ ℛ R (r.left i)
  let r₂ := fun i ↦ ℛ R (r.right i)
  let Φ : A ⊗[R] (A ⊗[R] A) →ₗ[R] A := (TensorProduct.lid R A).toLinearMap ∘ₗ
    TensorProduct.map (φ.toLinearMap.flip (HopfAlgebra.antipode R b'))
      ((TensorProduct.lid R A).toLinearMap ∘ₗ
        (φ.toLinearMap.flip (HopfAlgebra.antipode R b)).rTensor A)
  have hco := congrArg Φ (Coalgebra.sum_tmul_tmul_eq r r₁ r₂)
  simp only [Φ, map_sum, LinearMap.comp_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul,
    LinearMap.flip_apply, toLinearMap_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.lid_tmul, smul_smul] at hco
  rw [mul_apply_eq_comp, φ.contractLeftₗ_apply r, φ.contractLeftₗ_apply r, map_sum]
  simp only [HopfAlgebra.antipode_mul_antidistrib, φ.apply_mul_right (r₁ _), map_smul,
    φ.contractLeftₗ_apply (r₂ _), Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact hco

private theorem contractLeftₗ_one : φ.contractLeftₗ 1 = 1 := by
  ext a
  simp [φ.contractLeftₗ_apply (ℛ R a), sum_counit_smul]

/-- The module algebra structure `b · a = Σ φ(a₁, S b) a₂` on `A` over `B`. -/
noncomputable def contractLeft : LeftModuleAlgebra R B A where
  action := AlgHom.ofLinearMap φ.contractLeftₗ φ.contractLeftₗ_one φ.contractLeftₗ_mul
  action_one b := by
    simp [contractLeftₗ, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  action_mul b a a' := by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ← (ℛ R b).eq]
    simp only [map_sum, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
      LinearMap.sum_apply, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.mul'_apply,
      AlgHom.ofLinearMap_apply, φ.contractLeftₗ_apply ((ℛ R a).mul (ℛ R a')),
      φ.contractLeftₗ_apply (ℛ R a), φ.contractLeftₗ_apply (ℛ R a'), Repr.mul_index,
      Repr.mul_left, Repr.mul_right, φ.apply_mul_left (ℛ R b).antipode, Repr.antipode_index,
      Repr.antipode_left, Repr.antipode_right, Finset.sum_smul, Finset.sum_mul,
      Finset.mul_sum, smul_mul_smul_comm, Finset.sum_product]
    rw [sum_sum_sum_rev]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]

/-- `b · a = Σ φ(a₁, S b) a₂` in any representation of `Δ a`. -/
theorem contractLeft_action {a : A} {ι : Type*} (r : Repr R a ι) (b : B) :
    φ.contractLeft.action b a =
      ∑ i ∈ r.index, φ (r.left i) (HopfAlgebra.antipode R b) • r.right i := by
  simp [contractLeft, φ.contractLeftₗ_apply r]

/-- The two contractions commute. -/
theorem commute_contractLeft_contractRight (x : B) (z : Coop B) :
    Commute (φ.contractLeft.action x) (φ.contractRight.action z) := by
  induction z with | mk z =>
  refine LinearMap.ext fun a ↦ ?_
  let r := ℛ R a
  let r₁ := fun i ↦ ℛ R (r.left i)
  let r₂ := fun i ↦ ℛ R (r.right i)
  let Φ : A ⊗[R] (A ⊗[R] A) →ₗ[R] A := (TensorProduct.lid R A).toLinearMap ∘ₗ
    TensorProduct.map (φ.toLinearMap.flip (HopfAlgebra.antipode R x))
      ((TensorProduct.rid R A).toLinearMap ∘ₗ (φ.toLinearMap.flip z).lTensor A)
  have hco := congrArg Φ (Coalgebra.sum_tmul_tmul_eq r r₁ r₂)
  simp only [Φ, map_sum, LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
    LinearMap.flip_apply, toLinearMap_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.lid_tmul, TensorProduct.rid_tmul, smul_smul] at hco
  rw [mul_apply_eq_comp, mul_apply_eq_comp, φ.contractRight_action r, φ.contractLeft_action r,
    map_sum, map_sum]
  simp only [map_smul, φ.contractLeft_action (r₁ _), φ.contractRight_action (r₂ _),
    Finset.smul_sum, smul_smul]
  refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_).trans hco
  rw [mul_comm]

/-- The module algebra structure on `A` over `B ⊗ Bᶜᵒᵖ` combining the two contractions:
`(x ⊗ z) · a = Σ φ(a₁, S x) a₂ φ(a₃, z)`. -/
noncomputable def contractBoth : LeftModuleAlgebra R (B ⊗[R] Coop B) A :=
  φ.contractLeft.tensor φ.contractRight φ.commute_contractLeft_contractRight

@[simp]
theorem contractBoth_action_tmul (x : B) (z : Coop B) (a : A) :
    φ.contractBoth.action (x ⊗ₜ[R] z) a =
      φ.contractLeft.action x (φ.contractRight.action z a) := by
  simp [contractBoth]

/-- `(x ⊗ z) · a = Σ φ(a₁, S x) a₂ φ(a₃, z)`, for a representation `r` of `Δ a` and
representations `s i` of the coproducts of its right legs. -/
theorem contractBoth_action_tmul_mk {a : A} {ι : Type*} (r : Repr R a ι) {κ : ι → Type*}
    (s : ∀ i, Repr R (r.right i) (κ i)) (x z : B) :
    φ.contractBoth.action (x ⊗ₜ[R] Coop.mk z) a =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index,
        (φ (r.left i) (HopfAlgebra.antipode R x) * φ ((s i).right j) z) • (s i).left j := by
  rw [contractBoth_action_tmul, ← mul_apply_eq_comp,
    (φ.commute_contractLeft_contractRight x (Coop.mk z)).eq, mul_apply_eq_comp,
    φ.contractLeft_action r, map_sum]
  simp only [map_smul, φ.contractRight_action (s _), Finset.smul_sum, smul_smul]

end Antipode

end SkewHopfPairing

end TauCeti
