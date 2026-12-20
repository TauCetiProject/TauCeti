/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.LinearAlgebra.End.ScalarExtension

/-!
# First-order endomorphisms of a scalar extension to the dual numbers

Let `M` be a module over a commutative semiring `R`, let `B` be a commutative `R`-algebra and
`B[ε] = B[X]/(X²)` its dual numbers. An endomorphism `E` of the scalar extension `B ⊗[R] M`
gives the endomorphism

```text
1 + ε E : B[ε] ⊗[R] M → B[ε] ⊗[R] M,
```

`Module.End.firstOrder E`, whose reduction modulo `ε` is the identity. Conversely, every
`B[ε]`-linear endomorphism reducing to the identity is of this form for a unique `E`, its
`ε`-coefficient `Module.End.firstOrderCoeff`. Since `ε² = 0`, the construction turns addition
into composition, so over a commutative ring the endomorphisms `1 + ε E` are invertible.

Under this dictionary, naturality of `1 + ε E` in the module is naturality of `E`
(`Module.End.baseChange_comp_firstOrder_iff`), and compatibility of the endomorphisms `1 + ε E`
with the tensor comparison `(B[ε] ⊗ M) ⊗ (B[ε] ⊗ N) ≃ B[ε] ⊗ (M ⊗ N)` is the Leibniz rule
`E_{M ⊗ N} = E_M ⊗ 1 + 1 ⊗ E_N` (`Module.End.distribBaseChange_comp_firstOrder_iff`). This is the
linear algebra behind the identification of the tensor automorphisms over `B[ε]` that reduce to
the identity with the tensor derivations over `B`.

## Main declarations

* `Module.End.firstOrder`: the endomorphism `1 + ε E` of `B[ε] ⊗[R] M`.
* `Module.End.firstOrderCoeff`: the `ε`-coefficient of an endomorphism of `B[ε] ⊗[R] M`.
* `Module.End.firstOrderCoeff_firstOrder`, `Module.End.firstOrder_firstOrderCoeff`: the two
  constructions are inverse on the endomorphisms reducing to the identity.
* `Module.End.firstOrder_add`: `1 + ε (E + F) = (1 + ε E) (1 + ε F)`.
* `Module.End.firstOrderGL`: the endomorphisms `1 + ε E` as automorphisms.
* `Module.End.baseChange_comp_firstOrder_iff`: naturality in the module.
* `Module.End.distribBaseChange_comp_firstOrder_iff`: tensor compatibility is the Leibniz rule.
-/

public section

open scoped TensorProduct DualNumber
open TrivSqZeroExt TensorProduct

namespace TauCeti

variable {R B M : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]
variable [AddCommMonoid M] [Module R M]

/-- `ε` times the image of `z` under the inclusion `B ⊗[R] M → B[ε] ⊗[R] M` along `b ↦ b` is the
image of `z` along `b ↦ b ε`. -/
theorem eps_smul_rTensor_inlAlgHom (z : B ⊗[R] M) :
    (ε : B[ε]) • LinearMap.rTensor M (inlAlgHom R B B).toLinearMap z =
      LinearMap.rTensor M ((inrHom B B).restrictScalars R) z := by
  induction z using TensorProduct.inductionOn with
  | tmul b m =>
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, smul_tmul', smul_eq_mul]
    congr 1
    ext <;> simp
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

/-- An element of `B[ε] ⊗[R] M` is the sum of its constant part and `ε` times its
`ε`-coefficient. -/
theorem rTensor_inlAlgHom_fstHom_add_eps_smul_rTensor_inlAlgHom_sndHom (y : B[ε] ⊗[R] M) :
    LinearMap.rTensor M (inlAlgHom R B B).toLinearMap
        (LinearMap.rTensor M (fstHom R B B).toLinearMap y) +
      (ε : B[ε]) • LinearMap.rTensor M (inlAlgHom R B B).toLinearMap
        (LinearMap.rTensor M ((sndHom B B).restrictScalars R) y) = y := by
  have h : (inlAlgHom R B B).toLinearMap ∘ₗ (fstHom R B B).toLinearMap +
      (inrHom B B).restrictScalars R ∘ₗ (sndHom B B).restrictScalars R = LinearMap.id :=
    LinearMap.ext inl_fst_add_inr_snd_eq
  rw [eps_smul_rTensor_inlAlgHom, ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply,
    ← LinearMap.add_apply, ← LinearMap.rTensor_add, h, LinearMap.rTensor_id, LinearMap.id_apply]

/-- The `ε`-coefficient of the image of `B ⊗[R] M` in `B[ε] ⊗[R] M` vanishes. -/
@[simp]
theorem rTensor_sndHom_rTensor_inlAlgHom (z : B ⊗[R] M) :
    LinearMap.rTensor M ((sndHom B B).restrictScalars R)
        (LinearMap.rTensor M (inlAlgHom R B B).toLinearMap z) = 0 := by
  rw [← LinearMap.rTensor_comp_apply]
  convert LinearMap.congr_fun (LinearMap.rTensor_zero (R := R) (N := B) (P := B) M) z
  ext x
  simp

/-- The `ε`-coefficient of `ε` times the image of `z` is `z`. -/
@[simp]
theorem rTensor_sndHom_eps_smul_rTensor_inlAlgHom (z : B ⊗[R] M) :
    LinearMap.rTensor M ((sndHom B B).restrictScalars R)
        ((ε : B[ε]) • LinearMap.rTensor M (inlAlgHom R B B).toLinearMap z) = z := by
  rw [eps_smul_rTensor_inlAlgHom, ← LinearMap.rTensor_comp_apply]
  convert LinearMap.congr_fun (LinearMap.rTensor_id M B) z
  ext x
  simp

end TauCeti

namespace Module.End

open TauCeti

variable {R B M N : Type*} [CommSemiring R]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

section CommSemiring

variable [CommSemiring B] [Algebra R B]

/-- The endomorphism `1 + ε E` of `B[ε] ⊗[R] M` attached to an endomorphism `E` of
`B ⊗[R] M`, with `E` extended to `B[ε] ⊗[R] M` along the inclusion `B → B[ε]`. -/
noncomputable def firstOrder (E : Module.End B (B ⊗[R] M)) : Module.End B[ε] (B[ε] ⊗[R] M) :=
  1 + (ε : B[ε]) • mapValue (inlAlgHom R B B) E

/-- The definition of `firstOrder E` as `1 + ε E`. -/
theorem firstOrder_def (E : Module.End B (B ⊗[R] M)) :
    firstOrder E = 1 + (ε : B[ε]) • mapValue (inlAlgHom R B B) E :=
  (rfl)

/-- The value of `1 + ε E` on `1 ⊗ m`. -/
theorem firstOrder_one_tmul (E : Module.End B (B ⊗[R] M)) (m : M) :
    firstOrder E (1 ⊗ₜ m) =
      1 ⊗ₜ m + (ε : B[ε]) • LinearMap.rTensor M (inlAlgHom R B B).toLinearMap (E (1 ⊗ₜ m)) := by
  simp [firstOrder, one_smul]

/-- The `ε`-coefficient of an endomorphism `X` of `B[ε] ⊗[R] M`: the `B`-linear endomorphism of
`B ⊗[R] M` sending `1 ⊗ m` to the `ε`-coefficient of `X (1 ⊗ m)`. When `X` reduces to the
identity modulo `ε`, `X = 1 + ε (firstOrderCoeff X)`. -/
noncomputable def firstOrderCoeff (X : Module.End B[ε] (B[ε] ⊗[R] M)) :
    Module.End B (B ⊗[R] M) :=
  LinearMap.liftBaseChange B
    (LinearMap.rTensor M ((sndHom B B).restrictScalars R) ∘ₗ X.restrictScalars R ∘ₗ
      TensorProduct.mk R B[ε] M 1)

/-- The value of the `ε`-coefficient on `1 ⊗ m`. -/
@[simp]
theorem firstOrderCoeff_one_tmul (X : Module.End B[ε] (B[ε] ⊗[R] M)) (m : M) :
    firstOrderCoeff X (1 ⊗ₜ m) =
      LinearMap.rTensor M ((sndHom B B).restrictScalars R) (X (1 ⊗ₜ m)) := by
  simp [firstOrderCoeff]

/-- The `ε`-coefficient of `1 + ε E` is `E`. -/
@[simp]
theorem firstOrderCoeff_firstOrder (E : Module.End B (B ⊗[R] M)) :
    firstOrderCoeff (firstOrder E) = E :=
  LinearMap.ext_one_tmul fun m ↦ by
    rw [firstOrderCoeff_one_tmul, firstOrder_one_tmul, map_add,
      rTensor_sndHom_eps_smul_rTensor_inlAlgHom]
    simp

/-- `E ↦ 1 + ε E` is injective. -/
theorem firstOrder_injective :
    Function.Injective (firstOrder : Module.End B (B ⊗[R] M) → Module.End B[ε] (B[ε] ⊗[R] M)) :=
  Function.LeftInverse.injective firstOrderCoeff_firstOrder

/-- `1 + ε E = 1 + ε F` exactly when `E = F`. -/
@[simp]
theorem firstOrder_inj {E F : Module.End B (B ⊗[R] M)} : firstOrder E = firstOrder F ↔ E = F :=
  firstOrder_injective.eq_iff

/-- The endomorphism `1 + ε E` reduces to the identity modulo `ε`. -/
@[simp]
theorem mapValue_fstHom_firstOrder (E : Module.End B (B ⊗[R] M)) :
    mapValue (fstHom R B B) (firstOrder E) = 1 := by
  simp [firstOrder_def, Algebra.smul_def]

/-- An endomorphism of `B[ε] ⊗[R] M` reducing to the identity modulo `ε` is `1 + ε E` for its
`ε`-coefficient `E`. -/
theorem firstOrder_firstOrderCoeff {X : Module.End B[ε] (B[ε] ⊗[R] M)}
    (hX : mapValue (fstHom R B B) X = 1) : firstOrder (firstOrderCoeff X) = X := by
  refine LinearMap.ext_one_tmul fun m ↦ ?_
  have hfst : LinearMap.rTensor M (fstHom R B B).toLinearMap (X (1 ⊗ₜ m)) = 1 ⊗ₜ m := by
    rw [← mapValue_rTensor_apply, hX]
    simp
  conv_rhs => rw [← rTensor_inlAlgHom_fstHom_add_eps_smul_rTensor_inlAlgHom_sndHom (X (1 ⊗ₜ m))]
  rw [firstOrder_one_tmul, firstOrderCoeff_one_tmul, hfst, LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply, map_one]

/-- An endomorphism of `B[ε] ⊗[R] M` reduces to the identity modulo `ε` exactly when it is of the
form `1 + ε E`. -/
theorem mapValue_fstHom_eq_one_iff {X : Module.End B[ε] (B[ε] ⊗[R] M)} :
    mapValue (fstHom R B B) X = 1 ↔ ∃ E, firstOrder E = X :=
  ⟨fun hX ↦ ⟨_, firstOrder_firstOrderCoeff hX⟩, fun ⟨E, hE⟩ ↦ hE ▸ mapValue_fstHom_firstOrder E⟩

/-- `1 + ε 0 = 1`. -/
@[simp]
theorem firstOrder_zero : firstOrder (0 : Module.End B (B ⊗[R] M)) = 1 := by
  simp [firstOrder]

/-- Since `ε² = 0`, `1 + ε (E + F) = (1 + ε E) (1 + ε F)`. -/
theorem firstOrder_add (E F : Module.End B (B ⊗[R] M)) :
    firstOrder (E + F) = firstOrder E * firstOrder F := by
  simp only [firstOrder, mapValue_add, mul_add, add_mul, one_mul, mul_one, smul_add,
    smul_mul_smul_comm, DualNumber.eps_mul_eps, zero_smul, add_zero]
  abel

/-- Naturality of `1 + ε E` in the module is naturality of `E`: for an `R`-linear map
`u : M → N`, the endomorphisms `1 + ε E` and `1 + ε F` are intertwined by the scalar extension of
`u` to `B[ε]` exactly when `E` and `F` are intertwined by its scalar extension to `B`. -/
theorem baseChange_comp_firstOrder_iff (u : M →ₗ[R] N) (E : Module.End B (B ⊗[R] M))
    (F : Module.End B (B ⊗[R] N)) :
    u.baseChange B[ε] ∘ₗ firstOrder E = firstOrder F ∘ₗ u.baseChange B[ε] ↔
      u.baseChange B ∘ₗ E = F ∘ₗ u.baseChange B := by
  refine ⟨fun h ↦ LinearMap.ext_one_tmul fun m ↦ ?_, fun h ↦ ?_⟩
  · -- Compare the `ε`-coefficients of the two sides at `1 ⊗ m`.
    have hm := congrArg (LinearMap.rTensor N ((sndHom B B).restrictScalars R))
      (LinearMap.congr_fun h (1 ⊗ₜ m))
    simpa [firstOrder_one_tmul, ← LinearMap.rTensor_baseChange] using hm
  · have hε := baseChange_comp_mapValue (inlAlgHom R B B) u E F h
    simp only [firstOrder, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul,
      LinearMap.smul_comp, hε, Module.End.one_eq_id, LinearMap.comp_id, LinearMap.id_comp]

/-- The tensor comparison of `(1 + ε E)(1 ⊗ m)` and `(1 + ε F)(1 ⊗ n)`: since `ε² = 0`, it is
`1 ⊗ (m ⊗ n)` plus `ε` times the Leibniz expression `E (1 ⊗ m) ⊗ (1 ⊗ n) + (1 ⊗ m) ⊗ F (1 ⊗ n)`. -/
theorem distribBaseChange_symm_firstOrder_tmul_firstOrder (E : Module.End B (B ⊗[R] M))
    (F : Module.End B (B ⊗[R] N)) (m : M) (n : N) :
    (AlgebraTensorModule.distribBaseChange R B[ε] M N).symm
        (firstOrder E (1 ⊗ₜ m) ⊗ₜ firstOrder F (1 ⊗ₜ n)) =
      1 ⊗ₜ (m ⊗ₜ n) + (ε : B[ε]) • LinearMap.rTensor (M ⊗[R] N) (inlAlgHom R B B).toLinearMap
        ((AlgebraTensorModule.distribBaseChange R B M N).symm
          (E (1 ⊗ₜ m) ⊗ₜ (1 ⊗ₜ n) + (1 ⊗ₜ m) ⊗ₜ F (1 ⊗ₜ n))) := by
  have hm : (1 : B[ε]) ⊗ₜ[R] m = LinearMap.rTensor M (inlAlgHom R B B).toLinearMap (1 ⊗ₜ m) := by
    simp
  have hn : (1 : B[ε]) ⊗ₜ[R] n = LinearMap.rTensor N (inlAlgHom R B B).toLinearMap (1 ⊗ₜ n) := by
    simp
  rw [firstOrder_one_tmul, firstOrder_one_tmul, hm, hn, map_add, map_add, smul_add,
    ← AlgHom.distribBaseChange_symm_rTensor_tmul, ← AlgHom.distribBaseChange_symm_rTensor_tmul,
    ← hm, ← hn]
  simp only [tmul_add, add_tmul, ← smul_tmul', tmul_smul, map_add, map_smul, smul_add, smul_smul,
    DualNumber.eps_mul_eps, zero_smul, add_zero, AlgebraTensorModule.distribBaseChange_symm_tmul,
    mul_one]
  abel

/-- Compatibility of the endomorphisms `1 + ε E`, `1 + ε F` and `1 + ε G` with the tensor
comparison `(B[ε] ⊗ M) ⊗ (B[ε] ⊗ N) ≃ B[ε] ⊗ (M ⊗ N)` is the Leibniz rule
`G = E ⊗ 1 + 1 ⊗ F` for the comparison `(B ⊗ M) ⊗ (B ⊗ N) ≃ B ⊗ (M ⊗ N)`. -/
theorem distribBaseChange_comp_firstOrder_iff (E : Module.End B (B ⊗[R] M))
    (F : Module.End B (B ⊗[R] N)) (G : Module.End B (B ⊗[R] (M ⊗[R] N))) :
    (AlgebraTensorModule.distribBaseChange R B[ε] M N).symm.toLinearMap ∘ₗ
        TensorProduct.map (firstOrder E) (firstOrder F) =
      firstOrder G ∘ₗ (AlgebraTensorModule.distribBaseChange R B[ε] M N).symm.toLinearMap ↔
    (AlgebraTensorModule.distribBaseChange R B M N).symm.toLinearMap ∘ₗ
        (E.rTensor (B ⊗[R] N) + F.lTensor (B ⊗[R] M)) =
      G ∘ₗ (AlgebraTensorModule.distribBaseChange R B M N).symm.toLinearMap := by
  have key (m : M) (n : N) :
      (AlgebraTensorModule.distribBaseChange R B[ε] M N).symm
          (firstOrder E (1 ⊗ₜ m) ⊗ₜ firstOrder F (1 ⊗ₜ n)) =
        firstOrder G (1 ⊗ₜ (m ⊗ₜ n)) ↔
      (AlgebraTensorModule.distribBaseChange R B M N).symm (E (1 ⊗ₜ m) ⊗ₜ (1 ⊗ₜ n)) +
          (AlgebraTensorModule.distribBaseChange R B M N).symm ((1 ⊗ₜ m) ⊗ₜ F (1 ⊗ₜ n)) =
        G (1 ⊗ₜ (m ⊗ₜ n)) := by
    rw [distribBaseChange_symm_firstOrder_tmul_firstOrder, firstOrder_one_tmul, map_add]
    -- The `ε`-coefficients of the two sides are the two sides of the Leibniz rule.
    exact ⟨fun h ↦ by simpa using congrArg (LinearMap.rTensor (M ⊗[R] N)
      ((sndHom B B).restrictScalars R)) h, fun h ↦ by rw [h]⟩
  -- Both sides of each equation are determined by their values on `(1 ⊗ m) ⊗ (1 ⊗ n)`.
  refine ⟨fun h ↦ TensorProduct.ext (LinearMap.ext_one_tmul₂ fun m n ↦ ?_),
    fun h ↦ TensorProduct.ext (LinearMap.ext_one_tmul₂ fun m n ↦ ?_)⟩
  · simpa using (key m n).1 (by simpa using LinearMap.congr_fun h ((1 ⊗ₜ m) ⊗ₜ (1 ⊗ₜ n)))
  · simpa using (key m n).2 (by simpa using LinearMap.congr_fun h ((1 ⊗ₜ m) ⊗ₜ (1 ⊗ₜ n)))

end CommSemiring

section CommRing

variable [CommRing B] [Algebra R B]

/-- The automorphisms `1 + ε E` of `B[ε] ⊗[R] M`, as a homomorphism from the additive group of
endomorphisms of `B ⊗[R] M`; the inverse of `1 + ε E` is `1 - ε E`. -/
noncomputable def firstOrderGL :
    Multiplicative (Module.End B (B ⊗[R] M)) →* LinearMap.GeneralLinearGroup B[ε] (B[ε] ⊗[R] M)
    where
  toFun E :=
    { val := firstOrder E.toAdd
      inv := firstOrder (-E.toAdd)
      val_inv := by
        rw [← firstOrder_add]
        exact (congrArg firstOrder (add_neg_cancel E.toAdd)).trans firstOrder_zero
      inv_val := by
        rw [← firstOrder_add]
        exact (congrArg firstOrder (neg_add_cancel E.toAdd)).trans firstOrder_zero }
  map_one' := Units.ext firstOrder_zero
  map_mul' E F := Units.ext (firstOrder_add E.toAdd F.toAdd)

/-- The underlying endomorphism of `firstOrderGL E` is `1 + ε E`. -/
@[simp]
theorem coe_firstOrderGL (E : Multiplicative (Module.End B (B ⊗[R] M))) :
    (firstOrderGL E : Module.End B[ε] (B[ε] ⊗[R] M)) = firstOrder E.toAdd :=
  (rfl)

end CommRing

end Module.End
