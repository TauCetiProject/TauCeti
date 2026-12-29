/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import TauCeti.LinearAlgebra.PiTensorProduct.Fin
public import TauCeti.LinearAlgebra.PiTensorProduct.Map
public import TauCeti.LinearAlgebra.PiTensorProduct.TensorProduct
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Basic operations on tensor powers

Mathlib's `TensorPower.mulEquiv` identifies `⨂[R]^k M ⊗[R] ⨂[R]^m M` with `⨂[R]^(k + m) M`.  This
file records the inverse operation: `TensorPower.splitAt` cuts a tensor power of length `n` after
its first `k` factors, landing in `⨂[R]^k M ⊗[R] ⨂[R]^(n - k) M`, together with its value on pure
tensors, the fact that it is injective, and the unit and associativity laws of the inverse of
`TensorPower.mulEquiv`. It also identifies the first tensor power with the underlying module,
identifies `⨂[R]^n M ⊗[R] M` with `⨂[R]^(n + 1) M` by appending one factor via
`PiTensorProduct.finSnocEquiv`, describes tensor-power maps in degrees `0` and `1`, and shows that
`TensorPower.mulEquiv` is natural with respect to tensor-power maps.

## Main definitions

* `TensorPower.splitAt`: split a tensor power at a specified position.
* `TauCeti.TensorPower.oneEquiv`: identify the first tensor power with the underlying module.
* `TauCeti.TensorPower.succEquiv`: append one factor to a tensor power.

## Main results

* `TauCeti.TensorPower.mulEquiv_comp_map`: `TensorPower.mulEquiv` intertwines tensor-power maps
  with the tensor-power map of the appended family.
* `TensorPower.apply_mulEquiv_eq_mul`: a linear map with values in an algebra which is
  multiplicative on concatenations of pure tensors is multiplicative on concatenations of tensors.
* `TauCeti.TensorPower.assoc_trans_lTensor_mulEquiv_comp_rTensor`: the identification
  `(P ⊗ ⨂^k M) ⊗ ⨂^m M ≅ P ⊗ ⨂^(k + m) M` carries `(f ⊗ 1) ⊗ 1` to `f ⊗ 1`.
* `TauCeti.TensorPower.lTensor_isEmptyEquiv_trans_rid_comp_rTensor`: the identification
  `P ⊗ ⨂^0 M ≅ P` carries `f ⊗ 1` to `f`.
* `TensorPower.algebraMap₀_symm_map`, `TensorPower.oneEquiv_map`: a tensor-power map along
  `σ : R →+* S` is `σ` in degree `0` and its unique factor in degree `1`, under the
  identifications of `⨂[R]^0 M` with `R` and of `⨂[R]^1 M` with `M`.
* `TensorPower.lid_map_algebraMap₀_symm`, `TensorPower.rid_map_algebraMap₀_symm`: an empty
  block on either side is absorbed by the scalar identification of `⨂[R]^0 M`.
* `TensorPower.mulEquiv_symm_assoc`: cutting a tensor power into three blocks does not depend on
  the order of the two cuts.

-/

public section

open scoped TensorProduct

universe uR uM

variable (R : Type uR) (M : Type uM) [CommSemiring R] [AddCommMonoid M] [Module R M]

namespace TauCeti.TensorPower

/-- A tensor word of length one is a single letter. -/
noncomputable def oneEquiv : TensorPower R 1 M ≃ₗ[R] M :=
  PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 ↦ M) 0

/-- The length-one tensor-power equivalence evaluates a pure tensor at its unique index. -/
@[simp]
theorem oneEquiv_tprod (f : Fin 1 → M) :
    oneEquiv R M (PiTensorProduct.tprod R f) = f 0 :=
  PiTensorProduct.subsingletonEquiv_apply_tprod 0 f

/-- The inverse length-one tensor-power equivalence sends a letter to the corresponding pure
tensor. -/
@[simp]
theorem oneEquiv_symm_apply (a : M) :
    (oneEquiv R M).symm a = PiTensorProduct.tprod R (fun _ ↦ a) :=
  PiTensorProduct.subsingletonEquiv_symm_apply' 0 a

/-- Appending one factor to a tensor power: `⨂[R]^n M ⊗[R] M ≃ ⨂[R]^(n + 1) M`. -/
noncomputable def succEquiv (n : ℕ) : TensorPower R n M ⊗[R] M ≃ₗ[R] TensorPower R (n + 1) M :=
  PiTensorProduct.finSnocEquiv R (fun _ : Fin (n + 1) ↦ M)

/-- Appending a letter to a pure tensor word gives the pure tensor of the extended word. -/
@[simp]
theorem succEquiv_tprod_tmul (n : ℕ) (x : Fin n → M) (m : M) :
    succEquiv R M n (PiTensorProduct.tprod R x ⊗ₜ m) = PiTensorProduct.tprod R (Fin.snoc x m) :=
  PiTensorProduct.finSnocEquiv_tmul R (fun _ : Fin (n + 1) ↦ M) x m

section map

variable {R M} {N : Type*} [AddCommMonoid N] [Module R N]

/-- The inverse length-one equivalence commutes with applying a linear map to its factor. -/
theorem oneEquiv_symm_comp (f : M →ₗ[R] N) :
    (oneEquiv R N).symm.toLinearMap ∘ₗ f =
      PiTensorProduct.map (fun _ : Fin 1 ↦ f) ∘ₗ (oneEquiv R M).symm.toLinearMap := by
  ext
  simp

/-- Concatenating tensor powers intertwines the tensor product of two tensor-power maps with the
tensor-power map of the appended family of factors. -/
theorem mulEquiv_comp_map {d e : ℕ} (f : Fin d → M →ₗ[R] N) (g : Fin e → M →ₗ[R] N) :
    (TensorPower.mulEquiv (R := R) (M := N) (n := d) (m := e)).toLinearMap ∘ₗ
        TensorProduct.map (PiTensorProduct.map f) (PiTensorProduct.map g) =
      PiTensorProduct.map (Fin.append f g) ∘ₗ TensorPower.mulEquiv.toLinearMap := by
  refine TensorProduct.ext ?_
  ext x y
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply,
    LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, TensorProduct.map_tmul,
    PiTensorProduct.map_tprod, ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod]
  congr 1 with i
  refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp

/-- Concatenation commutes with applying the same linear map to every tensor factor. -/
theorem mulEquiv_comp_map_const (d e : ℕ) (f : M →ₗ[R] N) :
    (TensorPower.mulEquiv (R := R) (M := N) (n := d) (m := e)).toLinearMap ∘ₗ
        TensorProduct.map (PiTensorProduct.map (fun _ : Fin d ↦ f))
          (PiTensorProduct.map (fun _ : Fin e ↦ f)) =
      PiTensorProduct.map (fun _ : Fin (d + e) ↦ f) ∘ₗ
        TensorPower.mulEquiv.toLinearMap := by
  simpa only [Fin.append_castAdd_natAdd (f := fun _ : Fin (d + e) ↦ f)] using
    mulEquiv_comp_map (fun _ : Fin d ↦ f) (fun _ : Fin e ↦ f)

/-- Conjugating by `TensorPower.mulEquiv` turns the tensor product of two tensor-power
endomorphisms into the tensor-power endomorphism of the appended family. -/
theorem mulEquiv_conj_map {d e : ℕ} (f : Fin d → M →ₗ[R] M) (g : Fin e → M →ₗ[R] M) :
    (TensorPower.mulEquiv (R := R) (M := M) (n := d) (m := e)).conj
        (TensorProduct.map (PiTensorProduct.map f) (PiTensorProduct.map g)) =
      PiTensorProduct.map (Fin.append f g) := by
  rw [LinearEquiv.conj_apply, mulEquiv_comp_map, LinearMap.comp_assoc,
    LinearEquiv.comp_symm, LinearMap.comp_id]

/-- The identifications `(P ⊗ ⨂^k M) ⊗ ⨂^m M ≅ P ⊗ ⨂^(k + m) M`, by the associator followed by
`TensorPower.mulEquiv`, carry `(f ⊗ 1) ⊗ 1` to `f ⊗ 1` for a linear map `f : P → Q`. -/
theorem assoc_trans_lTensor_mulEquiv_comp_rTensor (k m : ℕ) {P Q : Type*} [AddCommMonoid P]
    [Module R P] [AddCommMonoid Q] [Module R Q] (f : P →ₗ[R] Q) :
    ((TensorProduct.assoc R Q _ _).trans (TensorPower.mulEquiv.lTensor Q)).toLinearMap ∘ₗ
        (f.rTensor (⨂[R]^k M)).rTensor (⨂[R]^m M) =
      f.rTensor (⨂[R]^(k + m) M) ∘ₗ
        ((TensorProduct.assoc R P _ _).trans (TensorPower.mulEquiv.lTensor P)).toLinearMap :=
  TensorProduct.ext_threefold fun _ _ _ ↦ by simp

/-- The identifications `P ⊗ ⨂^0 M ≅ P`, by `PiTensorProduct.isEmptyEquiv` followed by the right
unitor, carry `f ⊗ 1` to `f` for a linear map `f : P → Q`. -/
theorem lTensor_isEmptyEquiv_trans_rid_comp_rTensor {P Q : Type*} [AddCommMonoid P] [Module R P]
    [AddCommMonoid Q] [Module R Q] (f : P →ₗ[R] Q) :
    (((PiTensorProduct.isEmptyEquiv (Fin 0)).lTensor Q).trans (TensorProduct.rid R Q)).toLinearMap
        ∘ₗ f.rTensor (⨂[R]^0 M) =
      f ∘ₗ (((PiTensorProduct.isEmptyEquiv (Fin 0)).lTensor P).trans
        (TensorProduct.rid R P)).toLinearMap :=
  TensorProduct.ext' fun _ _ ↦ by simp

end map

end TauCeti.TensorPower

namespace TensorPower

variable {R M} in
/-- If a linear map `H` to an algebra sends the concatenation of any two pure tensors to the product
of their values under `F` and `G`, then it does so for the concatenation of any two tensors. -/
theorem apply_mulEquiv_eq_mul {A : Type*} [Semiring A] [Algebra R A] {h k : ℕ}
    {F : ⨂[R]^h M →ₗ[R] A} {G : ⨂[R]^k M →ₗ[R] A} {H : ⨂[R]^(h + k) M →ₗ[R] A}
    (hH : ∀ x y, H (PiTensorProduct.tprod R (Fin.append x y)) =
      F (PiTensorProduct.tprod R x) * G (PiTensorProduct.tprod R y))
    (s : ⨂[R]^h M) (t : ⨂[R]^k M) : H (mulEquiv (s ⊗ₜ t)) = F s * G t := by
  have hFG : (TensorProduct.mk R _ _).compr₂ (H ∘ₗ mulEquiv.toLinearMap) =
      (LinearMap.mul R A).compl₁₂ F G := by
    ext x y
    simpa [← gMul_def, tprod_mul_tprod] using hH x y
  exact LinearMap.congr_fun₂ hFG s t

/-- Split a tensor power after its first `k` factors. -/
noncomputable def splitAt (n k : ℕ) (hk : k ≤ n) :
    TensorPower R n M →ₗ[R] TensorPower R k M ⊗[R] TensorPower R (n - k) M :=
  (mulEquiv (R := R) (M := M)).symm.toLinearMap ∘ₗ
    (cast R M (Nat.add_sub_of_le hk).symm).toLinearMap

/-- Concatenating the two blocks produced by `splitAt` recovers the original tensor, up to the
cast identifying `k + (n - k)` with `n`. -/
@[simp]
theorem mulEquiv_splitAt (n k : ℕ) (hk : k ≤ n) (x : TensorPower R n M) :
    mulEquiv (splitAt R M n k hk x) =
      cast R M (Nat.add_sub_of_le hk).symm x := by
  simp [splitAt]

/-- Splitting a tensor power at a fixed position loses no information. -/
theorem splitAt_injective (n k : ℕ) (hk : k ≤ n) :
    Function.Injective (splitAt R M n k hk) := by
  rw [splitAt, LinearMap.coe_comp]
  exact (LinearEquiv.injective _).comp (LinearEquiv.injective _)

/-- Splitting a pure tensor separates its first `k` entries from the remaining entries. -/
@[simp]
theorem splitAt_tprod (n k : ℕ) (hk : k ≤ n) (x : Fin n → M) :
    splitAt R M n k hk (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod R (fun i : Fin k ↦ x (Fin.castLE hk i)) ⊗ₜ[R]
        PiTensorProduct.tprod R (fun j : Fin (n - k) ↦ x ⟨k + j.val, by omega⟩) := by
  apply mulEquiv.injective
  rw [mulEquiv_splitAt, cast_tprod, ← gMul_def,
    tprod_mul_tprod]
  congr 1 with i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
    simp only [Function.comp_apply, Fin.append_left, Fin.append_right] <;>
    exact congrArg x (Fin.ext (by simp))

/-- Under the scalar identifications `TensorPower.algebraMap₀`, every tensor-power map in degree
`0` along `σ : R →+* S` is `σ`; for linear maps it is the identity of `R`. -/
@[simp]
theorem algebraMap₀_symm_map {S : Type*} [CommSemiring S] {σ : R →+* S} {N : Type*}
    [AddCommMonoid N] [Module S N] (f : Fin 0 → M →ₛₗ[σ] N) (x : TensorPower R 0 M) :
    algebraMap₀.symm (PiTensorProduct.map f x) = σ (algebraMap₀.symm x) := by
  simp [algebraMap₀]

variable {R M} in
/-- Under the length-one identifications `TauCeti.TensorPower.oneEquiv`, a tensor-power map in
degree `1` is its unique factor. -/
@[simp]
theorem oneEquiv_map {S : Type*} [CommSemiring S] {σ : R →+* S} {P : Type*} [AddCommMonoid P]
    [Module S P] (f : Fin 1 → M →ₛₗ[σ] P) (x : TensorPower R 1 M) :
    TauCeti.TensorPower.oneEquiv S P (PiTensorProduct.map f x) =
      f 0 (TauCeti.TensorPower.oneEquiv R M x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r v => simp [Fin.fin_one_eq_zero]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Regrouping in degree one commutes with identifying each tensor power with its
coefficient module. -/
@[simp]
theorem map_oneEquiv_tensorDistribEquiv {A B : Type*} [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] (z : ⨂[R]^1 (A ⊗[R] B)) :
    TensorProduct.map (TauCeti.TensorPower.oneEquiv R A).toLinearMap
        (TauCeti.TensorPower.oneEquiv R B).toLinearMap
        (PiTensorProduct.tensorDistribEquiv R (fun _ : Fin 1 ↦ A) (fun _ ↦ B) z) =
      TauCeti.TensorPower.oneEquiv R (A ⊗[R] B) z := by
  refine LinearMap.congr_fun (g := (TauCeti.TensorPower.oneEquiv R (A ⊗[R] B)).toLinearMap)
    (f := TensorProduct.map (TauCeti.TensorPower.oneEquiv R A).toLinearMap
      (TauCeti.TensorPower.oneEquiv R B).toLinearMap ∘ₗ
      (PiTensorProduct.tensorDistribEquiv R (fun _ : Fin 1 ↦ A) (fun _ ↦ B)).toLinearMap) ?_ z
  apply PiTensorProduct.ext_tprod_tmul
  intro m n
  simp

/-- Identifying the empty left tensor block with scalars agrees with concatenation. -/
theorem lid_map_algebraMap₀_symm (n : ℕ) (z : TensorPower R 0 M ⊗[R] TensorPower R n M) :
    TensorProduct.lid R (TensorPower R n M)
      (TensorProduct.map (algebraMap₀ (R := R) (M := M)).symm.toLinearMap
        LinearMap.id z) =
      cast R M (Nat.zero_add n) (mulEquiv z) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    obtain ⟨a, rfl⟩ := (algebraMap₀ (R := R) (M := M)).surjective a
    simpa only [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, LinearMap.id_apply, TensorProduct.lid_tmul,
      ← gMul_def] using (algebraMap₀_mul a b).symm

/-- Identifying the empty right tensor block with scalars agrees with concatenation. -/
theorem rid_map_algebraMap₀_symm (n : ℕ) (z : TensorPower R n M ⊗[R] TensorPower R 0 M) :
    TensorProduct.rid R (TensorPower R n M)
      (TensorProduct.map LinearMap.id
        (algebraMap₀ (R := R) (M := M)).symm.toLinearMap z) =
      cast R M (Nat.add_zero n) (mulEquiv z) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    obtain ⟨b, rfl⟩ := (algebraMap₀ (R := R) (M := M)).surjective b
    simpa only [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, LinearMap.id_apply, TensorProduct.rid_tmul,
      ← gMul_def] using (mul_algebraMap₀ b a).symm

/-- Splitting a tensor power into three consecutive blocks is independent of the order of
the two cuts, after applying the tensor associator. -/
theorem mulEquiv_symm_assoc (p q r : ℕ) (x : TensorPower R (p + q + r) M) :
    (TensorProduct.assoc R _ _ _)
      (TensorProduct.map (mulEquiv (R := R) (M := M)).symm.toLinearMap
        LinearMap.id ((mulEquiv (R := R) (M := M)).symm x)) =
      TensorProduct.map LinearMap.id
        (mulEquiv (R := R) (M := M)).symm.toLinearMap
        ((mulEquiv (R := R) (M := M)).symm
          (cast R M (Nat.add_assoc p q r) x)) := by
  obtain ⟨x, rfl⟩ := (mulEquiv (R := R) (M := M)
    (n := p + q) (m := r)).surjective x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a c =>
    obtain ⟨a, rfl⟩ := (mulEquiv (R := R) (M := M)
      (n := p) (m := q)).surjective a
    induction a using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
    | tmul a b =>
      simp only [LinearEquiv.symm_apply_apply, TensorProduct.map_tmul,
        LinearEquiv.coe_toLinearMap, LinearMap.id_apply, TensorProduct.assoc_tmul]
      rw [← gMul_def, ← gMul_def, mul_assoc]
      simp only [gMul_def, LinearEquiv.symm_apply_apply,
        TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap]

end TensorPower
