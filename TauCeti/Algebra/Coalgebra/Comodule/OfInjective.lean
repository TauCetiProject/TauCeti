/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Inheriting a comodule through an injective map

A linear coaction inherits the comodule laws from an ambient comodule if its inclusion
intertwines coactions and remains injective after tensoring with the double coalgebra.
This permits restriction to split homogeneous pieces without assuming the coalgebra flat.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable {R C M N : Type*} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M]
  [AddCommMonoid N] [Module R N]

/-- Inherit the comodule laws from an equivariant inclusion. Injectivity after tensoring
with `C ⊗ C` suffices for coassociativity; injectivity of the inclusion suffices for the
counit law. In particular, a split inclusion requires no flatness hypothesis on `C`. -/
@[implicit_reducible]
def ofInjective (ρ : N →ₗ[R] N ⊗[R] C) (i : N →ₗ[R] M)
    (hi : Function.Injective i) (hiCC : Function.Injective (i.rTensor (C ⊗[R] C)))
    (hρ : i.rTensor C ∘ₗ ρ = coact (R := R) (C := C) ∘ₗ i) : Comodule R C N where
  coact := ρ
  coassoc := by
    ext n
    apply hiCC
    have hρn (n : N) : i.rTensor C (ρ n) = coact (R := R) (C := C) (i n) :=
      LinearMap.congr_fun hρ n
    have hmap (z : N ⊗[R] C) :
        (i.rTensor C).rTensor C (ρ.rTensor C z) =
          (coact (R := R) (C := C) (M := M)).rTensor C (i.rTensor C z) := by
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hρ,
        LinearMap.rTensor_comp, LinearMap.comp_apply]
    have hcomul (z : N ⊗[R] C) :
        i.rTensor (C ⊗[R] C) (Coalgebra.comul.lTensor N z) =
          Coalgebra.comul.lTensor M (i.rTensor C z) := by
      simp only [LinearMap.rTensor_def, LinearMap.lTensor_def, TensorProduct.map_map,
        LinearMap.comp_id, LinearMap.id_comp]
    have hassoc (z : (N ⊗[R] C) ⊗[R] C) :
        i.rTensor (C ⊗[R] C) (TensorProduct.assoc R N C C z) =
          TensorProduct.assoc R M C C ((i.rTensor C).rTensor C z) := by
      simpa only [LinearMap.rTensor_def, TensorProduct.map_id] using
        TensorProduct.map_map_assoc i (LinearMap.id : C →ₗ[R] C)
          (LinearMap.id : C →ₗ[R] C) z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hassoc, hmap, hρn, coassoc_apply, hcomul, hρn]
  lTensor_counit_comp_coact := by
    ext n
    -- The right unitor identifies the counit law with an equality in `N`.
    apply (TensorProduct.rid R N).injective
    apply hi
    have hn := LinearMap.congr_fun hρ n
    have hc := congrArg (fun z ↦ TensorProduct.rid R M
      (Coalgebra.counit.lTensor M z)) hn
    have hnatural (z : N ⊗[R] C) :
        TensorProduct.rid R M (Coalgebra.counit.lTensor M (i.rTensor C z)) =
          i (TensorProduct.rid R N (Coalgebra.counit.lTensor N z)) := by
      induction z using TensorProduct.inductionOn with
      | tmul n c => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    simpa only [LinearMap.comp_apply, hnatural, lTensor_counit_coact,
      TensorProduct.rid_tmul, one_smul, LinearMap.flip_apply, TensorProduct.mk_apply] using hc

/-- The coaction inherited through an inclusion is the specified linear coaction. -/
@[simp]
theorem ofInjective_coact (ρ : N →ₗ[R] N ⊗[R] C) (i : N →ₗ[R] M)
    (hi : Function.Injective i) (hiCC : Function.Injective (i.rTensor (C ⊗[R] C)))
    (hρ : i.rTensor C ∘ₗ ρ = coact (R := R) (C := C) ∘ₗ i) :
    letI := ofInjective ρ i hi hiCC hρ
    coact (R := R) (C := C) (M := N) = ρ :=
  (rfl)

/-- Let `T` be a family of comodule endomorphisms of a comodule `M` over a projective coalgebra
`C`, and let `i : N → M` be a linear map whose range contains every common fixed point of `T`. The
coaction sends each common fixed point of `T` into the range of `N ⊗[R] C → M ⊗[R] C`. -/
theorem coact_mem_range_rTensor_of_forall_apply_eq {R C M N : Type*} [CommRing R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Projective R C] [AddCommGroup M]
    [Module R M] [Comodule R C M] [AddCommMonoid N] [Module R N] {ι : Type*}
    (T : ι → Comodule.Hom R C M M) (i : N →ₗ[R] M)
    (hi : ∀ m, (∀ j, T j m = m) → m ∈ LinearMap.range i) {m : M} (hm : ∀ j, T j m = m) :
    coact (R := R) (C := C) m ∈ LinearMap.range (i.rTensor C) := by
  -- Subtraction in `C` is used only in the proof.
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup R
  have h := (TensorProduct.forall_lTensor_eq_zero_iff_mem_range (M := C)
    (fun j ↦ (T j).toLinearMap - LinearMap.id)
    (TensorProduct.comm R M C (coact (R := R) (C := C) m))).mp fun j ↦ by
      rw [LinearMap.lTensor_sub, LinearMap.sub_apply, ← LinearMap.comm_comp_rTensor_comp_comm_eq]
      simp [Comodule.Hom.map_coact_apply, LinearMap.rTensor_def, hm]
  obtain ⟨y, hy⟩ := h
  rw [← (TensorProduct.comm R M C).symm_apply_apply (coact (R := R) (C := C) m), ← hy]
  clear hy
  induction y with
  | add y z hy hz => simpa only [map_add] using add_mem hy hz
  | tmul c x =>
    obtain ⟨n, hn⟩ := hi x fun j ↦ by
      simpa [sub_eq_zero] using (Submodule.mem_iInf _).mp x.property j
    exact ⟨n ⊗ₜ c, by simpa using congrArg (· ⊗ₜ[R] c) hn⟩

end TauCeti.Comodule
