/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.KisinModule.Basic

/-!
# Kisin modules in terms of the linearized Frobenius

Let `S` be a commutative ring with an endomorphism `σ` and let `E ∈ S`. A Kisin module
(`TauCeti.KisinModule σ E`) is defined through its semilinear Frobenius `φ`. Here the same data are
described through the linearized Frobenius `F = 1 ⊗ φ : S ⊗_{σ,S} M → M`.

* A finite free module `M` with a linear map `F : S ⊗_{σ,S} M → M` such that
  `E ^ h • M ⊆ range F` for some `h` is the same as a Kisin module
  (`TauCeti.KisinModule.ofLinearization`).
* When `E` is a non-zero-divisor, `M` has `E`-height at most `h` exactly when `F` is injective
  and `E ^ h • M ⊆ range F` (`TauCeti.KisinModule.hasHeightLE_iff_injective_and_smul_mem_range`).
  For `h = 1` this is the shape of the definition of a minuscule Breuil–Kisin–Fargues module.
* A linear map commutes with the semilinear Frobenii exactly when it commutes with the linearized
  ones (`TauCeti.KisinModule.forall_hom_frobenius_iff`).
* The linearized Frobenius becomes bijective after any extension of scalars `S → L` that makes
  `E` a unit (`TauCeti.KisinModule.bijective_baseChange_linearization`), for instance `S[1/E]`.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral p-adic Hodge theory*, arXiv:1602.03148v3,
  Definition 4.22.
* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), §2.1.3.
-/

public section

noncomputable section

open CategoryTheory
open scoped ChangeOfRings TensorProduct nonZeroDivisors

universe u

namespace TauCeti.KisinModule

variable {S : Type u} [CommRing S] {σ : S →+* S} {E : S}

/-- The Kisin module of a finite free module `M` with a linear map `F : S ⊗_{σ,S} M → M` whose
cokernel is killed by a power of `E`. Its Frobenius is `m ↦ F (1 ⊗ m)`. -/
-- Exposed so that the carrier is `M` in the statements below.
@[expose] def ofLinearization (M : ModuleCat.{u} S) [Module.Free S M] [Module.Finite S M]
    (F : (ModuleCat.extendScalars σ).obj M ⟶ M)
    (hF : ∃ h, ∀ m : M, E ^ h • m ∈ LinearMap.range F.hom) : KisinModule σ E where
  toModuleCat := M
  frobenius := ModuleCat.extendScalarsHomEquivSemilinearMap σ M M F
  exists_hasHeightLE := hF.imp fun h hh ↦ LinearMap.hasHeightLE_iff.mpr fun m ↦ by
    rw [← ModuleCat.range_extendScalarsHomEquivSemilinearMap_symm, Equiv.symm_apply_apply]
    exact hh m

@[simp]
theorem toModuleCat_ofLinearization (M : ModuleCat.{u} S) [Module.Free S M] [Module.Finite S M]
    (F : (ModuleCat.extendScalars σ).obj M ⟶ M)
    (hF : ∃ h, ∀ m : M, E ^ h • m ∈ LinearMap.range F.hom) :
    (ofLinearization M F hF).toModuleCat = M := (rfl)

/-- The linearized Frobenius of `ofLinearization M F hF` is `F`. -/
@[simp]
theorem linearization_ofLinearization (M : ModuleCat.{u} S) [Module.Free S M] [Module.Finite S M]
    (F : (ModuleCat.extendScalars σ).obj M ⟶ M)
    (hF : ∃ h, ∀ m : M, E ^ h • m ∈ LinearMap.range F.hom) :
    (ofLinearization M F hF).linearization = F :=
  (ofLinearization M F hF).linearization_eq.trans <|
    (ModuleCat.extendScalarsHomEquivSemilinearMap σ M M).symm_apply_apply F

/-- A Kisin module is recovered from its linearized Frobenius. -/
@[simp]
theorem ofLinearization_linearization (M : KisinModule σ E)
    (hF : ∃ h, ∀ m : M, E ^ h • m ∈ LinearMap.range M.linearization.hom) :
    ofLinearization M.toModuleCat M.linearization hF = M := by
  have h : ModuleCat.extendScalarsHomEquivSemilinearMap σ _ _ M.linearization = M.frobenius :=
    (congrArg _ M.linearization_eq).trans (Equiv.apply_symm_apply _ M.frobenius)
  cases M
  simp only [ofLinearization, h]

/-- For a non-zero-divisor `E`, a Kisin module has `E`-height at most `h` exactly when its
linearized Frobenius `F` is injective and `E ^ h • M ⊆ range F`. -/
theorem hasHeightLE_iff_injective_and_smul_mem_range (M : KisinModule σ E) (hE : E ∈ S⁰) {h : ℕ} :
    M.frobenius.HasHeightLE E h ↔ Function.Injective M.linearization.hom ∧
      ∀ m : M, E ^ h • m ∈ LinearMap.range M.linearization.hom := by
  rw [hasHeightLE_iff_smul_mem_range_linearization]
  exact ⟨fun H ↦ ⟨M.linearization_injective hE, H⟩, And.right⟩

/-- A Kisin module has `E`-height at most `h` exactly when `E ^ h` kills the cokernel of its
linearized Frobenius. -/
theorem hasHeightLE_iff_smul_quotient_eq_zero (M : KisinModule σ E) {h : ℕ} :
    M.frobenius.HasHeightLE E h ↔
      ∀ x : M ⧸ LinearMap.range M.linearization.hom, E ^ h • x = 0 := by
  rw [hasHeightLE_iff_smul_mem_range_linearization, (Submodule.mkQ_surjective _).forall]
  simp [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]

/-- A linear map between Kisin modules commutes with the Frobenii exactly when it commutes with
the linearized Frobenii. -/
theorem forall_hom_frobenius_iff {M N : KisinModule σ E} (f : M.toModuleCat ⟶ N.toModuleCat) :
    (∀ m : M, f.hom (M.frobenius m) = N.frobenius (f.hom m)) ↔
      (ModuleCat.extendScalars σ).map f ≫ N.linearization = M.linearization ≫ f := by
  rw [linearization_eq, linearization_eq,
    ModuleCat.extendScalars_map_comp_extendScalarsHomEquivSemilinearMap_symm_eq_iff]

/-- The linearized Frobenius of a Kisin module becomes bijective after extension of scalars to
an algebra `L` in which `E` is a unit, such as `S[1/E]`. -/
theorem bijective_baseChange_linearization {L : Type*} [CommRing L] [Algebra S L]
    (hE : IsUnit (algebraMap S L E)) (M : KisinModule σ E) :
    Function.Bijective (M.linearization.hom.baseChange L) := by
  obtain ⟨h, hM⟩ := M.exists_hasHeightLE
  rw [hasHeightLE_iff_smul_mem_range_linearization] at hM
  have hsurj : Function.Surjective (M.linearization.hom.baseChange L) := by
    intro y
    induction y with
    | add y z hy hz =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨b, rfl⟩ := hz
      exact ⟨a + b, map_add _ a b⟩
    | tmul l m =>
      obtain ⟨x, hx⟩ := hM m
      obtain ⟨c, hc⟩ := (hE.pow h).exists_left_inv
      refine ⟨(l * c) ⊗ₜ x, ?_⟩
      rw [LinearMap.baseChange_tmul, hx, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_left_comm,
        map_pow, mul_comm _ c, hc, mul_one]
  -- Source and target are free over `L` of the same finite rank.
  let b := Module.Free.chooseBasis S M
  let e := ((ModuleCat.ExtendScalars.basis σ b).baseChange L).equiv (b.baseChange L)
    (Equiv.refl _)
  have : Module.Finite L (L ⊗[S] M) := inferInstance
  exact OrzechProperty.bijective_of_surjective_of_injective e.toLinearMap _ e.injective hsurj

end TauCeti.KisinModule
