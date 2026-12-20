/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Module.CharacterModule
import all TauCeti.Algebra.Module.CharacterModule.MulOpposite

/-!
# Reduction and torsion of additive character modules

Write `M⁺ = Hom(M, ℚ/ℤ)`. Pullback along reduction identifies `(M/IM)⁺` with `M⁺[I]`.
In the other direction, restriction to `M[I]` identifies `M⁺/IM⁺` with `M[I]⁺` when
`I` is finitely generated. These are the two finite-level comparisons used in passing
between adic modules and discrete modules killed elementwise by powers of an ideal.

The scalar action on characters is by precomposition. We use the exactness of this
contravariant functor from `CharacterModule.exact_opDual` on the underlying additive maps.
-/

public section

open Submodule

namespace CharacterModule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A character is killed by an ideal exactly when it vanishes on the ideal multiple. -/
theorem mem_torsionBySet_iff_forall (χ : CharacterModule M) (I : Ideal R) :
    χ ∈ torsionBySet R (CharacterModule M) I ↔
      ∀ x ∈ (I • ⊤ : Submodule R M), χ x = 0 := by
  rw [mem_torsionBySet_iff]
  constructor
  · intro h x hx
    refine smul_induction_on hx (fun a ha y _ ↦ ?_) (fun y z hy hz ↦ ?_)
    · exact DFunLike.congr_fun (h ⟨a, ha⟩) y
    · rw [map_add, hy, hz, zero_add]
  · intro h a
    exact DFunLike.ext _ _ fun x ↦ h (a.val • x) (smul_mem_smul a.property mem_top)

/-- Pullback from the quotient has image exactly the characters killed by the ideal. -/
theorem range_dual_mkQ_smul_top (I : Ideal R) :
    LinearMap.range (dual (I • ⊤ : Submodule R M).mkQ) =
      torsionBySet R (CharacterModule M) I := by
  ext χ
  rw [mem_torsionBySet_iff_forall]
  have h := exact_opDual (LinearMap.exact_subtype_mkQ (I • ⊤ : Submodule R M))
  constructor
  · intro hχ x hx
    exact DFunLike.congr_fun ((h χ).mpr hχ) ⟨x, hx⟩
  · intro hχ
    exact (h χ).mp (DFunLike.ext _ _ fun x : ↥(I • ⊤ : Submodule R M) ↦ hχ x x.property)

variable (M) in
/-- Characters of the reduction, identified by pullback with the torsion in the dual. -/
noncomputable def quotientSMulTopEquiv (I : Ideal R) :
    CharacterModule (M ⧸ (I • ⊤ : Submodule R M)) ≃ₗ[R]
      torsionBySet R (CharacterModule M) I :=
  (LinearEquiv.ofInjective _ (dual_injective_of_surjective _ (mkQ_surjective _))).trans
    (LinearEquiv.ofEq _ _ (range_dual_mkQ_smul_top I))

/-- The character corresponding to a character on the reduction evaluates by reduction. -/
@[simp]
theorem quotientSMulTopEquiv_apply (I : Ideal R)
    (χ : CharacterModule (M ⧸ (I • ⊤ : Submodule R M))) (x : M) :
    (quotientSMulTopEquiv M I χ).val x = χ (Submodule.Quotient.mk x) :=
  (rfl)

/-- Evaluate the descended character on a representative. -/
@[simp]
theorem quotientSMulTopEquiv_symm_apply_mk (I : Ideal R)
    (χ : torsionBySet R (CharacterModule M) I) (x : M) :
    (quotientSMulTopEquiv M I).symm χ (Submodule.Quotient.mk x) = χ.val x := by
  rw [← quotientSMulTopEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The kernel of restriction to `M[I]` consists of sums of ideal multiples of characters.
Finite generation lets us realize `M[I]` as the kernel of a map to a *finite* product. -/
theorem ker_dual_torsionBySet_subtype {I : Ideal R} (hI : I.FG) :
    LinearMap.ker (dual (torsionBySet R M I).subtype) =
      I • (⊤ : Submodule R (CharacterModule M)) := by
  refine le_antisymm ?_ (smul_le.mpr ?_)
  · obtain ⟨n, a, ha⟩ := fg_iff_exists_fin_generating_family.mp hI
    let f : M →ₗ[R] (Fin n → M) := LinearMap.pi fun i ↦ a i • LinearMap.id
    have hf : Function.Exact (torsionBySet R M I).subtype f := by
      rw [LinearMap.exact_iff, range_subtype, ← ha, ← torsionBySet_eq_torsionBySet_span]
      ext x
      simp [f, funext_iff, mem_torsionBySet_iff]
    intro χ hχ
    -- opDual and dual have the same underlying function over a commutative ring.
    obtain ⟨ψ, rfl⟩ := (exact_opDual hf χ).mp hχ
    let η (i : Fin n) := dual (LinearMap.single R (fun _ : Fin n ↦ M) i) ψ
    have he : opDual f ψ = ∑ i, a i • η i := by
      ext x
      rw [opDual_apply, ← Finset.univ_sum_single (f x), map_sum, sum_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [he]
    exact sum_mem fun i _ ↦ smul_mem_smul (ha ▸ subset_span (Set.mem_range_self i)) mem_top
  · intro a ha χ _
    ext x
    have hx := (mem_torsionBySet_iff _ _).mp x.property ⟨a, ha⟩
    exact (congrArg χ hx).trans (map_zero χ)

variable (M) in
/-- Restricting characters to ideal torsion induces an isomorphism from the reduction
of the character module when the ideal is finitely generated. -/
noncomputable def torsionBySetDualEquiv {I : Ideal R} (hI : I.FG) :
    (CharacterModule M ⧸ (I • ⊤ : Submodule R (CharacterModule M))) ≃ₗ[R]
      CharacterModule (torsionBySet R M I) :=
  (Submodule.quotEquivOfEq _ _ (ker_dual_torsionBySet_subtype hI).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (dual_surjective_of_injective _ (injective_subtype _)))

/-- Restriction of a character representative to an ideal-torsion element. -/
@[simp]
theorem torsionBySetDualEquiv_apply_mk {I : Ideal R} (hI : I.FG)
    (χ : CharacterModule M) (x : torsionBySet R M I) :
    torsionBySetDualEquiv M hI (Submodule.Quotient.mk χ) x = χ x :=
  (rfl)

end CharacterModule
