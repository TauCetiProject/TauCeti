/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.SModEq.Basic
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.Algebra.Module.CharacterModule
import TauCeti.Algebra.Module.CharacterModule.MulOpposite

/-!
# Reduction and torsion of additive character modules

Write `M⁺ = Hom(M, ℚ/ℤ)`. Pullback along reduction identifies `(M/IM)⁺` with `M⁺[I]`.
In the other direction, restriction to `M[I]` identifies `M⁺/IM⁺` with `M[I]⁺` when
`I` is finitely generated. These are the two finite-level comparisons used in passing
between adic modules and discrete modules killed elementwise by powers of an ideal.

For a single scalar `r`, characters with the same class in `M⁺/rM⁺` agree on every element of `M`
killed by `r` (`CharacterModule.apply_eq_of_mk_eq`).

The scalar action on characters is by precomposition. We use the exactness of this
contravariant functor over commutative rings via `CharacterModule.exact_dual`.

## Provenance

`CharacterModule.apply_eq_of_mk_eq` is adapted from `New.RelationSetting.apply_eq_of_mkQ_eq` in
`grh/src/Lib/ClassField/GreenbergWiles/RelationsModL.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Submodule CharacterModule TauCeti.CharacterModule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A character is killed by an ideal exactly when it vanishes on the ideal multiple. -/
theorem CharacterModule.mem_torsionBySet_iff_forall (χ : CharacterModule M) (I : Ideal R) :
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
theorem Ideal.range_dual_mkQ_smul_top (I : Ideal R) :
    LinearMap.range (dual (I • ⊤ : Submodule R M).mkQ) =
      torsionBySet R (CharacterModule M) I := by
  ext χ
  rw [mem_torsionBySet_iff_forall]
  have h := exact_dual (LinearMap.exact_subtype_mkQ (I • ⊤ : Submodule R M))
  constructor
  · intro hχ x hx
    exact DFunLike.congr_fun ((h χ).mpr hχ) ⟨x, hx⟩
  · intro hχ
    exact (h χ).mp (DFunLike.ext _ _ fun x : ↥(I • ⊤ : Submodule R M) ↦ hχ x x.property)

variable (M) in
/-- Characters of the reduction, identified by pullback with the torsion in the dual. -/
noncomputable def TauCeti.CharacterModule.quotientSMulTopDualEquiv (I : Ideal R) :
    CharacterModule (M ⧸ (I • ⊤ : Submodule R M)) ≃ₗ[R]
      torsionBySet R (CharacterModule M) I :=
  (LinearEquiv.ofInjective _ (dual_injective_of_surjective _ (mkQ_surjective _))).trans
    (LinearEquiv.ofEq _ _ I.range_dual_mkQ_smul_top)

/-- The character corresponding to a character on the reduction evaluates by reduction. -/
@[simp]
theorem Ideal.quotientSMulTopDualEquiv_apply (I : Ideal R)
    (χ : CharacterModule (M ⧸ (I • ⊤ : Submodule R M))) (x : M) :
    (quotientSMulTopDualEquiv M I χ).val x = χ (Submodule.Quotient.mk x) :=
  (rfl)

/-- Evaluate the descended character on a representative. -/
@[simp]
theorem Ideal.quotientSMulTopDualEquiv_symm_apply_mk (I : Ideal R)
    (χ : torsionBySet R (CharacterModule M) I) (x : M) :
    (quotientSMulTopDualEquiv M I).symm χ (Submodule.Quotient.mk x) = χ.val x := by
  rw [← I.quotientSMulTopDualEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Congruence modulo `IM` can be tested against the characters killed by `I`. -/
theorem Ideal.smodEq_iff_forall_torsionBySet (I : Ideal R) {x y : M} :
    x ≡ y [SMOD (I • ⊤ : Submodule R M)] ↔
      ∀ χ ∈ torsionBySet R (CharacterModule M) I, χ x = χ y := by
  constructor
  · intro h χ hχ
    rw [← sub_eq_zero, ← map_sub]
    exact (mem_torsionBySet_iff_forall χ I).mp hχ _ (SModEq.sub_mem.mp h)
  · intro h
    rw [SModEq.def]
    apply TauCeti.CharacterModule.eval_injective
    ext χ
    have he := h _ (quotientSMulTopDualEquiv M I χ).property
    exact (I.quotientSMulTopDualEquiv_apply χ x).symm.trans
      (he.trans (I.quotientSMulTopDualEquiv_apply χ y))

/-- The kernel of restriction to `M[I]` consists of sums of ideal multiples of characters.
Finite generation lets us realize `M[I]` as the kernel of a map to a *finite* product. -/
theorem Ideal.FG.ker_dual_torsionBySet_subtype {I : Ideal R} (hI : I.FG) :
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
    obtain ⟨ψ, rfl⟩ := (exact_dual hf χ).mp hχ
    let η (i : Fin n) := dual (LinearMap.single R (fun _ : Fin n ↦ M) i) ψ
    have he : dual f ψ = ∑ i, a i • η i := by
      ext x
      rw [coe_dual_eq_opDual, opDual_apply, ← Finset.univ_sum_single (f x), map_sum, sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [η, f, CharacterModule.smul_apply, coe_dual_eq_opDual, opDual_apply,
        LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.single_apply]
    rw [he]
    exact _root_.sum_mem fun i _ ↦
      smul_mem_smul (ha ▸ Submodule.subset_span (Set.mem_range_self i)) mem_top
  · intro a ha χ _
    ext x
    have hx := (mem_torsionBySet_iff _ _).mp x.property ⟨a, ha⟩
    exact (congrArg χ hx).trans (map_zero χ)

variable (M) in
/-- Restricting characters to ideal torsion induces an isomorphism from the reduction
of the character module when the ideal is finitely generated. -/
noncomputable def TauCeti.CharacterModule.torsionBySetDualEquiv {I : Ideal R} (hI : I.FG) :
    (CharacterModule M ⧸ (I • ⊤ : Submodule R (CharacterModule M))) ≃ₗ[R]
      CharacterModule (torsionBySet R M I) :=
  (Submodule.quotEquivOfEq _ _ hI.ker_dual_torsionBySet_subtype.symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (dual_surjective_of_injective _ (injective_subtype _)))

/-- Restriction of a character representative to an ideal-torsion element. -/
@[simp]
theorem Ideal.FG.torsionBySetDualEquiv_apply_mk {I : Ideal R} (hI : I.FG)
    (χ : CharacterModule M) (x : torsionBySet R M I) :
    torsionBySetDualEquiv M hI (Submodule.Quotient.mk χ) x = χ x :=
  (rfl)

/-- Two characters of `M` that have the same image in `QuotSMulTop r (CharacterModule M)` agree on
every element of `M` killed by `r`. -/
theorem CharacterModule.apply_eq_of_mk_eq {r : R} (χ χ' : CharacterModule M)
    (h_mk : (Submodule.Quotient.mk χ : QuotSMulTop r (CharacterModule M)) =
      Submodule.Quotient.mk χ')
    {a : M} (ha : r • a = 0) : χ a = χ' a := by
  obtain ⟨η, -, hη⟩ :=
    (mem_smul_pointwise_iff_exists _ _ _).mp ((Submodule.Quotient.eq _).mp h_mk)
  have h_val : η (r • a) = χ a - χ' a := DFunLike.congr_fun hη a
  rwa [ha, map_zero, eq_comm, sub_eq_zero] at h_val
