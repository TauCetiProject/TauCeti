/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.FractionalIdeal.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.Domain
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.NumberTheory.NumberField.FractionalIdeal
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.FractionalIdeal.Section

/-!
# Lattices with an action of a ring of integers

Let `L` be a number field. An `𝓞 L`-module `M` whose rank over `ℤ` is `[L : ℚ]` has rank one over
`𝓞 L`. Hence `ℚ ⊗ M` is one-dimensional over `L`, and if `M` is finitely generated and torsion-free,
it is isomorphic to a nonzero fractional ideal of `L`.

Let `𝓞 L` act on a complex vector space `V`. A nonzero algebraic integer acts without kernel. If the
action preserves a subgroup `Λ` of `V` of rank `[L : ℚ]`, then the orbit of any nonzero vector of
`Λ` has the same rank as `Λ`, so it spans `V` over `ℝ` as soon as `Λ` does. For this, `Λ` need not
be finitely generated.

## Main results

* `TauCeti.NumberField.exists_fractionalIdeal_linearEquiv`: a finitely generated torsion-free
  `𝓞 L`-module of rank `[L : ℚ]` over `ℤ` is isomorphic to a nonzero fractional ideal.
* `TauCeti.NumberField.exists_rational_linearEquiv`: `ℚ ⊗ M` is one-dimensional over `L`.
* `RingHom.action_injective`: an action of `𝓞 L` on a nonzero complex vector space is faithful.
* `TauCeti.NumberField.span_range_action_eq_top`: the orbit of a nonzero vector of `Λ` spans `V`
  over `ℝ`.
-/

public section

open Module NumberField
open scoped TensorProduct nonZeroDivisors

variable {L : Type*} [Field L] [NumberField L]

namespace TauCeti.NumberField

/-! ### Modules of rank `[L : ℚ]` -/

section Module

variable {M : Type*} [AddCommGroup M] [Module (𝓞 L) M]

/-- If `M` has rank `[L : ℚ]` over `ℤ`, then `L ⊗ M` is one-dimensional over `L`. -/
private theorem finrank_tensorProduct_eq_one (h : finrank ℤ M = finrank ℚ L) :
    finrank L (L ⊗[𝓞 L] M) = 1 := by
  have hM := finrank_mul_finrank_of_isFractionRing_isLocalization ℤ (𝓞 L) L M
  rw [RingOfIntegers.rank, h] at hM
  rw [IsFractionRing.finrank_right_eq (𝓞 L) L,
    IsLocalizedModule.finrank_eq (𝓞 L)⁰ (TensorProduct.mk (𝓞 L) L M 1) le_rfl]
  exact Nat.eq_of_mul_eq_mul_left finrank_pos (hM.trans (mul_one _).symm)

/-- **A finitely generated torsion-free `𝓞 L`-module of rank `[L : ℚ]` over `ℤ` is isomorphic to a
nonzero fractional ideal** of `L`. -/
theorem exists_fractionalIdeal_linearEquiv [Module.Finite (𝓞 L) M] [IsTorsionFree (𝓞 L) M]
    (h : finrank ℤ M = finrank ℚ L) :
    ∃ 𝔟 : FractionalIdeal (𝓞 L)⁰ L, 𝔟 ≠ 0 ∧ Nonempty (M ≃ₗ[𝓞 L] (𝔟 : Submodule (𝓞 L) L)) := by
  have hM : finrank L (L ⊗[𝓞 L] M) = 1 := finrank_tensorProduct_eq_one h
  have := Module.nontrivial_of_finrank_pos (hM ▸ one_pos)
  obtain ⟨t, ht⟩ := exists_ne (0 : L ⊗[𝓞 L] M)
  exact ⟨_, FractionalIdeal.ofSection_ne_zero hM ht,
    ⟨FractionalIdeal.linearEquivOfSection hM ht⟩⟩

/-- **`ℚ ⊗ M` is one-dimensional over `L`**, for an `𝓞 L`-module `M` of rank `[L : ℚ]` over `ℤ`:
there is an isomorphism `ℚ ⊗ M ≃ L` that takes the action of `a : 𝓞 L` to multiplication by `a`. -/
theorem exists_rational_linearEquiv (h : finrank ℤ M = finrank ℚ L) :
    ∃ J : ℚ ⊗[ℤ] M ≃ₗ[ℚ] L, ∀ (a : 𝓞 L) (x : M), J (1 ⊗ₜ (a • x)) = a * J (1 ⊗ₜ x) := by
  obtain ⟨e⟩ : Nonempty (L ≃ₗ[L] L ⊗[𝓞 L] M) :=
    nonempty_linearEquiv_of_finrank_eq_one (finrank_tensorProduct_eq_one h)
  -- `L` is the localization of `𝓞 L` at the nonzero integers, so `L ⊗ M` is the one of `M`.
  have hmk : IsLocalizedModule (Algebra.algebraMapSubmonoid (𝓞 L) ℤ⁰)
      (TensorProduct.mk (𝓞 L) L M 1) := inferInstance
  have hloc : IsLocalizedModule ℤ⁰ ((TensorProduct.mk (𝓞 L) L M 1).restrictScalars ℤ) :=
    .restrictScalars ℤ⁰ _
  have hbc : IsBaseChange ℚ ((TensorProduct.mk (𝓞 L) L M 1).restrictScalars ℤ) :=
    (isLocalizedModule_iff_isBaseChange ℤ⁰ ℚ _).1 hloc
  let J : ℚ ⊗[ℤ] M ≃ₗ[ℚ] L := hbc.equiv.trans (e.symm.restrictScalars ℚ)
  have hJ (x : M) : J (1 ⊗ₜ x) = e.symm (1 ⊗ₜ x) :=
    congrArg e.symm ((hbc.equiv_tmul 1 x).trans (one_smul ℚ _))
  refine ⟨J, fun a x ↦ ?_⟩
  rw [hJ, hJ, TensorProduct.tmul_smul, ← algebraMap_smul L a, map_smul, smul_eq_mul]

end Module

end TauCeti.NumberField

/-! ### Actions on complex vector spaces -/

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- An algebraic integer `a ≠ 0` acts without kernel, as it divides its norm. -/
private theorem eq_zero_of_action_eq_zero {ρ : 𝓞 L →+* Module.End ℂ V} {a : 𝓞 L} {v : V}
    (hv : v ≠ 0) (ha : ρ a v = 0) : a = 0 := by
  by_contra h0
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {a}))
  have hN : Ideal.absNorm (Ideal.span {a}) ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  have h := congrArg (fun x ↦ ρ x v) hb
  simp only [map_mul, mul_apply_eq_comp, ha, map_zero, map_natCast,
    natCast_apply_eq_smul] at h
  rw [← Nat.cast_smul_eq_nsmul ℂ] at h
  exact (smul_eq_zero.1 h.symm).elim (Nat.cast_ne_zero.2 hN) hv

/-- An action of `𝓞 L` on a nonzero complex vector space is faithful. -/
theorem RingHom.action_injective [Nontrivial V] (ρ : 𝓞 L →+* Module.End ℂ V) :
    Function.Injective ρ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact (injective_iff_map_eq_zero ρ).2 fun a ha ↦
    eq_zero_of_action_eq_zero hv (by rw [ha, LinearMap.zero_apply])

namespace TauCeti.NumberField

variable {ρ : 𝓞 L →+* Module.End ℂ V} {Λ : Submodule ℤ V}

/-- **The orbit of a nonzero vector `v₀` of `Λ` has the same rank as `Λ`**: for a subgroup `Λ` of
rank `[L : ℚ]` that is stable under an action of `𝓞 L`, every vector of `Λ` has a nonzero integer
multiple of the form `ρ a v₀`. -/
theorem exists_zsmul_eq_action (hΛ : ∀ a, ∀ v ∈ Λ, ρ a v ∈ Λ)
    (hrank : finrank ℤ Λ = finrank ℚ L) {v₀ : V} (hv₀ : v₀ ∈ Λ) (h0 : v₀ ≠ 0) {v : V}
    (hv : v ∈ Λ) : ∃ n : ℤ, n ≠ 0 ∧ ∃ a : 𝓞 L, n • v = ρ a v₀ := by
  let f : 𝓞 L →ₗ[ℤ] Λ := AddMonoidHom.toIntLinearMap
    { toFun a := ⟨ρ a v₀, hΛ a v₀ hv₀⟩
      map_zero' := Subtype.ext (by simp)
      map_add' a b := Subtype.ext (by simp) }
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun a ha ↦
    eq_zero_of_action_eq_zero h0 (congrArg Subtype.val ha)
  have hfin : Module.rank ℤ Λ < Cardinal.aleph0 :=
    (Cardinal.toNat_pos.1 (hrank ▸ finrank_pos : 0 < finrank ℤ Λ)).2
  -- The range of `f` has the same finite rank as `Λ`, so the quotient is a torsion group.
  have hrange : Module.rank ℤ (LinearMap.range f) = Module.rank ℤ Λ :=
    Cardinal.toNat_injOn ((Submodule.rank_le _).trans_lt hfin) hfin <|
      (LinearMap.finrank_range_of_inj hf).trans ((RingOfIntegers.rank L).trans hrank.symm)
  have hquot : Module.rank ℤ (Λ ⧸ LinearMap.range f) = 0 :=
    Cardinal.eq_of_add_eq_add_right
      ((rank_quotient_add_rank_of_isDomain _).trans (hrange.symm.trans (zero_add _).symm))
      (hrange ▸ hfin)
  obtain ⟨n, hn, h⟩ := rank_eq_zero_iff.1 hquot (Submodule.Quotient.mk ⟨v, hv⟩)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨a, ha⟩ := h
  exact ⟨n, hn, a, (congrArg Subtype.val ha).symm⟩

/-- **The orbit of a nonzero vector spans over the real numbers.** Let `Λ` be a subgroup of `V` of
rank `[L : ℚ]` that spans `V` over `ℝ` and is stable under an action of `𝓞 L`. For `v₀ ≠ 0` in `Λ`,
the vectors `ρ a v₀` span `V` over `ℝ`. -/
theorem span_range_action_eq_top (hΛ : ∀ a, ∀ v ∈ Λ, ρ a v ∈ Λ)
    (hspan : Submodule.span ℝ (Λ : Set V) = ⊤) (hrank : finrank ℤ Λ = finrank ℚ L) {v₀ : V}
    (hv₀ : v₀ ∈ Λ) (h0 : v₀ ≠ 0) :
    Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ ρ a v₀) = ⊤ := by
  refine eq_top_iff.2 (hspan.ge.trans (Submodule.span_le.2 fun v hv ↦ ?_))
  obtain ⟨n, hn, a, ha⟩ := exists_zsmul_eq_action hΛ hrank hv₀ h0 hv
  have hva : v = (n : ℝ)⁻¹ • ρ a v₀ := by
    rw [← ha, ← Int.cast_smul_eq_zsmul ℝ, inv_smul_smul₀ (Int.cast_ne_zero.2 hn)]
  rw [hva]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- For a subgroup of rank `[L : ℚ]` that spans `V` over `ℝ` and is stable under an action of
`𝓞 L`, some orbit spans `V` over `ℝ`. This is the hypothesis of `TauCeti.CMType.ofAction`. -/
theorem exists_span_range_action_eq_top (hΛ : ∀ a, ∀ v ∈ Λ, ρ a v ∈ Λ)
    (hspan : Submodule.span ℝ (Λ : Set V) = ⊤) (hrank : finrank ℤ Λ = finrank ℚ L) :
    ∃ v : V, Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ ρ a v) = ⊤ :=
  let ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    fun h : Λ = ⊥ ↦ (finrank_pos (R := ℚ) (M := L)).ne' (by rw [← hrank, h, finrank_bot])
  ⟨v, span_range_action_eq_top hΛ hspan hrank hv h0⟩

end TauCeti.NumberField
