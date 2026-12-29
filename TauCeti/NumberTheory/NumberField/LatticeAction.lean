/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.FractionalIdeal.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.Domain
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.NumberTheory.NumberField.FractionalIdeal
import Mathlib.RingTheory.Algebraic.Integral
import TauCeti.Algebra.Module.Torsion.GenericRankOne
import TauCeti.RingTheory.FractionalIdeal.Section

/-!
# Lattices with an action of a ring of integers

Let `L` be a number field. An `𝓞 L`-module `M` whose rank over `ℤ` is `[L : ℚ]` has rank one over
`𝓞 L`. Hence `ℚ ⊗ M` is one-dimensional over `L`, and if `M` is finitely generated and torsion-free,
it is isomorphic to a nonzero fractional ideal of `L`.

Let `𝓞 L` act linearly on a module `V` over a semiring `K`, and suppose that `V` is torsion-free
over `ℤ`; for instance `V` is a vector space over a field of characteristic zero, or a lattice, with
`K = ℤ`. A nonzero algebraic integer acts without kernel. If the action preserves a subgroup `Λ` of
`V` of rank `[L : ℚ]`, then the orbit of any nonzero vector of `Λ` has the same rank as `Λ`. If `V`
is also a vector space over a field `k` of characteristic zero, the orbit therefore spans `V` over
`k` as soon as `Λ` does; for instance `k = ℝ` for a lattice in a complex vector space. For this, `Λ`
need not be finitely generated.

## Main results

* `TauCeti.NumberField.finrank_tensorProduct_eq_one`: an `𝓞 L`-module of rank `[L : ℚ]` over `ℤ`
  has rank one over `𝓞 L`.
* `TauCeti.NumberField.exists_fractionalIdeal_linearEquiv`: a finitely generated torsion-free
  `𝓞 L`-module of rank `[L : ℚ]` over `ℤ` is isomorphic to a nonzero fractional ideal.
* `TauCeti.NumberField.exists_tensorRat_linearEquiv`: `ℚ ⊗ M` is one-dimensional over `L`.
* `TauCeti.NumberField.exists_tensorRat_linearEquiv_of_action`: the same for a subgroup that is
  stable under an action of `𝓞 L`.
* `TauCeti.NumberField.exists_zsmul_eq_smul`: every element of a torsion-free `𝓞 L`-module of rank
  `[L : ℚ]` over `ℤ` has a nonzero integer multiple in the orbit of a given nonzero element.
* `TauCeti.NumberField.eq_zero_of_action_apply_eq_zero`: a nonzero algebraic integer acts
  without kernel.
* `RingHom.action_injective`: an action of `𝓞 L` on a nonzero module that is torsion-free over
  `ℤ` is faithful.
* `TauCeti.NumberField.exists_zsmul_eq_action`: every vector of `Λ` has a nonzero integer multiple
  in the orbit of a given nonzero vector of `Λ`.
* `TauCeti.NumberField.span_range_action_eq_top`: the orbit of a nonzero vector of `Λ` spans `V`
  over `k`.
-/

public section

open Module NumberField
open scoped TensorProduct nonZeroDivisors

variable {L : Type*} [Field L] [NumberField L]

namespace TauCeti.NumberField

/-! ### Modules of rank `[L : ℚ]` -/

section Module

variable {M : Type*} [AddCommGroup M] [Module (𝓞 L) M]

/-- **An `𝓞 L`-module `M` of rank `[L : ℚ]` over `ℤ` has rank one over `𝓞 L`**: the vector space
`L ⊗ M` is one-dimensional over `L`. -/
theorem finrank_tensorProduct_eq_one (h : finrank ℤ M = finrank ℚ L) :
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
theorem exists_tensorRat_linearEquiv (h : finrank ℤ M = finrank ℚ L) :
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

/-- **The orbit of a nonzero element `x₀` of `M` has the same rank as `M`**: in a torsion-free
`𝓞 L`-module `M` of rank `[L : ℚ]` over `ℤ`, every element has a nonzero integer multiple of the
form `a • x₀`. -/
theorem exists_zsmul_eq_smul [IsTorsionFree (𝓞 L) M] (h : finrank ℤ M = finrank ℚ L) {x₀ : M}
    (h0 : x₀ ≠ 0) (x : M) : ∃ n : ℤ, n ≠ 0 ∧ ∃ a : 𝓞 L, n • x = a • x₀ := by
  -- `M` has rank one over `𝓞 L`, so `a • x = b • x₀` with `a ≠ 0`; then clear the denominator `a`.
  obtain ⟨a, b, ha, hab⟩ :=
    exists_smul_eq_smul_of_finrank_eq_one (finrank_tensorProduct_eq_one h) h0 x
  obtain ⟨c, n, hn, hc⟩ := Algebra.IsAlgebraic.exists_smul_eq_mul ℤ b ha
  refine ⟨n, hn, c, smul_right_injective M ha ?_⟩
  simp only
  rw [smul_comm, hab, ← mul_smul, ← hc, smul_assoc]

end Module

end TauCeti.NumberField

/-! ### Actions by linear maps -/

section Action

variable {K V : Type*} [Semiring K] [AddCommGroup V] [Module K V]

omit [NumberField L] in
/-- **A nonzero algebraic integer acts without kernel** on a module that is torsion-free over `ℤ`,
as it divides a nonzero integer. -/
theorem TauCeti.NumberField.eq_zero_of_action_apply_eq_zero [IsTorsionFree ℤ V]
    {ρ : 𝓞 L →+* Module.End K V} {a : 𝓞 L} {v : V} (hv : v ≠ 0) (ha : ρ a v = 0) : a = 0 := by
  by_contra h0
  obtain ⟨r, hr, b, hb⟩ := (RingOfIntegers.isIntegral a).isAlgebraic.exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero h0)
  have h : ρ (algebraMap ℤ (𝓞 L) r) v = 0 := by
    rw [hb, mul_comm, map_mul, mul_apply_eq_comp, ha, map_zero]
  rw [eq_intCast, map_intCast, intCast_apply_eq_smul] at h
  exact (smul_eq_zero.1 h).elim hr hv

omit [NumberField L] in
/-- An action of `𝓞 L` on a nonzero module that is torsion-free over `ℤ` is faithful. -/
theorem RingHom.action_injective [IsTorsionFree ℤ V] [Nontrivial V] (ρ : 𝓞 L →+* Module.End K V) :
    Function.Injective ρ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact (injective_iff_map_eq_zero ρ).2 fun a ha ↦
    TauCeti.NumberField.eq_zero_of_action_apply_eq_zero hv (by rw [ha, LinearMap.zero_apply])

namespace TauCeti.NumberField

variable {ρ : 𝓞 L →+* Module.End K V} {Λ : Submodule ℤ V}

omit [NumberField L] in
/-- The `𝓞 L`-module structure on a subgroup that is stable under an action of `𝓞 L`. -/
private abbrev moduleOfAction (hΛ : ∀ a, ∀ v ∈ Λ, ρ a v ∈ Λ) : Module (𝓞 L) Λ :=
  letI := Module.compHom V ρ
  letI : SMul (𝓞 L) Λ := ⟨fun a x ↦ ⟨ρ a x, hΛ a x x.property⟩⟩
  Function.Injective.module (𝓞 L) Λ.subtype.toAddMonoidHom Subtype.val_injective fun _ _ ↦ rfl

/-- **`ℚ ⊗ Λ` is one-dimensional over `L`**, for a subgroup `Λ` of rank `[L : ℚ]` that is stable
under an action `ρ` of `𝓞 L`: there is an isomorphism `ℚ ⊗ Λ ≃ L` that takes `ρ a` to multiplication
by `a`. -/
theorem exists_tensorRat_linearEquiv_of_action (hΛ : ∀ a, ∀ v ∈ Λ, ρ a v ∈ Λ)
    (hrank : finrank ℤ Λ = finrank ℚ L) :
    ∃ J : ℚ ⊗[ℤ] Λ ≃ₗ[ℚ] L, ∀ (a : 𝓞 L) (x : Λ),
      J (1 ⊗ₜ ⟨ρ a x, hΛ a x x.property⟩) = a * J (1 ⊗ₜ x) :=
  letI := moduleOfAction hΛ
  exists_tensorRat_linearEquiv hrank

/-- **The orbit of a nonzero vector `v₀` of `Λ` has the same rank as `Λ`**: for a subgroup `Λ` of
rank `[L : ℚ]` that is stable under an action of `𝓞 L` on a module that is torsion-free over `ℤ`,
every vector of `Λ` has a nonzero integer multiple of the form `ρ a v₀`. -/
theorem exists_zsmul_eq_action [IsTorsionFree ℤ V] (hΛ : ∀ a, ∀ v ∈ Λ, ρ a v ∈ Λ)
    (hrank : finrank ℤ Λ = finrank ℚ L) {v₀ : V} (hv₀ : v₀ ∈ Λ) (h0 : v₀ ≠ 0) {v : V}
    (hv : v ∈ Λ) : ∃ n : ℤ, n ≠ 0 ∧ ∃ a : 𝓞 L, n • v = ρ a v₀ := by
  let _ := moduleOfAction hΛ
  have : IsTorsionFree (𝓞 L) Λ := .of_smul_eq_zero fun a x h ↦ or_iff_not_imp_right.2 fun hx ↦
    eq_zero_of_action_apply_eq_zero (Subtype.coe_ne_coe.2 hx) (congrArg Subtype.val h)
  obtain ⟨n, hn, a, ha⟩ := exists_zsmul_eq_smul hrank (x₀ := (⟨v₀, hv₀⟩ : Λ))
    (Subtype.coe_ne_coe.1 h0) ⟨v, hv⟩
  exact ⟨n, hn, a, congrArg Subtype.val ha⟩

variable {k : Type*} [Field k] [CharZero k] [Module k V]

/-- **The orbit of a nonzero vector spans.** Let `Λ` be a subgroup of `V` of rank `[L : ℚ]` that is
stable under an action of `𝓞 L` and spans `V` over a field `k` of characteristic zero, which need
not be the field over which `𝓞 L` acts linearly. For `v₀ ≠ 0` in `Λ`, the vectors `ρ a v₀` span `V`
over `k`. -/
theorem span_range_action_eq_top (hΛ : ∀ a, ∀ v ∈ Λ, ρ a v ∈ Λ)
    (hspan : Submodule.span k (Λ : Set V) = ⊤) (hrank : finrank ℤ Λ = finrank ℚ L) {v₀ : V}
    (hv₀ : v₀ ∈ Λ) (h0 : v₀ ≠ 0) :
    Submodule.span k (Set.range fun a : 𝓞 L ↦ ρ a v₀) = ⊤ := by
  have : IsTorsionFree ℤ V := .trans_faithfulSMul ℤ k V
  refine eq_top_iff.2 (hspan.ge.trans (Submodule.span_le.2 fun v hv ↦ ?_))
  obtain ⟨n, hn, a, ha⟩ := exists_zsmul_eq_action hΛ hrank hv₀ h0 hv
  have hva : v = (n : k)⁻¹ • ρ a v₀ := by
    rw [← ha, ← Int.cast_smul_eq_zsmul k, inv_smul_smul₀ (Int.cast_ne_zero.2 hn)]
  rw [hva]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- For a subgroup of rank `[L : ℚ]` that spans `V` over `k` and is stable under an action of
`𝓞 L`, some orbit spans `V` over `k`. For `k = ℝ` and a complex vector space `V`, this is the
hypothesis of `TauCeti.CMType.ofAction`. -/
theorem exists_span_range_action_eq_top (hΛ : ∀ a, ∀ v ∈ Λ, ρ a v ∈ Λ)
    (hspan : Submodule.span k (Λ : Set V) = ⊤) (hrank : finrank ℤ Λ = finrank ℚ L) :
    ∃ v : V, Submodule.span k (Set.range fun a : 𝓞 L ↦ ρ a v) = ⊤ :=
  let ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    fun h : Λ = ⊥ ↦ (finrank_pos (R := ℚ) (M := L)).ne' (by rw [← hrank, h, finrank_bot])
  ⟨v, span_range_action_eq_top hΛ hspan hrank hv h0⟩

end TauCeti.NumberField

end Action
