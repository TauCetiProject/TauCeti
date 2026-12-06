/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Unique extension of group homomorphisms across a complementary normal subgroup

If a subgroup `N₀` and a normal subgroup `K` of a group `G` satisfy `N₀ ⊔ K = ⊤`, then any
homomorphism `ρ₀ : N₀ →* M` into a monoid `M` vanishing on `N₀ ⊓ K` extends uniquely to a
homomorphism `R : G →* M` with `R.comp N₀.subtype = ρ₀` and `K ≤ R.ker`
(`MonoidHom.existsUnique_extend_of_sup_eq_top`).

The extension is constructed via `QuotientGroup.quotientKerEquivOfSurjective` applied to the
canonical surjection `N₀ →* G ⧸ K`.
-/

public section

namespace MonoidHom

/-- If `N₀` and a normal subgroup `K` of `G` satisfy `N₀ ⊔ K = ⊤`, then any homomorphism
`ρ₀ : N₀ →* M` into a monoid `M` vanishing on `N₀ ⊓ K` extends uniquely to a homomorphism
`R : G →* M` with `R.comp N₀.subtype = ρ₀` and `K ≤ R.ker`. -/
theorem existsUnique_extend_of_sup_eq_top {G M : Type*} [Group G] [Monoid M]
    {N₀ K : Subgroup G} [K.Normal] (ρ₀ : N₀ →* M) (h_sup : N₀ ⊔ K = ⊤)
    (h_ker : ∀ y : N₀, (y : G) ∈ K → ρ₀ y = 1) :
    ∃! R : G →* M, R.comp N₀.subtype = ρ₀ ∧ K ≤ R.ker := by
  let φ : N₀ →* G ⧸ K := (QuotientGroup.mk' K).comp N₀.subtype
  have hφ_surj : Function.Surjective φ := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hg : g ∈ ((N₀ ⊔ K : Subgroup G) : Set G) := h_sup ▸ Subgroup.mem_top g
    rw [Subgroup.mul_normal] at hg
    obtain ⟨x, hx, k, hk, rfl⟩ := Set.mem_mul.mp hg
    refine ⟨⟨x, hx⟩, ?_⟩
    simp [φ, (QuotientGroup.eq_one_iff k).mpr hk]
  have hφ_ker : K.subgroupOf N₀ = φ.ker := by
    ext x
    simp [φ, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]
  let e : N₀ ⧸ K.subgroupOf N₀ ≃* G ⧸ K :=
    (QuotientGroup.quotientMulEquivOfEq hφ_ker).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
  let R : G →* M := (QuotientGroup.lift (K.subgroupOf N₀) ρ₀ fun y hy ↦ h_ker y hy).comp
    (e.symm.toMonoidHom.comp (QuotientGroup.mk' K))
  have hR_comp : R.comp N₀.subtype = ρ₀ := by
    ext x
    have he : e (QuotientGroup.mk x) = QuotientGroup.mk (x : G) := rfl
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, R, QuotientGroup.mk'_apply, ← he,
      MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    rfl
  have hR_ker : K ≤ R.ker := fun k hk ↦ by
    simp [R, (QuotientGroup.eq_one_iff k).mpr hk]
  refine ⟨R, ⟨hR_comp, hR_ker⟩, ?_⟩
  rintro R' ⟨hR'_comp, hR'_ker⟩
  ext g
  have hg : g ∈ ((N₀ ⊔ K : Subgroup G) : Set G) := h_sup ▸ Subgroup.mem_top g
  rw [Subgroup.mul_normal] at hg
  obtain ⟨x, hx, k, hk, rfl⟩ := Set.mem_mul.mp hg
  rw [R'.map_mul, R.map_mul, mem_ker.mp (hR'_ker hk), mem_ker.mp (hR_ker hk), mul_one, mul_one]
  exact (DFunLike.congr_fun hR'_comp ⟨x, hx⟩).trans (DFunLike.congr_fun hR_comp ⟨x, hx⟩).symm

end MonoidHom
