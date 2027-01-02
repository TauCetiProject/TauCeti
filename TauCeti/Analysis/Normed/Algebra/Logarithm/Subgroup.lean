/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse
import TauCeti.Analysis.Normed.Algebra.Exponential
public import TauCeti.Topology.Algebra.Group.SmallElements
import Mathlib.Topology.Algebra.Group.Units

/-!
# Small logarithms of discrete groups

Isolation of the identity controls the logarithms near zero. If a discrete subgroup
contains a sufficiently small nonidentity element, it has a nonzero logarithm that
commutes with all sufficiently small subgroup logarithms. The logarithm can belong
to a different subgroup element.

## References

Small commuting logarithms give the short vectors used to estimate the thin part.
This is an auxiliary step for the nondivergence argument in N. A. Shah's thesis,
Theorem 1.12, pp. 8–9, and S. G. Dani and G. A. Margulis (1993), Theorem 6.1.
-/

public section

open Set Filter Topology NormedSpace MonoidHom

namespace MonoidHom

variable {G R : Type*} [Group G]

section TopologicalRing

variable [Ring R] [TopologicalSpace R] [IsTopologicalRing R] {ρ : G →* Rˣ}

/-- All logarithms of images of subgroup elements. -/
def logSet (ρ : G →* Rˣ) (Γ : Subgroup G) : Set R :=
  {x | ∃ g ∈ Γ, (ρ g : R) = exp x}

theorem mem_logSet_iff {Γ : Subgroup G} {x : R} :
    x ∈ logSet ρ Γ ↔ ∃ g ∈ Γ, (ρ g : R) = exp x := Iff.rfl

/-- Zero is a logarithm of the identity. -/
@[simp] theorem zero_mem_logSet {Γ : Subgroup G} : 0 ∈ logSet ρ Γ :=
  mem_logSet_iff.mpr ⟨1, Γ.one_mem, by simp⟩

end TopologicalRing

variable [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℚ R] [CompleteSpace R]
  {ρ : G →* Rˣ}

/-- Uniform isolation of the identity gives uniform isolation of the zero logarithm. -/
theorem exists_logSet_isolating_nhds (ρ : G →* Rˣ) (hρ : IsInducing ρ) {V : Set G} (hv : V ∈ 𝓝 1) :
    ∃ U ∈ 𝓝 (0 : R), ∀ Γ : Subgroup G, (∀ g ∈ Γ, g ∈ V → g = 1) →
      ∀ x ∈ logSet ρ Γ, x ∈ U → x = 0 := by
  obtain ⟨D, hd, hi, _⟩ := exists_mem_nhds_injOn_exp_and_commute_of_commute_exp R
  obtain ⟨E, he, hE⟩ :=
    (Units.isOpenEmbedding_val.isInducing.comp hρ).exists_mem_nhds_preimage_image_exp_subset
      (by simp) hv
  refine ⟨D ∩ E, inter_mem hd he, ?_⟩
  rintro Γ h x hx ⟨hxd, hxe⟩
  obtain ⟨g, hg, heq⟩ := mem_logSet_iff.mp hx
  apply hi hxd (mem_of_mem_nhds hd)
  rw [← heq, h g hg (hE ⟨x, hxe, heq.symm⟩), map_one, Units.val_one, exp_zero]

/-- If a discrete subgroup contains a sufficiently small nonidentity element, some
element of that subgroup has a nonzero logarithm in `V` that commutes with every
subgroup logarithm in `U`. The two elements can differ. -/
theorem exists_small_commuting_log (ρ : G →* Rˣ) (hρ : IsInducing ρ) :
    ∃ U ∈ 𝓝 (0 : R), ∀ V ∈ 𝓝 (0 : R), ∃ W ∈ 𝓝 (1 : G),
      ∀ (Γ : Subgroup G) [DiscreteTopology Γ], ∀ g ∈ Γ, g ≠ 1 → g ∈ W →
      ∃ x ∈ logSet ρ Γ, x ≠ 0 ∧ x ∈ V ∧ ∀ y ∈ logSet ρ Γ, y ∈ U → Commute y x := by
  let σ : G →* R × Rᵐᵒᵖ := (Units.embedProduct R).comp ρ
  have hσ : IsInducing σ := Units.isClosedEmbedding_embedProduct.isInducing.comp hρ
  have hn : {g | ‖σ g - 1‖ < 1 / 16} ∈ 𝓝 (1 : G) :=
    (isOpen_lt (hσ.continuous.sub continuous_const).norm continuous_const).mem_nhds
      (by simp)
  obtain ⟨D, hd, _, hc⟩ := exists_mem_nhds_injOn_exp_and_commute_of_commute_exp R
  have hval := Units.isOpenEmbedding_val.isInducing.comp hρ
  obtain ⟨E, he, hE⟩ := hval.exists_mem_nhds_preimage_image_exp_subset (by simp) hn
  refine ⟨D ∩ E, inter_mem hd he, ?_⟩
  intro V hv
  have ht := Units.continuous_val.continuousAt.tendsto.comp
    (hρ.continuous.continuousAt (x := (1 : G))).tendsto
  rw [map_one, Units.val_one] at ht
  have hl := ht (image_exp_mem_nhds_one (inter_mem hd hv))
  rw [hσ.nhds_eq_comap, map_one] at hl
  obtain ⟨K, hk, hs⟩ := Filter.mem_comap.mp hl
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hk
  have ho : {g | ‖σ g - 1‖ < r} ∈ 𝓝 (1 : G) :=
    (isOpen_lt (hσ.continuous.sub continuous_const).norm continuous_const).mem_nhds (by simpa)
  refine ⟨_, inter_mem hn ho, ?_⟩
  rintro Γ hΓ g hg hne ⟨h1, h2⟩
  obtain ⟨k, hkΓ, hk1, hkg, hcc⟩ :=
    σ.exists_commute_of_discrete (hσ.comp IsInducing.subtypeVal) hg hne h1
  have hkm : σ k ∈ K := hball (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hkg.trans_lt h2))
  obtain ⟨x, ⟨hxd, hxv⟩, hx⟩ := hs hkm
  rw [Function.comp_apply] at hx
  refine ⟨x, mem_logSet_iff.mpr ⟨k, hkΓ, hx.symm⟩, ?_, hxv, ?_⟩
  · intro hz
    have hi : IsInducing (fun a : Γ ↦ ρ a) := hρ.comp IsInducing.subtypeVal
    have he : ρ k = ρ 1 := by
      apply Units.ext
      rw [← hx, hz, exp_zero, map_one, Units.val_one]
    have hk : (⟨k, hkΓ⟩ : Γ) = 1 := by
      apply hi.injective
      exact he
    exact hk1 (congrArg Subtype.val hk)
  rintro y hy ⟨hyd, hye⟩
  obtain ⟨a, ha, hay⟩ := mem_logSet_iff.mp hy
  have hcomm := ((hcc a ha (hE ⟨y, hye, hay.symm⟩)).map ρ).map (Units.coeHom R)
  simp only [Units.coeHom_apply] at hcomm
  rw [hay, ← hx] at hcomm
  exact hc y hyd x (hc x hxd _ hcomm.symm).symm

omit [TopologicalSpace G]

variable {Γ : Subgroup G} {x y : R}

/-- Commuting logarithms have a sum in the same set. -/
theorem add_mem_logSet (hx : x ∈ logSet ρ Γ) (hy : y ∈ logSet ρ Γ) (hc : Commute x y) :
    x + y ∈ logSet ρ Γ := by
  obtain ⟨a, ha, ha'⟩ := mem_logSet_iff.mp hx
  obtain ⟨b, hb, hb'⟩ := mem_logSet_iff.mp hy
  refine mem_logSet_iff.mpr ⟨a * b, Γ.mul_mem ha hb, ?_⟩
  rw [map_mul, Units.val_mul, ha', hb', exp_add_of_commute hc]

/-- Negation preserves the set of logarithms. -/
theorem neg_mem_logSet (hx : x ∈ logSet ρ Γ) : -x ∈ logSet ρ Γ := by
  obtain ⟨a, ha, ha'⟩ := mem_logSet_iff.mp hx
  refine mem_logSet_iff.mpr ⟨a⁻¹, Γ.inv_mem ha, ?_⟩
  rw [map_inv, ← Ring.inverse_exp, ← ha', Ring.inverse_unit]

/-- Conjugation carries logarithms to logarithms of the conjugated group. -/
theorem conj_mem_logSet {Γ' : Subgroup G} (g : G) (h : ∀ a ∈ Γ, g * a * g⁻¹ ∈ Γ')
    (hx : x ∈ logSet ρ Γ) :
    (ρ g : R) * x * ↑(ρ g)⁻¹ ∈ logSet ρ Γ' := by
  obtain ⟨a, ha, ha'⟩ := mem_logSet_iff.mp hx
  refine mem_logSet_iff.mpr ⟨g * a * g⁻¹, h a ha, ?_⟩
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, ha', exp_units_conj]

end MonoidHom
