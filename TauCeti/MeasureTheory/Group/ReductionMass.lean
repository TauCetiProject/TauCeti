/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure

/-!
# Mass of a subgroup measured through a finite reduction

A measure on the ambient group may be invariant under only part of the integral subgroup.
If almost every integral point reduces into the image of that part, the number of cosets
that contribute is the size of that image, not the size of the whole reduction group.

The coset count follows
`New.Filling.IsFillingData.card_reducedImage_mul_measure_congruenceSubgroup_eq` in
[lsernau/grh-lean, `New/Spanning/MainTerm/GlobalToLocal.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/GlobalToLocal.lean
-/

public section

open Set Function

namespace MeasureTheory

/-- Let `φ` be reduction on `J` and `B` a subgroup of `J` with finite reduction image.
If right translation by `B` preserves `μ` and almost every point of `J` reduces into `φ(B)`,
then `μ(J)` is the mass of the kernel times the size of `φ(B)`. The kernel need only be
null-measurable. Neither surjectivity of `φ` nor invariance under all of `J` is required. -/
theorem card_map_mul_measure_ker_eq_of_ae {G F : Type*} [Group G] [Group F] [MeasurableSpace G]
    (J : Subgroup G) (φ : J →* F) (B : Subgroup J) [Finite (B.map φ)] (μ : Measure G)
    (hker : NullMeasurableSet ((φ.ker.map J.subtype : Subgroup G) : Set G) μ)
    (hB : ∀ b : B, MeasurePreserving (fun x : G ↦ x * (b.val : G)) μ μ)
    (hμ : ∀ᵐ x ∂μ, ∀ hx : x ∈ J, φ ⟨x, hx⟩ ∈ B.map φ) :
    Nat.card (B.map φ) * μ (φ.ker.map J.subtype : Subgroup G) = μ J := by
  classical
  let := Fintype.ofFinite (B.map φ)
  let fibre (a : B.map φ) : Set G := {x | ∃ hx : x ∈ J, φ ⟨x, hx⟩ = a}
  have hfibre (a : B.map φ) : ∃ b : B,
      fibre a = (fun x : G ↦ x * ((b⁻¹ : B).val : G)) ⁻¹' (φ.ker.map J.subtype : Set G) := by
    obtain ⟨b, hb, hab⟩ := Subgroup.mem_map.mp a.property
    refine ⟨⟨b, hb⟩, ?_⟩
    ext x
    simp only [fibre, mem_ofPred_eq, mem_preimage, Subgroup.coe_map, mem_image,
      Subgroup.coe_subtype, Subgroup.coe_inv]
    constructor
    · rintro ⟨hx, ha⟩
      exact ⟨(⟨x, hx⟩ : J) * b⁻¹, by simp [MonoidHom.mem_ker, ha, hab], rfl⟩
    · rintro ⟨y, hy, hxy⟩
      have hxb : (↑(y * b) : G) = x := by
        calc
          (↑(y * b) : G) = (x * (b : G)⁻¹) * (b : G) := by rw [Subgroup.coe_mul, hxy]
          _ = x := inv_mul_cancel_right ..
      refine ⟨hxb ▸ (y * b).property, ?_⟩
      have hsub : (⟨x, hxb ▸ (y * b).property⟩ : J) = y * b := Subtype.ext hxb.symm
      rw [hsub, map_mul, MonoidHom.mem_ker.mp hy, one_mul, hab]
  have hdis : Pairwise (Disjoint on fibre) := by
    intro a a' haa'
    exact Set.disjoint_left.mpr fun x ⟨hx, h⟩ ⟨_, h'⟩ ↦ haa' (Subtype.ext (h.symm.trans h'))
  have hcover : (⋃ a, fibre a) =ᵐ[μ] (J : Set G) := hμ.mono fun x hx ↦ by
    simp only [mem_iUnion, fibre, mem_ofPred_eq]
    exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨⟨φ ⟨x, h⟩, hx h⟩, h, rfl⟩⟩
  rw [← measure_congr hcover, measure_iUnion₀ (fun _ _ haa' ↦ (hdis haa').aedisjoint) (fun a ↦ by
    obtain ⟨b, hb⟩ := hfibre a
    rw [hb]
    exact hker.preimage (hB b⁻¹).quasiMeasurePreserving)]
  have hmass (a : B.map φ) : μ (fibre a) = μ (φ.ker.map J.subtype : Subgroup G) := by
    obtain ⟨b, hb⟩ := hfibre a
    rw [hb, (hB b⁻¹).measure_preimage hker]
  rw [Nat.card_eq_fintype_card]
  simp only [hmass, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end MeasureTheory
