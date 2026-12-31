/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Basic
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap

import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Geometry.Symplectic.Manifold.Quotient.OrbitSpaceMap

/-!
# Local morphisms of symplectic toric orbifolds

Let `(σ₁, π₁ : G₁ → T, μ₁)` and `(σ₂, π₂ : G₂ → T, μ₂)` present two symplectic toric orbifolds
`P₁ / K₁` and `P₂ / K₂` for the same torus `T`, where `Kᵢ` is the kernel of `πᵢ`
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`). Toric orbifolds with the same moment image
are compared over small open sets of moment values first, and the local comparisons are then
corrected so that they agree on overlaps. This file defines the maps which occur there.

A map `φ : P₁ / K₁ → P₂ / K₂` is a *morphism of toric orbifolds over* a set `U ⊆ 𝔱*` of moment
values if, over `U`, it has smooth symplectic local lifts, commutes with the actions of `T` and
matches the moment maps (`TauCeti.SmoothTwoForm.IsToricOrbifoldMapOn`). When `U` is open and `μ₁` is
continuous and `G₁`-invariant, nothing is asked of `φ` off the preimage of `U`
(`TauCeti.SmoothTwoForm.IsToricOrbifoldMapOn.congr`). The actions of `T` are compared through
representatives: if `π₁ g₁ = π₂ g₂`, then `φ` carries the class of `g₁ • x₁` to the class of
`g₂ • x₂` whenever it carries that of `x₁` to that of `x₂`. Since `φ` matches the moment maps, it
carries the part of `P₁ / K₁` over `U` into the part of `P₂ / K₂` over `U`, so morphisms over `U`
compose.

## Main definitions

* `TauCeti.SmoothTwoForm.IsToricOrbifoldMapOn`: morphisms of toric orbifolds over a set of moment
  values.

## Main results

* `TauCeti.SmoothTwoForm.IsToricOrbifoldMapOn.mono`,
  `TauCeti.SmoothTwoForm.IsToricOrbifoldMapOn.comp`: restriction and composition.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldMapOn.congr`: being a morphism over `U` only depends on the
  values of the map over `U`.
* `TauCeti.SmoothTwoForm.isToricOrbifoldMapOn_iUnion_iff`: a map is a morphism over a union of sets
  of moment values exactly when it is a morphism over each of them.
* `TauCeti.SmoothTwoForm.exists_isToricOrbifoldMapOn_union`: morphisms over two open sets of moment
  values glue if they agree over the intersection.

The bijections which are morphisms over all moment values are the isomorphisms of toric orbifolds,
studied in `TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Isomorphism`.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Section 7.
-/

public section

noncomputable section

open Function Module MulAction Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

variable {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT}
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [CommGroup T]
  {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
  {E₁ H₁ P₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace P₁] [ChartedSpace H₁ P₁] [IsManifold I₁ ∞ P₁]
  [MulAction G₁ P₁]
  {E₂ H₂ P₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace P₂] [ChartedSpace H₂ P₂] [IsManifold I₂ ∞ P₂]
  [MulAction G₂ P₂]
  {E₃ H₃ P₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
  {I₃ : ModelWithCorners ℝ E₃ H₃} [TopologicalSpace P₃] [ChartedSpace H₃ P₃] [IsManifold I₃ ∞ P₃]
  [MulAction G₃ P₃]

/-- **Morphisms of symplectic toric orbifolds over a set of moment values.** Let
`(σᵢ, πᵢ : Gᵢ → T, μᵢ)`, for `i = 1, 2`, present two symplectic toric orbifolds `Pᵢ / Kᵢ` for the
torus `T`, where `Kᵢ` is the kernel of `πᵢ`, and let `U` be a set of moment values. A map
`φ : P₁ / K₁ → P₂ / K₂` is a morphism of toric orbifolds over `U` when, at the points with moment
value in `U`, it has smooth symplectic local lifts, is `T`-equivariant and matches the moment
maps. -/
structure IsToricOrbifoldMapOn (σ₁ : SmoothTwoForm I₁ P₁) (π₁ : G₁ →* T)
    (μ₁ : P₁ → Dual ℝ (GroupLieAlgebra IT T)) (σ₂ : SmoothTwoForm I₂ P₂) (π₂ : G₂ →* T)
    (μ₂ : P₂ → Dual ℝ (GroupLieAlgebra IT T)) (U : Set (Dual ℝ (GroupLieAlgebra IT T)))
    (φ : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₂.ker P₂)) : Prop where
  /-- Near every point over `U` the map has a smooth lift that pulls `σ₂` back to `σ₁`. -/
  exists_lift {x : P₁} (hx : μ₁ x ∈ U) : ∃ W : Set P₁, IsOpen W ∧ x ∈ W ∧ ∃ f : P₁ → P₂,
    ContMDiffOn I₁ I₂ ∞ f W ∧ σ₁.IsSymplecticMapOn σ₂ f W ∧
      ∀ y ∈ W, Quotient.mk _ (f y) = φ (Quotient.mk _ y)
  /-- The map commutes over `U` with the actions of the torus on the orbit spaces. -/
  mk_smul {g₁ : G₁} {g₂ : G₂} (hg : π₁ g₁ = π₂ g₂) {x₁ : P₁} {x₂ : P₂} (hU : μ₁ x₁ ∈ U)
    (hx : φ (Quotient.mk _ x₁) = Quotient.mk _ x₂) :
    φ (Quotient.mk _ (g₁ • x₁)) = Quotient.mk _ (g₂ • x₂)
  /-- The map matches the moment maps over `U`. -/
  apply_eq {x₁ : P₁} {x₂ : P₂} (hU : μ₁ x₁ ∈ U)
    (hx : φ (Quotient.mk _ x₁) = Quotient.mk _ x₂) : μ₁ x₁ = μ₂ x₂

variable {σ₁ : SmoothTwoForm I₁ P₁} {π₁ : G₁ →* T} {μ₁ : P₁ → Dual ℝ (GroupLieAlgebra IT T)}
  {σ₂ : SmoothTwoForm I₂ P₂} {π₂ : G₂ →* T} {μ₂ : P₂ → Dual ℝ (GroupLieAlgebra IT T)}
  {σ₃ : SmoothTwoForm I₃ P₃} {π₃ : G₃ →* T} {μ₃ : P₃ → Dual ℝ (GroupLieAlgebra IT T)}
  {U U' : Set (Dual ℝ (GroupLieAlgebra IT T))}
  {φ φ' : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₂.ker P₂)}
  {ψ : Quotient (orbitRel π₂.ker P₂) → Quotient (orbitRel π₃.ker P₃)}

namespace IsToricOrbifoldMapOn

/-- A morphism of toric orbifolds over `U` is a morphism over every subset of `U`. -/
protected theorem mono (hφ : IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ) (h : U' ⊆ U) :
    IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ U' φ where
  exists_lift hx := hφ.exists_lift (h hx)
  mk_smul hg _ _ hU hx := hφ.mk_smul hg (h hU) hx
  apply_eq hU hx := hφ.apply_eq (h hU) hx

/-- **Being a morphism of toric orbifolds over `U` only depends on the values over `U`.** If the
moment map of the source is invariant and the preimage of `U` is open, a map that agrees over `U`
with a morphism over `U` is itself a morphism over `U`. -/
protected theorem congr (hφ : IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ) (hU : IsOpen (μ₁ ⁻¹' U))
    (hμ : ∀ (g : G₁) (x : P₁), μ₁ (g • x) = μ₁ x)
    (h : ∀ x, μ₁ x ∈ U → φ' (Quotient.mk _ x) = φ (Quotient.mk _ x)) :
    IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ' where
  exists_lift {x} hx := by
    obtain ⟨W, hW, hxW, f, hf, hfσ, hfφ⟩ := hφ.exists_lift hx
    exact ⟨W ∩ μ₁ ⁻¹' U, hW.inter hU, ⟨hxW, hx⟩, f, hf.mono inter_subset_left,
      hfσ.mono inter_subset_left, fun y hy ↦ (hfφ y hy.1).trans (h y hy.2).symm⟩
  mk_smul {g₁ _} hg {x₁ _} hx₁ hx := by
    rw [h _ (by rwa [mem_preimage, hμ] : g₁ • x₁ ∈ μ₁ ⁻¹' U)]
    exact hφ.mk_smul hg hx₁ ((h x₁ hx₁).symm.trans hx)
  apply_eq hx₁ hx := hφ.apply_eq hx₁ ((h _ hx₁).symm.trans hx)

/-- Composites of morphisms of toric orbifolds over `U` are morphisms over `U`. -/
protected theorem comp (hψ : IsToricOrbifoldMapOn σ₂ π₂ μ₂ σ₃ π₃ μ₃ U ψ)
    (hφ : IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ) (hπ₂ : Surjective π₂) :
    IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₃ π₃ μ₃ U (ψ ∘ φ) where
  exists_lift {x} hx := by
    obtain ⟨W, hW, hxW, f, hf, hfσ, hfφ⟩ := hφ.exists_lift hx
    obtain ⟨W', hW', hxW', f', hf', hfσ', hfψ⟩ :=
      hψ.exists_lift (x := f x) (hφ.apply_eq hx (hfφ x hxW).symm ▸ hx)
    exact exists_contMDiffOn_isSymplecticMapOn_comp hW hxW hf hfσ hfφ hW' hxW' hf' hfσ' hfψ
  mk_smul {g₁ g₃} hg {x₁ x₃} hU hx := by
    obtain ⟨g₂, hg₂⟩ := hπ₂ (π₁ g₁)
    obtain ⟨x₂, hx₂⟩ := Quotient.exists_rep (φ (Quotient.mk _ x₁))
    rw [comp_apply, ← hx₂] at hx
    rw [comp_apply, hφ.mk_smul hg₂.symm hU hx₂.symm,
      hψ.mk_smul (hg₂.trans hg) (hφ.apply_eq hU hx₂.symm ▸ hU) hx]
  apply_eq {x₁ x₃} hU hx := by
    obtain ⟨x₂, hx₂⟩ := Quotient.exists_rep (φ (Quotient.mk _ x₁))
    rw [comp_apply, ← hx₂] at hx
    have h := hφ.apply_eq hU hx₂.symm
    exact h.trans (hψ.apply_eq (h ▸ hU) hx)

end IsToricOrbifoldMapOn

/-- **Morphisms of toric orbifolds are local over the moment values.** A map is a morphism over a
union of sets of moment values exactly when it is a morphism over each of them. -/
theorem isToricOrbifoldMapOn_iUnion_iff {κ : Sort*} {U : κ → Set (Dual ℝ (GroupLieAlgebra IT T))} :
    IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ (⋃ a, U a) φ ↔
      ∀ a, IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ (U a) φ := by
  refine ⟨fun h a ↦ h.mono (subset_iUnion U a), fun h ↦ ⟨fun hx ↦ ?_, fun hg _ _ hU hx ↦ ?_,
    fun hU hx ↦ ?_⟩⟩
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hx
    exact (h a).exists_lift ha
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hU
    exact (h a).mk_smul hg ha hx
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hU
    exact (h a).apply_eq ha hx

/-- **Gluing morphisms of toric orbifolds.** Let the moment map of the source be invariant, and let
`U` and `V` be sets of moment values with open preimages. Morphisms `φ` over `U` and `φ'` over `V`
which agree over `U ∩ V` are the restrictions of a morphism over `U ∪ V`. -/
theorem exists_isToricOrbifoldMapOn_union (hμ : ∀ (g : G₁) (x : P₁), μ₁ (g • x) = μ₁ x)
    {V : Set (Dual ℝ (GroupLieAlgebra IT T))} (hU : IsOpen (μ₁ ⁻¹' U)) (hV : IsOpen (μ₁ ⁻¹' V))
    (hφ : IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ)
    (hφ' : IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ V φ')
    (h : ∀ x, μ₁ x ∈ U → μ₁ x ∈ V → φ (Quotient.mk _ x) = φ' (Quotient.mk _ x)) :
    ∃ Φ : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₂.ker P₂),
      IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ (U ∪ V) Φ ∧
      (∀ x, μ₁ x ∈ U → Φ (Quotient.mk _ x) = φ (Quotient.mk _ x)) ∧
      ∀ x, μ₁ x ∈ V → Φ (Quotient.mk _ x) = φ' (Quotient.mk _ x) := by
  classical
  -- Use `φ` at the classes of the points over `U`, and `φ'` elsewhere.
  let S : Set (Quotient (orbitRel π₁.ker P₁)) := Quotient.mk _ '' (μ₁ ⁻¹' U)
  have hS (x : P₁) : Quotient.mk _ x ∈ S ↔ μ₁ x ∈ U := by
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ mem_image_of_mem _ hx⟩
    obtain ⟨k, rfl⟩ := MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.1 hyx
    rwa [Subgroup.smul_def, hμ]
  have hΦU (x : P₁) (hx : μ₁ x ∈ U) : S.piecewise φ φ' (Quotient.mk _ x) = φ (Quotient.mk _ x) :=
    piecewise_eq_of_mem _ _ _ ((hS x).2 hx)
  have hΦV (x : P₁) (hx : μ₁ x ∈ V) :
      S.piecewise φ φ' (Quotient.mk _ x) = φ' (Quotient.mk _ x) := by
    by_cases hxU : μ₁ x ∈ U
    · rw [hΦU x hxU, h x hxU hx]
    · exact piecewise_eq_of_notMem _ _ _ (mt (hS x).1 hxU)
  refine ⟨S.piecewise φ φ', ?_, hΦU, hΦV⟩
  rw [union_eq_iUnion, isToricOrbifoldMapOn_iUnion_iff, Bool.forall_bool]
  exact ⟨hφ'.congr hV hμ hΦV, hφ.congr hU hμ hΦU⟩

end TauCeti.SmoothTwoForm
