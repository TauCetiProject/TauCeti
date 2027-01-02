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
* `TauCeti.SmoothTwoForm.IsToricOrbifoldIsoOn`: pairs of morphisms over a set of moment values which
  are inverse to each other over it.

## Main results

* `TauCeti.SmoothTwoForm.IsToricOrbifoldMapOn.mono`,
  `TauCeti.SmoothTwoForm.IsToricOrbifoldMapOn.comp`: restriction and composition.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldMapOn.congr`: being a morphism over `U` only depends on the
  values of the map over `U`.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldIsoOn.symm`,
  `TauCeti.SmoothTwoForm.IsToricOrbifoldIsoOn.mono`,
  `TauCeti.SmoothTwoForm.IsToricOrbifoldIsoOn.trans`: inversion, restriction and composition of
  isomorphisms over `U`.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldIsoOn.congr`: being an isomorphism over `U` only depends on
  the values of the two maps over `U`.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldMapOn.of_isSymplecticMapOn`: an equivariant symplectic map
  defined on an invariant open set induces a morphism.
* `TauCeti.SmoothTwoForm.isToricOrbifoldMapOn_iUnion_iff`: a map is a morphism over a union of sets
  of moment values exactly when it is a morphism over each of them.
* `TauCeti.SmoothTwoForm.isToricOrbifoldIsoOn_iUnion_iff`: the same for isomorphisms.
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

/-- **Morphisms from equivariant lifts.** Let `f : P₁ → P₂` be smooth on an open set `O` invariant
under `G₁`, with `f^* σ₂ = σ₁` and `μ₂ ∘ f = μ₁` on `O`, and equivariant on `O` along a homomorphism
`χ : G₁ → G₂` over the torus, where `μ₂` is invariant. A map of the orbit spaces lifted by `f` on
`O` is a morphism of toric orbifolds over every set `U` of moment values with `μ₁⁻¹(U) ⊆ O`. -/
theorem of_isSymplecticMapOn (hμ₂ : ∀ (g : G₂) x, μ₂ (g • x) = μ₂ x)
    {f : P₁ → P₂} {O : Set P₁} (hO : IsOpen O) (hf : ContMDiffOn I₁ I₂ ∞ f O)
    (hfσ : σ₁.IsSymplecticMapOn σ₂ f O) (χ : G₁ →* G₂) (hχ : ∀ g, π₂ (χ g) = π₁ g)
    (hfχ : ∀ g, ∀ x ∈ O, g • x ∈ O ∧ f (g • x) = χ g • f x) (hfμ : ∀ x ∈ O, μ₂ (f x) = μ₁ x)
    (hφ : ∀ x ∈ O, φ (Quotient.mk _ x) = Quotient.mk _ (f x)) (hU : μ₁ ⁻¹' U ⊆ O) :
    IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ where
  exists_lift hx := ⟨O, hO, hU hx, f, hf, hfσ, fun y hy ↦ (hφ y hy).symm⟩
  mk_smul {g₁ g₂} hg {x₁ x₂} hx₁ hx := by
    obtain ⟨hgx, hfg⟩ := hfχ g₁ x₁ (hU hx₁)
    rw [hφ _ (hU hx₁)] at hx
    rw [hφ _ hgx, hfg]
    exact Quotient.sound (π₂.ker.orbitRel_smul_smul_of_inv_mul_mem (by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hχ, hg, inv_mul_cancel]) (Quotient.exact hx))
  apply_eq {x₁ x₂} hx₁ hx := by
    rw [hφ _ (hU hx₁)] at hx
    obtain ⟨k, rfl⟩ := MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.1 hx
    rw [← hfμ _ (hU hx₁), Subgroup.smul_def, hμ₂]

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

/-! ### Isomorphisms over a set of moment values -/

/-- **Isomorphisms of symplectic toric orbifolds over a set of moment values.** The morphisms of
toric orbifolds `φ : P₁ / K₁ → P₂ / K₂` and `ψ : P₂ / K₂ → P₁ / K₁` over `U` are inverse to each
other over `U`. Nothing is asked of the composites off the parts of the orbifolds over `U`. -/
structure IsToricOrbifoldIsoOn (σ₁ : SmoothTwoForm I₁ P₁) (π₁ : G₁ →* T)
    (μ₁ : P₁ → Dual ℝ (GroupLieAlgebra IT T)) (σ₂ : SmoothTwoForm I₂ P₂) (π₂ : G₂ →* T)
    (μ₂ : P₂ → Dual ℝ (GroupLieAlgebra IT T)) (U : Set (Dual ℝ (GroupLieAlgebra IT T)))
    (φ : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₂.ker P₂))
    (ψ : Quotient (orbitRel π₂.ker P₂) → Quotient (orbitRel π₁.ker P₁)) : Prop where
  /-- The map is a morphism over `U`. -/
  isToricOrbifoldMapOn : IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ
  /-- The inverse is a morphism over `U`. -/
  isToricOrbifoldMapOn_inv : IsToricOrbifoldMapOn σ₂ π₂ μ₂ σ₁ π₁ μ₁ U ψ
  /-- The inverse is a left inverse over `U`. -/
  left_inv {x : P₁} (hx : μ₁ x ∈ U) : ψ (φ (Quotient.mk _ x)) = Quotient.mk _ x
  /-- The inverse is a right inverse over `U`. -/
  right_inv {y : P₂} (hy : μ₂ y ∈ U) : φ (ψ (Quotient.mk _ y)) = Quotient.mk _ y

namespace IsToricOrbifoldIsoOn

variable {φ₁ : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₂.ker P₂)}
  {φ' φ₁' : Quotient (orbitRel π₂.ker P₂) → Quotient (orbitRel π₁.ker P₁)}
  {ψ' : Quotient (orbitRel π₃.ker P₃) → Quotient (orbitRel π₂.ker P₂)}

/-- The inverse of an isomorphism over `U` is an isomorphism over `U`. -/
protected theorem symm (h : IsToricOrbifoldIsoOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ φ') :
    IsToricOrbifoldIsoOn σ₂ π₂ μ₂ σ₁ π₁ μ₁ U φ' φ :=
  ⟨h.isToricOrbifoldMapOn_inv, h.isToricOrbifoldMapOn, h.right_inv, h.left_inv⟩

/-- An isomorphism over `U` is an isomorphism over every subset of `U`. -/
protected theorem mono (h : IsToricOrbifoldIsoOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ φ') (hU : U' ⊆ U) :
    IsToricOrbifoldIsoOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ U' φ φ' :=
  ⟨h.isToricOrbifoldMapOn.mono hU, h.isToricOrbifoldMapOn_inv.mono hU, fun hx ↦ h.left_inv (hU hx),
    fun hy ↦ h.right_inv (hU hy)⟩

/-- **Being an isomorphism of toric orbifolds over `U` only depends on the values over `U`.** If the
moment maps are invariant and the preimages of `U` are open, a pair of maps that agrees over `U`
with an isomorphism over `U` is itself an isomorphism over `U`. -/
protected theorem congr (h : IsToricOrbifoldIsoOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ φ')
    (hU₁ : IsOpen (μ₁ ⁻¹' U)) (hU₂ : IsOpen (μ₂ ⁻¹' U))
    (hμ₁ : ∀ (g : G₁) (x : P₁), μ₁ (g • x) = μ₁ x) (hμ₂ : ∀ (g : G₂) (y : P₂), μ₂ (g • y) = μ₂ y)
    (hφ : ∀ x, μ₁ x ∈ U → φ₁ (Quotient.mk _ x) = φ (Quotient.mk _ x))
    (hφ' : ∀ y, μ₂ y ∈ U → φ₁' (Quotient.mk _ y) = φ' (Quotient.mk _ y)) :
    IsToricOrbifoldIsoOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ₁ φ₁' where
  isToricOrbifoldMapOn := h.isToricOrbifoldMapOn.congr hU₁ hμ₁ hφ
  isToricOrbifoldMapOn_inv := h.isToricOrbifoldMapOn_inv.congr hU₂ hμ₂ hφ'
  left_inv {x} hx := by
    obtain ⟨y, hy⟩ := Quotient.exists_rep (φ (Quotient.mk _ x))
    rw [hφ x hx, ← hy, hφ' y (h.isToricOrbifoldMapOn.apply_eq hx hy.symm ▸ hx), hy, h.left_inv hx]
  right_inv {y} hy := by
    obtain ⟨x, hx⟩ := Quotient.exists_rep (φ' (Quotient.mk _ y))
    rw [hφ' y hy, ← hx, hφ x (h.isToricOrbifoldMapOn_inv.apply_eq hy hx.symm ▸ hy), hx,
      h.right_inv hy]

/-- Composites of isomorphisms over `U` are isomorphisms over `U`. -/
protected theorem trans (h : IsToricOrbifoldIsoOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ φ')
    (h' : IsToricOrbifoldIsoOn σ₂ π₂ μ₂ σ₃ π₃ μ₃ U ψ ψ') (hπ₂ : Surjective π₂) :
    IsToricOrbifoldIsoOn σ₁ π₁ μ₁ σ₃ π₃ μ₃ U (ψ ∘ φ) (φ' ∘ ψ') where
  isToricOrbifoldMapOn := h'.isToricOrbifoldMapOn.comp h.isToricOrbifoldMapOn hπ₂
  isToricOrbifoldMapOn_inv := h.isToricOrbifoldMapOn_inv.comp h'.isToricOrbifoldMapOn_inv hπ₂
  left_inv {x} hx := by
    obtain ⟨y, hy⟩ := Quotient.exists_rep (φ (Quotient.mk _ x))
    rw [comp_apply, comp_apply, ← hy,
      h'.left_inv (h.isToricOrbifoldMapOn.apply_eq hx hy.symm ▸ hx), hy, h.left_inv hx]
  right_inv {z} hz := by
    obtain ⟨y, hy⟩ := Quotient.exists_rep (ψ' (Quotient.mk _ z))
    rw [comp_apply, comp_apply, ← hy,
      h.right_inv (h'.isToricOrbifoldMapOn_inv.apply_eq hz hy.symm ▸ hz), hy, h'.right_inv hz]

end IsToricOrbifoldIsoOn

/-- **Isomorphisms of toric orbifolds are local over the moment values.** A pair of maps is an
isomorphism over a union of sets of moment values exactly when it is one over each of them. -/
theorem isToricOrbifoldIsoOn_iUnion_iff {κ : Sort*} {U : κ → Set (Dual ℝ (GroupLieAlgebra IT T))}
    {φ' : Quotient (orbitRel π₂.ker P₂) → Quotient (orbitRel π₁.ker P₁)} :
    IsToricOrbifoldIsoOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ (⋃ a, U a) φ φ' ↔
      ∀ a, IsToricOrbifoldIsoOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ (U a) φ φ' := by
  refine ⟨fun h a ↦ h.mono (subset_iUnion U a), fun h ↦
    ⟨isToricOrbifoldMapOn_iUnion_iff.2 fun a ↦ (h a).isToricOrbifoldMapOn,
      isToricOrbifoldMapOn_iUnion_iff.2 fun a ↦ (h a).isToricOrbifoldMapOn_inv,
      fun hx ↦ ?_, fun hy ↦ ?_⟩⟩
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hx
    exact (h a).left_inv ha
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hy
    exact (h a).right_inv ha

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
