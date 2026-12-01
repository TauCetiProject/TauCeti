/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.SmoothMap
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sum

/-!
# The boundary of a disjoint union

Mathlib computes the boundary of a disjoint union of manifolds as a set,
`∂(M ⊕ M') = inl '' ∂M ∪ inr '' ∂M'` (`ModelWithCorners.boundary_disjointUnion`). This file
turns that into maps between the boundaries, for any model with corners `I`:

* the inclusions `∂M → ∂(M ⊕ M')`, `∂M' → ∂(M ⊕ M')` (`TauCeti.boundarySumInl`,
  `TauCeti.boundarySumInr`);
* the splitting `∂(M ⊕ M') ≃ ∂M ⊕ ∂M'` (`TauCeti.boundarySumSplit`), obtained from Mathlib's
  `Equiv.subtypeSum`, whose inverse is `Sum.elim boundarySumInl boundarySumInr`.

For `C^k` manifolds `M`, `M'` with boundary modelled on the half-space `𝓡∂ (n + 1)`, whose
boundaries carry Tau Ceti's boundary manifold structure (`TauCeti.boundaryChartedSpace`):

* the two inclusions are `C^k` local diffeomorphisms
  (`TauCeti.isLocalDiffeomorph_boundarySumInl`, `TauCeti.isLocalDiffeomorph_boundarySumInr`);
* together they give a `C^k` diffeomorphism `∂M ⊕ ∂M' ≃ ∂(M ⊕ M')`
  (`TauCeti.boundarySumDiffeomorph`), with inverse `TauCeti.boundarySumSplit`.
-/

public section

noncomputable section

open Function Set

open scoped Manifold ContDiff

namespace TauCeti

/-! ### Boundary points of a disjoint union -/

section Boundary

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']

/-- `inl x` is a boundary point of `M ⊕ M'` exactly when `x` is a boundary point of `M`. -/
theorem sumInl_mem_boundary_iff {x : M} :
    (Sum.inl x : M ⊕ M') ∈ I.boundary (M ⊕ M') ↔ x ∈ I.boundary M := by
  simp [ModelWithCorners.boundary_disjointUnion]

/-- `inr x` is a boundary point of `M ⊕ M'` exactly when `x` is a boundary point of `M'`. -/
theorem sumInr_mem_boundary_iff {x : M'} :
    (Sum.inr x : M ⊕ M') ∈ I.boundary (M ⊕ M') ↔ x ∈ I.boundary M' := by
  simp [ModelWithCorners.boundary_disjointUnion]

variable (M') in
/-- The inclusion `∂M → ∂(M ⊕ M')`, `x ↦ inl x`. -/
def boundarySumInl (x : I.boundary M) : I.boundary (M ⊕ M') :=
  ⟨Sum.inl x, sumInl_mem_boundary_iff.2 x.property⟩

variable (M) in
/-- The inclusion `∂M' → ∂(M ⊕ M')`, `x ↦ inr x`. -/
def boundarySumInr (x : I.boundary M') : I.boundary (M ⊕ M') :=
  ⟨Sum.inr x, sumInr_mem_boundary_iff.2 x.property⟩

@[simp]
theorem coe_boundarySumInl (x : I.boundary M) :
    (boundarySumInl M' x : M ⊕ M') = Sum.inl (x : M) :=
  (rfl)

@[simp]
theorem coe_boundarySumInr (x : I.boundary M') :
    (boundarySumInr M x : M ⊕ M') = Sum.inr (x : M') :=
  (rfl)

/-- The splitting `∂(M ⊕ M') ≃ ∂M ⊕ ∂M'` of a boundary point of the disjoint union according to
the summand it lies in (Mathlib's `Equiv.subtypeSum`). Its inverse is
`Sum.elim (boundarySumInl M') (boundarySumInr M)` (`TauCeti.coe_boundarySumSplit_symm`). -/
def boundarySumSplit : I.boundary (M ⊕ M') ≃ I.boundary M ⊕ I.boundary M' :=
  Equiv.subtypeSum.trans <|
    Equiv.sumCongr (Equiv.subtypeEquivRight fun _ ↦ sumInl_mem_boundary_iff)
      (Equiv.subtypeEquivRight fun _ ↦ sumInr_mem_boundary_iff)

@[simp]
theorem coe_boundarySumSplit_symm :
    ⇑(boundarySumSplit (I := I) (M := M) (M' := M')).symm =
      Sum.elim (boundarySumInl M') (boundarySumInr M) := by
  ext (x | x) <;> rfl

@[simp]
theorem boundarySumSplit_boundarySumInl (x : I.boundary M) :
    boundarySumSplit (boundarySumInl M' x) = .inl x :=
  (rfl)

@[simp]
theorem boundarySumSplit_boundarySumInr (x : I.boundary M') :
    boundarySumSplit (boundarySumInr M x) = .inr x :=
  (rfl)

/-- Every boundary point of `M ⊕ M'` lies in the image of `∂M` or of `∂M'`. -/
theorem boundarySumInl_or_boundarySumInr (q : I.boundary (M ⊕ M')) :
    (∃ x, boundarySumInl M' x = q) ∨ ∃ x, boundarySumInr M x = q := by
  rw [← boundarySumSplit.symm_apply_apply q]
  obtain x | x := boundarySumSplit q
  · exact .inl ⟨x, by simp⟩
  · exact .inr ⟨x, by simp⟩

end Boundary

/-! ### The boundary of a disjoint union as a manifold -/

open _root_.TauCeti.EuclideanHalfSpace

variable {n : ℕ} {k : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (n + 1)) M']
  [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k M']

variable (k M') in
/-- The inclusion `∂M → ∂(M ⊕ M')` is a `C^k` local diffeomorphism. -/
theorem isLocalDiffeomorph_boundarySumInl :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) k (boundarySumInl M' : (𝓡∂ (n + 1)).boundary M → _) :=
  fun x ↦ by
  let g : (𝓡∂ (n + 1)).boundary (M ⊕ M') → (𝓡∂ (n + 1)).boundary M := fun q ↦
    ⟨Sum.elim id (fun _ ↦ (x : M)) q.val, by
      obtain ⟨y | y, hy⟩ := q
      · exact sumInl_mem_boundary_iff.1 hy
      · exact x.property⟩
  let Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) ((𝓡∂ (n + 1)).boundary M)
      ((𝓡∂ (n + 1)).boundary (M ⊕ M')) k :=
    { toFun := boundarySumInl M'
      invFun := g
      source := univ
      target := Subtype.val ⁻¹' range Sum.inl
      map_source' := fun y _ ↦ mem_range_self (y : M)
      map_target' := fun _ _ ↦ mem_univ _
      left_inv' := fun _ _ ↦ rfl
      right_inv' := by
        rintro ⟨_, hq⟩ ⟨y, rfl⟩
        rfl
      open_source := isOpen_univ
      open_target := isOpen_range_inl.preimage continuous_subtypeVal
      contMDiffOn_toFun := (contMDiff_iff_comp_subtypeVal_boundary.2
        (ContMDiff.inl.comp (isImmersion_subtypeVal_boundary (k := k) M).contMDiff)).contMDiffOn
      contMDiffOn_invFun := (contMDiff_iff_comp_subtypeVal_boundary.2
        ((contMDiff_id.sumElim contMDiff_const).comp
          (isImmersion_subtypeVal_boundary (k := k) (M ⊕ M')).contMDiff)).contMDiffOn }
  exact Φ.isLocalDiffeomorphAt _ _ _ (mem_univ x)

variable (k M) in
/-- The inclusion `∂M' → ∂(M ⊕ M')` is a `C^k` local diffeomorphism. -/
theorem isLocalDiffeomorph_boundarySumInr :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) k (boundarySumInr M : (𝓡∂ (n + 1)).boundary M' → _) :=
  fun x ↦ by
  let g : (𝓡∂ (n + 1)).boundary (M ⊕ M') → (𝓡∂ (n + 1)).boundary M' := fun q ↦
    ⟨Sum.elim (fun _ ↦ (x : M')) id q.val, by
      obtain ⟨y | y, hy⟩ := q
      · exact x.property
      · exact sumInr_mem_boundary_iff.1 hy⟩
  let Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) ((𝓡∂ (n + 1)).boundary M')
      ((𝓡∂ (n + 1)).boundary (M ⊕ M')) k :=
    { toFun := boundarySumInr M
      invFun := g
      source := univ
      target := Subtype.val ⁻¹' range Sum.inr
      map_source' := fun y _ ↦ mem_range_self (y : M')
      map_target' := fun _ _ ↦ mem_univ _
      left_inv' := fun _ _ ↦ rfl
      right_inv' := by
        rintro ⟨_, hq⟩ ⟨y, rfl⟩
        rfl
      open_source := isOpen_univ
      open_target := isOpen_range_inr.preimage continuous_subtypeVal
      contMDiffOn_toFun := (contMDiff_iff_comp_subtypeVal_boundary.2
        (ContMDiff.inr.comp (isImmersion_subtypeVal_boundary (k := k) M').contMDiff)).contMDiffOn
      contMDiffOn_invFun := (contMDiff_iff_comp_subtypeVal_boundary.2
        ((contMDiff_const.sumElim contMDiff_id).comp
          (isImmersion_subtypeVal_boundary (k := k) (M ⊕ M')).contMDiff)).contMDiffOn }
  exact Φ.isLocalDiffeomorphAt _ _ _ (mem_univ x)

variable (k M M') in
/-- `Sum.elim (boundarySumInl M') (boundarySumInr M) : ∂M ⊕ ∂M' → ∂(M ⊕ M')` is a `C^k` local
diffeomorphism. -/
theorem isLocalDiffeomorph_sumElim_boundarySumInl_boundarySumInr :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) k
      (Sum.elim (boundarySumInl M') (boundarySumInr M) :
        (𝓡∂ (n + 1)).boundary M ⊕ (𝓡∂ (n + 1)).boundary M' → _)
  | .inl x => (isLocalDiffeomorph_boundarySumInl k M' x).of_comp_right
      (isLocalDiffeomorph_sumInl x)
  | .inr x => (isLocalDiffeomorph_boundarySumInr k M x).of_comp_right
      (isLocalDiffeomorph_sumInr x)

variable (k M M') in
/-- **The boundary of a disjoint union.** The `C^k` diffeomorphism `∂M ⊕ ∂M' ≃ ∂(M ⊕ M')` given by
the two inclusions, for Tau Ceti's boundary manifold structures. Its inverse is
`TauCeti.boundarySumSplit` (`TauCeti.boundarySumDiffeomorph_symm_apply`). -/
def boundarySumDiffeomorph :
    Diffeomorph (𝓡 n) (𝓡 n) ((𝓡∂ (n + 1)).boundary M ⊕ (𝓡∂ (n + 1)).boundary M')
      ((𝓡∂ (n + 1)).boundary (M ⊕ M')) k :=
  (isLocalDiffeomorph_sumElim_boundarySumInl_boundarySumInr k M M').diffeomorphOfBijective
    (coe_boundarySumSplit_symm (I := 𝓡∂ (n + 1)) (M := M) (M' := M') ▸
      boundarySumSplit.symm.bijective)

@[simp]
theorem boundarySumDiffeomorph_apply
    (s : (𝓡∂ (n + 1)).boundary M ⊕ (𝓡∂ (n + 1)).boundary M') :
    boundarySumDiffeomorph k M M' s = Sum.elim (boundarySumInl M') (boundarySumInr M) s := by
  rw [boundarySumDiffeomorph, IsLocalDiffeomorph.coe_diffeomorphOfBijective]

@[simp]
theorem boundarySumDiffeomorph_symm_apply (q : (𝓡∂ (n + 1)).boundary (M ⊕ M')) :
    (boundarySumDiffeomorph k M M').symm q = boundarySumSplit q := by
  conv_rhs => rw [← (boundarySumDiffeomorph k M M').symm_apply_apply (boundarySumSplit q)]
  rw [boundarySumDiffeomorph_apply, ← coe_boundarySumSplit_symm, Equiv.symm_apply_apply]

end TauCeti
