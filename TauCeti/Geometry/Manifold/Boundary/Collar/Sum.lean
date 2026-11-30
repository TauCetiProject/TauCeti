/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.Boundary.SmoothMap
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sum

/-!
# The boundary and the collars of a disjoint union

Let `M` and `M'` be `C^k` manifolds with boundary modelled on the half-space `𝓡∂ (n + 1)`. Mathlib
computes the boundary of the disjoint union as a set,
`∂(M ⊕ M') = inl '' ∂M ∪ inr '' ∂M'` (`ModelWithCorners.boundary_disjointUnion`). Here the
boundaries carry Tau Ceti's boundary manifold structure (`TauCeti.boundaryChartedSpace`), and:

* the inclusions `∂M → ∂(M ⊕ M')`, `∂M' → ∂(M ⊕ M')` (`TauCeti.boundarySumInl`,
  `TauCeti.boundarySumInr`) are `C^k` local diffeomorphisms
  (`TauCeti.isLocalDiffeomorph_boundarySumInl`, `TauCeti.isLocalDiffeomorph_boundarySumInr`);
* together they give a `C^k` diffeomorphism `∂M ⊕ ∂M' ≃ ∂(M ⊕ M')`
  (`TauCeti.boundarySumDiffeomorph`), with explicit inverse `TauCeti.boundarySumSplit`;
* smooth collars `c` of `M` and `c'` of `M'` give the smooth collar `c ⊕ c'` of `M ⊕ M'`
  (`TauCeti.SmoothCollar.sum`), which is `c` on `∂M × [0, 1)` and `c'` on `∂M' × [0, 1)`.

This is the disjoint-union statement of GeometricTopology Layer 1.1 ("collars of a disjoint union
are the disjoint unions of collars").
-/

public section

noncomputable section

open Function Set

open scoped Manifold ContDiff

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

variable {n : ℕ} {k : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (n + 1)) M']

/-! ### Boundary points of a disjoint union -/

/-- `inl x` is a boundary point of `M ⊕ M'` exactly when `x` is a boundary point of `M`. -/
theorem sumInl_mem_boundary_iff {x : M} :
    (Sum.inl x : M ⊕ M') ∈ (𝓡∂ (n + 1)).boundary (M ⊕ M') ↔
      x ∈ (𝓡∂ (n + 1)).boundary M := by
  simp [ModelWithCorners.boundary_disjointUnion]

/-- `inr x` is a boundary point of `M ⊕ M'` exactly when `x` is a boundary point of `M'`. -/
theorem sumInr_mem_boundary_iff {x : M'} :
    (Sum.inr x : M ⊕ M') ∈ (𝓡∂ (n + 1)).boundary (M ⊕ M') ↔
      x ∈ (𝓡∂ (n + 1)).boundary M' := by
  simp [ModelWithCorners.boundary_disjointUnion]

variable (M') in
/-- The inclusion `∂M → ∂(M ⊕ M')`, `x ↦ inl x`. -/
@[expose] def boundarySumInl (x : (𝓡∂ (n + 1)).boundary M) : (𝓡∂ (n + 1)).boundary (M ⊕ M') :=
  ⟨Sum.inl x, sumInl_mem_boundary_iff.2 x.property⟩

variable (M) in
/-- The inclusion `∂M' → ∂(M ⊕ M')`, `x ↦ inr x`. -/
@[expose] def boundarySumInr (x : (𝓡∂ (n + 1)).boundary M') : (𝓡∂ (n + 1)).boundary (M ⊕ M') :=
  ⟨Sum.inr x, sumInr_mem_boundary_iff.2 x.property⟩

@[simp]
theorem coe_boundarySumInl (x : (𝓡∂ (n + 1)).boundary M) :
    (boundarySumInl M' x : M ⊕ M') = Sum.inl (x : M) :=
  rfl

@[simp]
theorem coe_boundarySumInr (x : (𝓡∂ (n + 1)).boundary M') :
    (boundarySumInr M x : M ⊕ M') = Sum.inr (x : M') :=
  rfl

/-- The splitting `∂(M ⊕ M') → ∂M ⊕ ∂M'` of a boundary point of the disjoint union according to
the summand it lies in, inverse to `Sum.elim (boundarySumInl M') (boundarySumInr M)`. -/
@[expose] def boundarySumSplit :
    (𝓡∂ (n + 1)).boundary (M ⊕ M') → (𝓡∂ (n + 1)).boundary M ⊕ (𝓡∂ (n + 1)).boundary M'
  | ⟨.inl x, h⟩ => .inl ⟨x, sumInl_mem_boundary_iff.1 h⟩
  | ⟨.inr x, h⟩ => .inr ⟨x, sumInr_mem_boundary_iff.1 h⟩

@[simp]
theorem boundarySumSplit_boundarySumInl (x : (𝓡∂ (n + 1)).boundary M) :
    boundarySumSplit (boundarySumInl M' x) = .inl x :=
  rfl

@[simp]
theorem boundarySumSplit_boundarySumInr (x : (𝓡∂ (n + 1)).boundary M') :
    boundarySumSplit (boundarySumInr M x) = .inr x :=
  rfl

@[simp]
theorem sumElim_boundarySumSplit (q : (𝓡∂ (n + 1)).boundary (M ⊕ M')) :
    Sum.elim (boundarySumInl M') (boundarySumInr M) (boundarySumSplit q) = q := by
  obtain ⟨x | x, h⟩ := q <;> rfl

@[simp]
theorem boundarySumSplit_sumElim
    (s : (𝓡∂ (n + 1)).boundary M ⊕ (𝓡∂ (n + 1)).boundary M') :
    boundarySumSplit (Sum.elim (boundarySumInl M') (boundarySumInr M) s) = s := by
  obtain x | x := s <;> rfl

/-- Every boundary point of `M ⊕ M'` lies in the image of `∂M` or of `∂M'`. -/
theorem boundarySumInl_or_boundarySumInr (q : (𝓡∂ (n + 1)).boundary (M ⊕ M')) :
    (∃ x, boundarySumInl M' x = q) ∨ ∃ x, boundarySumInr M x = q := by
  rw [← sumElim_boundarySumSplit q]
  obtain x | x := boundarySumSplit q
  · exact .inl ⟨x, rfl⟩
  · exact .inr ⟨x, rfl⟩

/-! ### The boundary of a disjoint union as a manifold -/

variable [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k M']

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
    (bijective_iff_has_inverse.2 ⟨boundarySumSplit, boundarySumSplit_sumElim,
      sumElim_boundarySumSplit⟩)

@[simp]
theorem boundarySumDiffeomorph_apply
    (s : (𝓡∂ (n + 1)).boundary M ⊕ (𝓡∂ (n + 1)).boundary M') :
    boundarySumDiffeomorph k M M' s = Sum.elim (boundarySumInl M') (boundarySumInr M) s := by
  rw [boundarySumDiffeomorph, IsLocalDiffeomorph.coe_diffeomorphOfBijective]

@[simp]
theorem boundarySumDiffeomorph_symm_apply (q : (𝓡∂ (n + 1)).boundary (M ⊕ M')) :
    (boundarySumDiffeomorph k M M').symm q = boundarySumSplit q := by
  conv_rhs => rw [← (boundarySumDiffeomorph k M M').symm_apply_apply (boundarySumSplit q)]
  rw [boundarySumDiffeomorph_apply, sumElim_boundarySumSplit]

/-! ### Collars of a disjoint union -/

namespace SmoothCollar

/-- **The collar of a disjoint union.** Smooth collars `c` of `M` and `c'` of `M'` give the smooth
collar of `M ⊕ M'` that is `c` on `∂M × [0, 1)` and `c'` on `∂M' × [0, 1)`. -/
@[expose] def sum (c : SmoothCollar n k M) (c' : SmoothCollar n k M') :
    SmoothCollar n k (M ⊕ M') where
  toFun p := Sum.elim (fun x ↦ Sum.inl (c (x, p.2))) (fun x ↦ Sum.inr (c' (x, p.2)))
    (boundarySumSplit p.1)
  isLocalDiffeomorph' := by
    rintro ⟨q, t⟩
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := boundarySumInl_or_boundarySumInr q
    · exact IsLocalDiffeomorphAt.of_comp_right (e := Prod.map (boundarySumInl M') id)
        ((c.isLocalDiffeomorph (x, t)).comp (hg := isLocalDiffeomorph_sumInl _))
        ((isLocalDiffeomorph_boundarySumInl k M' x).prodMap
          ((Diffeomorph.refl _ _ _).isLocalDiffeomorph t))
    · exact IsLocalDiffeomorphAt.of_comp_right (e := Prod.map (boundarySumInr M) id)
        ((c'.isLocalDiffeomorph (x, t)).comp (hg := isLocalDiffeomorph_sumInr _))
        ((isLocalDiffeomorph_boundarySumInr k M x).prodMap
          ((Diffeomorph.refl _ _ _).isLocalDiffeomorph t))
  injective' := by
    rintro ⟨q, t⟩ ⟨q', t'⟩ h
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := boundarySumInl_or_boundarySumInr q <;>
    obtain ⟨x', rfl⟩ | ⟨x', rfl⟩ := boundarySumInl_or_boundarySumInr q' <;>
    simp only [boundarySumSplit_boundarySumInl, boundarySumSplit_boundarySumInr, Sum.elim_inl,
      Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (c.injective h)
      rfl
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (c'.injective h)
      rfl
  apply_zero' q := by
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := boundarySumInl_or_boundarySumInr q
    · simp
    · simp

variable (c : SmoothCollar n k M) (c' : SmoothCollar n k M')

@[simp]
theorem sum_apply_boundarySumInl (x : (𝓡∂ (n + 1)).boundary M) (t : normalIioOpens 1) :
    c.sum c' (boundarySumInl M' x, t) = Sum.inl (c (x, t)) :=
  rfl

@[simp]
theorem sum_apply_boundarySumInr (x : (𝓡∂ (n + 1)).boundary M') (t : normalIioOpens 1) :
    c.sum c' (boundarySumInr M x, t) = Sum.inr (c' (x, t)) :=
  rfl

end SmoothCollar

end TauCeti
