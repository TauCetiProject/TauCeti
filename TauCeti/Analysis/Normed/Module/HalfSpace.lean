/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Compactness.Compact

/-!
# Half-spaces of a real normed space

A strict half-space `{y | φ y < u}` cut out by a nonzero linear functional holds points of
arbitrarily large norm, and is therefore unbounded. Linearity alone suffices: `φ` need not be
continuous, so the results apply to a discontinuous functional on an infinite-dimensional space.
For such a `φ` the set need not be topologically open, which is why it is called strict rather
than open here.

The second part of the file describes interiors. A nonzero linear functional, again possibly
discontinuous, bounded below by `c` on a set exceeds `c` at every interior point of the set
(`TauCeti.lt_apply_of_mem_interior`). For continuous functionals it follows that the interior
of a finite intersection of closed half-spaces `{x | c i ≤ φ i x}` with nonzero `φ i` is the
intersection of the open ones (`TauCeti.interior_setOf_forall_le_apply`). The same holds for
the interior of an intersection of closed half-spaces `{x | 0 ≤ φ i x}` over a compact family of
indices `i ∈ S` on which `φ` depends continuously: as soon as no `φ i` vanishes, the interior is
the intersection `{x | ∀ i ∈ S, 0 < φ i x}` of the open half-spaces. Compactness makes this
intersection open; it is what identifies a closed convex cone given by infinitely many linear
inequalities, such as a cone of curvature tensors, with its strict counterpart.

## Main results

* `TauCeti.exists_apply_lt_and_lt_norm` and `TauCeti.exists_lt_apply_and_lt_norm` — either side
  of a nonzero linear functional holds points of arbitrarily large norm.
* `TauCeti.not_isBounded_halfSpace_lt` and `TauCeti.not_isBounded_halfSpace_gt` — either strict
  half-space is unbounded.
* `TauCeti.lt_apply_of_mem_interior` — a nonzero linear functional bounded below by `c` on a
  set exceeds `c` at its interior points.
* `TauCeti.interior_setOf_forall_le_apply` — the interior of a finite intersection of closed
  half-spaces is the intersection of the open ones.
* `TauCeti.isOpen_setOf_forall_mem_pos_apply` — over a compact continuous family of continuous
  functionals, the intersection of the open half-spaces is open.
* `TauCeti.interior_setOf_forall_mem_nonneg_apply` — the interior of the intersection of the
  closed half-spaces is the intersection of the open ones.
* `TauCeti.interior_setOf_forall_nonneg_apply` — the same for a continuous family indexed by a
  proper space that scales quadratically, `φ (c • v) = c ^ 2 • φ v`: the conditions on the unit
  sphere, which is compact, are those at every vector, respectively every nonzero vector.
* `TauCeti.isOpenEmbedding_val_val_halfSpace_pos` — the open half-space `{x | 0 < f x}` of the
  closed half-space `{x | 0 ≤ f x}` embeds openly into the ambient space.
* `TauCeti.locallyCompactSpace_halfSpace` — a closed half-space `{x | 0 ≤ f x}` of a
  finite-dimensional space is locally compact.
* `ContinuousLinearMap.interior_setOfPred_le` — in a real topological vector space, the
  interior of the closed half-space `{y | c ≤ ℓ y}` of a nonzero continuous functional is the
  open half-space `{y | c < ℓ y}`, and `ContinuousLinearMap.notMem_interior_setOfPred_le_iff`
  places the remaining points of the half-space on the hyperplane `ℓ = c`; dually,
  `ContinuousLinearMap.closure_setOfPred_lt` makes the open half-space dense in the closed one.
* `ContinuousLinearMap.exists_apply_eq_one` — a nonzero continuous functional takes the value `1`.
-/

public section

namespace TauCeti

open Bornology Filter Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A strict half-space contains points of arbitrarily large norm.** For a nonzero linear
functional `φ`, every bound `u` and every radius `R` admit a `y` with `φ y < u` and `R < ‖y‖`.
Linearity suffices; `φ` need not be continuous. -/
theorem exists_apply_lt_and_lt_norm {φ : E →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) (u R : ℝ) :
    ∃ y : E, φ y < u ∧ R < ‖y‖ := by
  obtain ⟨v, hv⟩ := LinearMap.surjective_iff_ne_zero.mpr hφ (-1)
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr <| by rintro rfl; simp at hv
  -- Walk along the ray `t • v`, where `φ = -t`, past both the bound `u` and the radius `R`.
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℝ, (R + 1) / ‖v‖ ≤ t ∧ |u| + 1 ≤ t :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  refine ⟨t • v, ?_, ?_⟩
  · simp only [map_smul, hv, smul_eq_mul, mul_neg_one]
    linarith [neg_abs_le u]
  · rw [norm_smul, Real.norm_of_nonneg (by linarith [abs_nonneg u])]
    linarith [(div_le_iff₀ hv0).mp ht1]

/-- **The other side of a nonzero linear functional also contains points of arbitrarily large
norm**: every bound `u` and radius `R` admit a `y` with `u < φ y` and `R < ‖y‖`. -/
theorem exists_lt_apply_and_lt_norm {φ : E →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) (u R : ℝ) :
    ∃ y : E, u < φ y ∧ R < ‖y‖ := by
  simpa using exists_apply_lt_and_lt_norm (neg_ne_zero.mpr hφ) (-u) R

/-- **A strict half-space cut out by a nonzero linear functional is unbounded.** No radius bounds
`{y | φ y < u}`. Linearity suffices; `φ` need not be continuous. -/
theorem not_isBounded_halfSpace_lt {φ : E →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) (u : ℝ) :
    ¬ IsBounded {y | φ y < u} := by
  rw [isBounded_iff_forall_norm_le]
  push Not
  exact exists_apply_lt_and_lt_norm hφ u

/-- **The half-space on the other side of a nonzero linear functional is unbounded.** No radius
bounds `{y | u < φ y}` either. Linearity suffices; `φ` need not be continuous. -/
theorem not_isBounded_halfSpace_gt {φ : E →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) (u : ℝ) :
    ¬ IsBounded {y | u < φ y} := by
  simpa using not_isBounded_halfSpace_lt (neg_ne_zero.mpr hφ) (-u)

/-! ### Interior points and supporting half-spaces -/

/-- **Interior points lie strictly inside a supporting half-space.** If a nonzero linear
functional `φ` is at least `c` on a set `s`, it is greater than `c` at every interior point of
`s`. -/
theorem lt_apply_of_mem_interior {s : Set E} {φ : E →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) {c : ℝ}
    (hs : ∀ y ∈ s, c ≤ φ y) {x : E} (hx : x ∈ interior s) : c < φ x := by
  -- A nonzero functional is open onto `ℝ`, so it maps `interior s` into `interior (Ici c)`.
  have himage : φ '' s ⊆ Ici c := image_subset_iff.2 fun y hy ↦ mem_Ici.2 (hs y hy)
  rw [← mem_Ioi, ← interior_Ici]
  exact interior_mono himage <|
    (φ.isOpenMap_of_finiteDimensional (LinearMap.surjective hφ)).image_interior_subset s
      ⟨x, hx, rfl⟩

/-- **The interior of a finite intersection of closed half-spaces.** If no `φ i` vanishes, the
interior of `{x | ∀ i, c i ≤ φ i x}` is `{x | ∀ i, c i < φ i x}`. -/
theorem interior_setOf_forall_le_apply {ι : Type*} [Finite ι] {φ : ι → StrongDual ℝ E}
    (hφ : ∀ i, φ i ≠ 0) (c : ι → ℝ) :
    interior {x | ∀ i, c i ≤ φ i x} = {x | ∀ i, c i < φ i x} := by
  refine Subset.antisymm (fun _ hx i ↦
    lt_apply_of_mem_interior (s := {x | ∀ i, c i ≤ φ i x})
      (ContinuousLinearMap.coe_injective.ne (hφ i)) (fun _ hy ↦ hy i) hx) ?_
  refine interior_maximal (fun _ hx i ↦ (hx i).le) ?_
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (φ i).continuous

/-! ### Intersections of half-spaces over a compact family -/

section Compact

variable {ι : Type*} [TopologicalSpace ι] {S : Set ι} {φ : ι → StrongDual ℝ E}

/-- **Over a compact family, the intersection of open half-spaces is open.** If `φ` depends
continuously on `i` in the compact set `S`, then `{x | ∀ i ∈ S, 0 < φ i x}` is open. -/
theorem isOpen_setOf_forall_mem_pos_apply (hS : IsCompact S) (hφ : ContinuousOn φ S) :
    IsOpen {x | ∀ i ∈ S, 0 < φ i x} := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hcont : Continuous fun p : E × S ↦ φ p.2 p.1 :=
    (hφ.domRestrict.comp continuous_snd).clm_apply continuous_fst
  -- The tube lemma over the compact space `S`.
  simpa [Subtype.forall] using
    isOpen_forall_prodMk_mem (ι := (id : S → S)) continuous_id (isOpen_lt continuous_const hcont)

/-- **The interior of an intersection of closed half-spaces over a compact family.** If `φ`
depends continuously on `i` in the compact set `S` and no `φ i` with `i ∈ S` vanishes, then the
interior of `{x | ∀ i ∈ S, 0 ≤ φ i x}` is `{x | ∀ i ∈ S, 0 < φ i x}`. -/
theorem interior_setOf_forall_mem_nonneg_apply (hS : IsCompact S) (hφ : ContinuousOn φ S)
    (hφ₀ : ∀ i ∈ S, φ i ≠ 0) :
    interior {x | ∀ i ∈ S, 0 ≤ φ i x} = {x | ∀ i ∈ S, 0 < φ i x} :=
  Subset.antisymm
    (fun _ hx i hi ↦ lt_apply_of_mem_interior (s := {x | ∀ i ∈ S, 0 ≤ φ i x})
      (ContinuousLinearMap.coe_injective.ne (hφ₀ i hi)) (fun _ hy ↦ hy i hi) hx)
    ((isOpen_setOf_forall_mem_pos_apply hS hφ).subset_interior_iff.mpr fun _ hx i hi ↦
      (hx i hi).le)

end Compact

/-! ### Quadratically homogeneous families -/

section Homogeneous

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : F → StrongDual ℝ E}

/-- For a family of functionals scaling as `φ (c • v) = c ^ 2 • φ v`, nonnegativity on the unit
sphere is nonnegativity everywhere. -/
theorem setOf_forall_mem_sphere_nonneg_apply (hφ : ∀ (c : ℝ) v, φ (c • v) = c ^ 2 • φ v) :
    {x | ∀ v ∈ Metric.sphere (0 : F) 1, 0 ≤ φ v x} = {x | ∀ v, 0 ≤ φ v x} := by
  refine Subset.antisymm (fun x hx v ↦ ?_) fun x hx v _ ↦ hx v
  rcases eq_or_ne v 0 with rfl | hv
  · simp [show φ 0 = 0 by simpa using hφ 0 0]
  have h := hx (‖v‖⁻¹ • v)
    (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hv))
  rw [hφ, smul_apply, smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h (pow_pos (inv_pos.mpr (norm_pos_iff.mpr hv)) 2)

/-- For a family of functionals scaling as `φ (c • v) = c ^ 2 • φ v`, positivity on the unit sphere
is positivity at every nonzero vector. -/
theorem setOf_forall_mem_sphere_pos_apply (hφ : ∀ (c : ℝ) v, φ (c • v) = c ^ 2 • φ v) :
    {x | ∀ v ∈ Metric.sphere (0 : F) 1, 0 < φ v x} = {x | ∀ v ≠ 0, 0 < φ v x} := by
  refine Subset.antisymm (fun x hx v hv ↦ ?_) fun x hx v hv ↦ hx v (by rintro rfl; simp at hv)
  have h := hx (‖v‖⁻¹ • v)
    (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hv))
  rw [hφ, smul_apply, smul_eq_mul] at h
  exact pos_of_mul_pos_right h (by positivity)

/-- **The interior of the cone cut out by a quadratically homogeneous family.** If `φ` is
continuous on a proper space (for instance a finite-dimensional one), scales as
`φ (c • v) = c ^ 2 • φ v`, and `φ v ≠ 0` for `v ≠ 0`, then the interior of
`{x | ∀ v, 0 ≤ φ v x}` is `{x | ∀ v ≠ 0, 0 < φ v x}`. -/
theorem interior_setOf_forall_nonneg_apply [ProperSpace F] (hcont : Continuous φ)
    (hφ : ∀ (c : ℝ) v, φ (c • v) = c ^ 2 • φ v) (hφ₀ : ∀ v ≠ 0, φ v ≠ 0) :
    interior {x | ∀ v, 0 ≤ φ v x} = {x | ∀ v ≠ 0, 0 < φ v x} := by
  rw [← setOf_forall_mem_sphere_nonneg_apply hφ, ← setOf_forall_mem_sphere_pos_apply hφ]
  exact interior_setOf_forall_mem_nonneg_apply (isCompact_sphere 0 1) hcont.continuousOn
    fun v hv ↦ hφ₀ v (by rintro rfl; simp at hv)

end Homogeneous

/-! ### Topology of a closed half-space -/

/-- **The open half-space of a closed half-space embeds openly into the ambient space.** The
inclusion of `{x | 0 < f x}`, as a subspace of the closed half-space `H = {x | 0 ≤ f x}`, into `E`
is an open embedding: its range is the open half-space `{y | 0 < f y}` of `E`. -/
theorem isOpenEmbedding_val_val_halfSpace_pos {f : StrongDual ℝ E} :
    IsOpenEmbedding fun z : {x : ↥{x : E | 0 ≤ f x} | 0 < f x} ↦ (z.val : E) := by
  refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
  have : range (fun z : {x : ↥{x : E | 0 ≤ f x} | 0 < f x} ↦ (z.val : E)) = {y : E | 0 < f y} := by
    ext y
    refine ⟨?_, fun (hy : 0 < f y) ↦ ⟨⟨⟨y, hy.le⟩, hy⟩, rfl⟩⟩
    rintro ⟨z, rfl⟩
    exact z.property
  rw [this]
  exact isOpen_lt continuous_const f.continuous

/-- A closed half-space `{x | 0 ≤ f x}` of a finite-dimensional real normed space is locally
compact. -/
instance locallyCompactSpace_halfSpace [FiniteDimensional ℝ E] {f : StrongDual ℝ E} :
    LocallyCompactSpace ↥{x : E | 0 ≤ f x} :=
  (isClosed_le continuous_const f.continuous).locallyCompactSpace

end TauCeti

/-! ### The half-space of a single functional -/

namespace ContinuousLinearMap

open Set

/-- A nonzero continuous linear functional takes the value `1`. -/
theorem exists_apply_eq_one {R M : Type*} [DivisionSemiring R] [TopologicalSpace R]
    [AddCommMonoid M] [TopologicalSpace M] [Module R M] {ℓ : M →L[R] R} (hℓ : ℓ ≠ 0) :
    ∃ e, ℓ e = 1 :=
  LinearMap.surjective_iff_ne_zero.mpr (coe_injective.ne hℓ) 1

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [ContinuousAdd E] [Module ℝ E]
  [ContinuousSMul ℝ E]

/-- The interior of the closed half-space `{y | c ≤ ℓ y}` of a nonzero continuous linear
functional `ℓ` is the open half-space `{y | c < ℓ y}`. -/
@[simp]
theorem interior_setOfPred_le (ℓ : StrongDual ℝ E) (hℓ : ℓ ≠ 0) (c : ℝ) :
    interior {y | c ≤ ℓ y} = {y | c < ℓ y} := by
  have h := (ℓ.isOpenMap_of_ne_zero hℓ).preimage_interior_eq_interior_preimage ℓ.continuous
    (Ici c)
  rw [interior_Ici] at h
  exact h.symm

/-- The open half-space `{y | c < ℓ y}` of a nonzero continuous linear functional `ℓ` is dense in
the closed half-space `{y | c ≤ ℓ y}`. -/
@[simp]
theorem closure_setOfPred_lt (ℓ : StrongDual ℝ E) (hℓ : ℓ ≠ 0) (c : ℝ) :
    closure {y | c < ℓ y} = {y | c ≤ ℓ y} := by
  have h := (ℓ.isOpenMap_of_ne_zero hℓ).preimage_closure_eq_closure_preimage ℓ.continuous
    (Ioi c)
  rw [closure_Ioi] at h
  exact h.symm

/-- A point of the closed half-space `{y | c ≤ ℓ y}` lies outside its interior exactly when the
functional `ℓ` is nonzero and the point lies on the hyperplane `ℓ = c`. For `ℓ = 0` the
half-space is empty or the whole space, and has no such points. -/
theorem notMem_interior_setOfPred_le_iff (ℓ : StrongDual ℝ E) {c : ℝ} {y : E} (hy : c ≤ ℓ y) :
    y ∉ interior {y | c ≤ ℓ y} ↔ ℓ ≠ 0 ∧ ℓ y = c := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    rw [show {y : E | c ≤ (0 : StrongDual ℝ E) y} = univ from
      eq_univ_of_forall fun z => by simpa using hy, interior_univ]
    simp
  rw [ℓ.interior_setOfPred_le hℓ, mem_ofPred_eq, not_lt]
  exact ⟨fun h => ⟨hℓ, le_antisymm h hy⟩, fun h => h.2.le⟩

end ContinuousLinearMap
