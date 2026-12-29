/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.RicciFlow.Spacetime.Worldline
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction
import TauCeti.Geometry.Manifold.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.IntegralCurve.Basic

/-!
# Maps between spacetime clocks

A map `f` between two spacetimes is *time-preserving* when `t' ∘ f = t`, and
*`∂ₜ`-preserving* when its differential carries `∂ₜ` to `∂'ₜ`. Isometries of Ricci flow
spacetimes, and the comparison maps between two Ricci flow spacetimes, have both properties.
This file develops the temporal half of that theory over `TauCeti.SpacetimeClock`, where no
metric is involved.

A map with both properties carries integral curves of `∂ₜ` to integral curves of `∂'ₜ`, so it
carries worldlines to worldlines (`SpacetimeClock.IsTimeVectorPreserving.apply_worldline`).
Hence survival intervals can only grow (`IsTimeVectorPreserving.worldlineInterval_subset`), a
point whose image has a bad worldline has a bad worldline itself, images of product domains are
product domains, and the image of a worldline image lies in the worldline image of the image of
the starting set. For a diffeomorphism with both properties these become equalities, and such
self-diffeomorphisms form a subgroup `SpacetimeClock.autSubgroup` of the diffeomorphism group.
Every isometry of a Ricci flow spacetime is such an automorphism of its clock.

The restriction `SpacetimeClock.restrict` of a clock to an open subset is again a clock, and its
inclusion is time- and `∂ₜ`-preserving. So a point survives in the open subset at most as long as
in the ambient spacetime, and while it survives there its worldline is the ambient one
(`SpacetimeClock.coe_worldline_restrict`).

The property of being `∂ₜ`-preserving needs no separate differentiability hypothesis: at a point
where `f` is not differentiable, Mathlib's `mfderiv` is zero, while `∂'ₜ` never vanishes
(`IsTimeVectorPreserving.mdifferentiableAt`).

## References

* R. H. Bamler and B. Kleiner, *Uniqueness and stability of Ricci flow through singularities*,
  Definitions 6.16 and 6.18.
* B. Kleiner and J. Lott, *Singular Ricci flows I*, Definitions 1.2 and 1.11.
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SpacetimeClock

variable {n n' n'' : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (n' + 1)) M']
  [IsManifold (𝓡∂ (n' + 1)) ∞ M']
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace (EuclideanHalfSpace (n'' + 1)) M'']
  [IsManifold (𝓡∂ (n'' + 1)) ∞ M'']
  (C : SpacetimeClock n M) (C' : SpacetimeClock n' M') (C'' : SpacetimeClock n'' M'')

/-- A map between spacetimes is *time-preserving* when it preserves absolute time,
`t' ∘ f = t`. -/
@[mk_iff]
structure IsTimePreserving (f : M → M') : Prop where
  /-- The image of a point has the same time as the point. -/
  time_apply (x : M) : C'.time (f x) = C.time x

/-- A map between spacetimes is *`∂ₜ`-preserving* when its differential carries the time vector
field of the source to the time vector field of the target, `f_* ∂ₜ = ∂'ₜ`. -/
@[mk_iff]
structure IsTimeVectorPreserving (f : M → M') : Prop where
  /-- The differential carries `∂ₜ` at `x` to `∂'ₜ` at `f x`. -/
  mfderiv_timeVector (x : M) :
    mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) f x (C.timeVector x) = C'.timeVector (f x)

variable {C C' C''} {f : M → M'} {g : M' → M''} {x : M} {t : ℝ} {J : Set ℝ} {S X : Set M}
  {γ : ℝ → M}

/-! ## Time-preserving maps -/

/-- The identity is time-preserving. -/
theorem isTimePreserving_id : C.IsTimePreserving C id :=
  ⟨fun _ ↦ rfl⟩

/-- A composition of time-preserving maps is time-preserving. -/
theorem IsTimePreserving.comp (hg : C'.IsTimePreserving C'' g) (hf : C.IsTimePreserving C' f) :
    C.IsTimePreserving C'' (g ∘ f) :=
  ⟨fun x ↦ (hg.time_apply (f x)).trans (hf.time_apply x)⟩

/-- A time-preserving map carries `ker dt` into `ker dt'`: where it is differentiable, its
differential preserves the time components of tangent vectors, `dt'(df v) = dt v`. -/
theorem IsTimePreserving.mvfderiv_time_mfderiv (hf : C.IsTimePreserving C' f)
    (hfx : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) f x) (v : TangentSpace (𝓡∂ (n + 1)) x) :
    mvfderiv (𝓡∂ (n' + 1)) C'.time (f x) (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) f x v) =
      mvfderiv (𝓡∂ (n + 1)) C.time x v := by
  rw [← mvfderiv_comp_apply x (C'.contMDiff_time.mdifferentiable (by simp) (f x)) hfx]
  congr 2
  exact funext hf.time_apply

/-! ## `∂ₜ`-preserving maps -/

/-- A `∂ₜ`-preserving map is differentiable: otherwise its differential would vanish, while
`∂'ₜ` is nowhere zero. -/
theorem IsTimeVectorPreserving.mdifferentiableAt (hf : C.IsTimeVectorPreserving C' f) (x : M) :
    MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) f x := by
  by_contra h
  have hx := hf.mfderiv_timeVector x
  rw [mfderiv_zero_of_not_mdifferentiableAt h] at hx
  have h₁ := C'.mvfderiv_time_timeVector (f x)
  rw [← hx] at h₁
  simp at h₁

/-- A `∂ₜ`-preserving map is differentiable everywhere. -/
theorem IsTimeVectorPreserving.mdifferentiable (hf : C.IsTimeVectorPreserving C' f) :
    MDifferentiable (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) f :=
  hf.mdifferentiableAt

/-- The identity is `∂ₜ`-preserving. -/
theorem isTimeVectorPreserving_id : C.IsTimeVectorPreserving C id :=
  ⟨fun x ↦ by rw [mfderiv_id, ContinuousLinearMap.id_apply, id_eq]⟩

/-- A composition of `∂ₜ`-preserving maps is `∂ₜ`-preserving. -/
theorem IsTimeVectorPreserving.comp (hg : C'.IsTimeVectorPreserving C'' g)
    (hf : C.IsTimeVectorPreserving C' f) : C.IsTimeVectorPreserving C'' (g ∘ f) :=
  ⟨fun x ↦ by
    rw [mfderiv_comp_apply x (hg.mdifferentiableAt (f x)) (hf.mdifferentiableAt x),
      hf.mfderiv_timeVector, hg.mfderiv_timeVector, Function.comp_apply]⟩

/-- A `∂ₜ`-preserving map carries integral curves of `∂ₜ` to integral curves of `∂'ₜ`. -/
theorem IsTimeVectorPreserving.isMIntegralCurveOn_comp (hf : C.IsTimeVectorPreserving C' f)
    (hγ : IsMIntegralCurveOn γ C.timeVector J) : IsMIntegralCurveOn (f ∘ γ) C'.timeVector J :=
  hγ.map_of_mfderiv_eq (fun _ _ ↦ hf.mdifferentiableAt _) (fun _ _ ↦ hf.mfderiv_timeVector _)

/-! ## Worldlines under maps -/

/-- **Survival is preserved by maps.** Under a time- and `∂ₜ`-preserving map, the image of a
point survives at least as long as the point itself. -/
theorem IsTimeVectorPreserving.worldlineInterval_subset (hf : C.IsTimeVectorPreserving C' f)
    (hft : C.IsTimePreserving C' f) (x : M) :
    C.worldlineInterval x ⊆ C'.worldlineInterval (f x) := by
  intro t ht
  obtain ⟨γ, hbase, hγ⟩ := C.mem_worldlineInterval_iff.mp ht
  rw [mem_worldlineInterval_iff, hft.time_apply]
  exact ⟨f ∘ γ, by rw [Function.comp_apply, hbase], hf.isMIntegralCurveOn_comp hγ⟩

/-- **Maps carry worldlines to worldlines.** A time- and `∂ₜ`-preserving map sends the point
of the worldline of `x` at a survival time `t` to the point of the worldline of `f x` at `t`. -/
theorem IsTimeVectorPreserving.apply_worldline [T2Space M'] (hf : C.IsTimeVectorPreserving C' f)
    (hft : C.IsTimePreserving C' f) (ht : t ∈ C.worldlineInterval x) :
    f (C.worldline x t) = C'.worldline (f x) t := by
  obtain ⟨γ, hbase, hγ, heq⟩ := C.exists_isMIntegralCurveOn_worldline_eq ht
  rw [heq]
  refine C'.eqOn_worldline (x := f x) (γ := f ∘ γ) ordConnected_uIcc ?_
    (hf.isMIntegralCurveOn_comp hγ) ?_ right_mem_uIcc
  · rw [hft.time_apply]
    exact left_mem_uIcc
  · rw [hft.time_apply, Function.comp_apply, hbase]

/-- A point whose image under a time- and `∂ₜ`-preserving map has a bad worldline has a bad
worldline itself: its worldline is born no earlier than that of its image. -/
theorem IsTimeVectorPreserving.isBadWorldline_of_apply (hf : C.IsTimeVectorPreserving C' f)
    (hft : C.IsTimePreserving C' f) (h : C'.IsBadWorldline (f x)) : C.IsBadWorldline x := by
  rw [isBadWorldline_iff] at h ⊢
  exact h.trans_le (csInf_le_csInf (bddBelow_Ici.mono (C'.worldlineInterval_subset_Ici (f x)))
    ⟨_, C.time_mem_worldlineInterval x⟩ (hf.worldlineInterval_subset hft x))

/-- The image of a worldline image under a time- and `∂ₜ`-preserving map lies in the worldline
image of the image of the starting set, over the same times. -/
theorem IsTimeVectorPreserving.image_worldlineImage_subset [T2Space M']
    (hf : C.IsTimeVectorPreserving C' f) (hft : C.IsTimePreserving C' f) (S : Set M)
    (J : Set ℝ) : f '' C.worldlineImage S J ⊆ C'.worldlineImage (f '' S) J := by
  rintro _ ⟨_, hy, rfl⟩
  obtain ⟨x, hx, t, ⟨ht, hs⟩, rfl⟩ := C.mem_worldlineImage_iff.mp hy
  exact C'.mem_worldlineImage_iff.mpr ⟨f x, mem_image_of_mem f hx, t,
    ⟨ht, hf.worldlineInterval_subset hft x hs⟩, (hf.apply_worldline hft hs).symm⟩

/-- The image of a product domain under a time- and `∂ₜ`-preserving map is a product domain
over the same interval. -/
theorem IsProductDomain.image [T2Space M'] (hX : C.IsProductDomain X J)
    (hf : C.IsTimeVectorPreserving C' f) (hft : C.IsTimePreserving C' f) :
    C'.IsProductDomain (f '' X) J where
  ordConnected := hX.ordConnected
  mapsTo_time := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hft.time_apply]
    exact hX.mapsTo_time hx
  survives := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hX.survives hx).trans (hf.worldlineInterval_subset hft x)
  worldline_mem := by
    rintro _ ⟨x, hx, rfl⟩ t ht
    rw [← hf.apply_worldline hft (hX.survives hx ht)]
    exact mem_image_of_mem f (hX.worldline_mem hx ht)

/-! ## Isomorphisms -/

section Diffeomorph

variable {Φ : M ≃ₘ^∞⟮𝓡∂ (n + 1), 𝓡∂ (n' + 1)⟯ M'}

/-- The inverse of a time-preserving diffeomorphism is time-preserving. -/
theorem IsTimePreserving.symm (hΦ : C.IsTimePreserving C' Φ) : C'.IsTimePreserving C Φ.symm :=
  ⟨fun y ↦ by rw [← hΦ.time_apply, Φ.apply_symm_apply]⟩

/-- The inverse of a `∂ₜ`-preserving diffeomorphism is `∂ₜ`-preserving. -/
theorem IsTimeVectorPreserving.symm (hΦ : C.IsTimeVectorPreserving C' Φ) :
    C'.IsTimeVectorPreserving C Φ.symm :=
  ⟨Φ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq (by simp) hΦ.mfderiv_timeVector⟩

/-- A time- and `∂ₜ`-preserving diffeomorphism preserves survival intervals. -/
theorem IsTimeVectorPreserving.worldlineInterval_apply (hΦ : C.IsTimeVectorPreserving C' Φ)
    (hΦt : C.IsTimePreserving C' Φ) (x : M) :
    C'.worldlineInterval (Φ x) = C.worldlineInterval x := by
  refine Subset.antisymm ?_ (hΦ.worldlineInterval_subset hΦt x)
  simpa only [Φ.symm_apply_apply] using hΦ.symm.worldlineInterval_subset hΦt.symm (Φ x)

/-- A time- and `∂ₜ`-preserving diffeomorphism preserves bad worldlines. -/
theorem IsTimeVectorPreserving.isBadWorldline_apply_iff (hΦ : C.IsTimeVectorPreserving C' Φ)
    (hΦt : C.IsTimePreserving C' Φ) : C'.IsBadWorldline (Φ x) ↔ C.IsBadWorldline x := by
  rw [isBadWorldline_iff, isBadWorldline_iff, hΦ.worldlineInterval_apply hΦt]

variable [T2Space M']

/-- A time- and `∂ₜ`-preserving diffeomorphism carries worldline images to worldline images. -/
theorem IsTimeVectorPreserving.image_worldlineImage (hΦ : C.IsTimeVectorPreserving C' Φ)
    (hΦt : C.IsTimePreserving C' Φ) (S : Set M) (J : Set ℝ) :
    Φ '' C.worldlineImage S J = C'.worldlineImage (Φ '' S) J := by
  have : T2Space M := Φ.toHomeomorph.symm.t2Space
  refine Subset.antisymm (hΦ.image_worldlineImage_subset hΦt S J) ?_
  have h := image_mono (f := Φ) (hΦ.symm.image_worldlineImage_subset hΦt.symm (Φ '' S) J)
  rwa [Φ.image_symm_image, Φ.symm_image_image] at h

/-- A time- and `∂ₜ`-preserving diffeomorphism carries product domains exactly to product
domains. -/
theorem IsTimeVectorPreserving.isProductDomain_image_iff (hΦ : C.IsTimeVectorPreserving C' Φ)
    (hΦt : C.IsTimePreserving C' Φ) :
    C'.IsProductDomain (Φ '' X) J ↔ C.IsProductDomain X J := by
  have : T2Space M := Φ.toHomeomorph.symm.t2Space
  refine ⟨fun h ↦ ?_, fun h ↦ h.image hΦ hΦt⟩
  simpa only [Φ.symm_image_image] using h.image hΦ.symm hΦt.symm

end Diffeomorph

/-! ## Automorphisms -/

variable (C) in
/-- The automorphisms of a spacetime clock: the time- and `∂ₜ`-preserving self-diffeomorphisms
of the spacetime, a subgroup of the diffeomorphism group. -/
def autSubgroup : Subgroup (M ≃ₘ^∞⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M) where
  carrier := {Φ | C.IsTimePreserving C Φ ∧ C.IsTimeVectorPreserving C Φ}
  one_mem' := ⟨isTimePreserving_id, isTimeVectorPreserving_id⟩
  mul_mem' hΦ hΨ := ⟨hΦ.1.comp hΨ.1, hΦ.2.comp hΨ.2⟩
  inv_mem' hΦ := ⟨hΦ.1.symm, hΦ.2.symm⟩

/-- Membership in the automorphism subgroup. -/
@[simp]
theorem mem_autSubgroup_iff {Φ : M ≃ₘ^∞⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M} :
    Φ ∈ C.autSubgroup ↔ C.IsTimePreserving C Φ ∧ C.IsTimeVectorPreserving C Φ :=
  Iff.rfl

/-! ## Restriction to open subsets -/

section Restrict

open TopologicalSpace TauCeti.Manifold

variable (C) in
/-- The restriction of a spacetime clock to an open subset `U`, with the time function and the
time vector field of the ambient spacetime. Its initial slice is the part of the initial slice
lying in `U`. -/
noncomputable def restrict (U : Opens M) : SpacetimeClock n U where
  time := C.time ∘ Subtype.val
  timeVector y := (tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) y).symm (C.timeVector y)
  contMDiff_time := C.contMDiff_time.comp contMDiff_subtypeVal
  contMDiff_timeVector := contMDiff_restrictOpen_vectorField C.contMDiff_timeVector U
  time_nonneg y := C.time_nonneg y
  time_eq_zero_iff y := by
    rw [Function.comp_apply, C.time_eq_zero_iff, ModelWithCorners.boundary_open, mem_preimage]
  mvfderiv_time_timeVector y := by
    rw [mvfderiv_comp_apply y (C.contMDiff_time.mdifferentiable (by simp) _)
      (contMDiff_subtypeVal (n := ∞).mdifferentiableAt (by simp)), mfderiv_subtype_val_apply,
      tangentSpaceOpenEquiv_symm_apply, C.mvfderiv_time_timeVector]

variable {U : Opens M}

/-- The time of a point of an open subset is its time in the ambient spacetime. -/
@[simp]
theorem restrict_time (y : U) : (C.restrict U).time y = C.time y :=
  (rfl)

/-- The time vector of the restriction is the ambient time vector, read in the tangent space of
the open subset. -/
@[simp]
theorem restrict_timeVector (y : U) :
    (C.restrict U).timeVector y = (tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) y).symm
      (C.timeVector y) :=
  (rfl)

variable (C U)

/-- The inclusion of an open subset is time-preserving. -/
theorem isTimePreserving_restrict : (C.restrict U).IsTimePreserving C Subtype.val :=
  ⟨fun _ ↦ rfl⟩

/-- The inclusion of an open subset is `∂ₜ`-preserving. -/
theorem isTimeVectorPreserving_restrict : (C.restrict U).IsTimeVectorPreserving C Subtype.val :=
  ⟨fun y ↦ by rw [mfderiv_subtype_val_apply, restrict_timeVector,
    tangentSpaceOpenEquiv_symm_apply]⟩

variable {C U}

/-- A point of an open subset survives in the subset at most as long as in the ambient
spacetime. -/
theorem worldlineInterval_restrict_subset (y : U) :
    (C.restrict U).worldlineInterval y ⊆ C.worldlineInterval y :=
  (C.isTimeVectorPreserving_restrict U).worldlineInterval_subset
    (C.isTimePreserving_restrict U) y

/-- While a point survives in an open subset, its worldline there is its ambient worldline. -/
theorem coe_worldline_restrict [T2Space M] {y : U} (ht : t ∈ (C.restrict U).worldlineInterval y) :
    ((C.restrict U).worldline y t : M) = C.worldline y t :=
  (C.isTimeVectorPreserving_restrict U).apply_worldline (C.isTimePreserving_restrict U) ht

end Restrict

end SpacetimeClock

end TauCeti
