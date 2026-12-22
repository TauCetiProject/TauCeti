/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision.RankTwo

/-!
# Elementary steps and chains of regular fans

For a regular fan `Φ` and a cone `σ` of `Φ`, `Φ*σ` is the star subdivision
`TauCeti.Toric.Fan.starSubdivisionAlong`, which adds the ray through the sum `u_σ` of the primitive
generators of the rays of `σ`. Two regular fans are related by an *elementary step* when one is
obtained from the other by such a star subdivision along a cone of dimension at least two (a smooth
star subdivision or a smooth star assembling). They are *joined by a chain* when they are related by
the reflexive transitive closure of this relation.

The dimension bound is exactly what makes a step change the fan. Along a ray `σ` the star
subdivision is `Φ` itself: inside every cone `τ` of `Φ` containing `σ`, the only ray of `τ` in `σ`
is `σ`, and the star subdivision of `τ` along a single ray `ρ` is the fan of faces of `τ`, since the
new generator `u_ρ` is the primitive generator of `ρ`. Along a cone of dimension at least two the
ray through `u_σ` is not a cone of `Φ`: it lies in `σ`, so it would be a face of `σ` containing
`u_σ`, and such a face contains `σ`. Along the zero cone the construction has no cones at all.
Hence `Φ*σ = Φ` exactly when `σ` is a ray.

The step relation is symmetric, so being joined by a chain is an equivalence relation. A step
relates two regular fans with the same support, each containing the zero cone; so every fan of a
chain has the support of its ends, a chain from a regular fan stays among regular fans, and a fan
that is not regular, or is empty, is joined only to itself.

## Main declarations

* `TauCeti.Toric.Fan.starSubdivisionAlong_cones_eq_empty_iff`: the star subdivision along `σ` has
  no cones exactly when `σ` is the zero cone.
* `TauCeti.Toric.Fan.starSubdivisionAlong_eq_self_iff`: the star subdivision along `σ` is the fan
  itself exactly when `σ` is a ray.
* `TauCeti.Toric.Fan.coe_toCone_starSubdivisionAlongRay_mem_cones_iff`: the ray through `u_σ` is
  a cone of the original fan exactly when `σ` is a ray.
* `TauCeti.Toric.Fan.IsRegularStarSubdivision`: `Φ'` is the star subdivision of the regular fan
  `Φ` along its cone `σ`.
* `TauCeti.Toric.Fan.IsElementaryStep`: the elementary step relation, with
  `TauCeti.Toric.Fan.IsElementaryStep.symm`, `TauCeti.Toric.Fan.IsElementaryStep.ne`,
  `TauCeti.Toric.Fan.IsElementaryStep.isRegular_left`,
  `TauCeti.Toric.Fan.IsElementaryStep.isRegular_right` and
  `TauCeti.Toric.Fan.IsElementaryStep.support_eq`.
* `TauCeti.Toric.Fan.equivalence_reflTransGen_isElementaryStep`: being joined by a chain is an
  equivalence relation.
* `TauCeti.Toric.Fan.support_eq_of_reflTransGen_isElementaryStep` and
  `TauCeti.Toric.Fan.isRegular_of_reflTransGen_isElementaryStep`: chains preserve the support and
  regularity.
* `TauCeti.Toric.Fan.reflTransGen_isElementaryStep_iff_of_not_isRegular` and
  `TauCeti.Toric.Fan.reflTransGen_isElementaryStep_iff_of_cones_eq_empty`: a fan that is not
  regular, or is empty, is joined only to itself.
* `TauCeti.Toric.Fan.isTwoDimStarSubdivisionStep_iff_exists_isRegularStarSubdivision` and
  `TauCeti.Toric.Fan.IsTwoDimStarSubdivisionStep.isElementaryStep`: a star subdivision along a
  two-dimensional cone is a regular star subdivision and an elementary step.

## References

* D. Abramovich, K. Matsuki, S. Rashid, *A note on the factorization theorem of toric birational
  maps after Morelli and its toroidal extension*, Tohoku Math. J. 51 (1999), 489–537,
  Definition 2.1.
-/

public section

open Set

namespace TauCeti.Toric

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-! ### The star subdivision of a regular cone along a single ray -/

namespace Fan

/-- The star subdivision of the fan of faces of a regular cone `τ` along a single ray `ρ` is that
fan: the new generator is the primitive generator of `ρ` itself. -/
@[simp]
theorem starSubdivision_singleton (hi : IsIntegralLattice i) {τ : PointedCone ℝ V}
    (hτ : IsRegularCone i τ) (ρ : ToricRay τ) :
    starSubdivision hi {ρ} hτ = ofCone hi hτ.toIsToricCone := by
  have hgen (k : Option (ToricRay τ)) : starSubdivisionGenerator hi {ρ} hτ.toIsToricCone k =
      starSubdivisionGenerator hi {ρ} hτ.toIsToricCone (some (k.getD ρ)) := by
    cases k <;> simp
  ext C
  rw [mem_starSubdivision_cones, mem_ofCone_cones]
  constructor
  · rintro ⟨S, -, rfl⟩
    -- Replacing `none` by `some ρ` does not change the cone, and gives an index set omitting
    -- `none`, whose cone is a face of `τ`.
    have hS : starSubdivisionCone hi {ρ} hτ.toIsToricCone S =
        starSubdivisionCone hi {ρ} hτ.toIsToricCone ((fun k ↦ some (k.getD ρ)) '' S) := by
      simp only [starSubdivisionCone_def, image_image]
      exact congrArg _ (image_congr fun k _ ↦ congrArg i (hgen k))
    rw [hS]
    exact isFaceOf_starSubdivisionCone hi _ hτ (by simp)
  · intro hC
    by_cases hρC : ρ.toPointedCone ≤ C
    · -- The face is spanned by the primitive generators of its rays, and `u_ρ` takes the place of
      -- the generator of `ρ`.
      have hface := hτ.faceOrderIso_symm_apply_toPointedCone hi (hτ.faceOrderIso hi ⟨C, hC⟩)
      rw [OrderIso.symm_apply_apply, IsRegularCone.faceOrderIso_apply,
        ToricRay.range_faceEmbedding] at hface
      refine ⟨insert none (some '' {ν | ν.toPointedCone ≤ C} \ {some ρ}),
        ⟨ρ, Finset.mem_singleton_self ρ, by simp⟩, ?_⟩
      rw [starSubdivisionCone_def]
      refine le_antisymm ?_ ?_
      · refine Submodule.span_le.2 ?_
        rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        rw [hgen]
        rcases hk with rfl | ⟨⟨ν, hν, rfl⟩, -⟩
        · simpa using hρC (primitiveGenerator_mem hi hτ.toIsToricCone ρ)
        · simpa using hν (primitiveGenerator_mem hi hτ.toIsToricCone ν)
      · refine (le_of_eq hface).trans (Submodule.span_le.2 ?_)
        rintro _ ⟨_, ⟨ν, hν, rfl⟩, rfl⟩
        refine PointedCone.subset_hull ⟨_, ?_, rfl⟩
        by_cases hνρ : ν = ρ
        · subst hνρ
          exact ⟨none, mem_insert _ _, by simp⟩
        · exact ⟨some ν, mem_insert_of_mem _ ⟨⟨ν, hν, rfl⟩, by simpa using hνρ⟩,
            starSubdivisionGenerator_some _ _ _ ν⟩
    · exact (mem_starSubdivision_cones hi _ hτ).1 (mem_starSubdivision_cones_of_isFaceOf hi _ hτ hC
        ⟨ρ, Finset.mem_singleton_self ρ, hρC⟩)

/-! ### When the star subdivision along a cone changes the fan -/

/-- A cone whose span has dimension at least two is nonzero. -/
private theorem ne_bot_of_two_le_finrank {σ : PointedCone ℝ V} (hi : IsIntegralLattice i)
    (h2 : 2 ≤ Module.finrank ℝ (Submodule.span ℝ (σ : Set V))) : σ ≠ ⊥ := by
  have _ := hi.finiteDimensional
  intro h
  rw [PointedCone.finrank_span_coe_eq_zero_iff.2 h] at h2
  omega

section Along

variable (Φ : Fan i) (hΦ : Φ.IsRegular) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)

/-- Along a nonzero cone, the star subdivision of a regular fan contains the zero cone. -/
theorem bot_mem_starSubdivisionAlong_cones (hσ0 : σ ≠ ⊥) :
    (⊥ : PointedCone ℝ V) ∈ (Φ.starSubdivisionAlong hΦ hσ).cones :=
  Φ.mem_starSubdivisionAlong_cones_of_not_le hΦ hσ (Φ.bot_mem hσ) fun h ↦ hσ0 (le_bot_iff.1 h)

/-- The star subdivision of a regular fan along `σ` has no cones exactly when `σ` is the zero cone:
along the zero cone every cone of the fan is replaced by the star subdivision along no rays. -/
theorem starSubdivisionAlong_cones_eq_empty_iff :
    (Φ.starSubdivisionAlong hΦ hσ).cones = ∅ ↔ σ = ⊥ := by
  refine ⟨fun h ↦ by_contra fun hσ0 ↦ ?_, ?_⟩
  · exact notMem_empty _ (h ▸ Φ.bot_mem_starSubdivisionAlong_cones hΦ hσ hσ0)
  · rintro rfl
    refine eq_empty_of_forall_notMem fun C hC ↦ ?_
    rcases (Φ.mem_starSubdivisionAlong_cones hΦ hσ).1 hC with ⟨-, hC⟩ | ⟨τ, hτ, hστ, hC⟩
    · exact hC bot_le
    · obtain ⟨S, ⟨ρ, hρ, -⟩, -⟩ := (mem_starSubdivision_cones _ _ _).1 hC
      exact ρ.toPointedCone_ne_bot (le_bot_iff.1 ((ToricRay.mem_faceFinset _ _).1 hρ))

/-- Along a ray, the star subdivision of a regular fan is the fan itself. -/
theorem starSubdivisionAlong_eq_self_of_finrank_eq_one
    (h1 : Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = 1) :
    Φ.starSubdivisionAlong hΦ hσ = Φ := by
  -- Inside a cone `τ` of `Φ` containing `σ`, the only ray of `τ` contained in `σ` is `σ`.
  have hlocal {τ : PointedCone ℝ V} (hτ : τ ∈ Φ.cones) (hστ : σ ≤ τ) :
      ToricRay.faceFinset (Φ.isFaceOf_of_le hτ hσ hστ) (Φ.isToricCone hσ).fg =
        {⟨⟨σ, Φ.isFaceOf_of_le hτ hσ hστ⟩, h1⟩} := by
    ext ν
    rw [ToricRay.mem_faceFinset, Finset.mem_singleton]
    exact ToricRay.toPointedCone_le_toPointedCone_iff (Φ.isToricCone hτ).salient
      (ρ := ⟨⟨σ, Φ.isFaceOf_of_le hτ hσ hστ⟩, h1⟩)
  ext C
  rw [mem_starSubdivisionAlong_cones]
  constructor
  · rintro (⟨hC, -⟩ | ⟨τ, hτ, hστ, hC⟩)
    · exact hC
    · rw [hlocal hτ hστ, starSubdivision_singleton, mem_ofCone_cones] at hC
      exact Φ.mem_of_isFaceOf hτ hC
  · intro hC
    by_cases hσC : σ ≤ C
    · refine Or.inr ⟨C, hC, hσC, ?_⟩
      rw [hlocal hC hσC, starSubdivision_singleton, mem_ofCone_cones]
    · exact Or.inl ⟨hC, hσC⟩

/-- Along a cone of dimension at least two, the ray of the star subdivision through the sum `u_σ`
of the primitive generators of the rays of `σ` is not a cone of the original fan: it would be a face
of `σ` containing `u_σ`, hence would contain `σ`. -/
theorem coe_toCone_starSubdivisionAlongRay_notMem_cones (hσ0 : σ ≠ ⊥)
    (h2 : 2 ≤ Module.finrank ℝ (Submodule.span ℝ (σ : Set V))) :
    ((Φ.starSubdivisionAlongRay hΦ hσ hσ0).toCone : PointedCone ℝ V) ∉ Φ.cones := by
  have _ := Φ.lattice.finiteDimensional
  have hdim := (Φ.starSubdivisionAlongRay hΦ hσ hσ0).finrank_span
  rw [coe_toCone_starSubdivisionAlongRay] at hdim ⊢
  intro hR
  have hσt := Φ.isToricCone hσ
  have hu : i (∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ) hσt.fg,
      primitiveGenerator Φ.lattice hσt ρ) ∈ σ := by
    rw [map_sum]
    exact Submodule.sum_mem _ fun ρ _ ↦ ρ.val.isFaceOf.le (primitiveGenerator_mem Φ.lattice hσt ρ)
  have hRσ : PointedCone.hull ℝ {i (∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ)
      hσt.fg, primitiveGenerator Φ.lattice hσt ρ)} ≤ σ :=
    Submodule.span_le.2 (singleton_subset_iff.2 hu)
  have hσR := hσt.le_of_isFaceOf_of_sum_primitiveGenerator_mem Φ.lattice
    (Φ.isFaceOf_of_le hσ hR hRσ) (Submodule.subset_span (mem_singleton _))
  have := Submodule.finrank_mono (Submodule.span_mono (R := ℝ) (SetLike.coe_mono hσR))
  omega

/-- The ray of the star subdivision of a regular fan along a nonzero cone `σ` through the sum of the
primitive generators of the rays of `σ` is a cone of the original fan exactly when `σ` is a ray. -/
theorem coe_toCone_starSubdivisionAlongRay_mem_cones_iff (hσ0 : σ ≠ ⊥) :
    ((Φ.starSubdivisionAlongRay hΦ hσ hσ0).toCone : PointedCone ℝ V) ∈ Φ.cones ↔
      Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = 1 := by
  have _ := Φ.lattice.finiteDimensional
  refine ⟨fun h ↦ ?_, fun h1 ↦ ?_⟩
  · have h0 : Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) ≠ 0 :=
      fun h0 ↦ hσ0 (PointedCone.finrank_span_coe_eq_zero_iff.1 h0)
    by_contra h1
    exact Φ.coe_toCone_starSubdivisionAlongRay_notMem_cones hΦ hσ hσ0 (by omega) h
  · have h := (Φ.starSubdivisionAlongRay hΦ hσ hσ0).toCone.property
    rw [coe_toCone_starSubdivisionAlongRay] at h ⊢
    rwa [Φ.starSubdivisionAlong_eq_self_of_finrank_eq_one hΦ hσ h1] at h

/-- Along a cone of dimension at least two, the star subdivision of a regular fan differs from the
fan. -/
theorem starSubdivisionAlong_ne_self (h2 : 2 ≤ Module.finrank ℝ (Submodule.span ℝ (σ : Set V))) :
    Φ.starSubdivisionAlong hΦ hσ ≠ Φ := by
  have hσ0 := ne_bot_of_two_le_finrank Φ.lattice h2
  intro heq
  have h := (Φ.starSubdivisionAlongRay hΦ hσ hσ0).toCone.property
  rw [coe_toCone_starSubdivisionAlongRay, heq] at h
  exact Φ.coe_toCone_starSubdivisionAlongRay_notMem_cones hΦ hσ hσ0 h2
    (by rwa [coe_toCone_starSubdivisionAlongRay])

/-- The star subdivision of a regular fan along one of its cones is the fan itself exactly when
the cone is a ray. -/
theorem starSubdivisionAlong_eq_self_iff :
    Φ.starSubdivisionAlong hΦ hσ = Φ ↔ Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = 1 := by
  have _ := Φ.lattice.finiteDimensional
  refine ⟨fun heq ↦ ?_, Φ.starSubdivisionAlong_eq_self_of_finrank_eq_one hΦ hσ⟩
  by_contra h1
  by_cases h0 : Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = 0
  · have hσ0 := PointedCone.finrank_span_coe_eq_zero_iff.1 h0
    have hempty := (Φ.starSubdivisionAlong_cones_eq_empty_iff hΦ hσ).2 hσ0
    rw [heq] at hempty
    exact notMem_empty σ (hempty ▸ hσ)
  · exact Φ.starSubdivisionAlong_ne_self hΦ hσ (by omega) heq

end Along

/-! ### Regular star subdivisions -/

/-- `Φ'` is the *regular star subdivision* of the regular fan `Φ` along its cone `σ`: the fan
`TauCeti.Toric.Fan.starSubdivisionAlong`, written `Φ*σ`. -/
def IsRegularStarSubdivision (Φ' Φ : Fan i) (σ : PointedCone ℝ V) : Prop :=
  ∃ (hΦ : Φ.IsRegular) (hσ : σ ∈ Φ.cones), Φ' = Φ.starSubdivisionAlong hΦ hσ

/-- `Φ'` is the regular star subdivision of `Φ` along `σ` exactly when `Φ` is regular, `σ` is a cone
of `Φ` and `Φ'` is the star subdivision of `Φ` along `σ`. -/
theorem isRegularStarSubdivision_iff {Φ' Φ : Fan i} {σ : PointedCone ℝ V} :
    IsRegularStarSubdivision Φ' Φ σ ↔
      ∃ (hΦ : Φ.IsRegular) (hσ : σ ∈ Φ.cones), Φ' = Φ.starSubdivisionAlong hΦ hσ :=
  Iff.rfl

/-- The star subdivision of a regular fan along one of its cones is a regular star subdivision. -/
theorem isRegularStarSubdivision_starSubdivisionAlong {Φ : Fan i} (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) :
    IsRegularStarSubdivision (Φ.starSubdivisionAlong hΦ hσ) Φ σ :=
  ⟨hΦ, hσ, rfl⟩

namespace IsRegularStarSubdivision

variable {Φ' Φ : Fan i} {σ : PointedCone ℝ V}

/-- The fan subdivided by a regular star subdivision is regular. -/
theorem isRegular_right (h : IsRegularStarSubdivision Φ' Φ σ) : Φ.IsRegular :=
  h.1

/-- The cone along which a regular star subdivision is taken is a cone of the subdivided fan. -/
theorem mem_cones (h : IsRegularStarSubdivision Φ' Φ σ) : σ ∈ Φ.cones :=
  h.2.1

/-- A regular star subdivision is regular. -/
theorem isRegular_left (h : IsRegularStarSubdivision Φ' Φ σ) : Φ'.IsRegular := by
  obtain ⟨hΦ, hσ, rfl⟩ := h
  exact Φ.isRegular_starSubdivisionAlong hΦ hσ

/-- A regular star subdivision along a nonzero cone subdivides the fan. -/
theorem isSubdivision (h : IsRegularStarSubdivision Φ' Φ σ) (hσ0 : σ ≠ ⊥) :
    Φ'.IsSubdivision Φ := by
  obtain ⟨hΦ, hσ, rfl⟩ := h
  exact Φ.starSubdivisionAlong_isSubdivision hΦ hσ hσ0

/-- A regular star subdivision along a nonzero cone has the support of the fan. -/
theorem support_eq (h : IsRegularStarSubdivision Φ' Φ σ) (hσ0 : σ ≠ ⊥) :
    Φ'.support = Φ.support :=
  (h.isSubdivision hσ0).support_eq

/-- A regular star subdivision is the subdivided fan itself exactly when it is taken along a
ray. -/
theorem eq_iff (h : IsRegularStarSubdivision Φ' Φ σ) :
    Φ' = Φ ↔ Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = 1 := by
  obtain ⟨hΦ, hσ, rfl⟩ := h
  exact Φ.starSubdivisionAlong_eq_self_iff hΦ hσ

/-- A regular star subdivision along a nonzero cone contains the zero cone. -/
theorem bot_mem_left (h : IsRegularStarSubdivision Φ' Φ σ) (hσ0 : σ ≠ ⊥) :
    (⊥ : PointedCone ℝ V) ∈ Φ'.cones := by
  obtain ⟨hΦ, hσ, rfl⟩ := h
  exact Φ.bot_mem_starSubdivisionAlong_cones hΦ hσ hσ0

end IsRegularStarSubdivision

/-! ### Elementary steps -/

/-- Two fans are related by an *elementary step* (Abramovich–Matsuki–Rashid, Definition 2.1) when
one is the regular star subdivision of the other along one of its cones of dimension at least two:
a smooth star subdivision `Φ' = Φ*σ`, or a smooth star assembling `Φ = Φ'*σ`. Both fans are then
regular. -/
def IsElementaryStep (Φ Φ' : Fan i) : Prop :=
  ∃ σ : PointedCone ℝ V, 2 ≤ Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) ∧
    (IsRegularStarSubdivision Φ' Φ σ ∨ IsRegularStarSubdivision Φ Φ' σ)

/-- Two fans are related by an elementary step exactly when one is the regular star subdivision of
the other along a cone whose span has dimension at least two. -/
theorem isElementaryStep_iff {Φ Φ' : Fan i} :
    IsElementaryStep Φ Φ' ↔ ∃ σ : PointedCone ℝ V,
      2 ≤ Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) ∧
        (IsRegularStarSubdivision Φ' Φ σ ∨ IsRegularStarSubdivision Φ Φ' σ) :=
  Iff.rfl

/-- The star subdivision of a regular fan along one of its cones of dimension at least two is an
elementary step. -/
theorem isElementaryStep_starSubdivisionAlong {Φ : Fan i} (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (h2 : 2 ≤ Module.finrank ℝ (Submodule.span ℝ (σ : Set V))) :
    IsElementaryStep Φ (Φ.starSubdivisionAlong hΦ hσ) :=
  ⟨σ, h2, Or.inl (isRegularStarSubdivision_starSubdivisionAlong hΦ hσ)⟩

namespace IsElementaryStep

variable {Φ Φ' : Fan i}

/-- The elementary step relation is symmetric. -/
theorem symm (h : IsElementaryStep Φ Φ') : IsElementaryStep Φ' Φ := by
  obtain ⟨σ, h2, h⟩ := h
  exact ⟨σ, h2, h.symm⟩

instance : Std.Symm (IsElementaryStep (i := i)) :=
  ⟨fun _ _ ↦ symm⟩

/-- The first fan of an elementary step is regular. -/
theorem isRegular_left (h : IsElementaryStep Φ Φ') : Φ.IsRegular := by
  obtain ⟨σ, -, h | h⟩ := h
  · exact h.isRegular_right
  · exact h.isRegular_left

/-- The second fan of an elementary step is regular. -/
theorem isRegular_right (h : IsElementaryStep Φ Φ') : Φ'.IsRegular :=
  h.symm.isRegular_left

/-- An elementary step preserves the support. -/
theorem support_eq (h : IsElementaryStep Φ Φ') : Φ.support = Φ'.support := by
  obtain ⟨σ, h2, h | h⟩ := h
  · exact (h.support_eq (ne_bot_of_two_le_finrank Φ.lattice h2)).symm
  · exact h.support_eq (ne_bot_of_two_le_finrank Φ'.lattice h2)

/-- An elementary step changes the fan: the dimension bound excludes the star subdivisions along
rays, which are identities. -/
theorem ne (h : IsElementaryStep Φ Φ') : Φ ≠ Φ' := by
  obtain ⟨σ, h2, h | h⟩ := h
  · exact fun heq ↦ (by omega : ¬2 ≤ 1) (h.eq_iff.1 heq.symm ▸ h2)
  · exact fun heq ↦ (by omega : ¬2 ≤ 1) (h.eq_iff.1 heq ▸ h2)

/-- The first fan of an elementary step contains the zero cone. -/
theorem bot_mem_left (h : IsElementaryStep Φ Φ') : (⊥ : PointedCone ℝ V) ∈ Φ.cones := by
  obtain ⟨σ, h2, h | h⟩ := h
  · exact Φ.bot_mem h.mem_cones
  · exact h.bot_mem_left (ne_bot_of_two_le_finrank Φ'.lattice h2)

/-- The second fan of an elementary step contains the zero cone. -/
theorem bot_mem_right (h : IsElementaryStep Φ Φ') : (⊥ : PointedCone ℝ V) ∈ Φ'.cones :=
  h.symm.bot_mem_left

end IsElementaryStep

/-- The elementary step relation is symmetric. -/
theorem isElementaryStep_comm {Φ Φ' : Fan i} : IsElementaryStep Φ Φ' ↔ IsElementaryStep Φ' Φ :=
  ⟨IsElementaryStep.symm, IsElementaryStep.symm⟩

/-! ### Chains -/

/-- Being joined by a chain of elementary steps is an equivalence relation on fans. -/
theorem equivalence_reflTransGen_isElementaryStep :
    Equivalence (Relation.ReflTransGen (IsElementaryStep (i := i))) :=
  ⟨fun _ ↦ .refl, fun h ↦ Std.Symm.symm _ _ h, .trans⟩

/-- Fans joined by a chain have the same support. -/
theorem support_eq_of_reflTransGen_isElementaryStep {Φ Φ' : Fan i}
    (h : Relation.ReflTransGen IsElementaryStep Φ Φ') : Φ.support = Φ'.support := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans hstep.support_eq

/-- A fan joined by a chain to a regular fan is regular. -/
theorem isRegular_of_reflTransGen_isElementaryStep {Φ Φ' : Fan i}
    (h : Relation.ReflTransGen IsElementaryStep Φ Φ') (hΦ : Φ.IsRegular) : Φ'.IsRegular := by
  rcases h.cases_tail with rfl | ⟨_, -, hstep⟩
  · exact hΦ
  · exact hstep.isRegular_right

/-- A fan that is not regular is joined by a chain only to itself: no elementary step starts at
it. -/
theorem reflTransGen_isElementaryStep_iff_of_not_isRegular {Φ Φ' : Fan i} (hΦ : ¬Φ.IsRegular) :
    Relation.ReflTransGen IsElementaryStep Φ Φ' ↔ Φ' = Φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .refl⟩
  rcases h.cases_head with rfl | ⟨_, hstep, -⟩
  · rfl
  · exact (hΦ hstep.isRegular_left).elim

/-- The empty fan is joined by a chain only to itself: every fan of an elementary step contains the
zero cone. -/
theorem reflTransGen_isElementaryStep_iff_of_cones_eq_empty {Φ Φ' : Fan i}
    (hΦ : Φ.cones = ∅) : Relation.ReflTransGen IsElementaryStep Φ Φ' ↔ Φ' = Φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .refl⟩
  rcases h.cases_head with rfl | ⟨_, hstep, -⟩
  · rfl
  · exact absurd (hΦ ▸ hstep.bot_mem_left) (notMem_empty _)

/-! ### Star subdivisions along two-dimensional cones -/

/-- A star subdivision along a two-dimensional cone is a regular star subdivision along a cone
whose span has dimension two. -/
theorem isTwoDimStarSubdivisionStep_iff_exists_isRegularStarSubdivision {Φ Ψ : Fan i} :
    Φ.IsTwoDimStarSubdivisionStep Ψ ↔ ∃ σ : PointedCone ℝ V,
      Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = 2 ∧ IsRegularStarSubdivision Φ Ψ σ := by
  rw [isTwoDimStarSubdivisionStep_iff]
  constructor
  · rintro ⟨hΨ, σ, hσ, h2, rfl⟩
    exact ⟨σ, h2, isRegularStarSubdivision_starSubdivisionAlong hΨ hσ⟩
  · rintro ⟨σ, h2, hΨ, hσ, rfl⟩
    exact ⟨hΨ, σ, hσ, h2, rfl⟩

/-- A star subdivision along a two-dimensional cone is an elementary step from the subdivided
fan. -/
theorem IsTwoDimStarSubdivisionStep.isElementaryStep {Φ Ψ : Fan i}
    (h : Φ.IsTwoDimStarSubdivisionStep Ψ) : IsElementaryStep Ψ Φ := by
  obtain ⟨σ, h2, h⟩ := isTwoDimStarSubdivisionStep_iff_exists_isRegularStarSubdivision.1 h
  exact ⟨σ, h2.ge, Or.inl h⟩

/-- Fans related by finitely many star subdivisions along two-dimensional cones are joined by a
chain. -/
theorem reflTransGen_isElementaryStep_of_reflTransGen_isTwoDimStarSubdivisionStep {Φ Ψ : Fan i}
    (h : Relation.ReflTransGen IsTwoDimStarSubdivisionStep Φ Ψ) :
    Relation.ReflTransGen IsElementaryStep Φ Ψ :=
  Relation.ReflTransGen.mono (r := IsTwoDimStarSubdivisionStep) (p := IsElementaryStep)
    (fun _ _ hstep ↦ hstep.isElementaryStep.symm) _ _ h

end Fan

end TauCeti.Toric
