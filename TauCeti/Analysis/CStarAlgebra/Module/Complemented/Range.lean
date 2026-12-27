/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Range
public import TauCeti.Analysis.CStarAlgebra.Module.Complemented.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Unitary

/-!
# Ranges of adjointable isometries are orthogonally complemented

A closed submodule of a Hilbert C⋆-module need not be orthogonally complemented, but the range of an
adjointable isometry `V` (`V* ∘ V = id`) is
(`TauCeti.AdjointableMap.isOrthogonallyComplemented_rangeSubmodule_of_adjoint_comp_self_eq_id`),
with orthogonal projection `V ∘ V*`
(`TauCeti.AdjointableMap.starProjection_rangeSubmodule_of_adjoint_comp_self_eq_id`). Accordingly
`V` is a unitary onto its range (`TauCeti.AdjointableMap.rangeUnitary`), and its target is the
direct sum of the orthogonal complement of its range and its source
(`TauCeti.AdjointableMap.orthogonalRangeProdUnitary`).

An adjointable map agreeing with an orthogonal projection is a star projection
(`TauCeti.CStarSubmodule.IsOrthogonallyComplemented.isStarProjection_of_forall_apply_eq`), and the
orthogonally complemented submodules are exactly the ranges of star projections
(`TauCeti.CStarSubmodule.isOrthogonallyComplemented_iff_exists_isStarProjection`).

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 3.
-/

public section

namespace TauCeti.CStarSubmodule.IsOrthogonallyComplemented

variable {B E : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E]

/-- An adjointable map acting as the orthogonal projection is a star projection. -/
theorem isStarProjection_of_forall_apply_eq {P : AdjointableMap B E E}
    {M : CStarSubmodule B E} (hM : M.IsOrthogonallyComplemented)
    (h : ∀ x, P x = hM.starProjection x) : IsStarProjection P := by
  apply AdjointableMap.isStarProjection_iff_forall_inner.mpr
  intro x y
  rw [h, h, ← sub_eq_zero, ← CStarModule.inner_sub_right]
  exact CStarSubmodule.inner_right_of_mem_orthogonal (hM.starProjection_apply_mem x)
    (hM.sub_starProjection_mem_orthogonal y)

end TauCeti.CStarSubmodule.IsOrthogonallyComplemented

/-- A star projection is a self-adjoint idempotent for the `B`-valued inner product. -/
private theorem TauCeti.AdjointableMap.selfAdjoint_idempotent_of_isStarProjection {B E : Type*}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E]
    [CStarModule B E] {p : AdjointableMap B E E} (hp : IsStarProjection p) :
    LinearMap.IsAdjointPair (CStarModule.innerₛₗ (A := B) (E := E)).flip
        (CStarModule.innerₛₗ (A := B) (E := E)).flip p p ∧ ∀ x, p (p x) = p x := by
  refine ⟨?_, fun x ↦ by simpa [mul_def] using DFunLike.congr_fun hp.isIdempotentElem.eq x⟩
  have h := p.isAdjointPair
  rwa [← star_eq_adjoint, hp.isSelfAdjoint.star_eq] at h

namespace TauCeti.CStarSubmodule

open AdjointableMap

variable {B E : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E]

/-- A C⋆-submodule is orthogonally complemented if and only if it is the range of a star projection
in the C⋆-algebra of adjointable operators. -/
theorem isOrthogonallyComplemented_iff_exists_isStarProjection {M : CStarSubmodule B E} :
    M.IsOrthogonallyComplemented ↔
      ∃ p : AdjointableMap B E E, IsStarProjection p ∧ p.rangeSubmodule = M := by
  refine ⟨fun hM ↦ ?_, ?_⟩
  · let p : AdjointableMap B E E :=
      ⟨hM.starProjection, hM.starProjection,
        CStarModule.isAdjointPair_inner_iff.mp hM.isAdjointPair_starProjection⟩
    exact ⟨p, hM.isStarProjection_of_forall_apply_eq fun x ↦ mk_apply .., toSubmodule_injective <|
      (toSubmodule_rangeSubmodule p).trans hM.range_starProjection⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hadj, hidem⟩ := selfAdjoint_idempotent_of_isStarProjection hp
    exact isOrthogonallyComplemented_iff_exists_selfAdjoint_idempotent.mpr
      ⟨p, hadj, hidem, (coe_rangeSubmodule p).symm⟩

end TauCeti.CStarSubmodule

namespace TauCeti.AdjointableMap

variable {B E F : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul B F] [CStarModule B F]
  {V : AdjointableMap B E F}

/-- For an adjointable isometry `V`, the map `V ∘ V*` is a self-adjoint idempotent with the range of
`V`. -/
private theorem selfAdjoint_idempotent_self_comp_adjoint (hV : V.adjoint.comp V = .id B E) :
    LinearMap.IsAdjointPair (CStarModule.innerₛₗ (A := B) (E := F)).flip
        (CStarModule.innerₛₗ (A := B) (E := F)).flip (V.comp V.adjoint) (V.comp V.adjoint) ∧
      (∀ x, V.comp V.adjoint (V.comp V.adjoint x) = V.comp V.adjoint x) ∧
      Set.range (V.comp V.adjoint) = (V.rangeSubmodule : Set F) := by
  obtain ⟨hadj, hidem⟩ := selfAdjoint_idempotent_of_isStarProjection
    (isStarProjection_self_comp_adjoint_of_adjoint_comp_self_eq_id hV)
  exact ⟨hadj, hidem, by
    rw [range_self_comp_adjoint_of_adjoint_comp_self_eq_id hV, coe_rangeSubmodule]⟩

/-- The range of an adjointable isometry `V` (`V* ∘ V = id`) is orthogonally complemented, with
orthogonal projection `V ∘ V*`
(`TauCeti.AdjointableMap.starProjection_rangeSubmodule_of_adjoint_comp_self_eq_id`). -/
theorem isOrthogonallyComplemented_rangeSubmodule_of_adjoint_comp_self_eq_id
    (hV : V.adjoint.comp V = .id B E) : V.rangeSubmodule.IsOrthogonallyComplemented :=
  CStarSubmodule.isOrthogonallyComplemented_iff_exists_selfAdjoint_idempotent.mpr
    ⟨_, selfAdjoint_idempotent_self_comp_adjoint hV⟩

/-- The orthogonal projection onto the range of an adjointable isometry `V` is `V ∘ V*`. -/
theorem starProjection_rangeSubmodule_of_adjoint_comp_self_eq_id [StarOrderedRing B]
    (hV : V.adjoint.comp V = .id B E) (x : F) :
    (isOrthogonallyComplemented_rangeSubmodule_of_adjoint_comp_self_eq_id hV).starProjection x =
      V (V.adjoint x) := by
  obtain ⟨hadj, hidem, hrange⟩ := selfAdjoint_idempotent_self_comp_adjoint hV
  rw [← (isOrthogonallyComplemented_rangeSubmodule_of_adjoint_comp_self_eq_id
    hV).eq_starProjection_of_isAdjointPair_idempotent hadj hidem hrange, comp_apply]

open WithCStarModule
open scoped WithCStarModule

/-- An adjointable isometry `V` (`V* ∘ V = id`), as a module unitary onto its range. -/
noncomputable def rangeUnitary (hV : V.adjoint.comp V = .id B E) :
    CStarModuleUnitary B E V.rangeSubmodule :=
  .ofSurjective V.rangeRestrict V.surjective_rangeRestrict fun x y ↦ by
    rw [CStarSubmodule.inner_coe, coe_rangeRestrict_apply, coe_rangeRestrict_apply,
      (adjoint_comp_self_eq_id_iff_inner_map_map V).mp hV]

@[simp]
theorem coe_rangeUnitary_apply (hV : V.adjoint.comp V = .id B E) (x : E) :
    (rangeUnitary hV x : F) = V x :=
  (congrArg Subtype.val (CStarModuleUnitary.ofSurjective_apply _ _ _ x)).trans
    (V.coe_rangeRestrict_apply x)

/-- The inverse of the unitary from `E` onto the range of `V` is the restriction of `V*`. -/
@[simp]
theorem rangeUnitary_symm_apply (hV : V.adjoint.comp V = .id B E) (y : V.rangeSubmodule) :
    (rangeUnitary hV).symm y = V.adjoint (y : F) := by
  rw [CStarModuleUnitary.symm_apply_eq, Subtype.ext_iff, coe_rangeUnitary_apply]
  obtain ⟨x, hx⟩ := mem_rangeSubmodule.mp y.property
  rw [← hx, ← comp_apply V.adjoint V, hV, id_apply]

section OrthogonalRangeProd

variable [StarOrderedRing B]

/-- For an adjointable isometry `V : E → F`, the module unitary `(y, x) ↦ y + V x` from the direct
sum of the orthogonal complement of the range of `V` and `E` onto `F`. -/
noncomputable def orthogonalRangeProdUnitary (hV : V.adjoint.comp V = .id B E) :
    CStarModuleUnitary B C⋆ᵐᵒᵈ(B, V.rangeSubmodule.orthogonal × E) F :=
  .ofSurjective (fun z ↦ (z.1 : F) + V z.2)
    (fun y ↦ by
      have hy : y - V (V.adjoint y) ∈ V.rangeSubmodule.orthogonal := by
        simpa only [starProjection_rangeSubmodule_of_adjoint_comp_self_eq_id hV] using
          (isOrthogonallyComplemented_rangeSubmodule_of_adjoint_comp_self_eq_id
            hV).sub_starProjection_mem_orthogonal y
      exact ⟨(equiv B (V.rangeSubmodule.orthogonal × E)).symm (⟨_, hy⟩, V.adjoint y), by simp⟩)
    fun z w ↦ by
      have hz (u : V.rangeSubmodule.orthogonal) (x : E) : inner B (V x) (u : F) = 0 :=
        CStarSubmodule.mem_orthogonal.mp u.property _ (mem_rangeSubmodule.mpr ⟨x, rfl⟩)
      have hz' (u : V.rangeSubmodule.orthogonal) (x : E) : inner B (u : F) (V x) = 0 :=
        CStarSubmodule.mem_orthogonal'.mp u.property _ (mem_rangeSubmodule.mpr ⟨x, rfl⟩)
      rw [CStarModule.inner_add_left, CStarModule.inner_add_right, CStarModule.inner_add_right, hz,
        hz', add_zero, zero_add, (adjoint_comp_self_eq_id_iff_inner_map_map V).mp hV, prod_inner,
        CStarSubmodule.inner_coe]

@[simp]
theorem orthogonalRangeProdUnitary_apply (hV : V.adjoint.comp V = .id B E)
    (z : C⋆ᵐᵒᵈ(B, V.rangeSubmodule.orthogonal × E)) :
    orthogonalRangeProdUnitary hV z = (z.1 : F) + V z.2 :=
  CStarModuleUnitary.ofSurjective_apply _ _ _ z

/-- The second coordinate of the inverse of `(y, x) ↦ y + V x` is `V*`. -/
@[simp]
theorem orthogonalRangeProdUnitary_symm_apply_snd (hV : V.adjoint.comp V = .id B E) (y : F) :
    ((orthogonalRangeProdUnitary hV).symm y).2 = V.adjoint y := by
  obtain ⟨z, rfl⟩ : ∃ z, orthogonalRangeProdUnitary hV z = y :=
    ⟨_, (orthogonalRangeProdUnitary hV).apply_symm_apply y⟩
  have h : V.adjoint (z.1 : F) = 0 := by
    rw [← mem_kerSubmodule, kerSubmodule_adjoint_eq_orthogonal_rangeSubmodule]
    exact z.1.property
  have hV' : V.adjoint (V z.2) = z.2 := by simpa using DFunLike.congr_fun hV z.2
  rw [CStarModuleUnitary.symm_apply_apply, orthogonalRangeProdUnitary_apply, map_add, h, hV',
    zero_add]

/-- The first coordinate of the inverse of `(y, x) ↦ y + V x` is `y - V (V* y)`. -/
@[simp]
theorem coe_orthogonalRangeProdUnitary_symm_apply_fst (hV : V.adjoint.comp V = .id B E) (y : F) :
    (((orthogonalRangeProdUnitary hV).symm y).1 : F) = y - V (V.adjoint y) := by
  rw [eq_sub_iff_add_eq, ← orthogonalRangeProdUnitary_symm_apply_snd hV y,
    ← orthogonalRangeProdUnitary_apply hV, CStarModuleUnitary.apply_symm_apply]

end OrthogonalRangeProd

end TauCeti.AdjointableMap
