/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Cone.FaceMorphism
public import TauCeti.Geometry.Toric.Algebraic.Ray.Generation

/-!
# The barycentre of a toric cone

The barycentre of a toric cone `σ` in an integral lattice `i : N →+ V` is the lattice vector
`∑ ρ, u_ρ`, the sum of the primitive generators `u_ρ` of the rays `ρ` of `σ`. It is the
canonical lattice point in the relative interior of `σ`: the only face of `σ` containing it is
`σ` itself. These are the points at which barycentric subdivisions of cone complexes
star-subdivide their cells.

A face morphism carries the rays of its source bijectively onto the rays of its image face and
each primitive generator to a primitive generator, so it carries the barycentre of its source to
the barycentre of its image face. The barycentre of a cell glued into a cone complex is thus
independent of where the cell is glued.

## Main declarations

* `TauCeti.Toric.barycenter`: the sum of the primitive ray generators of a toric cone.
* `TauCeti.Toric.barycenter_of_isFaceOf`: the barycentre of a face is the sum of the primitive
  generators of the rays of the ambient cone lying in the face.
* `TauCeti.Toric.barycenter_mem_iff_of_isFaceOf`: a face contains the barycentre exactly when it
  is the whole cone.
* `TauCeti.Toric.barycenter_mem_iff_of_inf_isFaceOf`: a cone meeting a toric cone in a face of it
  contains the barycentre exactly when it contains the toric cone.
* `TauCeti.Toric.barycenter_eq_zero_iff`: the barycentre vanishes exactly for the zero cone.
* `TauCeti.Toric.IsFaceMorphism.map_barycenter`: face morphisms preserve barycentres.

## References

* D. Abramovich, L. Caporaso and S. Payne, *The tropicalization of the moduli space of curves*,
  §2.5.
* D. Abramovich, K. Matsuki and S. Rashid, *A note on the factorization theorem of toric
  birational maps after Morelli and its toroidal extension*, Definition 2.1.
-/

public section

namespace TauCeti.Toric

variable {N N' V V' : Type*} [AddCommGroup N] [AddCommGroup N'] [AddCommGroup V]
  [AddCommGroup V'] [Module ℝ V] [Module ℝ V'] {i : N →+ V} {j : N' →+ V'}
  {σ : PointedCone ℝ V}

/-- The barycentre of a toric cone: the sum of the primitive generators of its rays. -/
noncomputable def barycenter (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) : N :=
  ∑ᶠ ρ : ToricRay σ, primitiveGenerator hi hσ ρ

theorem barycenter_def (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) :
    barycenter hi hσ = ∑ᶠ ρ : ToricRay σ, primitiveGenerator hi hσ ρ :=
  (rfl)

/-- The barycentre as a sum over the finitely many rays. -/
theorem barycenter_eq_sum (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
    [Fintype (ToricRay σ)] : barycenter hi hσ = ∑ ρ, primitiveGenerator hi hσ ρ :=
  (barycenter_def hi hσ).trans (finsum_eq_sum_of_fintype _)

/-- The barycentre of the zero cone, which has no rays, is zero. -/
@[simp]
theorem barycenter_bot (hi : IsIntegralLattice i) (hσ : IsToricCone i (⊥ : PointedCone ℝ V)) :
    barycenter hi hσ = 0 :=
  (barycenter_def hi hσ).trans (finsum_of_isEmpty _)

/-- The barycentre of a face `τ` of a toric cone `σ` is the sum of the primitive generators of
the rays of `σ` contained in `τ`. -/
theorem barycenter_of_isFaceOf (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
    {τ : PointedCone ℝ V} (hτ : τ.IsFaceOf σ) :
    barycenter hi (hσ.of_isFaceOf hτ) =
      ∑ ρ ∈ ToricRay.faceFinset hτ (hσ.of_isFaceOf hτ).fg, primitiveGenerator hi hσ ρ := by
  have := ToricRay.finite_of_fg (hσ.of_isFaceOf hτ).fg
  let _ := Fintype.ofFinite (ToricRay τ)
  have huniv : ToricRay.faceFinset (.refl τ) (hσ.of_isFaceOf hτ).fg = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun ρ ↦ (ToricRay.mem_faceFinset _ _).2 ρ.val.isFaceOf.le
  rw [barycenter_eq_sum, ToricRay.faceFinset_eq_map hτ (.refl τ) hτ, huniv, Finset.sum_map]
  simp

/-- The image of the barycentre lies in the cone. -/
@[simp]
theorem barycenter_mem (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) :
    i (barycenter hi hσ) ∈ σ := by
  have := ToricRay.finite_of_fg hσ.fg
  let _ := Fintype.ofFinite (ToricRay σ)
  rw [barycenter_eq_sum, map_sum]
  exact sum_mem fun ρ _ ↦ ρ.val.isFaceOf.le (primitiveGenerator_mem hi hσ ρ)

/-- The barycentre lies in the relative interior of the cone: a face containing its image is the
whole cone. -/
theorem eq_of_isFaceOf_of_barycenter_mem (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
    {F : PointedCone ℝ V} (hF : F.IsFaceOf σ) (hb : i (barycenter hi hσ) ∈ F) : F = σ := by
  -- By the face property `F` contains every primitive generator, and these span `σ`.
  have := ToricRay.finite_of_fg hσ.fg
  let _ := Fintype.ofFinite (ToricRay σ)
  rw [barycenter_eq_sum, map_sum] at hb
  refine le_antisymm hF.le ((hσ.hull_primitiveGenerator hi).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
  exact hF.mem_of_sum_mem (fun ν ↦ ν.val.isFaceOf.le (primitiveGenerator_mem hi hσ ν)) hb ρ

/-- A face of a toric cone contains the image of the barycentre exactly when it is the whole
cone. -/
@[simp]
theorem barycenter_mem_iff_of_isFaceOf (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
    {F : PointedCone ℝ V} (hF : F.IsFaceOf σ) : i (barycenter hi hσ) ∈ F ↔ F = σ :=
  ⟨eq_of_isFaceOf_of_barycenter_mem hi hσ hF, fun h ↦ h ▸ barycenter_mem hi hσ⟩

/-- A cone `τ` which meets a toric cone `σ` in a face of `σ` contains the image of the barycentre
of `σ` exactly when it contains `σ`. -/
theorem barycenter_mem_iff_of_inf_isFaceOf (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
    {τ : PointedCone ℝ V} (hτ : (σ ⊓ τ).IsFaceOf σ) : i (barycenter hi hσ) ∈ τ ↔ σ ≤ τ :=
  ⟨fun h ↦ inf_eq_left.1 (eq_of_isFaceOf_of_barycenter_mem hi hσ hτ ⟨barycenter_mem hi hσ, h⟩),
    fun h ↦ h (barycenter_mem hi hσ)⟩

/-- The barycentre of a toric cone vanishes exactly when the cone is zero. -/
@[simp]
theorem barycenter_eq_zero_iff (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) :
    barycenter hi hσ = 0 ↔ σ = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (eq_of_isFaceOf_of_barycenter_mem hi hσ hσ.salient.bot_isFaceOf ?_).symm
    rw [h, map_zero]
    exact zero_mem _
  · subst h
    exact barycenter_bot hi hσ

namespace IsFaceMorphism

/-- A face morphism carries the barycentre of its source to the barycentre of its image face. -/
theorem map_barycenter {τ : PointedCone ℝ V'} {f : N →+ N'} {hi : IsIntegralLattice i}
    (h : IsFaceMorphism hi j σ τ f) (hj : IsIntegralLattice j) (hσ : IsToricCone i σ)
    (hσ' : IsToricCone j (σ.map (hi.extend j f))) :
    f (barycenter hi hσ) = barycenter hj hσ' := by
  -- `f` is also a face morphism onto its image face, whose rays are the images of those of `σ`.
  have h' : IsFaceMorphism hi j σ (σ.map (hi.extend j f)) f :=
    ⟨h.injective, .refl _, h.range_eq⟩
  have hinj := hj.isBaseChange.liftBaseChange_injective
  have hsurj : Function.Surjective (h'.rayEmbedding hinj) := fun ρ ↦
    Set.mem_range.1 (by rw [h'.range_rayEmbedding hinj]; exact ρ.val.isFaceOf.le)
  have := ToricRay.finite_of_fg hσ.fg
  rw [barycenter_def, map_finsum f (Set.toFinite _), barycenter_def]
  simp_rw [h'.map_primitiveGenerator hj hσ hσ']
  exact finsum_comp_equiv (.ofBijective _ ⟨(h'.rayEmbedding hinj).injective, hsurj⟩)

end IsFaceMorphism

end TauCeti.Toric
