/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.RingTheory.Algebraic.Basic
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes

/-!
# Points with algebraic residue field extension are closed in their fibre

Let `f : Y ⟶ X` be a morphism of schemes and `η` a point of `Y` whose residue field `κ(η)` is
algebraic over the residue field `κ(f η)` of its image. Then `η` is closed in its fibre: a
specialization `η ⤳ y` with `f y = f η` is trivial
(`AlgebraicGeometry.Scheme.Hom.eq_of_specializes_of_isAlgebraic`). No finiteness hypothesis on `f`
is needed.

Contrapositively, a point that specializes to another point of its fibre, such as the generic point
of a curve contracted to a point by a morphism of surfaces, has a residue field containing an
element transcendental over the residue field of its image
(`AlgebraicGeometry.Scheme.Hom.exists_transcendental_of_specializes`). This is the residue field
condition under which point blowups separate the valuation of such a curve.

## Proof

Let `ρ : 𝒪_{Y,y} ⟶ 𝒪_{Y,η}` be the specialization map and `P` the preimage of the maximal ideal of
`𝒪_{Y,η}`, the prime of `𝒪_{Y,y}` corresponding to `η`. The image `A` of `𝒪_{Y,y}` in `κ(η)`
contains the image of `κ(f η)`, because `f y = f η` and the stalk maps of `f` commute with
specialization. So `A` is a `κ(f η)`-subalgebra of the algebraic extension `κ(η)`, hence a field
(`AlgHom.ker_isMaximal_of_isAlgebraic` for the inclusion of `A`). As `P` is the kernel of the
surjection `𝒪_{Y,y} → A`, it is maximal, hence the maximal ideal of `𝒪_{Y,y}`, which says `η = y`
(`TauCeti.AlgebraicGeometry.Scheme.comap_stalkSpecializes_maximalIdeal_eq_iff`).

## Main results

* `AlgebraicGeometry.Scheme.Hom.eq_of_specializes_of_isAlgebraic`: a point with algebraic residue
  field extension has no proper specialization in its fibre.
* `AlgebraicGeometry.Scheme.Hom.exists_transcendental_of_specializes`: a point with a proper
  specialization in its fibre has a residue field element transcendental over the residue field
  of its image.

-/

public section

open CategoryTheory IsLocalRing Polynomial

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

/-- **A point with algebraic residue field extension is closed in its fibre.** Let `f : Y ⟶ X` be
a morphism of schemes and `η` a point of `Y` such that `κ(η)` is algebraic over `κ(f η)` through
the residue field map of `f`. Then every specialization `η ⤳ y` with `f y = f η` is trivial. -/
theorem eq_of_specializes_of_isAlgebraic (f : Y ⟶ X) {η y : Y} (h : η ⤳ y) (hf : f y = f η)
    (halg : letI := (f.residueFieldMap η).hom.toAlgebra
      Algebra.IsAlgebraic (X.residueField (f η)) (Y.residueField η)) :
    η = y := by
  let := (f.residueFieldMap η).hom.toAlgebra
  let g : Y.presheaf.stalk y →+* Y.residueField η :=
    (Y.residue η).hom.comp (Y.presheaf.stalkSpecializes h).hom
  -- The image of `𝒪_{Y,y}` in `κ(η)` contains the image of `κ(f η)`.
  have hfy : f y ⤳ f η := specializes_of_eq hf
  have hσ (c : X.residueField (f η)) :
      algebraMap (X.residueField (f η)) (Y.residueField η) c ∈ g.rangeS := by
    obtain ⟨c, rfl⟩ := X.residue_surjective (f η) c
    refine ⟨f.stalkMap y (X.presheaf.stalkSpecializes hfy c), ?_⟩
    have hc : X.presheaf.stalkSpecializes (f.base.hom.map_specializes h)
        (X.presheaf.stalkSpecializes hfy c) = c := by
      rw [← CommRingCat.comp_apply, TopCat.Presheaf.stalkSpecializes_comp,
        TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.id_apply]
    simp only [g, RingHom.comp_apply, ← stalkSpecializes_stalkMap_apply, hc,
      RingHom.algebraMap_toAlgebra]
    exact (congr($(residue_residueFieldMap f η) c)).symm
  let A : Subalgebra (X.residueField (f η)) (Y.residueField η) :=
    { g.rangeS with algebraMap_mem' := hσ }
  -- `A` is a field, so the kernel of `g`, the prime of `𝒪_{Y,y}` defined by `η`, is maximal.
  have hmax : (RingHom.ker g).IsMaximal := by
    have hA := A.val.ker_isMaximal_of_isAlgebraic
    rw [(RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective] at hA
    let g' : Y.presheaf.stalk y →+* A := g.codRestrict A fun a ↦ ⟨a, rfl⟩
    have hker : RingHom.ker g = (⊥ : Ideal A).comap g' := by
      ext a
      rw [RingHom.mem_ker, Ideal.mem_comap, Ideal.mem_bot, Subtype.ext_iff]
      rfl
    rw [hker]
    exact Ideal.comap_isMaximal_of_surjective g' fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩
  refine (TauCeti.AlgebraicGeometry.Scheme.comap_stalkSpecializes_maximalIdeal_eq_iff h).mp ?_
  rw [← eq_maximalIdeal hmax]
  ext a
  exact (residue_eq_zero_iff _).symm

/-- **A point with a proper specialization in its fibre has transcendental residue field.** Let
`f : Y ⟶ X` be a morphism of schemes and `η ⤳ y` a specialization of distinct points with
`f y = f η`, for instance the generic point of a curve contracted by `f` to `f η` and a point of
that curve. Then `κ(η)` contains an element `w` transcendental over `κ(f η)`: no nonzero polynomial
over `κ(f η)` vanishes at `w` through the residue field map of `f`. -/
theorem exists_transcendental_of_specializes (f : Y ⟶ X) {η y : Y} (h : η ⤳ y) (hne : η ≠ y)
    (hf : f y = f η) :
    ∃ w : Y.residueField η, ∀ p : (X.residueField (f η))[X],
      p.eval₂ (f.residueFieldMap η).hom w = 0 → p = 0 := by
  let := (f.residueFieldMap η).hom.toAlgebra
  by_contra! H
  refine hne (f.eq_of_specializes_of_isAlgebraic h hf ⟨fun w ↦ ?_⟩)
  obtain ⟨p, hp, hp0⟩ := H w
  exact ⟨p, hp0, by rwa [aeval_def]⟩

end AlgebraicGeometry.Scheme.Hom
