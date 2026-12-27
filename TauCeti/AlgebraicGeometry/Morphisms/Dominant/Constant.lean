/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Constant morphisms are not dominant

A morphism `f : X ⟶ Y` of integral schemes is dominant exactly when the pullback of sections
extends to a homomorphism of function fields `K(Y) ⟶ K(X)`: a homomorphism sending the germ of
every section `s` over an open `U` to the germ of its pullback `f^* s` over `f⁻¹ U`
(`AlgebraicGeometry.Scheme.Hom.isDominant_iff_exists_germToFunctionField_comp_eq`). For a dominant
morphism this is the pullback of rational functions `f^*`. Otherwise `f` sends the generic point
of `X` to a point `y` that is not the generic point of `Y`; a nonzero section vanishing at `y`
then pulls back to a section vanishing at the generic point of `X`, hence to the zero rational
function, and no injective homomorphism of fields can send its nonzero germ to `0`.

A morphism whose image is a single closed point of a scheme with more than one point is not
dominant (`AlgebraicGeometry.Scheme.Hom.not_isDominant_of_forall_apply_eq`). This applies to a
constant morphism `X ⟶ Spec K ⟶ Y` through a `K`-rational point of a `K`-scheme `Y`, whose image
is a closed point (`AlgebraicGeometry.Scheme.Hom.not_isDominant_comp_of_section`). So a constant
morphism from a curve to the projective line, or to any curve, is not dominant and induces no
homomorphism of function fields.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isDominant_iff_exists_germToFunctionField_comp_eq`: a morphism of
  integral schemes is dominant exactly when the pullback of sections extends to the function
  fields.
* `AlgebraicGeometry.Scheme.Hom.not_isDominant_of_forall_apply_eq`: a morphism with a single
  closed point as image, into a scheme with more than one point, is not dominant.
* `AlgebraicGeometry.Scheme.Hom.not_isDominant_comp_of_section`: a morphism factoring through a
  rational point is not dominant, and
  `AlgebraicGeometry.Scheme.Hom.not_exists_germToFunctionField_comp_eq_of_section`: it induces no
  homomorphism of function fields.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section I.6.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

/-- **The pullback of rational functions exists only for dominant morphisms.** A morphism
`f : X ⟶ Y` of integral schemes is dominant exactly when some homomorphism `φ : K(Y) ⟶ K(X)` of
function fields sends the germ of every section `s` of `𝒪_Y` over an open `U` to the germ of its
pullback `f^* s` over `f⁻¹ U`, whenever both opens are nonempty. Such a `φ` is then the pullback of
rational functions `f^*` (`AlgebraicGeometry.Scheme.Hom.germToFunctionField_functionFieldMap`). -/
theorem isDominant_iff_exists_germToFunctionField_comp_eq [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) :
    IsDominant f ↔ ∃ φ : Y.functionField ⟶ X.functionField,
      ∀ (U : Y.Opens) [Nonempty U] [Nonempty (f ⁻¹ᵁ U)],
        Y.germToFunctionField U ≫ φ = f.app U ≫ X.germToFunctionField (f ⁻¹ᵁ U) := by
  refine ⟨fun _ ↦ ⟨f.functionFieldMap, fun U _ _ ↦ f.germToFunctionField_functionFieldMap U⟩,
    fun ⟨φ, hφ⟩ ↦ ?_⟩
  by_contra hf
  -- `f` sends the generic point of `X` to a point `y` whose stalk is not a field
  set y := f (genericPoint X)
  have hy : ¬ IsField (Y.presheaf.stalk y) := fun h ↦
    hf (isDominant_iff_genericPoint_eq.mpr (Scheme.eq_genericPoint_of_isField_stalk h))
  -- so some nonzero germ `t` at `y` vanishes at `y`, the germ of a section `s` over some `U ∋ y`
  obtain ⟨t, ht, ht0⟩ : ∃ t ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk y), t ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot
      (mt (IsLocalRing.isField_iff_maximalIdeal_eq).mpr hy)
  obtain ⟨U, hyU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq Y.presheaf t
  have : Nonempty U := ⟨⟨y, hyU⟩⟩
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨genericPoint X, hyU⟩⟩
  -- the pullback of `s` has zero germ at the generic point of `X`
  have hpull : X.germToFunctionField (f ⁻¹ᵁ U) (f.app U s) = 0 := by
    have hunit : ¬ IsUnit (f.stalkMap (genericPoint X) (Y.presheaf.germ U y hyU s)) :=
      fun h ↦ ht ((isUnit_map_iff (f.stalkMap (genericPoint X)).hom _).mp h)
    have hgerm : X.germToFunctionField (f ⁻¹ᵁ U) (f.app U s) =
        f.stalkMap (genericPoint X) (Y.presheaf.germ U y hyU s) :=
      congr($(f.germ_stalkMap U (genericPoint X) hyU) s).symm
    rw [hgerm]
    -- the stalk at the generic point is the function field, a field
    by_contra h
    exact hunit (Ne.isUnit (G₀ := X.functionField) h)
  -- while the germ of `s` at the generic point of `Y` is nonzero, and `φ` is injective
  have hs : Y.germToFunctionField U s ≠ 0 := fun h ↦ ht0 <| by
    rw [(germToFunctionField_injective Y U).eq_iff.mp (h.trans (map_zero _).symm), map_zero]
  exact hs (φ.hom.injective (by simpa [hpull] using congr($(hφ U) s)))

/-- **A constant morphism with closed value is not dominant**: a morphism `f : X ⟶ Y` sending every
point to the same closed point `y` of a scheme `Y` with more than one point is not dominant, since
its image is not dense. -/
theorem not_isDominant_of_forall_apply_eq [Nontrivial Y] (f : X ⟶ Y) {y : Y} (hy : IsClosed {y})
    (h : ∀ x, f x = y) : ¬ IsDominant f := by
  intro hf
  have hsub : Set.univ ⊆ {y} := by
    rw [← f.denseRange.closure_range, hy.closure_subset_iff]
    exact Set.range_subset_iff.mpr h
  obtain ⟨a, b, hab⟩ := exists_pair_ne Y
  exact hab ((hsub (Set.mem_univ a)).trans (hsub (Set.mem_univ b)).symm)

variable {K : Type u} [Field K] {π : Y ⟶ Spec (.of K)} {p : Spec (.of K) ⟶ Y}

/-- **A morphism through a rational point is not dominant**: if `p` is a `K`-rational point of a
scheme `Y` over `Spec K` with more than one point, every morphism `X ⟶ Spec K ⟶ Y` factoring
through `p` is not dominant. Its image is the closed point given by `p`. -/
theorem not_isDominant_comp_of_section [Nontrivial Y] (hp : p ≫ π = 𝟙 (Spec (.of K)))
    (g : X ⟶ Spec (.of K)) : ¬ IsDominant (g ≫ p) :=
  not_isDominant_of_forall_apply_eq _ (TauCeti.AlgebraicGeometry.isClosed_singleton_of_section hp)
    fun x ↦ by rw [Scheme.Hom.comp_apply, Subsingleton.elim (g x) (IsLocalRing.closedPoint K)]

/-- **A morphism through a rational point induces no homomorphism of function fields**: if `p` is
a `K`-rational point of an integral scheme `Y` over `Spec K` with more than one point, and `X` is
integral, no homomorphism `K(Y) ⟶ K(X)` sends the germ of every section to the germ of its
pullback along a morphism `X ⟶ Spec K ⟶ Y` factoring through `p`. -/
theorem not_exists_germToFunctionField_comp_eq_of_section [IsIntegral X] [IsIntegral Y]
    [Nontrivial Y] (hp : p ≫ π = 𝟙 (Spec (.of K))) (g : X ⟶ Spec (.of K)) :
    ¬ ∃ φ : Y.functionField ⟶ X.functionField,
      ∀ (U : Y.Opens) [Nonempty U] [Nonempty ((g ≫ p) ⁻¹ᵁ U)],
        Y.germToFunctionField U ≫ φ = (g ≫ p).app U ≫ X.germToFunctionField ((g ≫ p) ⁻¹ᵁ U) :=
  (isDominant_iff_exists_germToFunctionField_comp_eq (g ≫ p)).not.mp
    (not_isDominant_comp_of_section hp g)

end AlgebraicGeometry.Scheme.Hom
