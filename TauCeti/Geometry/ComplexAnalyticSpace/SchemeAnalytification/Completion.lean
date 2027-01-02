/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import TauCeti.Geometry.ComplexAnalyticSpace.Affine.Completion
public import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Chart
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.Geometry.ComplexAnalyticSpace.Noetherian
import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification.Affine.Basic
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap

/-!
# Completed local rings of complex schemes and of their analytifications

Let `X` be a scheme locally of finite type over `ℂ`, with comparison `φ_X : X^an ⟶ X`, and let `x`
be a point of `X^an`. The canonical local homomorphism `𝒪_{X,φ_X(x)} → 𝒪_{X^an,x}` is an isomorphism
modulo every power of the maximal ideals, so it induces an isomorphism of completed local rings
(`TauCeti.complexSchemeAnalytification.completedAnalyticStalkComparison`), and it is faithfully flat
(`TauCeti.complexSchemeAnalytification.faithfullyFlat_stalkMap_comparison`). No separatedness or
quasi-compactness of `X` is assumed, and nilpotents are kept. The stalk map itself is in general not
surjective: the germ of `exp` at a point of the affine line is not a rational function.

This follows from the case of the affine analytic models, proved in
`TauCeti.Geometry.ComplexAnalyticSpace.Affine.Completion`. Near `φ_X(x)` the scheme `X` is an open
subscheme `Spec (ℂ[X₀, …, Xₙ₋₁] ⧸ I)`, whose analytification is the affine analytic model of `I`
and an open subspace of `X^an`. So the stalk map of `φ_X` at `x` is isomorphic to a stalk map of
`Ideal.toSpecQuotient I`
(`TauCeti.complexSchemeAnalytification.exists_arrowStalkMapIso_toSpecQuotient`).

## Main definitions

* `TauCeti.complexSchemeAnalytification.completedAnalyticStalkComparison X x`: the isomorphism of
  the maximal-ideal completions of `𝒪_{X,φ_X(x)}` and `𝒪_{X^an,x}` extending the stalk map.

## Main results

* `TauCeti.complexSchemeAnalytification.quotientMap_stalkMap_comparison_bijective`: the stalk map is
  bijective modulo the `k`-th powers of the maximal ideals.
* `TauCeti.complexSchemeAnalytification.comap_stalkMap_comparison_maximalIdeal_pow`: the preimage of
  the `k`-th power of the maximal ideal is the `k`-th power of the maximal ideal.
* `TauCeti.complexSchemeAnalytification.exists_sub_stalkMap_comparison_mem`: every analytic germ is
  congruent to an algebraic one modulo the `k`-th power of the maximal ideal.
* `TauCeti.complexSchemeAnalytification.map_maximalIdeal_stalkMap_comparison`: the maximal ideal of
  `𝒪_{X,φ_X(x)}` generates that of `𝒪_{X^an,x}`. Hence for a morphism `f : X ⟶ Y` whose stalk map
  at `φ_X(x)` is formally unramified, the maximal ideal of `𝒪_{Y^an,f^an(x)}` generates that of
  `𝒪_{X^an,x}`
  (`TauCeti.complexSchemeAnalytification.map_maximalIdeal_stalkMap_map`).
* `TauCeti.complexSchemeAnalytification.faithfullyFlat_stalkMap_comparison`: the stalk map is
  faithfully flat.

## References

* A. Grothendieck et al., *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII,
  Théorème et définition 1.1 and its proof.
* J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956),
  Proposition 3 and its corollaries.
-/

public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace TauCeti.complexSchemeAnalytification

open ComplexAnalyticSpace
open LocallyOfFiniteTypeComplexScheme (forgetToLocallyRingedSpace)

variable (X : LocallyOfFiniteTypeComplexScheme.{u})
  (x : (complexSchemeAnalytification.obj X).obj.left)

/-- **The comparison of stalks is that of an affine model.** For every point `x` of `X^an` there are
an ideal `I` of a polynomial ring `ℂ[X₀, …, Xₙ₋₁]` and a point `y` of the affine analytic model of
`I` such that the stalk map of the comparison `X^an ⟶ X` at `x` is isomorphic to the stalk map of
polynomial evaluation `Ideal.toSpecQuotient I` at `y`. -/
theorem exists_arrowStalkMapIso_toSpecQuotient :
    ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ))
      (y : (Ideal.toComplexAnalyticSpace.{u} I).obj.left),
      Nonempty (Arrow.mk ((comparison X).left.stalkMap x) ≅
        Arrow.mk ((Ideal.toSpecQuotient I).left.stalkMap y)) := by
  -- `j` is an open immersion over `ℂ` from `Spec (ℂ[X] ⧸ I)` onto a neighbourhood of `φ_X x`.
  obtain ⟨n, I, k, _, hx, hk⟩ :=
    X.obj.hom.exists_isOpenImmersion_mvPolynomialQuotient.{u, 0} ((comparison X).left.base x)
  let j : Ideal.specQuotient I ⟶ X := ObjectProperty.homMk (Over.homMk k hk)
  have : IsOpenImmersion j.hom.left := ‹IsOpenImmersion k›
  -- So the affine analytic model is an open subspace of `X^an`, and it contains `x`.
  obtain ⟨z, hz⟩ := (range_map_base j).ge hx
  let i := Ideal.specQuotientAnalytificationIso I
  let l := i.inv ≫ complexSchemeAnalytification.map j
  -- `Ideal.specQuotient I`, viewed as a locally ringed space over `ℂ`, is by definition the target
  -- of `Ideal.toSpecQuotient I`.
  let j' : Over.mk (Spec.locallyRingedSpaceMap (CommRingCat.ofHom
      (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ I)).ulift)) ⟶ forgetToLocallyRingedSpace.obj X :=
    forgetToLocallyRingedSpace.map j
  have hl : l.hom ≫ comparison X = Ideal.toSpecQuotient I ≫ j' := by
    simp only [l, ObjectProperty.FullSubcategory.comp_hom, Category.assoc, map_comp_comparison]
    exact Ideal.specQuotientAnalytificationIso_inv_comp_comparison_assoc I _
  have hil : i.hom.hom.left ≫ l.hom.left = (complexSchemeAnalytification.map j).hom.left :=
    congrArg (·.hom.left) (i.hom_inv_id_assoc (complexSchemeAnalytification.map j))
  have : LocallyRingedSpace.IsOpenImmersion j'.left :=
    LocallyOfFiniteTypeComplexScheme.isOpenImmersion_forgetToLocallyRingedSpace_map j
  -- Composites of morphisms over `ℂ` are by definition composites of the underlying morphisms.
  have : LocallyRingedSpace.IsOpenImmersion l.hom.left :=
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion
      (i.inv.hom.left ≫ (complexSchemeAnalytification.map j).hom.left))
  obtain ⟨y, rfl⟩ : ∃ y, l.hom.left.base y = x :=
    ⟨i.hom.hom.left.base z, (LocallyRingedSpace.base_mem_iff_of_comp_eq hil (W := {x})).mpr hz⟩
  exact ⟨n, I, y, ⟨LocallyRingedSpace.arrowStalkMapIso (congrArg (·.left) hl) y⟩⟩

/-- **The comparison is an isomorphism on jets.** The stalk map of the comparison `X^an ⟶ X` induces
bijections between the algebraic local ring and the analytic stalk modulo the `k`-th powers of
their maximal ideals. -/
theorem quotientMap_stalkMap_comparison_bijective (k : ℕ) :
    Function.Bijective (Ideal.quotientMap
      (maximalIdeal ((complexSchemeAnalytification.obj X).obj.left.presheaf.stalk x) ^ k)
      ((comparison X).left.stalkMap x).hom
      ((Ideal.pow_right_mono (maximalIdeal_comap ((comparison X).left.stalkMap x).hom).ge k).trans
        (Ideal.le_comap_pow _ k))) := by
  obtain ⟨n, I, y, ⟨e⟩⟩ := exists_arrowStalkMapIso_toSpecQuotient X x
  let eA : (forgetToLocallyRingedSpace.obj X).left.presheaf.stalk ((comparison X).left.base x) ≃+*
      (Spec.locallyRingedSpaceObj _).presheaf.stalk ((Ideal.toSpecQuotient I).left.base y) :=
    (Arrow.leftFunc.mapIso e).commRingCatIsoToRingEquiv
  let eB : (complexSchemeAnalytification.obj X).obj.left.presheaf.stalk x ≃+*
      (Ideal.toComplexAnalyticSpace I).obj.left.presheaf.stalk y :=
    (Arrow.rightFunc.mapIso e).commRingCatIsoToRingEquiv
  refine (Ideal.quotientMap_bijective_iff_of_ringEquiv eA eB (fun a ↦ ?_) ?_ ?_ _ _).mpr
    (Ideal.quotientMap_stalkMap_toSpecQuotient_bijective I y k)
  · -- This is the commutative square of the isomorphism `e`, on elements.
    exact (congr($(CommRingCat.hom_ext_iff.mp e.hom.w) a)).symm
  · exact (Ideal.map_pow _ _ _).trans (congrArg (· ^ k) (map_ringEquiv_maximalIdeal eA))
  · exact (Ideal.map_pow _ _ _).trans (congrArg (· ^ k) (map_ringEquiv_maximalIdeal eB))

/-- **The comparison on jets.** The preimage under the stalk map of the comparison `X^an ⟶ X` of the
`k`-th power of the maximal ideal of the analytic stalk is the `k`-th power of the maximal ideal of
the algebraic local ring. -/
theorem comap_stalkMap_comparison_maximalIdeal_pow (k : ℕ) :
    (maximalIdeal ((complexSchemeAnalytification.obj X).obj.left.presheaf.stalk x) ^ k).comap
        ((comparison X).left.stalkMap x).hom =
      maximalIdeal ((forgetToLocallyRingedSpace.obj X).left.presheaf.stalk
        ((comparison X).left.base x)) ^ k := by
  have h := (quotientMap_stalkMap_comparison_bijective X x k).injective
  rwa [Ideal.quotientMap, Ideal.injective_lift_iff, ← RingHom.comap_ker, Ideal.mk_ker] at h

/-- **Analytic jets are algebraic.** Every analytic germ at `x` is congruent, modulo the `k`-th
power of the maximal ideal, to the image of an element of the algebraic local ring. -/
theorem exists_sub_stalkMap_comparison_mem (k : ℕ)
    (b : (complexSchemeAnalytification.obj X).obj.left.presheaf.stalk x) :
    ∃ a, b - (comparison X).left.stalkMap x a ∈
      maximalIdeal ((complexSchemeAnalytification.obj X).obj.left.presheaf.stalk x) ^ k := by
  obtain ⟨a, ha⟩ := (quotientMap_stalkMap_comparison_bijective X x k).surjective
    (Ideal.Quotient.mk _ b)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [Ideal.quotientMap_mk] at ha
  exact ⟨a, Ideal.Quotient.eq.mp ha.symm⟩

/-- **The completed-stalk comparison.** For a scheme `X` locally of finite type over `ℂ` and a point
`x` of `X^an`, the canonical map from the local ring of `X` at the image of `x` to the stalk of
`X^an` at `x` induces an isomorphism of their maximal-ideal completions. -/
def completedAnalyticStalkComparison :
    AdicCompletion (maximalIdeal ((forgetToLocallyRingedSpace.obj X).left.presheaf.stalk
        ((comparison X).left.base x)))
        ((forgetToLocallyRingedSpace.obj X).left.presheaf.stalk ((comparison X).left.base x)) ≃+*
      AdicCompletion
        (maximalIdeal ((complexSchemeAnalytification.obj X).obj.left.presheaf.stalk x))
        ((complexSchemeAnalytification.obj X).obj.left.presheaf.stalk x) :=
  (AdicCompletion.mapEquivOfBijective ((comparison X).left.stalkMap x).hom.toIntAlgHom
    (maximalIdeal_comap ((comparison X).left.stalkMap x).hom).ge
    (quotientMap_stalkMap_comparison_bijective X x)).toRingEquiv

/-- Modulo the `k`-th powers of the maximal ideals, the completed-stalk comparison is the
isomorphism on jets `quotientMap_stalkMap_comparison_bijective` induced by the stalk map. -/
@[simp]
theorem evalₐ_completedAnalyticStalkComparison (k : ℕ)
    (z : AdicCompletion (maximalIdeal ((forgetToLocallyRingedSpace.obj X).left.presheaf.stalk
        ((comparison X).left.base x)))
        ((forgetToLocallyRingedSpace.obj X).left.presheaf.stalk ((comparison X).left.base x))) :
    AdicCompletion.evalₐ _ k (completedAnalyticStalkComparison X x z) =
      Ideal.quotientMap _ ((comparison X).left.stalkMap x).hom
        ((Ideal.pow_right_mono (maximalIdeal_comap ((comparison X).left.stalkMap x).hom).ge k).trans
          (Ideal.le_comap_pow _ k)) (AdicCompletion.evalₐ _ k z) :=
  (congrArg _ (AdicCompletion.mapEquivOfBijective_apply _ _ _ _)).trans
    (AdicCompletion.evalₐ_mapₐ _ (maximalIdeal_comap ((comparison X).left.stalkMap x).hom).ge k z)

/-- The completed-stalk comparison extends the stalk map of the comparison `X^an ⟶ X`. -/
@[simp]
theorem completedAnalyticStalkComparison_of
    (a : (forgetToLocallyRingedSpace.obj X).left.presheaf.stalk ((comparison X).left.base x)) :
    completedAnalyticStalkComparison X x (AdicCompletion.of _ _ a) =
      AdicCompletion.of _ _ ((comparison X).left.stalkMap x a) :=
  (AdicCompletion.mapEquivOfBijective_apply _ _ _ _).trans
    (AdicCompletion.mapₐ_of _ (maximalIdeal_comap ((comparison X).left.stalkMap x).hom).ge a)

/-- The inverse of the completed-stalk comparison sends the image of an algebraic germ in the
analytic stalk back to that germ. -/
@[simp]
theorem completedAnalyticStalkComparison_symm_of
    (a : (forgetToLocallyRingedSpace.obj X).left.presheaf.stalk ((comparison X).left.base x)) :
    (completedAnalyticStalkComparison X x).symm
        (AdicCompletion.of _ _ ((comparison X).left.stalkMap x a)) = AdicCompletion.of _ _ a := by
  rw [RingEquiv.symm_apply_eq, completedAnalyticStalkComparison_of]

/-- **Flatness of analytification on stalks.** For a scheme `X` locally of finite type over `ℂ` and
a point `x` of `X^an`, the canonical map from the local ring of `X` at the image of `x` to the stalk
of `X^an` at `x` is faithfully flat. -/
theorem faithfullyFlat_stalkMap_comparison :
    ((comparison X).left.stalkMap x).hom.FaithfullyFlat := by
  obtain ⟨n, I, y, ⟨e⟩⟩ := exists_arrowStalkMapIso_toSpecQuotient X x
  exact (RingHom.FaithfullyFlat.respectsIso.arrow_mk_iso_iff e).mpr
    (Ideal.faithfullyFlat_stalkMap_toSpecQuotient I y)

/-- **The algebraic maximal ideal generates the analytic one.** Along the stalk map of the
comparison `X^an ⟶ X` at `x`, the maximal ideal of `𝒪_{X,φ_X(x)}` generates that of `𝒪_{X^an,x}`. -/
theorem map_maximalIdeal_stalkMap_comparison :
    (maximalIdeal ((forgetToLocallyRingedSpace.obj X).left.presheaf.stalk
      ((comparison X).left.base x))).map ((comparison X).left.stalkMap x).hom =
        maximalIdeal ((complexSchemeAnalytification.obj X).obj.left.presheaf.stalk x) := by
  refine le_antisymm (LocallyRingedSpace.map_maximalIdeal_stalkMap_le _ x) ?_
  -- By Nakayama's lemma it suffices to generate the maximal ideal modulo its square.
  refine Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
    (ringJacobson_eq_maximalIdeal _).ge fun b hb ↦ ?_
  obtain ⟨a, ha⟩ := exists_sub_stalkMap_comparison_mem X x 2 b
  rw [pow_two] at ha
  have ha' : a ∈ maximalIdeal _ := by
    rw [← pow_one (maximalIdeal _), ← comap_stalkMap_comparison_maximalIdeal_pow X x 1, pow_one]
    have := Ideal.sub_mem _ hb (Ideal.mul_le_right ha)
    rwa [sub_sub_cancel] at this
  rw [← add_sub_cancel (((comparison X).left.stalkMap x).hom a) b]
  exact add_mem (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha')) (Ideal.mem_sup_right ha)

variable {X} in
/-- **Unramified morphisms after analytification.** If the stalk map of `f : X ⟶ Y` at the image of
`x` in `X` is formally unramified, for instance if `f` is, then along the stalk map of `f^an` at `x`
the maximal ideal of `𝒪_{Y^an,f^an(x)}` generates that of `𝒪_{X^an,x}`. -/
theorem map_maximalIdeal_stalkMap_map {Y : LocallyOfFiniteTypeComplexScheme.{u}} (f : X ⟶ Y)
    (hf : (f.hom.left.stalkMap ((comparison X).left.base x)).hom.FormallyUnramified) :
    (maximalIdeal ((complexSchemeAnalytification.obj Y).obj.left.presheaf.stalk
      ((complexSchemeAnalytification.map f).hom.left.base x))).map
        ((complexSchemeAnalytification.map f).hom.left.stalkMap x).hom =
      maximalIdeal ((complexSchemeAnalytification.obj X).obj.left.presheaf.stalk x) := by
  have : LocallyOfFiniteType (f.hom.left ≫ Y.obj.hom) := by
    rw [Over.w f.hom]
    exact X.property
  have := locallyOfFiniteType_of_comp f.hom.left Y.obj.hom
  refine LocallyRingedSpace.map_maximalIdeal_stalkMap_eq_of_comp (g := (comparison Y).left) ?_
  rw [map_hom_left_comp_comparison_left]
  exact LocallyRingedSpace.map_maximalIdeal_stalkMap_comp_eq
    (map_maximalIdeal_stalkMap_comparison X x)
    (f.hom.left.map_maximalIdeal_stalkMap_of_formallyUnramified_stalkMap _ hf)

end TauCeti.complexSchemeAnalytification
