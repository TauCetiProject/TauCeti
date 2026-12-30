/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Affine.Completion
public import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.Geometry.ComplexAnalyticSpace.Noetherian
import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification.Affine
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic
import TauCeti.Geometry.RingedSpace.OpenImmersion
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.RingTheory.FiniteType.ULift
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap
import Mathlib.AlgebraicGeometry.Noetherian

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

attribute [local instance] ULift.algebra' in
/-- **The comparison of stalks is that of an affine model.** For every point `x` of `X^an` there are
an ideal `I` of a polynomial ring `ℂ[X₀, …, Xₙ₋₁]` and a point `y` of the affine analytic model of
`I` such that the stalk map of the comparison `X^an ⟶ X` at `x` is isomorphic to the stalk map of
polynomial evaluation `Ideal.toSpecQuotient I` at `y`. -/
theorem exists_arrowStalkMapIso_toSpecQuotient :
    ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ))
      (y : (Ideal.toComplexAnalyticSpace.{u} I).obj.left),
      Nonempty (Arrow.mk ((comparison X).left.stalkMap x) ≅
        Arrow.mk ((Ideal.toSpecQuotient I).left.stalkMap y)) := by
  obtain ⟨R, g, _, z, φ, hφ, hz', hfin⟩ :=
    X.obj.hom.exists_isOpenImmersion_finiteType ((comparison X).left.base x)
  let : Algebra (ULift.{u} ℂ) R := φ.hom.toAlgebra
  have : Algebra.FiniteType (ULift.{u} ℂ) R := hfin
  obtain ⟨n, I, ⟨e⟩⟩ := Algebra.FiniteType.exists_uliftMvPolynomialQuotient_algEquiv.{0, u, u}
    (R := ℂ) R
  let ψ : CommRingCat.of (ULift.{u} (MvPolynomial (Fin n) ℂ ⧸ I)) ≅ R :=
    e.toRingEquiv.toCommRingCatIso
  have hψ : CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ I)).ulift ≫ ψ.hom = φ := by
    ext c
    -- `φ` is the algebra map of `R`, and the lift of `algebraMap ℂ _` is that of the source of `e`,
    -- both by definition.
    exact e.commutes c
  -- `k` is an open immersion over `ℂ` from `Spec (ℂ[X] ⧸ I)` onto a neighbourhood of `φ_X x`.
  let k : Spec (.of (ULift.{u} (MvPolynomial (Fin n) ℂ ⧸ I))) ⟶ X.obj.left := Spec.map ψ.inv ≫ g
  have hk : k ≫ X.obj.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ I)).ulift) := by
    rw [Category.assoc, ← hφ, ← Spec.map_comp, ← hψ, Category.assoc, ψ.hom_inv_id,
      Category.comp_id]
  let j : Over.mk (Spec.locallyRingedSpaceMap (CommRingCat.ofHom
      (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ I)).ulift)) ⟶ forgetToLocallyRingedSpace.obj X :=
    Over.homMk k.toLRSHom ((Scheme.Hom.comp_toLRSHom k _).symm.trans (congrArg _ hk))
  -- An open immersion of schemes is by definition one of locally ringed spaces.
  have : LocallyRingedSpace.IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion k)
  -- The affine analytic model is the analytification of this neighbourhood, so it is an open
  -- subspace of `X^an`, and it contains `x`.
  have hI := (Ideal.isAnalytificationOn_toSpecQuotient I).comp_isOpenImmersion j
  obtain ⟨l, hl⟩ := (isAnalytificationOn_comparison (X := X)).exists_hom _ (Set.subset_univ _)
  have := isAnalytificationOn_comparison.isOpenImmersion_of_comp_eq hI l hl
  have hx : x ∈ Set.range l.hom.left.base := by
    rw [isAnalytificationOn_comparison.range_eq_preimage_of_comp_eq hI l hl, Set.mem_preimage,
      LocallyRingedSpace.IsOpenImmersion.coe_opensRange]
    refine ⟨Spec.map ψ.hom z, ?_⟩
    have hz : Spec.map ψ.hom ≫ k = g := by
      rw [← Spec.map_comp_assoc, ψ.inv_hom_id, Spec.map_id, Category.id_comp]
    exact (Scheme.Hom.comp_apply _ _ z).symm.trans
      ((congrArg (fun k : Spec R ⟶ _ ↦ k z) hz).trans hz')
  obtain ⟨y, rfl⟩ := hx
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
        ((comparison X).left.base x)) ^ k :=
  Ideal.comap_eq_of_quotientMap_injective
    (quotientMap_stalkMap_comparison_bijective X x k).injective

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
  let A := (forgetToLocallyRingedSpace.obj X).left.presheaf.stalk ((comparison X).left.base x)
  let B := (complexSchemeAnalytification.obj X).obj.left.presheaf.stalk x
  have := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  have hX (z : X.obj.left) : IsNoetherianRing (X.obj.left.presheaf.stalk z) := inferInstance
  -- `A` is by definition the stalk of the locally Noetherian scheme `X` at the image of `x`.
  have : IsNoetherianRing A := hX _
  let _ : Algebra A B := ((comparison X).left.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap A B) := (comparison X).left.prop x
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr
    (Module.FaithfullyFlat.of_bijective_quotientMap_maximalIdeal_pow (A := A) (B := B)
      (quotientMap_stalkMap_comparison_bijective X x))

end TauCeti.complexSchemeAnalytification
