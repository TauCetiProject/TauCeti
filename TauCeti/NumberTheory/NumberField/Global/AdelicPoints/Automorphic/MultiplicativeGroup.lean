/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Smooth
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Character
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.MultiplicativeGroup
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.ExponentialPolynomial
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.Torus
import TauCeti.RepresentationTheory.Automorphic.OneDimensional
import TauCeti.RepresentationTheory.RightRegular
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TotallyDisconnected
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Automorphic forms on `GL₁`

Let `K` be a number field. The adelic points of `𝔾ₘ = GL₁` are the ideles, and an automorphic form
on `GL₁` is a function on the idele class group of `K`. This file proves that the automorphic forms
on `GL₁` are exactly the finite sums

`x ↦ ∑ χ, χ(x) P_χ(log |x|)`

with Hecke characters `χ` and polynomials `P_χ`, and that the polynomials `P_χ` are unique. In
particular not every automorphic form on `GL₁` is a sum of characters: `log |x|` is not.

An automorphic form `f` is finite under `K_∞` and under the centre of the enveloping algebra. Since
`K_∞` meets every connected component of `∏_w K_wˣ`, and the principal ideles have finite index
modulo every open subgroup of the finite ideles, `f` is finite under translation by all ideles. So
it is a translation-finite continuous function on the idele class group, hence an exponential
polynomial. Conversely polynomials in `log |x|` are automorphic forms, as for every rational
character (`TauCeti.AdelicPoints.AutomorphicData.aeval_logIdeleNorm_mem_automorphicForms`).

## Main definitions

* `TauCeti.AdelicPoints.heckeExponentialPolynomial K`: the smooth function `∑ χ, χ(x) P_χ(log |x|)`.
* `TauCeti.AdelicPoints.AutomorphicData.generalizedCharacterExpansion`: the linear equivalence of
  the finitely supported families of polynomials `P_χ` with the automorphic forms on `GL₁`.

## Main results

* `TauCeti.AdelicPoints.heckeExponentialPolynomial_injective`: uniqueness of the polynomials `P_χ`.
* `isGFinite_rightTranslate_of_mem_automorphicForms_multiplicativeGroup`, in the namespace
  `TauCeti.AdelicPoints.AutomorphicData`: an automorphic form on `GL₁` is finite under translation
  by all adelic points.
* `generalizedCharacterExpansion_apply_symm_pointsMulEquiv`, in the namespace
  `TauCeti.AdelicPoints.AutomorphicData`: the value of the form with polynomials `P_χ` at an idele.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3, p. 195.
-/

public section

noncomputable section

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields TauCeti.MultiplicativeGroup
open Polynomial (aeval)
open scoped Polynomial
open scoped NumberField ContDiff Manifold NNReal LaurentPolynomial
open scoped NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints

open PointTopology

section

variable {K : Type*} [Field K] [NumberField K]

/-! ### Exponential polynomials as smooth functions -/

/-- The norm of the idele class of an adelic point of `𝔾ₘ` is the idele norm of its coordinate. -/
@[simp]
theorem ideleClassNorm_toIdeleClass
    (p : (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) × FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹]) :
    ideleClassNorm (toIdeleClass (𝓞 K) K p) =
      ideleNorm (pointsMulEquiv
        ((infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K K[T;T⁻¹]).symm p)) := by
  rw [toIdeleClass_apply, ideleClassNorm_mk]

variable (K) in
/-- The exponential polynomial `∑ χ, χ(x) P_χ(log |x|)` on the adelic points of `𝔾ₘ`, as a smooth
function of finite level, for a finitely supported family of polynomials `P_χ` indexed by the Hecke
characters `χ`. -/
def heckeExponentialPolynomial : (HeckeCharacter K →₀ ℂ[X]) →ₗ[ℂ] smoothFunctions K K[T;T⁻¹] :=
  Finsupp.lsum ℂ fun χ ↦ (adelicSmoothFunctions.mulCharacter
    ((groupLikeT K).heckeCharacterComp χ)).toLinearMap ∘ₗ
      (aeval (groupLikeT K).logIdeleNorm).toLinearMap

@[simp]
theorem heckeExponentialPolynomial_single (χ : HeckeCharacter K) (P : ℂ[X]) :
    heckeExponentialPolynomial K (.single χ P) = adelicSmoothFunctions.mulCharacter
      ((groupLikeT K).heckeCharacterComp χ) (aeval (groupLikeT K).logIdeleNorm P) := by
  simp [heckeExponentialPolynomial]

/-- The composition of a Hecke character `χ` with the coordinate of `𝔾ₘ` is the pullback of `χ`
along the map to the idele class group. -/
theorem heckeCharacterComp_groupLikeT_apply (χ : HeckeCharacter K)
    (p : (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) × FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹]) :
    ((groupLikeT K).heckeCharacterComp χ).val p = χ (toIdeleClass (𝓞 K) K p) := by
  rw [GroupLike.heckeCharacterComp_apply, characterValue_groupLikeT, toIdeleClass_apply]

/-- The smooth function of a family of polynomials is the pullback of an exponential polynomial on
the idele class group. -/
@[simp]
theorem heckeExponentialPolynomial_apply (c : HeckeCharacter K →₀ ℂ[X])
    (p : (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) × FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹]) :
    (heckeExponentialPolynomial K c).val p =
      exponentialPolynomial (fun c ↦ Real.log (ideleClassNorm c : ℝ≥0)) c
        (toIdeleClass (𝓞 K) K p) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' =>
    rw [map_add, map_add, Pi.add_apply, ← h, ← h', Subalgebra.coe_add, Pi.add_apply]
  | single χ P =>
    rw [heckeExponentialPolynomial_single, exponentialPolynomial_single,
      adelicSmoothFunctions.mulCharacter_apply, GroupLike.aeval_logIdeleNorm_apply,
      heckeCharacterComp_groupLikeT_apply, characterValue_groupLikeT,
      ← ideleClassNorm_toIdeleClass]

/-- The smooth function `∑ χ, χ(x) P_χ(log |x|)` determines the polynomials `P_χ`. -/
theorem heckeExponentialPolynomial_injective :
    Function.Injective (heckeExponentialPolynomial K) := fun c c' h ↦ by
  refine exponentialPolynomial_log_ideleClassNorm_injective <| funext <|
    (isQuotientMap_toIdeleClass (𝓞 K) K).surjective.forall.2 fun p ↦ ?_
  rw [← heckeExponentialPolynomial_apply, ← heckeExponentialPolynomial_apply, h]

/-- A smooth function that is the pullback of a function `g` on the idele class group is finite
under right translation exactly when `g` is. -/
theorem isGFinite_rightTranslate_iff_of_eq_comp_toIdeleClass {f : smoothFunctions K K[T;T⁻¹]}
    {g : IdeleClassGroup (𝓞 K) K → ℂ} (h : f.val = g ∘ toIdeleClass (𝓞 K) K) :
    (adelicSmoothFunctions.rightTranslate (infinitePointsModel K K[T;T⁻¹])
      (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w)
      (FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹])).IsGFinite f ↔
        (Representation.rightRegular ℂ (IdeleClassGroup (𝓞 K) K) ℂ).IsGFinite g := by
  rw [adelicSmoothFunctions.isGFinite_rightTranslate_iff, h,
    ← MonoidHom.coe_ofClass (toIdeleClass (𝓞 K) K)]
  refine Representation.isGFinite_rightRegular_comp_iff ?_
  rw [MonoidHom.coe_ofClass]
  exact (isQuotientMap_toIdeleClass (𝓞 K) K).surjective

end

namespace AutomorphicData

universe u
variable {K : Type u} [Field K] [NumberField K] (d : AutomorphicData K K[T;T⁻¹])

/-- The exponential polynomials `∑ χ, χ(x) P_χ(log |x|)` are automorphic forms on `GL₁`. -/
theorem heckeExponentialPolynomial_mem_automorphicForms (c : HeckeCharacter K →₀ ℂ[X]) :
    heckeExponentialPolynomial K c ∈ d.automorphicForms := by
  rw [← c.sum_single, Finsupp.sum, map_sum]
  refine sum_mem fun χ _ ↦ ?_
  rw [heckeExponentialPolynomial_single, mulCharacter_heckeCharacterComp_mem_automorphicForms_iff]
  exact d.aeval_logIdeleNorm_mem_automorphicForms _ _

variable {d} in
/-- Every automorphic form on `GL₁` is finite under right translation by all adelic points. -/
theorem isGFinite_rightTranslate_of_mem_automorphicForms_multiplicativeGroup
    {f : smoothFunctions K K[T;T⁻¹]}
    (hf : f ∈ d.automorphicForms) :
    (adelicSmoothFunctions.rightTranslate (infinitePointsModel K K[T;T⁻¹])
      (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w)
      (FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹])).IsGFinite f := by
  have h := mem_automorphicForms.1 hf
  refine adelicSmoothFunctions.isGFinite_rightTranslate_of_isCenterFinite
    (j := d.compactSubgroupAtInfinity.subtype) ?_
    (fun J ↦ ?_) h.compactFinite
    h.centerFinite h.left
  · rw [Subgroup.range_subtype]
    exact connectedComponentOfOne_sup_eq_top_of_maximal_isCompact
      d.maximal_isCompact_compactSubgroupAtInfinity
  · rw [← (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K K[T;T⁻¹]).range_subtype,
      ← MonoidHom.range_comp, range_snd_comp_subtype_rationalSubgroupOfInfinitePlacesFinite]
    exact finiteIndex_range_finiteDiagonal_sup (𝓞 K)
      (splitTorusCommHopfAlgProperty_laurentPolynomial K).torus J.isOpen

variable {d} in
/-- Every automorphic form on `GL₁` is an exponential polynomial `∑ χ, χ(x) P_χ(log |x|)`. -/
theorem exists_heckeExponentialPolynomial_eq {f : smoothFunctions K K[T;T⁻¹]}
    (hf : f ∈ d.automorphicForms) : ∃ c, heckeExponentialPolynomial K c = f := by
  -- `f` is the pullback of a function `g` on the idele class group.
  have hfac : f.val.FactorsThrough (toIdeleClass (𝓞 K) K) := fun p q h ↦ by
    have hγ : q * p⁻¹ ∈ rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K K[T;T⁻¹] :=
      toIdeleClass_eq_one_iff.1 (by rw [map_mul, map_inv, h, mul_inv_cancel])
    simpa using (adelicSmoothFunctions.mem_leftInvariant_iff.1
      (mem_automorphicForms.1 hf).left _ hγ p).symm
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff _).1 hfac
  have hgc : Continuous g := (isQuotientMap_toIdeleClass (𝓞 K) K).continuous_iff.2
    (hg ▸ adelicSmoothFunctions.continuous f)
  obtain ⟨c, hc⟩ := mem_range_exponentialPolynomial_log_ideleClassNorm_iff.2 ⟨hgc,
    (isGFinite_rightTranslate_iff_of_eq_comp_toIdeleClass hg).1
      (isGFinite_rightTranslate_of_mem_automorphicForms_multiplicativeGroup hf)⟩
  exact ⟨c, Subtype.ext <| funext fun p ↦ by
    rw [heckeExponentialPolynomial_apply, hc, hg, Function.comp_apply]⟩

/-- **The generalized character expansion** (Borel–Jacquet, §4.3). The automorphic forms on `GL₁`
over a number field `K` are the finite sums `∑ χ, χ(x) P_χ(log |x|)` with Hecke characters `χ` and
polynomials `P_χ`, and the polynomials are unique. -/
def generalizedCharacterExpansion : (HeckeCharacter K →₀ ℂ[X]) ≃ₗ[ℂ] d.automorphicForms :=
  .ofBijective ((heckeExponentialPolynomial K).codRestrict _
    d.heckeExponentialPolynomial_mem_automorphicForms)
    ⟨(LinearMap.injective_codRestrict_iff _).2 heckeExponentialPolynomial_injective,
      fun f ↦ (exists_heckeExponentialPolynomial_eq f.property).imp fun _ h ↦ Subtype.ext <| by
        rw [LinearMap.codRestrict_apply, h]⟩

@[simp]
theorem coe_generalizedCharacterExpansion (c : HeckeCharacter K →₀ ℂ[X]) :
    (d.generalizedCharacterExpansion c : smoothFunctions K K[T;T⁻¹]) =
      heckeExponentialPolynomial K c :=
  (rfl)

/-- The automorphic form of a family of polynomials `P_χ` has the value `∑ χ, χ(x) P_χ(log |x|)` at
the adelic point of `𝔾ₘ` with idele `x`. -/
theorem generalizedCharacterExpansion_apply_symm_pointsMulEquiv (c : HeckeCharacter K →₀ ℂ[X])
    (x : IdeleGroup (𝓞 K) K) :
    (d.generalizedCharacterExpansion c).val.val
        (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K K[T;T⁻¹] (pointsMulEquiv.symm x)) =
      c.sum fun χ P ↦ (χ x : ℂ) * P.eval (Real.log (ideleNorm x : ℝ≥0) : ℂ) := by
  rw [coe_generalizedCharacterExpansion, heckeExponentialPolynomial_apply,
    toIdeleClass_infinitePlacesFiniteContinuousMulEquiv, MulEquiv.apply_symm_apply,
    exponentialPolynomial_apply, ideleClassNorm_mk]

end AutomorphicData

end TauCeti.AdelicPoints
