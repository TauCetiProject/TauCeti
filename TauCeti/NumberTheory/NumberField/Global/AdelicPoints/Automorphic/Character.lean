/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Form
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.HarishChandra
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Restriction
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift
public import TauCeti.RepresentationTheory.Automorphic.CharacterTwist
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.RepresentationTheory.Automorphic.CentralCharacter.ExponentialPolynomial
import TauCeti.RepresentationTheory.Automorphic.FiniteDimensional
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TotallyDisconnected
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Hecke characters as automorphic forms

Let `G = Spec H` be a smooth affine group over a number field `K` and let `χ : G → 𝔾ₘ` be a
character defined over `K`, for example the determinant of `GL_n`. A Hecke character `η` of `K`
gives the character `x ↦ η(χ(x))` of `G(𝔸_K)`. It is trivial on `G(K)`, it is smooth, because
continuous homomorphisms of Lie groups are smooth and continuous characters of the finite adelic
points have open kernel, and it has moderate growth, because `|η(χ(x))|` is a real power of the
idele norm of `χ(x)`. Hence it is an automorphic form, and multiplication by it is an automorphism
of the space of automorphic forms.

The logarithm `log |χ(x)|` of the idele norm of `χ(x)` is an additive character of `G(𝔸_K)`, the
pairing of the Harish-Chandra map `TauCeti.AdelicPoints.harishChandra` with `χ`. It and all
polynomials in it are automorphic forms too: the translates of `P(log |χ(x)|)` span a
finite-dimensional space, and `|log t| ≤ t⁻¹ + t`.

## Main definitions

* `GroupLike.heckeCharacterComp`: the smooth character `η ∘ χ` in the coordinates for automorphic
  forms, as a homomorphism in the Hecke character `η`.
* `GroupLike.logIdeleNorm`: the smooth function `log |χ(x)|`.

## Main results

* `GroupLike.finitePart_heckeCharacterComp`: its finite part, in terms of the finite part of `η`.
* `hasModerateGrowth_ideleNorm_characterValue_infinitePlacesFinite`, in the namespace
  `TauCeti.AdelicPoints.AutomorphicData`: the idele norm of `χ` has moderate growth.
* `TauCeti.AdelicPoints.AutomorphicData.characterUnit_heckeCharacterComp_mem_automorphicForms`:
  `η ∘ χ` is an automorphic form.
* `TauCeti.AdelicPoints.AutomorphicData.aeval_logIdeleNorm_mem_automorphicForms`: polynomials in
  `log |χ(x)|` are automorphic forms.
* `TauCeti.AdelicPoints.AutomorphicData.map_mulCharacter_heckeCharacterComp_automorphicForms`:
  multiplication by `η ∘ χ` maps the space of automorphic forms onto itself.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*
  (1979), §§4.2–4.6.
-/

public section

noncomputable section

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields
open Polynomial (aeval coe_aeval_eq_eval)
open scoped NumberField ContDiff Manifold NNReal Polynomial
open scoped NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints

open PointTopology

/-- The value of a rational character at a rational point is a principal idele. -/
theorem _root_.GroupLike.characterValue_mem_principalSubgroup {R K H : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [CommRing H]
    [HopfAlgebra K H] (χ : GroupLike K H)
    {g : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints R K H}
    (hg : g ∈ rationalSubgroupOfInfinitePlacesFinite R K H) :
    χ.characterValue (AdeleRing R K) ((infinitePlacesFiniteContinuousMulEquiv R K H).symm g) ∈
      IdeleGroup.principalSubgroup R K := by
  rw [← SetLike.mem_coe, coe_rationalSubgroupOfInfinitePlacesFinite] at hg
  obtain ⟨_, ⟨γ, rfl⟩, rfl⟩ := hg
  rw [ContinuousMulEquiv.symm_apply_apply]
  exact (IdeleGroup.mem_principalSubgroup_iff _ _ _).2
    ⟨γ.ofConv χ, by rw [GroupLike.val_characterValue, diagonal_apply_apply]⟩

section

variable {K H : Type*} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.Smooth K H]

/-- **The character `η ∘ χ` of `G(𝔸_K)`** for a character `χ : G → 𝔾ₘ` over `K` and a Hecke
character `η`, in the coordinates for automorphic forms. It is multiplicative in `η`. -/
def _root_.GroupLike.heckeCharacterComp (χ : GroupLike K H) :
    HeckeCharacter K →* adelicSmoothFunctions.smoothCharacters (infinitePointsModel K H)
      (∀ w, InfiniteLocalPoints K H w) (FiniteAdelicPoints (𝓞 K) K H) where
  toFun η :=
    ⟨((η : IdeleClassGroup (𝓞 K) K →* ℂˣ).comp (QuotientGroup.mk' _)).comp
      ((χ.characterValue (AdeleRing (𝓞 K) K)).comp
        (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).symm.toMonoidHom),
    adelicSmoothFunctions.mem_smoothCharacters_iff_continuous.2 <| η.continuous.comp <|
      QuotientGroup.continuous_mk.comp <| χ.continuous_characterValue.comp
        (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).symm.continuous⟩
  -- the values of the trivial Hecke character and of a product are pointwise by definition
  map_one' := Subtype.ext <| MonoidHom.ext fun _ ↦ rfl
  map_mul' _ _ := Subtype.ext <| MonoidHom.ext fun _ ↦ rfl

@[simp]
theorem _root_.GroupLike.heckeCharacterComp_apply (χ : GroupLike K H) (η : HeckeCharacter K)
    (p : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H) :
    (χ.heckeCharacterComp η).val p =
      η (χ.characterValue (AdeleRing (𝓞 K) K)
        ((infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).symm p) : IdeleGroup (𝓞 K) K) :=
  (rfl)

/-- The finite part of `η ∘ χ` is the composition of the finite part of `η` with `χ`. -/
theorem _root_.GroupLike.finitePart_heckeCharacterComp (χ : GroupLike K H) (η : HeckeCharacter K)
    (t : FiniteAdelicPoints (𝓞 K) K H) :
    adelicSmoothFunctions.finitePart (χ.heckeCharacterComp η) t =
      η.finitePart (χ.characterValue (FiniteAdeleRing (𝓞 K) K) t) := by
  have h : χ.characterValue (AdeleRing (𝓞 K) K)
      ((infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).symm (1, t)) =
        IdeleGroup.ofFiniteIdele (𝓞 K) K (χ.characterValue (FiniteAdeleRing (𝓞 K) K) t) := by
    have ht : (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).symm (1, t) =
        finiteEmbed (𝓞 K) K H t := by
      rw [ContinuousMulEquiv.symm_apply_eq]
      exact Prod.ext (funext fun w ↦ by simp) (by simp)
    refine Units.ext ?_
    rw [ht, GroupLike.val_characterValue, IdeleGroup.coe_ofFiniteIdele]
    exact (finiteEmbed_apply_apply t _).trans (by simp)
  rw [adelicSmoothFunctions.finitePart_apply, GroupLike.heckeCharacterComp_apply, h,
    HeckeCharacter.finitePart_apply]

/-- The character `η ∘ χ` is trivial on the rational points. -/
theorem _root_.GroupLike.rationalSubgroupOfInfinitePlacesFinite_le_ker_heckeCharacterComp
    (χ : GroupLike K H) (η : HeckeCharacter K) :
    rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H ≤ (χ.heckeCharacterComp η).val.ker := by
  intro g hg
  rw [MonoidHom.mem_ker, GroupLike.heckeCharacterComp_apply,
    (QuotientGroup.eq_one_iff _).2 (χ.characterValue_mem_principalSubgroup hg), map_one]

/-- The logarithm `log |χ(x)|` of the idele norm of the value of a rational character `χ` of `G`, as
a smooth function of finite level. It is the pairing of the Harish-Chandra map with `χ`. -/
def _root_.GroupLike.logIdeleNorm (χ : GroupLike K H) : smoothFunctions K H :=
  ⟨fun p ↦ ((harishChandra K H
      ((infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).symm p)).toAdd χ : ℂ),
    adelicSmoothFunctions.ofReal_comp_mem_of_map_mul_eq_add
      (fun p q ↦ by rw [map_mul, map_mul, toAdd_mul, RealCharacterSpace.add_apply])
      (by simpa only [Function.comp_def, harishChandra_apply, ideleClassNorm_mk] using
        continuous_log_ideleClassNorm.comp <| QuotientGroup.continuous_mk.comp <|
          χ.continuous_characterValue.comp <|
            map_continuous (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).symm)⟩

/-- The value of `log |χ(x)|` is the pairing of the Harish-Chandra map with `χ`. -/
theorem _root_.GroupLike.logIdeleNorm_apply_eq_harishChandra (χ : GroupLike K H)
    (p : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H) :
    χ.logIdeleNorm.val p = (harishChandra K H
      ((infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).symm p)).toAdd χ :=
  (rfl)

@[simp]
theorem _root_.GroupLike.logIdeleNorm_apply (χ : GroupLike K H)
    (p : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H) :
    χ.logIdeleNorm.val p = Real.log (ideleNorm (χ.characterValue (AdeleRing (𝓞 K) K)
      ((infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).symm p)) : ℝ≥0) := by
  rw [GroupLike.logIdeleNorm_apply_eq_harishChandra, harishChandra_apply]

/-- The function `log |χ(x)|` is an additive character. -/
theorem _root_.GroupLike.logIdeleNorm_apply_mul (χ : GroupLike K H)
    (p q : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H) :
    χ.logIdeleNorm.val (p * q) = χ.logIdeleNorm.val p + χ.logIdeleNorm.val q := by
  simp only [GroupLike.logIdeleNorm_apply_eq_harishChandra, map_mul, toAdd_mul,
    RealCharacterSpace.add_apply, Complex.ofReal_add]

/-- The function `log |χ(x)|` vanishes at the rational points. -/
theorem _root_.GroupLike.logIdeleNorm_apply_eq_zero_of_mem (χ : GroupLike K H)
    {g : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H}
    (hg : g ∈ rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) : χ.logIdeleNorm.val g = 0 := by
  rw [← SetLike.mem_coe, coe_rationalSubgroupOfInfinitePlacesFinite] at hg
  obtain ⟨_, ⟨γ, rfl⟩, rfl⟩ := hg
  rw [GroupLike.logIdeleNorm_apply_eq_harishChandra, ContinuousMulEquiv.symm_apply_apply,
    harishChandra_diagonal, toAdd_one, RealCharacterSpace.zero_apply, Complex.ofReal_zero]

/-- A polynomial in the logarithm of the idele norm of `χ` has the value `P(log |χ(x)|)`. -/
@[simp]
theorem _root_.GroupLike.aeval_logIdeleNorm_apply (χ : GroupLike K H) (P : ℂ[X])
    (p : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H) :
    (aeval χ.logIdeleNorm P).val p =
      P.eval (Real.log (ideleNorm (χ.characterValue (AdeleRing (𝓞 K) K)
        ((infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).symm p)) : ℝ≥0) : ℂ) := by
  rw [Polynomial.aeval_subalgebra_coe, Polynomial.aeval_fn_apply, coe_aeval_eq_eval,
    GroupLike.logIdeleNorm_apply]

end

namespace AutomorphicData

universe u
variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.Smooth K H]
  (d : AutomorphicData K H) (χ : GroupLike K H) (η : HeckeCharacter K)

omit [Algebra.Smooth K H] in
/-- The idele norm of the value of a rational character has moderate growth, in the coordinates for
automorphic forms. -/
theorem hasModerateGrowth_ideleNorm_characterValue_infinitePlacesFinite :
    HasModerateGrowth d.height fun p ↦ ((ideleNorm (χ.characterValue (AdeleRing (𝓞 K) K)
      ((infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).symm p)) : ℝ≥0) : ℝ) :=
  d.hasModerateGrowth_comp_infinitePlacesFiniteContinuousMulEquiv_iff.1 <| by
    simpa only [ContinuousMulEquiv.symm_apply_apply] using
      AdelicPoints.hasModerateGrowth_ideleNorm_characterValue d.embedding.surjective χ

/-- The character `η ∘ χ` has moderate growth. -/
theorem hasModerateGrowth_heckeCharacterComp :
    HasModerateGrowth d.height fun p ↦ ((χ.heckeCharacterComp η).val p : ℂ) := by
  have h₀ x := zero_le_one.trans (d.one_le_height x)
  rcases le_total 0 η.shift with hη | hη
  · refine ((d.hasModerateGrowth_ideleNorm_characterValue_infinitePlacesFinite χ).rpow_const h₀
      hη).of_norm_le fun p ↦ ?_
    rw [GroupLike.heckeCharacterComp_apply, HeckeCharacter.norm_apply_eq_rpow_shift,
      ideleClassNorm_mk]
    exact Real.le_norm_self _
  · refine ((d.hasModerateGrowth_ideleNorm_characterValue_infinitePlacesFinite χ⁻¹).rpow_const h₀
      (neg_nonneg.2 hη)).of_norm_le fun p ↦ ?_
    rw [GroupLike.heckeCharacterComp_apply, HeckeCharacter.norm_apply_eq_rpow_shift,
      ideleClassNorm_mk]
    simp [GroupLike.characterValue_inv, Real.inv_rpow, Real.rpow_neg, le_abs_self]

/-- **A Hecke character composed with a rational character of `G` is an automorphic form.** -/
theorem characterUnit_heckeCharacterComp_mem_automorphicForms :
    (adelicSmoothFunctions.characterUnit (χ.heckeCharacterComp η) :
      smoothFunctions K H) ∈ d.automorphicForms :=
  mem_automorphicForms.2 <| adelicSmoothFunctions.isAutomorphicForm_characterUnit_iff.2
    ⟨χ.rationalSubgroupOfInfinitePlacesFinite_le_ker_heckeCharacterComp η,
      d.hasModerateGrowth_heckeCharacterComp χ η⟩

variable {d χ η} in
/-- **Twisting by `η ∘ χ` preserves and reflects automorphic forms.** -/
@[simp]
theorem mulCharacter_heckeCharacterComp_mem_automorphicForms_iff
    {f : smoothFunctions K H} :
    adelicSmoothFunctions.mulCharacter (χ.heckeCharacterComp η) f ∈ d.automorphicForms ↔
      f ∈ d.automorphicForms := by
  rw [mem_automorphicForms, mem_automorphicForms]
  refine adelicSmoothFunctions.isAutomorphicForm_mulCharacter_iff
    (fun x ↦ zero_le_one.trans (d.one_le_height x))
    (χ.rationalSubgroupOfInfinitePlacesFinite_le_ker_heckeCharacterComp η)
    (d.hasModerateGrowth_heckeCharacterComp χ η) ?_
  simpa using d.hasModerateGrowth_heckeCharacterComp χ η⁻¹

/-- The logarithm of the idele norm of a rational character has moderate growth. -/
theorem hasModerateGrowth_logIdeleNorm : HasModerateGrowth d.height χ.logIdeleNorm.val := by
  refine ((d.hasModerateGrowth_ideleNorm_characterValue_infinitePlacesFinite χ⁻¹).add
    (d.hasModerateGrowth_ideleNorm_characterValue_infinitePlacesFinite χ)
      d.one_le_height).of_norm_le fun p ↦ ?_
  rw [GroupLike.logIdeleNorm_apply, Complex.norm_real, Real.norm_eq_abs, Pi.add_apply]
  -- The claim is `|log t| ≤ t⁻¹ + t` for `t = |χ(x)|`.
  refine le_trans ?_ (Real.le_norm_self _)
  simpa [GroupLike.characterValue_inv, Real.rpow_neg_one] using
    Real.abs_log_le_inv_mul_rpow_add_rpow (coe_ideleNorm_pos (χ.characterValue (AdeleRing (𝓞 K) K)
      ((infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).symm p))).le one_pos

/-- **Polynomials in the logarithm of the idele norm of a rational character are automorphic
forms.** -/
theorem aeval_logIdeleNorm_mem_automorphicForms (P : ℂ[X]) :
    aeval χ.logIdeleNorm P ∈ d.automorphicForms := by
  have hgr : HasModerateGrowth d.height (aeval χ.logIdeleNorm P).val := by
    have h₀ x := zero_le_one.trans (d.one_le_height x)
    induction P using Polynomial.induction_on with
    | C a =>
      rw [Polynomial.aeval_C]
      exact .const a
    | add p q hp hq => simpa using hp.add hq d.one_le_height
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
      exact h.mul (d.hasModerateGrowth_logIdeleNorm χ) h₀
  have hfin : (adelicSmoothFunctions.rightTranslate (infinitePointsModel K H)
      (∀ w, InfiniteLocalPoints K H w) (FiniteAdelicPoints (𝓞 K) K H)).IsGFinite
        (aeval χ.logIdeleNorm P) := by
    rw [adelicSmoothFunctions.isGFinite_rightTranslate_iff]
    convert isGFinite_exponentialPolynomial (ℓ := fun p ↦ (χ.logIdeleNorm.val p).re)
      (fun p q ↦ by rw [χ.logIdeleNorm_apply_mul, Complex.add_re]) (.single 1 P) using 1
    ext p
    simp
  refine mem_automorphicForms.2 ⟨adelicSmoothFunctions.mem_leftInvariant_iff.2 fun γ hγ x ↦ ?_,
    hfin.comp _,
    adelicSmoothFunctions.isCenterFinite_of_isGFinite_rightTranslate_comp_inl (hfin.comp _), hgr⟩
  have h : χ.logIdeleNorm.val (γ * x) = χ.logIdeleNorm.val x := by
    rw [χ.logIdeleNorm_apply_mul, χ.logIdeleNorm_apply_eq_zero_of_mem hγ, zero_add]
  rw [GroupLike.logIdeleNorm_apply, GroupLike.logIdeleNorm_apply] at h
  rw [GroupLike.aeval_logIdeleNorm_apply, GroupLike.aeval_logIdeleNorm_apply, h]

/-- Multiplication by `η ∘ χ` maps the space of automorphic forms onto itself. -/
theorem map_mulCharacter_heckeCharacterComp_automorphicForms :
    d.automorphicForms.map (adelicSmoothFunctions.mulCharacter
      (χ.heckeCharacterComp η)).toLinearMap = d.automorphicForms := by
  rw [automorphicForms_def]
  exact adelicSmoothFunctions.map_mulCharacter_automorphicForms
    (χ.rationalSubgroupOfInfinitePlacesFinite_le_ker_heckeCharacterComp η)
    (d.hasModerateGrowth_heckeCharacterComp χ η)
    (by simpa using d.hasModerateGrowth_heckeCharacterComp χ η⁻¹)

end AutomorphicData

end TauCeti.AdelicPoints
