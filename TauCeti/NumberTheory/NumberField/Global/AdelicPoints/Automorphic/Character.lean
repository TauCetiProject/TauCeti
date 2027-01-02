/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Form
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Restriction
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift
public import TauCeti.RepresentationTheory.Automorphic.CharacterTwist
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

## Main definitions

* `GroupLike.heckeCharacterComp`: the smooth character `η ∘ χ` in the coordinates for automorphic
  forms, as a homomorphism in the Hecke character `η`.

## Main results

* `GroupLike.finitePart_heckeCharacterComp`: its finite part, in terms of the finite part of `η`.
* `TauCeti.AdelicPoints.AutomorphicData.characterUnit_mem_automorphicForms_iff`: the characters of
  `G(𝔸_K)` that are automorphic forms.
* `TauCeti.AdelicPoints.AutomorphicData.characterUnit_heckeCharacterComp_mem_automorphicForms`:
  `η ∘ χ` is an automorphic form.
* `TauCeti.AdelicPoints.AutomorphicData.map_mulCharacter_heckeCharacterComp_automorphicForms`:
  multiplication by `η ∘ χ` maps the space of automorphic forms onto itself.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*
  (1979), §§4.2–4.6.
-/

public section

noncomputable section

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields
open scoped NumberField ContDiff Manifold NNReal
open scoped NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints

open PointTopology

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
  rw [← SetLike.mem_coe, coe_rationalSubgroupOfInfinitePlacesFinite] at hg
  obtain ⟨_, ⟨γ, rfl⟩, rfl⟩ := hg
  -- `χ(γ)` is a principal idele, whose idele class is trivial
  have h : (χ.characterValue (AdeleRing (𝓞 K) K) (diagonal (𝓞 K) K H γ) : IdeleGroup (𝓞 K) K) ∈
      IdeleGroup.principalSubgroup (𝓞 K) K :=
    (IdeleGroup.mem_principalSubgroup_iff _ _ _).2
      ⟨γ.ofConv χ, by rw [GroupLike.val_characterValue, diagonal_apply_apply]⟩
  rw [MonoidHom.mem_ker, GroupLike.heckeCharacterComp_apply, ContinuousMulEquiv.symm_apply_apply,
    (QuotientGroup.eq_one_iff _).2 h, map_one]

end

namespace AutomorphicData

universe u
variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.Smooth K H]
  (d : AutomorphicData K H) (χ : GroupLike K H) (η : HeckeCharacter K)

/-- The character `η ∘ χ` has moderate growth. -/
theorem hasModerateGrowth_heckeCharacterComp :
    HasModerateGrowth d.height fun p ↦ ((χ.heckeCharacterComp η).val p : ℂ) := by
  have h₀ x := zero_le_one.trans (d.one_le_height x)
  -- the idele norm of the value of a rational character has moderate growth
  have key (ψ : GroupLike K H) : HasModerateGrowth d.height fun p ↦
      ((ideleNorm (ψ.characterValue (AdeleRing (𝓞 K) K)
        ((infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).symm p)) : ℝ≥0) : ℝ) :=
    d.hasModerateGrowth_comp_infinitePlacesFiniteContinuousMulEquiv_iff.1 <| by
      simpa only [ContinuousMulEquiv.symm_apply_apply] using
        hasModerateGrowth_ideleNorm_characterValue d.embedding.surjective ψ
  rcases le_total 0 η.shift with hη | hη
  · refine ((key χ).rpow_const h₀ hη).of_norm_le fun p ↦ ?_
    rw [GroupLike.heckeCharacterComp_apply, HeckeCharacter.norm_apply_eq_rpow_shift,
      ideleClassNorm_mk]
    exact Real.le_norm_self _
  · refine ((key χ⁻¹).rpow_const h₀ (neg_nonneg.2 hη)).of_norm_le fun p ↦ ?_
    rw [GroupLike.heckeCharacterComp_apply, HeckeCharacter.norm_apply_eq_rpow_shift,
      ideleClassNorm_mk]
    simp [GroupLike.characterValue_inv, Real.inv_rpow, Real.rpow_neg, le_abs_self]

variable {d} in
/-- **The automorphic characters**: a smooth character of `G(𝔸_K)` is an automorphic form exactly
when it is trivial on `G(K)` and has moderate growth. -/
theorem characterUnit_mem_automorphicForms_iff
    {φ : adelicSmoothFunctions.smoothCharacters (infinitePointsModel K H)
      (∀ w, InfiniteLocalPoints K H w) (FiniteAdelicPoints (𝓞 K) K H)} :
    (adelicSmoothFunctions.characterUnit φ : smoothFunctions K H) ∈ d.automorphicForms ↔
      rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H ≤ φ.val.ker ∧
        HasModerateGrowth d.height fun p ↦ (φ.val p : ℂ) :=
  mem_automorphicForms.trans adelicSmoothFunctions.isAutomorphicForm_characterUnit_iff

/-- **A Hecke character composed with a rational character of `G` is an automorphic form.** -/
theorem characterUnit_heckeCharacterComp_mem_automorphicForms :
    (adelicSmoothFunctions.characterUnit (χ.heckeCharacterComp η) :
      smoothFunctions K H) ∈ d.automorphicForms :=
  characterUnit_mem_automorphicForms_iff.2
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
