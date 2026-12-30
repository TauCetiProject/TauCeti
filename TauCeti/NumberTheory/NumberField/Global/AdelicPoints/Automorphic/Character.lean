/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Form
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift
public import TauCeti.RepresentationTheory.Automorphic.CharacterTwist
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TotallyDisconnected
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean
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

* `TauCeti.AdelicPoints.heckeCharacterComp`: the smooth character `η ∘ χ` in the coordinates for
  automorphic forms, as a homomorphism in the Hecke character `η`.

## Main results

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

/-- A continuous character of `∏_w G(K_w) × G(𝔸_{K,f})` is a smooth function of finite level. -/
private theorem mem_smoothCharacters_of_continuous
    {ψ : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H →* ℂˣ}
    (hψ : Continuous ψ) :
    ψ ∈ adelicSmoothFunctions.smoothCharacters (infinitePointsModel K H)
      (∀ w, InfiniteLocalPoints K H w) (FiniteAdelicPoints (𝓞 K) K H) := by
  -- the finite part has open kernel, and the infinite part is a smooth homomorphism of Lie groups
  let f : FiniteAdelicPoints (𝓞 K) K H →ₜ* ℂˣ :=
    ⟨ψ.comp (MonoidHom.inr _ _), hψ.comp (Continuous.prodMk_right 1)⟩
  have hinf : ContMDiff (infinitePointsModel K H) 𝓘(ℝ, ℂ) ∞ (ψ.comp (MonoidHom.inl _ _)) :=
    Lie.contMDiff_of_continuous_monoidHom _ (hψ.comp (Continuous.prodMk_left 1))
  have hval (x : ∀ w, InfiniteLocalPoints K H w) (t : FiniteAdelicPoints (𝓞 K) K H) :
      (ψ (x, t) : ℂ) = ψ (x, 1) * f t := by
    rw [← Units.val_mul]
    exact congrArg Units.val ((congrArg ψ (by simp)).trans (map_mul ψ (x, 1) (1, t)))
  refine adelicSmoothFunctions.mem_smoothCharacters.2 (adelicSmoothFunctions.mem_iff.2
    ⟨⟨f.ker, isSmoothCharacter_iff.1 f.isSmoothCharacter⟩,
      adelicSmoothFunctions.mem_level_iff.2 ⟨fun t ↦ ?_, fun x u hu ↦ ?_⟩⟩)
  · simp only [hval _ t]
    exact (Units.contMDiff_val.comp hinf).mul contMDiff_const
  · have hu : f u = 1 := MonoidHom.mem_ker.1 hu
    refine mem_rightTranslationStabilizer.2 fun t ↦ ?_
    rw [hval x (t * u), hval x t, map_mul, hu, mul_one]

/-- **The character `η ∘ χ` of `G(𝔸_K)`** for a character `χ : G → 𝔾ₘ` over `K` and a Hecke
character `η`, in the coordinates for automorphic forms. It is multiplicative in `η`. -/
def heckeCharacterComp (χ : GroupLike K H) :
    HeckeCharacter K →* adelicSmoothFunctions.smoothCharacters (infinitePointsModel K H)
      (∀ w, InfiniteLocalPoints K H w) (FiniteAdelicPoints (𝓞 K) K H) where
  toFun η :=
    ⟨((η : IdeleClassGroup (𝓞 K) K →* ℂˣ).comp (QuotientGroup.mk' _)).comp
      ((χ.characterValue (AdeleRing (𝓞 K) K)).comp
        (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).symm.toMonoidHom),
    mem_smoothCharacters_of_continuous <| η.continuous.comp <| QuotientGroup.continuous_mk.comp <|
      χ.continuous_characterValue.comp
        (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).symm.continuous⟩
  -- the values of the trivial Hecke character and of a product are pointwise by definition
  map_one' := Subtype.ext <| MonoidHom.ext fun _ ↦ rfl
  map_mul' _ _ := Subtype.ext <| MonoidHom.ext fun _ ↦ rfl

@[simp]
theorem heckeCharacterComp_apply (χ : GroupLike K H) (η : HeckeCharacter K)
    (p : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H) :
    (heckeCharacterComp χ η).val p =
      η (χ.characterValue (AdeleRing (𝓞 K) K)
        ((infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).symm p) : IdeleGroup (𝓞 K) K) :=
  (rfl)

/-- The character `η ∘ χ` is trivial on the rational points. -/
theorem rationalSubgroup_le_ker_heckeCharacterComp (χ : GroupLike K H) (η : HeckeCharacter K) :
    rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H ≤ (heckeCharacterComp χ η).val.ker := by
  intro g hg
  rw [← SetLike.mem_coe, coe_rationalSubgroupOfInfinitePlacesFinite] at hg
  obtain ⟨_, ⟨γ, rfl⟩, rfl⟩ := hg
  -- `χ(γ)` is a principal idele, whose idele class is trivial
  have h : (χ.characterValue (AdeleRing (𝓞 K) K) (diagonal (𝓞 K) K H γ) : IdeleGroup (𝓞 K) K) ∈
      IdeleGroup.principalSubgroup (𝓞 K) K := by
    rw [diagonal_eq_mapValue, GroupLike.characterValue_mapValue]
    exact ⟨_, rfl⟩
  rw [MonoidHom.mem_ker, heckeCharacterComp_apply, ContinuousMulEquiv.symm_apply_apply,
    (QuotientGroup.eq_one_iff _).2 h, map_one]

end

namespace AutomorphicData

universe u
variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.Smooth K H]
  (d : AutomorphicData K H) (χ : GroupLike K H) (η : HeckeCharacter K)

/-- The character `η ∘ χ` has moderate growth. -/
theorem hasModerateGrowth_heckeCharacterComp :
    HasModerateGrowth d.height fun p ↦ ((heckeCharacterComp χ η).val p : ℂ) := by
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
    rw [heckeCharacterComp_apply, HeckeCharacter.norm_apply_eq_rpow_shift, ideleClassNorm_mk]
    exact Real.le_norm_self _
  · refine ((key χ⁻¹).rpow_const h₀ (neg_nonneg.2 hη)).of_norm_le fun p ↦ ?_
    rw [heckeCharacterComp_apply, HeckeCharacter.norm_apply_eq_rpow_shift, ideleClassNorm_mk,
      GroupLike.characterValue_inv, map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv,
      Real.inv_rpow (NNReal.coe_nonneg _), Real.rpow_neg (NNReal.coe_nonneg _), inv_inv]
    exact Real.le_norm_self _

/-- **A Hecke character composed with a rational character of `G` is an automorphic form.** -/
theorem characterUnit_heckeCharacterComp_mem_automorphicForms :
    (adelicSmoothFunctions.characterUnit (heckeCharacterComp χ η) :
      smoothFunctions K H) ∈ d.automorphicForms :=
  mem_automorphicForms.2 <| adelicSmoothFunctions.isAutomorphicForm_characterUnit_iff.2
    ⟨rationalSubgroup_le_ker_heckeCharacterComp χ η, d.hasModerateGrowth_heckeCharacterComp χ η⟩

variable {d χ η} in
/-- **Twisting by `η ∘ χ` preserves and reflects automorphic forms.** -/
@[simp]
theorem mulCharacter_heckeCharacterComp_mem_automorphicForms_iff
    {f : smoothFunctions K H} :
    adelicSmoothFunctions.mulCharacter (heckeCharacterComp χ η) f ∈ d.automorphicForms ↔
      f ∈ d.automorphicForms := by
  rw [mem_automorphicForms, mem_automorphicForms]
  refine adelicSmoothFunctions.isAutomorphicForm_mulCharacter_iff
    (fun x ↦ zero_le_one.trans (d.one_le_height x))
    (rationalSubgroup_le_ker_heckeCharacterComp χ η) (d.hasModerateGrowth_heckeCharacterComp χ η) ?_
  simpa using d.hasModerateGrowth_heckeCharacterComp χ η⁻¹

/-- Multiplication by `η ∘ χ` maps the space of automorphic forms onto itself. -/
theorem map_mulCharacter_heckeCharacterComp_automorphicForms :
    d.automorphicForms.map (adelicSmoothFunctions.mulCharacter
      (heckeCharacterComp χ η)).toLinearMap = d.automorphicForms := by
  ext f
  rw [Submodule.mem_map_equiv, ← mulCharacter_heckeCharacterComp_mem_automorphicForms_iff (η := η)
    (χ := χ), LinearEquiv.apply_symm_apply]

end AutomorphicData

end TauCeti.AdelicPoints
