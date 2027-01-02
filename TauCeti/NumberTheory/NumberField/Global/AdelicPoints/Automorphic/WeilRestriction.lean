/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Form
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeilRestriction.InfinitePlaces
public import TauCeti.RepresentationTheory.Automorphic.Comap
public import TauCeti.RingTheory.WeilRestriction.Smooth
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeilRestriction.Height
import TauCeti.RepresentationTheory.Automorphic.Form.Comap

/-!
# Automorphic forms under restriction of scalars

Let `E / F` be an extension of number fields and let `G = Spec H` be a smooth affine group over `E`.
The isomorphism `(Res_{E/F} G)(𝔸_F) ≃ₜ* G(𝔸_E)` identifies the automorphic forms on
`G(E) \ G(𝔸_E)` with those on `(Res_{E/F} G)(F) \ (Res_{E/F} G)(𝔸_F)`.

Both spaces depend on a choice of maximal compact subgroups at the infinite places. A family
`K_w ≤ G(E_w)` gives the maximal compact subgroups `∏_{w ∣ v} K_w` of `(Res_{E/F} G)(F_v)`, and by
`TauCeti.Algebra.WeilRestriction.exists_eq_infiniteLocalLevel` every choice for `Res_{E/F} G` is of
this form. The closed immersions into general linear groups that define the heights on the two sides
are unrelated, and so are the integral models: the heights are comparable by
`TauCeti.Algebra.WeilRestriction.hasModerateGrowth_comp_adelicPointsContinuousMulEquiv_iff`.

The identification is the pullback of functions. On all smooth functions of finite level the
pullback is equivariant for right translation by every adelic point and for the Lie algebra at the
infinite places. Right translation by an arbitrary point at the infinite places does not preserve
the space of automorphic forms for given maximal compact subgroups. The points which act on it are
the finite adelic points and the normalizer of the maximal compact subgroup at the infinite places,
see `TauCeti.AdelicPoints.AutomorphicData.automorphicFormsSubrepresentation`, and for these the
equivariance restricts to the spaces of automorphic forms.

## Main definitions

* `TauCeti.AdelicPoints.resScalarsSmoothFunctionsEquiv`: the pullback, as an isomorphism between
  the algebras of smooth functions of finite level.
* `TauCeti.AdelicPoints.AutomorphicData.resScalarsEquiv`: the isomorphism between the spaces of
  automorphic forms.

## Main results

* `TauCeti.AdelicPoints.AutomorphicData.resScalarsSmoothFunctionsEquiv_mem_automorphicForms_iff`: a
  smooth function of finite level is an automorphic form on `G` exactly when its pullback is one on
  `Res_{E/F} G`.
* `TauCeti.AdelicPoints.AutomorphicData.exists_compactSubgroup_eq_infiniteLocalLevel`: automorphic
  data for `Res_{E/F} G` with the maximal compact subgroups `∏_{w ∣ v} K_w` exist.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.1, p. 194.
-/

public section

noncomputable section

open NumberField IsDedekindDomain TauCeti.Algebra TauCeti.Algebra.WeilRestriction
open scoped NumberField ContDiff Manifold TensorProduct
open scoped NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints

open PointTopology adelicSmoothFunctions

section SmoothFunctions

variable (F E H : Type*) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [CommRing H] [HopfAlgebra E H] [Algebra.Smooth E H]

/-- **Restriction of scalars for smooth functions of finite level.** The pullback along
`(Res_{E/F} G)(𝔸_F) ≃ₜ* G(𝔸_E)`, in product coordinates, is an isomorphism from the algebra of
smooth functions of finite level for `G` to the one for `Res_{E/F} G`. -/
def resScalarsSmoothFunctionsEquiv :
    smoothFunctions E H ≃ₐ[ℂ] smoothFunctions F (WeilRestriction F E H) :=
  comapEquiv (infinitePointsModel E H) (infinitePointsModel F (WeilRestriction F E H))
    (infinitePlacesContinuousMulEquiv F E H) (finiteAdelicPointsContinuousMulEquiv F E H)

variable {F E H}

@[simp]
theorem resScalarsSmoothFunctionsEquiv_apply (f : smoothFunctions E H)
    (x : (∀ v, InfiniteLocalPoints F (WeilRestriction F E H) v) ×
      FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H)) :
    (resScalarsSmoothFunctionsEquiv F E H f).val x =
      f.val (infinitePlacesContinuousMulEquiv F E H x.1,
        finiteAdelicPointsContinuousMulEquiv F E H x.2) :=
  comapEquiv_apply _ _ f x

@[simp]
theorem resScalarsSmoothFunctionsEquiv_symm_apply
    (f : smoothFunctions F (WeilRestriction F E H))
    (x : (∀ w, InfiniteLocalPoints E H w) × FiniteAdelicPoints (𝓞 E) E H) :
    ((resScalarsSmoothFunctionsEquiv F E H).symm f).val x =
      f.val ((infinitePlacesContinuousMulEquiv F E H).symm x.1,
        (finiteAdelicPointsContinuousMulEquiv F E H).symm x.2) :=
  comapEquiv_symm_apply _ _ f x

/-- On the adelic points themselves, the pullback of `f` is the composite of `f` with
`(Res_{E/F} G)(𝔸_F) ≃ₜ* G(𝔸_E)`. -/
theorem resScalarsSmoothFunctionsEquiv_infinitePlacesFiniteContinuousMulEquiv_apply
    (f : smoothFunctions E H) (x : AdelicPoints (𝓞 F) F (WeilRestriction F E H)) :
    (resScalarsSmoothFunctionsEquiv F E H f).val
        (infinitePlacesFiniteContinuousMulEquiv (𝓞 F) F (WeilRestriction F E H) x) =
      f.val (infinitePlacesFiniteContinuousMulEquiv (𝓞 E) E H
        (adelicPointsContinuousMulEquiv F E H x)) := by
  rw [resScalarsSmoothFunctionsEquiv_apply,
    infinitePlacesFiniteContinuousMulEquiv_adelicPointsContinuousMulEquiv]

/-- **Equivariance for right translation**, by points that correspond under restriction of
scalars. -/
theorem resScalarsSmoothFunctionsEquiv_rightTranslate
    (y : (∀ v, InfiniteLocalPoints F (WeilRestriction F E H) v) ×
      FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H)) (f : smoothFunctions E H) :
    resScalarsSmoothFunctionsEquiv F E H (rightTranslate (infinitePointsModel E H)
        (∀ w, InfiniteLocalPoints E H w) (FiniteAdelicPoints (𝓞 E) E H)
        (infinitePlacesContinuousMulEquiv F E H y.1, finiteAdelicPointsContinuousMulEquiv F E H y.2)
        f) =
      rightTranslate (infinitePointsModel F (WeilRestriction F E H))
        (∀ v, InfiniteLocalPoints F (WeilRestriction F E H) v)
        (FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H)) y
        (resScalarsSmoothFunctionsEquiv F E H f) :=
  comapEquiv_rightTranslate _ _ y f

/-- **Equivariance for the Lie algebra at the infinite places**, which is carried along by the
differential of `∏_{v ∣ ∞} (Res_{E/F} G)(F_v) ≃ₜ* ∏_{w ∣ ∞} G(E_w)`. -/
theorem resScalarsSmoothFunctionsEquiv_lie
    (X : ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel F (WeilRestriction F E H))
      (∀ v, InfiniteLocalPoints F (WeilRestriction F E H) v)) (f : smoothFunctions E H) :
    resScalarsSmoothFunctionsEquiv F E H
        ⁅((infinitePlacesContinuousMulEquiv F E H).groupLieAlgebraLieEquiv
          (infinitePointsModel F (WeilRestriction F E H)) (infinitePointsModel E H)).baseChange ℂ X,
          f⁆ =
      ⁅X, resScalarsSmoothFunctionsEquiv F E H f⁆ :=
  comapEquiv_lie _ _ X f

end SmoothFunctions

namespace AutomorphicData

universe u
variable {F E H : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [CommRing H] [HopfAlgebra E H]

/-- For maximal compact subgroups `K_w` of the groups `G(E_w)` there are automorphic data for
`Res_{E/F} G` with the maximal compact subgroups `∏_{w ∣ v} K_w`. -/
theorem exists_compactSubgroup_eq_infiniteLocalLevel (d : AutomorphicData E H) :
    ∃ d' : AutomorphicData F (WeilRestriction F E H),
      d'.compactSubgroup = infiniteLocalLevel F d.compactSubgroup := by
  have := d.integralModel.finiteType
  obtain ⟨d'⟩ := (inferInstance : Nonempty (AutomorphicData F (WeilRestriction F E H)))
  exact ⟨{ d' with
    compactSubgroup := infiniteLocalLevel F d.compactSubgroup
    maximal_isCompact_compactSubgroup := fun _ ↦ maximal_isCompact_infiniteLocalLevel_iff.2
      fun w _ ↦ d.maximal_isCompact_compactSubgroup w }, rfl⟩

variable {d : AutomorphicData E H} {d' : AutomorphicData F (WeilRestriction F E H)}

-- The height of the point of `G` that corresponds to `x`, in product coordinates.
private theorem height_infinitePlacesContinuousMulEquiv
    (x : (∀ v, InfiniteLocalPoints F (WeilRestriction F E H) v) ×
      FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H)) :
    d.height (infinitePlacesContinuousMulEquiv F E H x.1,
        finiteAdelicPointsContinuousMulEquiv F E H x.2) =
      AdelicPoints.height d.embedding.coord (adelicPointsContinuousMulEquiv F E H
        ((infinitePlacesFiniteContinuousMulEquiv (𝓞 F) F (WeilRestriction F E H)).symm x)) := by
  rw [← height_infinitePlacesFiniteContinuousMulEquiv,
    infinitePlacesFiniteContinuousMulEquiv_adelicPointsContinuousMulEquiv,
    ContinuousMulEquiv.apply_symm_apply]

variable [Algebra.Smooth E H]

/-- **Automorphic forms under restriction of scalars.** If the maximal compact subgroups for
`Res_{E/F} G` are the products `∏_{w ∣ v} K_w` of those for `G`, then a smooth function of finite
level on `G(𝔸_E)` is an automorphic form for `G` if and only if its pullback to
`(Res_{E/F} G)(𝔸_F)` is an automorphic form for `Res_{E/F} G`. -/
theorem resScalarsSmoothFunctionsEquiv_mem_automorphicForms_iff
    (h : d'.compactSubgroup = infiniteLocalLevel F d.compactSubgroup) {f : smoothFunctions E H} :
    resScalarsSmoothFunctionsEquiv F E H f ∈ d'.automorphicForms ↔ f ∈ d.automorphicForms := by
  rw [mem_automorphicForms, mem_automorphicForms]
  let e := (infinitePlacesFiniteContinuousMulEquiv (𝓞 F) F (WeilRestriction F E H)).symm
  have hd' : d'.height = AdelicPoints.height d'.embedding.coord ∘ e := funext d'.height_def
  refine isAutomorphicForm_comapEquiv_iff_of_hasModerateGrowth
    (fun γ ↦ mem_rationalSubgroupOfInfinitePlacesFinite_weilRestriction_iff.symm) (fun k ↦ ?_)
    (fun x ↦ zero_le_one.trans (d.one_le_height x)) (fun x ↦ zero_le_one.trans (d'.one_le_height x))
    ?_ ?_
  · rw [mem_compactSubgroupAtInfinity, mem_compactSubgroupAtInfinity, h,
      forall_mem_infiniteLocalLevel_iff]
  · simp only [height_infinitePlacesContinuousMulEquiv, hd']
    exact (HasModerateGrowth.comp_surjective_iff e.surjective).2
      (hasModerateGrowth_height_height_adelicPointsContinuousMulEquiv
        d'.embedding.surjective d.embedding.coord)
  · simp only [height_infinitePlacesContinuousMulEquiv, hd']
    exact (HasModerateGrowth.comp_surjective_iff e.surjective).2
      (hasModerateGrowth_height_adelicPointsContinuousMulEquiv_height
        d'.embedding.coord d.embedding.surjective)

/-- **Restriction of scalars for the spaces of automorphic forms**: the pullback of functions along
`(Res_{E/F} G)(𝔸_F) ≃ₜ* G(𝔸_E)` is an isomorphism from the space of automorphic forms on
`G(E) \ G(𝔸_E)` to the space of automorphic forms on `(Res_{E/F} G)(F) \ (Res_{E/F} G)(𝔸_F)`, if
the maximal compact subgroups for `Res_{E/F} G` are the products `∏_{w ∣ v} K_w` of those
for `G`. -/
def resScalarsEquiv (h : d'.compactSubgroup = infiniteLocalLevel F d.compactSubgroup) :
    d.automorphicForms ≃ₗ[ℂ] d'.automorphicForms :=
  (resScalarsSmoothFunctionsEquiv F E H).toLinearEquiv.ofSubmodules _ _ <| by
    ext f
    obtain ⟨f, rfl⟩ := (resScalarsSmoothFunctionsEquiv F E H).surjective f
    rw [resScalarsSmoothFunctionsEquiv_mem_automorphicForms_iff h]
    simp

variable (h : d'.compactSubgroup = infiniteLocalLevel F d.compactSubgroup)

@[simp]
theorem coe_resScalarsEquiv_apply (f : d.automorphicForms) :
    (resScalarsEquiv h f : smoothFunctions F (WeilRestriction F E H)) =
      resScalarsSmoothFunctionsEquiv F E H f :=
  (rfl)

@[simp]
theorem coe_resScalarsEquiv_symm_apply (f : d'.automorphicForms) :
    ((resScalarsEquiv h).symm f : smoothFunctions E H) =
      (resScalarsSmoothFunctionsEquiv F E H).symm f :=
  (rfl)

end AutomorphicData

end TauCeti.AdelicPoints
