/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Data
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePlacesFinite
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.LieGroup
public import TauCeti.RepresentationTheory.Automorphic.Form
import TauCeti.Algebra.Group.Subgroup.Conjugates

/-!
# Automorphic forms on the adelic points of a smooth affine group

Let `G = Spec H` be a smooth affine group over a number field `K`. An automorphic form on
`G(K)\G(𝔸_K)` is a function on `G(𝔸_K) = ∏_{w | ∞} G(K_w) × G(𝔸_{K,f})` that is smooth in the
infinite variable with an open level in the finite one, left invariant under `G(K)`, right
`K_∞`-finite for a maximal compact subgroup `K_∞ = ∏_w K_w`, finite under the centre of the complex
enveloping algebra, and of moderate growth for the height of a closed immersion into some `GL_n`.

The auxiliary choices are an `AutomorphicData`. The forms are the space
`adelicSmoothFunctions.automorphicForms` for the Lie group `∏_w G(K_w)`, the finite adelic points,
the rational diagonal and `K_∞`. They are written on the product
`∏_w G(K_w) × G(𝔸_{K,f})`, where the infinite variable can be differentiated;
`mem_automorphicForms_iff_adelicPoints` is the definition read on `G(𝔸_K)` itself.

The space does not depend on the closed immersion or on the integral model, and it changes by a
right translation when the maximal compact subgroups are conjugated. The normalizer of `K_∞`, in
particular `K_∞` itself, and the finite adelic points act on it by right translation, and the action
of the finite adelic points is smooth.

No reductivity is assumed; the classical theory is the case of a reductive group `G`.

## Main definitions

* `TauCeti.AdelicPoints.smoothFunctions`: the smooth functions of finite level on
  `∏_w G(K_w) × G(𝔸_{K,f})`.
* `TauCeti.AdelicPoints.AutomorphicData.automorphicForms`: the space of automorphic forms.
* `TauCeti.AdelicPoints.AutomorphicData.automorphicFormsSubrepresentation`: the action of the
  normalizer of `K_∞` and of `G(𝔸_{K,f})` on it.

## Main results

* `TauCeti.AdelicPoints.AutomorphicData.mem_automorphicForms_iff_adelicPoints`: the conditions on
  `G(𝔸_K)`.
* `TauCeti.AdelicPoints.AutomorphicData.automorphicForms_eq`: the space depends only on the maximal
  compact subgroups.
* `TauCeti.AdelicPoints.AutomorphicData.map_rightTranslate_automorphicForms`: right translation
  identifies the spaces for conjugate maximal compact subgroups.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*
  (1979), §§4.2–4.6.
-/

public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField ContDiff Manifold Pointwise TensorProduct
open scoped NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints

open PointTopology

section

variable {K H : Type*} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.Smooth K H]

variable (K H) in
/-- The functions on `∏_w G(K_w) × G(𝔸_{K,f})` that are smooth in the infinite variable and have an
open level in the finite one. -/
abbrev smoothFunctions :
    Subalgebra ℂ ((∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H → ℂ) :=
  adelicSmoothFunctions (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w)
    (FiniteAdelicPoints (𝓞 K) K H)

end

namespace AutomorphicData

universe u
variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.Smooth K H] (d d' : AutomorphicData K H)

/-- **The space of automorphic forms on `G(K)\G(𝔸_K)`**, for the maximal compact subgroup `K_∞` and
the height of the data `d`. -/
def automorphicForms : Submodule ℂ (smoothFunctions K H) :=
  adelicSmoothFunctions.automorphicForms (infinitePointsModel K H)
    (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) d.compactSubgroupAtInfinity d.one_le_height

theorem automorphicForms_def :
    d.automorphicForms = adelicSmoothFunctions.automorphicForms (infinitePointsModel K H)
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) d.compactSubgroupAtInfinity
      d.one_le_height :=
  (rfl)

/-- The space of automorphic forms in terms of the bundled height `d.groupHeight`. -/
theorem automorphicForms_eq_groupHeight :
    d.automorphicForms = adelicSmoothFunctions.automorphicForms (infinitePointsModel K H)
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) d.compactSubgroupAtInfinity
      d.groupHeight.one_le := by
  simp only [automorphicForms_def, coe_groupHeight]

variable {d d'} {f : smoothFunctions K H}

theorem mem_automorphicForms :
    f ∈ d.automorphicForms ↔ adelicSmoothFunctions.IsAutomorphicForm
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) d.compactSubgroupAtInfinity d.height f :=
  adelicSmoothFunctions.mem_automorphicForms (h := d.one_le_height)

/-- **Automorphic forms as functions on `G(𝔸_K)`.** A smooth function of finite level is an
automorphic form if and only if it is invariant under left translation by the rational points,
finite under `K_∞` and under the centre of the enveloping algebra, and of moderate growth for the
height of the closed immersion on `G(𝔸_K)`. -/
theorem mem_automorphicForms_iff_adelicPoints :
    f ∈ d.automorphicForms ↔
      (∀ (γ : WithConv (H →ₐ[K] K)) (x : AdelicPoints (𝓞 K) K H),
        f.val (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H (diagonal (𝓞 K) K H γ * x)) =
          f.val (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H x)) ∧
      Representation.IsGFinite ((adelicSmoothFunctions.rightTranslate (infinitePointsModel K H)
        (∀ w, InfiniteLocalPoints K H w) (FiniteAdelicPoints (𝓞 K) K H)).comp
          ((MonoidHom.inl _ _).comp d.compactSubgroupAtInfinity.subtype)) f ∧
      UniversalEnvelopingAlgebra.IsCenterFinite ℂ
        (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w)) f ∧
      HasModerateGrowth (AdelicPoints.height d.embedding.coord) fun x ↦
        f.val (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H x) := by
  rw [mem_automorphicForms, d.hasModerateGrowth_comp_infinitePlacesFiniteContinuousMulEquiv_iff,
    ← forall_mem_rationalSubgroupOfInfinitePlacesFinite_mul_eq_iff,
    ← adelicSmoothFunctions.mem_leftInvariant_iff]
  exact ⟨fun h ↦ ⟨h.left, h.compactFinite, h.centerFinite, h.growth⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- The constant function one is an automorphic form. -/
@[simp]
theorem one_mem_automorphicForms : 1 ∈ d.automorphicForms :=
  mem_automorphicForms.2 .one

/-! ### Right translation -/

/-- On `G(𝔸_K)`, right translation is the usual one. -/
theorem rightTranslate_infinitePlacesFiniteContinuousMulEquiv_apply
    (f : smoothFunctions K H) (x y : AdelicPoints (𝓞 K) K H) :
    (adelicSmoothFunctions.rightTranslate (infinitePointsModel K H)
      (∀ w, InfiniteLocalPoints K H w) (FiniteAdelicPoints (𝓞 K) K H)
      (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H y) f).val
        (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H x) =
      f.val (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H (x * y)) := by
  rw [adelicSmoothFunctions.rightTranslate_apply, map_mul, Prod.mul_def]

/-- **Right translation identifies the forms for conjugate maximal compact subgroups.** If
`K'_w = y_w K_w y_w⁻¹` for every infinite place `w`, then right translation by `y` carries the
automorphic forms for `(K_w)` onto those for `(K'_w)`. The finite component of `y` is arbitrary. -/
theorem map_rightTranslate_automorphicForms
    (y : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H)
    (h : ∀ w, d'.compactSubgroup w = MulAut.conj (y.1 w) • d.compactSubgroup w) :
    d.automorphicForms.map (adelicSmoothFunctions.rightTranslate (infinitePointsModel K H)
      (∀ w, InfiniteLocalPoints K H w) (FiniteAdelicPoints (𝓞 K) K H) y) =
        d'.automorphicForms := by
  have hK : d'.compactSubgroupAtInfinity = MulAut.conj y.1 • d.compactSubgroupAtInfinity := by
    rw [compactSubgroupAtInfinity_def, compactSubgroupAtInfinity_def, Subgroup.conj_smul_pi,
      funext h]
  have hd (z) : HasModerateGrowth d.height fun x ↦ d.height (x * z) := by
    simpa only [coe_groupHeight] using d.groupHeight.hasModerateGrowth_self_comp_mul_right z
  refine (adelicSmoothFunctions.map_rightTranslate_automorphicForms (hd y) (hd y⁻¹)).trans ?_
  ext f
  rw [adelicSmoothFunctions.mem_automorphicForms, mem_automorphicForms, hK]
  exact adelicSmoothFunctions.IsAutomorphicForm.height_change
    (fun x ↦ zero_le_one.trans (d.one_le_height x)) (fun x ↦ zero_le_one.trans (d'.one_le_height x))
    (d'.hasModerateGrowth_height d) (d.hasModerateGrowth_height d')

variable (d d') in
/-- **Independence of the choices.** The space of automorphic forms depends only on the maximal
compact subgroups at infinity, not on the closed immersion defining the height or on the integral
model. -/
theorem automorphicForms_eq (h : d.compactSubgroup = d'.compactSubgroup) :
    d.automorphicForms = d'.automorphicForms := by
  have h1 := map_rightTranslate_automorphicForms (d := d) (d' := d') 1 fun w ↦ by
    rw [Prod.fst_one, Pi.one_apply, map_one, one_smul, h]
  rwa [map_one, Module.End.one_eq_id, Submodule.map_id] at h1

variable (d) in
/-- **The action on automorphic forms by right translation** of the normalizer of `K_∞`, in
particular of `K_∞`, and of the finite adelic points. The action of `G(𝔸_{K,f})` is smooth. -/
def automorphicFormsSubrepresentation :
    Subrepresentation ((adelicSmoothFunctions.rightTranslate (infinitePointsModel K H)
      (∀ w, InfiniteLocalPoints K H w) (FiniteAdelicPoints (𝓞 K) K H)).comp
        ((Subgroup.normalizer (d.compactSubgroupAtInfinity :
          Set (∀ w, InfiniteLocalPoints K H w))).subtype.prodMap (MonoidHom.id _))) :=
  adelicSmoothFunctions.automorphicFormsSubrepresentation (infinitePointsModel K H)
    (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) d.compactSubgroupAtInfinity d.one_le_height
    fun _ ↦ by
      simpa only [coe_groupHeight] using d.groupHeight.hasModerateGrowth_self_comp_mul_right _

@[simp]
theorem automorphicFormsSubrepresentation_toSubmodule :
    d.automorphicFormsSubrepresentation.toSubmodule = d.automorphicForms := by
  rw [automorphicForms, automorphicFormsSubrepresentation,
    adelicSmoothFunctions.automorphicFormsSubrepresentation_toSubmodule]

@[simp]
theorem mem_automorphicFormsSubrepresentation :
    f ∈ d.automorphicFormsSubrepresentation ↔ f ∈ d.automorphicForms := by
  rw [← Subrepresentation.mem_toSubmodule, automorphicFormsSubrepresentation_toSubmodule]

/-- Every automorphic form is fixed by an open subgroup of the finite adelic points. -/
instance isSmooth_automorphicFormsSubrepresentation :
    Representation.IsSmooth (d.automorphicFormsSubrepresentation.toRepresentation.comp
      (MonoidHom.inr (Subgroup.normalizer (d.compactSubgroupAtInfinity :
        Set (∀ w, InfiniteLocalPoints K H w))) (FiniteAdelicPoints (𝓞 K) K H))) :=
  adelicSmoothFunctions.isSmooth_automorphicFormsSubrepresentation

end AutomorphicData

end TauCeti.AdelicPoints
