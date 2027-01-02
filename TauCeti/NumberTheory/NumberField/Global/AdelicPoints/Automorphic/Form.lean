/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Data
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePlacesFinite
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.LieGroup
public import TauCeti.RepresentationTheory.Automorphic.Comap
public import TauCeti.RepresentationTheory.Automorphic.Form
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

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
* `BialgHom.comapSmoothFunctions`: the pullback of these functions along a homomorphism `G' → G`.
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

variable {H' : Type*} [CommRing H'] [HopfAlgebra K H'] [Algebra.Smooth K H']

/-- **Pullback along a homomorphism of groups.** A homomorphism `G' → G` of smooth affine groups,
given by a homomorphism `φ` of Hopf algebras, pulls smooth functions of finite level on `G(𝔸_K)`
back to `G'(𝔸_K)`. -/
def _root_.BialgHom.comapSmoothFunctions (φ : H →ₐc[K] H') :
    smoothFunctions K H →ₐ[ℂ] smoothFunctions K H' :=
  adelicSmoothFunctions.comap φ.mapInfinitePoints
    ⟨BialgHom.mapDomain φ, BialgHom.continuous_mapDomain φ⟩

theorem _root_.BialgHom.comapSmoothFunctions_def (φ : H →ₐc[K] H') :
    φ.comapSmoothFunctions = adelicSmoothFunctions.comap φ.mapInfinitePoints
      ⟨BialgHom.mapDomain φ, BialgHom.continuous_mapDomain φ⟩ :=
  (rfl)

/-- The values of the pullback in the coordinates over the infinite places and the finite adeles. -/
@[simp]
theorem _root_.BialgHom.comapSmoothFunctions_apply_prod (φ : H →ₐc[K] H') (f : smoothFunctions K H)
    (y : (∀ w, InfiniteLocalPoints K H' w) × FiniteAdelicPoints (𝓞 K) K H') :
    (φ.comapSmoothFunctions f).val y =
      f.val (φ.mapInfinitePoints y.1, BialgHom.mapDomain φ y.2) := by
  rw [BialgHom.comapSmoothFunctions_def, adelicSmoothFunctions.comap_apply,
    ContinuousMonoidHom.coe_mk]

/-- On `G'(𝔸_K)`, the pullback is the composition with `G'(𝔸_K) → G(𝔸_K)`. -/
theorem _root_.BialgHom.comapSmoothFunctions_apply (φ : H →ₐc[K] H') (f : smoothFunctions K H)
    (x : AdelicPoints (𝓞 K) K H') :
    (φ.comapSmoothFunctions f).val (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H' x) =
      f.val (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H (BialgHom.mapDomain φ x)) := by
  rw [infinitePlacesFiniteContinuousMulEquiv_mapDomain, BialgHom.comapSmoothFunctions_apply_prod]
  exact congrArg (fun y ↦ f.val (y, _)) (funext fun w ↦ φ.mapInfinitePoints_apply _ w)

@[simp]
theorem _root_.BialgHom.comapSmoothFunctions_id :
    (BialgHom.id K H).comapSmoothFunctions = AlgHom.id ℂ (smoothFunctions K H) :=
  AlgHom.ext fun f ↦ Subtype.ext <| funext fun y ↦ by simp

/-- Pulling back along `G'' → G'` and `G' → G` is pulling back along `G'' → G`. -/
theorem _root_.BialgHom.comapSmoothFunctions_comp {H'' : Type*} [CommRing H''] [HopfAlgebra K H'']
    [Algebra.Smooth K H''] (ψ : H' →ₐc[K] H'') (φ : H →ₐc[K] H') :
    (ψ.comp φ).comapSmoothFunctions = ψ.comapSmoothFunctions.comp φ.comapSmoothFunctions :=
  AlgHom.ext fun f ↦ Subtype.ext <| funext fun y ↦ by
    simp [BialgHom.mapInfinitePoints_comp, BialgHom.mapDomain_comp]

/-- Pullback intertwines right translation by the image of `y` in `G(𝔸_K)` with right translation by
`y`. -/
theorem _root_.BialgHom.comapSmoothFunctions_rightTranslate (φ : H →ₐc[K] H')
    (y : (∀ w, InfiniteLocalPoints K H' w) × FiniteAdelicPoints (𝓞 K) K H')
    (f : smoothFunctions K H) :
    φ.comapSmoothFunctions (adelicSmoothFunctions.rightTranslate (infinitePointsModel K H) _ _
        (φ.mapInfinitePoints y.1, BialgHom.mapDomain φ y.2) f) =
      adelicSmoothFunctions.rightTranslate (infinitePointsModel K H') _ _ y
        (φ.comapSmoothFunctions f) := by
  rw [BialgHom.comapSmoothFunctions_def, ← adelicSmoothFunctions.comap_rightTranslate,
    ContinuousMonoidHom.coe_mk]

/-- Pullback intertwines the actions of the enveloping algebras, along the homomorphism induced by
the differential of `G' → G`. -/
theorem _root_.BialgHom.comapSmoothFunctions_representation (φ : H →ₐc[K] H')
    (u : UniversalEnvelopingAlgebra ℂ
      (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K H') (∀ w, InfiniteLocalPoints K H' w)))
    (f : smoothFunctions K H) :
    φ.comapSmoothFunctions (UniversalEnvelopingAlgebra.representation ℂ _ (smoothFunctions K H)
        (UniversalEnvelopingAlgebra.map ℂ
          (φ.mapInfinitePoints.groupLieAlgebraLieHom.baseChange ℂ) u) f) =
      UniversalEnvelopingAlgebra.representation ℂ _ (smoothFunctions K H') u
        (φ.comapSmoothFunctions f) := by
  rw [BialgHom.comapSmoothFunctions_def, adelicSmoothFunctions.comap_representation]

/-- If a subgroup `Γ` of `G(𝔸_K)` contains the image of `G'(K)`, then `G'(K)` lies in the preimage
of `Γ` in `G'(𝔸_K)`, in the coordinates over the infinite places and the finite adeles. -/
theorem rationalSubgroupOfInfinitePlacesFinite_le_comap {φ : H →ₐc[K] H'}
    {Γ : Subgroup ((∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H)}
    (hΓ : ∀ γ : WithConv (H' →ₐ[K] K), infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H
      (diagonal (𝓞 K) K H (BialgHom.mapDomain φ γ)) ∈ Γ) :
    rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H' ≤
      Γ.comap (φ.mapInfinitePoints.toMonoidHom.prodMap (BialgHom.mapDomain φ)) := by
  rw [rationalSubgroupOfInfinitePlacesFinite_def]
  rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
  have h := hΓ γ
  rwa [← mapDomain_diagonal, infinitePlacesFiniteContinuousMulEquiv_mapDomain,
    ← funext (φ.mapInfinitePoints_apply _)] at h

/-- If `f` is left invariant under a subgroup of `G(𝔸_K)` which contains the image of `G'(K)`, for
instance under `G(K)`, then its pullback is left invariant under `G'(K)`. -/
theorem _root_.BialgHom.comapSmoothFunctions_mem_leftInvariant {φ : H →ₐc[K] H'}
    {f : smoothFunctions K H}
    {Γ : Subgroup ((∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H)}
    (hΓ : ∀ γ : WithConv (H' →ₐ[K] K), infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H
      (diagonal (𝓞 K) K H (BialgHom.mapDomain φ γ)) ∈ Γ)
    (hf : f ∈ adelicSmoothFunctions.leftInvariant (infinitePointsModel K H) Γ) :
    φ.comapSmoothFunctions f ∈ adelicSmoothFunctions.leftInvariant (infinitePointsModel K H')
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H') := by
  rw [BialgHom.comapSmoothFunctions_def]
  exact adelicSmoothFunctions.leftInvariant_antitone
    (rationalSubgroupOfInfinitePlacesFinite_le_comap hΓ)
    (adelicSmoothFunctions.comap_mem_leftInvariant φ.mapInfinitePoints
      ⟨BialgHom.mapDomain φ, BialgHom.continuous_mapDomain φ⟩ hf)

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
