/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Form
public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.KFinite

/-!
# Smooth automorphic forms on the adelic points of a smooth affine group

Let `G = Spec H` be a smooth affine group over a number field `K`. A smooth automorphic form on
`G(K)\G(𝔸_K)` is a smooth function of finite level on `G(𝔸_K) = ∏_{w | ∞} G(K_w) × G(𝔸_{K,f})`
that is left invariant under `G(K)`, finite under the centre of the complex enveloping algebra, and
of uniform moderate growth: one power of the height bounds all its derivatives, up to constants.
Finiteness under a maximal compact subgroup `K_∞` is not required. So the whole group `G(𝔸_K)` acts
on the space by right translation, and not only the normalizer of `K_∞` and the finite points.

The forms are the space `adelicSmoothFunctions.smoothAutomorphicForms` for the Lie group
`∏_w G(K_w)`, the finite adelic points, the rational diagonal and the height of an
`AutomorphicData`. The space does not depend on these data.

If `G(K_∞)` is a real reductive group with maximal compact subgroup `K_∞`, as witnessed by a
reductive Cartan datum, then the automorphic forms are the `K_∞`-finite smooth automorphic forms.

## Main definitions

* `TauCeti.AdelicPoints.AutomorphicData.smoothAutomorphicForms`: the space of smooth automorphic
  forms.
* `TauCeti.AdelicPoints.AutomorphicData.smoothAutomorphicFormsSubrepresentation`: the action of
  `∏_w G(K_w) × G(𝔸_{K,f})` on it.
* `TauCeti.AdelicPoints.AutomorphicData.kFiniteEquiv`: its `K_∞`-finite vectors are the automorphic
  forms, given a reductive Cartan datum with maximal compact subgroup `K_∞`.

## Main results

* `TauCeti.AdelicPoints.AutomorphicData.mem_smoothAutomorphicForms_iff_adelicPoints`: the conditions
  on `G(𝔸_K)`.
* `TauCeti.AdelicPoints.AutomorphicData.smoothAutomorphicForms_eq`: the space is independent of all
  choices.
* `AutomorphicData.mem_automorphicForms_iff_mem_smoothAutomorphicForms_and_isGFinite`:
  automorphic forms are the `K_∞`-finite smooth automorphic forms, given such a datum.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.7.1, p. 23.
-/

public section

noncomputable section

open NumberField IsDedekindDomain Asymptotics
open scoped NumberField ContDiff Manifold TensorProduct
open scoped NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints.AutomorphicData

open PointTopology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.Smooth K H] (d d' : AutomorphicData K H)

/-- **The space of smooth automorphic forms on `G(K)\G(𝔸_K)`**, for the height of the data `d`. By
`TauCeti.AdelicPoints.AutomorphicData.smoothAutomorphicForms_eq` it does not depend on `d`. -/
def smoothAutomorphicForms : Submodule ℂ (smoothFunctions K H) :=
  adelicSmoothFunctions.smoothAutomorphicForms (infinitePointsModel K H) d.groupHeight
    (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H)

theorem smoothAutomorphicForms_def :
    d.smoothAutomorphicForms = adelicSmoothFunctions.smoothAutomorphicForms
      (infinitePointsModel K H) d.groupHeight (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) :=
  (rfl)

variable {d d'} {f : smoothFunctions K H}

theorem mem_smoothAutomorphicForms :
    f ∈ d.smoothAutomorphicForms ↔
      f ∈ adelicSmoothFunctions.uniformModerateGrowth (infinitePointsModel K H) d.groupHeight
        (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) ∧
      UniversalEnvelopingAlgebra.IsCenterFinite ℂ
        (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w)) f := by
  rw [smoothAutomorphicForms_def, adelicSmoothFunctions.mem_smoothAutomorphicForms]

/-- **Smooth automorphic forms as functions on `G(𝔸_K)`.** A smooth function of finite level is a
smooth automorphic form if and only if it is invariant under left translation by the rational
points, finite under the centre of the enveloping algebra, and one power of the height of the closed
immersion bounds all its derivatives on `G(𝔸_K)` up to constants. -/
theorem mem_smoothAutomorphicForms_iff_adelicPoints :
    f ∈ d.smoothAutomorphicForms ↔
      (∀ (γ : WithConv (H →ₐ[K] K)) (x : AdelicPoints (𝓞 K) K H),
        f.val (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H (diagonal (𝓞 K) K H γ * x)) =
          f.val (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H x)) ∧
      UniversalEnvelopingAlgebra.IsCenterFinite ℂ
        (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w)) f ∧
      ∃ N : ℝ, ∀ u : UniversalEnvelopingAlgebra ℂ
          (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w)),
        (fun x ↦ (UniversalEnvelopingAlgebra.representation ℂ _ (smoothFunctions K H) u f).val
          (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H x)) =O[⊤]
            fun x ↦ AdelicPoints.height d.embedding.coord x ^ N := by
  have h (g : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H → ℂ) (N : ℝ) :
      (fun x ↦ g (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H x)) =O[⊤]
        (fun x ↦ AdelicPoints.height d.embedding.coord x ^ N) ↔
          g =O[⊤] fun x ↦ d.groupHeight x ^ N := by
    rw [← (EquivLike.surjective (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H)).filter_map_top,
      isBigO_map]
    simp only [Function.comp_def, coe_groupHeight, height_infinitePlacesFiniteContinuousMulEquiv]
  simp only [h, ← adelicSmoothFunctions.mem_uniformGrowth]
  rw [mem_smoothAutomorphicForms, adelicSmoothFunctions.mem_uniformModerateGrowth
    d.groupHeight.one_le, ← forall_mem_rationalSubgroupOfInfinitePlacesFinite_mul_eq_iff,
    ← adelicSmoothFunctions.mem_leftInvariant_iff, and_assoc, and_comm (a := ∃ _, _)]

/-- Constants are smooth automorphic forms. -/
@[simp]
theorem algebraMap_mem_smoothAutomorphicForms (c : ℂ) :
    algebraMap ℂ (smoothFunctions K H) c ∈ d.smoothAutomorphicForms := by
  rw [smoothAutomorphicForms_def]
  exact adelicSmoothFunctions.algebraMap_mem_smoothAutomorphicForms c

/-- The constant function one is a smooth automorphic form. -/
@[simp]
theorem one_mem_smoothAutomorphicForms : 1 ∈ d.smoothAutomorphicForms := by
  simpa only [map_one] using algebraMap_mem_smoothAutomorphicForms (d := d) 1

variable (d d') in
/-- **Independence of the choices.** The space of smooth automorphic forms depends neither on the
closed immersion defining the height, nor on the integral model, nor on the maximal compact
subgroups. -/
theorem smoothAutomorphicForms_eq : d.smoothAutomorphicForms = d'.smoothAutomorphicForms := by
  rw [smoothAutomorphicForms_def, smoothAutomorphicForms_def]
  exact adelicSmoothFunctions.smoothAutomorphicForms_congr d.groupHeight.one_le
    d'.groupHeight.one_le
    (by simpa only [coe_groupHeight] using d'.hasModerateGrowth_height d)
    (by simpa only [coe_groupHeight] using d.hasModerateGrowth_height d')

/-- A smooth automorphic form has moderate growth. -/
theorem hasModerateGrowth_of_mem_smoothAutomorphicForms (hf : f ∈ d.smoothAutomorphicForms) :
    HasModerateGrowth d.height f.val := by
  rw [smoothAutomorphicForms_def] at hf
  simpa only [coe_groupHeight] using
    adelicSmoothFunctions.hasModerateGrowth_of_mem_smoothAutomorphicForms d.groupHeight.one_le hf

/-! ### The actions -/

/-- The enveloping algebra preserves smooth automorphic forms. -/
theorem representation_mem_smoothAutomorphicForms (hf : f ∈ d.smoothAutomorphicForms)
    (u : UniversalEnvelopingAlgebra ℂ
      (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w))) :
    UniversalEnvelopingAlgebra.representation ℂ _ (smoothFunctions K H) u f ∈
      d.smoothAutomorphicForms := by
  rw [smoothAutomorphicForms_def] at hf ⊢
  exact adelicSmoothFunctions.representation_mem_smoothAutomorphicForms hf u

variable (d) in
/-- **The representation of `∏_w G(K_w) × G(𝔸_{K,f})` on the smooth automorphic forms** by right
translation. The action of `G(𝔸_{K,f})` is smooth. -/
def smoothAutomorphicFormsSubrepresentation :
    Subrepresentation (adelicSmoothFunctions.rightTranslate (infinitePointsModel K H)
      (∀ w, InfiniteLocalPoints K H w) (FiniteAdelicPoints (𝓞 K) K H)) :=
  adelicSmoothFunctions.smoothAutomorphicFormsSubrepresentation (infinitePointsModel K H)
    d.groupHeight (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H)

variable (d) in
theorem smoothAutomorphicFormsSubrepresentation_def :
    d.smoothAutomorphicFormsSubrepresentation =
      adelicSmoothFunctions.smoothAutomorphicFormsSubrepresentation (infinitePointsModel K H)
        d.groupHeight (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) :=
  (rfl)

@[simp]
theorem smoothAutomorphicFormsSubrepresentation_toSubmodule :
    d.smoothAutomorphicFormsSubrepresentation.toSubmodule = d.smoothAutomorphicForms := by
  rw [smoothAutomorphicForms_def, smoothAutomorphicFormsSubrepresentation_def,
    adelicSmoothFunctions.smoothAutomorphicFormsSubrepresentation_toSubmodule]

@[simp]
theorem mem_smoothAutomorphicFormsSubrepresentation :
    f ∈ d.smoothAutomorphicFormsSubrepresentation ↔ f ∈ d.smoothAutomorphicForms := by
  rw [← Subrepresentation.mem_toSubmodule, smoothAutomorphicFormsSubrepresentation_toSubmodule]

/-- The additive group of smooth automorphic forms, as the carrier of the representation. It is
declared because the search for it otherwise times out in statements about this representation. -/
instance instAddCommGroupSmoothAutomorphicFormsSubrepresentation :
    AddCommGroup d.smoothAutomorphicFormsSubrepresentation.toSubmodule :=
  Submodule.addCommGroup _

/-- Every smooth automorphic form is fixed by an open subgroup of the finite adelic points. -/
instance isSmooth_smoothAutomorphicFormsSubrepresentation_comp_inr :
    Representation.IsSmooth (d.smoothAutomorphicFormsSubrepresentation.toRepresentation.comp
      (MonoidHom.inr (∀ w, InfiniteLocalPoints K H w) (FiniteAdelicPoints (𝓞 K) K H))) := by
  rw [smoothAutomorphicFormsSubrepresentation_def]
  exact adelicSmoothFunctions.isSmooth_smoothAutomorphicFormsSubrepresentation_comp_inr
    d.groupHeight

/-! ### Compact-finite vectors -/

section KFinite

variable (C : Lie.ReductiveCartanDatum (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w))
  (hC : C.fixedSubgroup = d.compactSubgroupAtInfinity)
include C hC

/-- **The automorphic forms are the `K_∞`-finite smooth automorphic forms.** In particular one power
of the height bounds all derivatives of an automorphic form, up to constants. Here `C` is a
reductive Cartan datum on `∏_w G(K_w)` with maximal compact subgroup `K_∞`. -/
theorem mem_automorphicForms_iff_mem_smoothAutomorphicForms_and_isGFinite :
    f ∈ d.automorphicForms ↔ f ∈ d.smoothAutomorphicForms ∧
      Representation.IsGFinite ((adelicSmoothFunctions.rightTranslate (infinitePointsModel K H)
        (∀ w, InfiniteLocalPoints K H w) (FiniteAdelicPoints (𝓞 K) K H)).comp
          ((MonoidHom.inl _ _).comp d.compactSubgroupAtInfinity.subtype)) f := by
  rw [mem_automorphicForms, ← coe_groupHeight, ← hC]
  exact adelicSmoothFunctions.isAutomorphicForm_iff_mem_smoothAutomorphicForms_and_isGFinite C

/-- If `∏_w G(K_w)` has a reductive Cartan datum `C` with maximal compact subgroup `K_∞`, every
automorphic form is a smooth automorphic form. -/
theorem automorphicForms_le_smoothAutomorphicForms :
    d.automorphicForms ≤ d.smoothAutomorphicForms := fun _ hf ↦
  ((mem_automorphicForms_iff_mem_smoothAutomorphicForms_and_isGFinite C hC).1 hf).1

/-- **The automorphic forms are the `K_∞`-finite vectors of the smooth automorphic forms**, for the
action of `K_∞` by right translation, if `∏_w G(K_w)` has a reductive Cartan datum `C` with maximal
compact subgroup `K_∞`. The equivalence does not change the underlying function
(`coe_kFiniteEquiv`). -/
def kFiniteEquiv :
    Representation.gFiniteSubmodule (d.smoothAutomorphicFormsSubrepresentation.toRepresentation.comp
      ((MonoidHom.inl _ _).comp d.compactSubgroupAtInfinity.subtype)) ≃ₗ[ℂ] d.automorphicForms :=
  (LinearEquiv.ofEq _ (d.automorphicForms.comap
      d.smoothAutomorphicFormsSubrepresentation.toSubmodule.subtype) <| by
    rw [automorphicForms_eq_groupHeight]
    -- `smoothAutomorphicFormsSubrepresentation_def` identifies the two representations. It cannot
    -- be used in a rewrite, since the type of the additive group structure depends on the
    -- representation, so the definition is unfolded here.
    exact adelicSmoothFunctions.gFiniteSubmodule_smoothAutomorphicFormsSubrepresentation
      d.groupHeight _ _).trans
    (Submodule.comapSubtypeEquivOfLe <| (automorphicForms_le_smoothAutomorphicForms C hC).trans_eq
      smoothAutomorphicFormsSubrepresentation_toSubmodule.symm)

@[simp]
theorem coe_kFiniteEquiv (f) : (kFiniteEquiv C hC f : smoothFunctions K H) = f.val.val :=
  (rfl)

@[simp]
theorem coe_kFiniteEquiv_symm (f : d.automorphicForms) :
    (((kFiniteEquiv C hC).symm f).val.val : smoothFunctions K H) = f :=
  (rfl)

end KFinite

end TauCeti.AdelicPoints.AutomorphicData
