/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Data
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.LieGroup
public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Adelic
public import TauCeti.RepresentationTheory.Automorphic.CuspForm
import TauCeti.Algebra.Group.Subgroup.Conjugates

/-!
# Cusp forms on the adelic points of a reductive group

Let `G` be a connected reductive group over a number field `K`. A *cusp form* on `G(K) \ G(𝔸_K)`
is an automorphic form `f` whose constant term

  `f_P(g) = ∫_{N(K) \ N(𝔸_K)} f(n g) dn`

vanishes for every proper parabolic subgroup `P` of `G` over `K`, where `N` is the unipotent radical
of `P`. The auxiliary choices are an `AutomorphicData`: a matrix embedding, which defines the height
in the growth condition, an integral model, and maximal compact subgroups `K_w` at the infinite
places. Automorphic forms are functions on `∏_w G(K_w) × G(𝔸_{K,f})`, where the infinite variable
can be differentiated; the constant terms are those of the corresponding functions on `G(𝔸_K)`.

It is enough to test the maximal proper parabolic subgroups
(`AutomorphicData.mem_cuspForms_iff_forall_isMaximalParabolic_constantTerm_eq_zero`). If `G` has no
proper parabolic subgroup, for instance if `G` is a torus, every automorphic form is a cusp form.

The definition and most results are stated for every smooth affine group `G`, since they do not use
that `G` is connected or reductive. But the space `AutomorphicData.cuspForms` is the usual space of
cusp forms only for connected reductive `G`. If `G` is disconnected, its identity component `G°`
contains a Borel subgroup and so is a proper parabolic subgroup in the sense of
`HopfIdeal.IsParabolic`. If moreover `G°` is reductive, its unipotent radical is trivial, the
constant term along `G°` is `f` itself, and the space is zero.

## Main definitions

* `TauCeti.AdelicPoints.AutomorphicData.cuspForms`: the space of cusp forms.
* `TauCeti.AdelicPoints.AutomorphicData.cuspFormsSubrepresentation`: right translation on it by the
  normaliser of `K_∞ = ∏_w K_w` and by `G(𝔸_{K,f})`.

## Main results

* `AdelicPoints.mem_cuspidalFunctions_iff_forall_isParabolic_constantTerm_eq_zero`,
  `AdelicPoints.mem_cuspidalFunctions_iff_forall_isMaximalParabolic_constantTerm_eq_zero`:
  cuspidality of a left `G(K)`-invariant function in terms of the constant terms on `G(𝔸_K)`.
* `TauCeti.AdelicPoints.AutomorphicData.isAutomorphicForm_constantTerm`: the constant term of an
  automorphic form along `P` is an automorphic form for the subgroup `N(𝔸_K) P(K)`.
* `AutomorphicData.mem_cuspForms_iff_forall_isParabolic_constantTerm_eq_zero`,
  `AutomorphicData.mem_cuspForms_iff_forall_isMaximalParabolic_constantTerm_eq_zero`: cusp forms in
  terms of the constant terms on `G(𝔸_K)`.
* `TauCeti.AdelicPoints.AutomorphicData.map_rightTranslate_cuspForms`,
  `TauCeti.AdelicPoints.AutomorphicData.cuspForms_eq_of_compactSubgroup_eq`: conjugating the maximal
  compact subgroups translates the space, and the matrix embedding and the integral model do not
  matter.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.4, p. 196.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.CommHopfAlgCat
open scoped ContDiff Manifold NumberField.InfinitePlace.Completion Pointwise

universe u

namespace TauCeti.AdelicPoints

variable {K : Type u} [Field K] [NumberField K] {G : FiniteTypeCommHopfAlgCat.{u, u} K}
  [Algebra.Smooth K G]

local notation "I" => infinitePointsModel K G
local notation "Γ" => rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K G
local notation "φ" => infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K G

/-- **Cuspidality in terms of constant terms on `G(𝔸_K)`**: a left `G(K)`-invariant smooth function
`f` of finite level is cuspidal for the unipotent radicals of the proper parabolic subgroups of `G`
over `K` exactly when `f_P = 0` for every such subgroup `P`. -/
theorem mem_cuspidalFunctions_iff_forall_isParabolic_constantTerm_eq_zero
    {f : adelicSmoothFunctions.leftInvariant I Γ} :
    f ∈ adelicSmoothFunctions.cuspidalFunctions I Γ
        (fun P : {P : HopfIdeal K G // HopfIdeal.IsParabolic K G.obj P ∧ P ≠ ⊥} ↦
          unipotentRadicalPointsOfInfinitePlacesFinite P.val) ↔
      ∀ P : HopfIdeal K G, HopfIdeal.IsParabolic K G.obj P → P ≠ ⊥ →
        constantTerm (V := ℂ) P (fun x ↦ f.val.val (φ x)) = 0 := by
  have h (P : HopfIdeal K G) (x) := constantTerm_unipotentRadicalPointsOfInfinitePlacesFinite P
    (adelicSmoothFunctions.continuous f.val).borel_measurable
    (fun γ hγ ↦ adelicSmoothFunctions.mem_leftInvariant_iff.mp f.property γ hγ.1) x
  simp only [adelicSmoothFunctions.mem_cuspidalFunctions_iff_forall_apply, Subtype.forall, and_imp,
    funext_iff, (EquivLike.surjective φ).forall, h, Pi.zero_apply]

/-- **Cuspidality is tested on maximal parabolic subgroups**: for a reductive group `G`, a left
`G(K)`-invariant smooth function `f` of finite level is cuspidal exactly when `f_P = 0` for every
maximal proper parabolic subgroup `P` of `G` over `K`. -/
theorem mem_cuspidalFunctions_iff_forall_isMaximalParabolic_constantTerm_eq_zero
    (hG : reductiveCommHopfAlgProperty K G) {f : adelicSmoothFunctions.leftInvariant I Γ} :
    f ∈ adelicSmoothFunctions.cuspidalFunctions I Γ
        (fun P : {P : HopfIdeal K G // HopfIdeal.IsParabolic K G.obj P ∧ P ≠ ⊥} ↦
          unipotentRadicalPointsOfInfinitePlacesFinite P.val) ↔
      ∀ P : HopfIdeal K G, HopfIdeal.IsMaximalParabolic K G.obj P →
        constantTerm (V := ℂ) P (fun x ↦ f.val.val (φ x)) = 0 :=
  mem_cuspidalFunctions_iff_forall_isParabolic_constantTerm_eq_zero.trans <|
    forall_isParabolic_constantTerm_eq_zero_iff hG
      ((adelicSmoothFunctions.continuous f.val).comp (map_continuous φ)).borel_measurable <|
        (forall_mem_rationalSubgroupOfInfinitePlacesFinite_mul_eq_iff f.val.val).mp
          (adelicSmoothFunctions.mem_leftInvariant_iff.mp f.property)

namespace AutomorphicData

variable (d d' : AutomorphicData K G)

/-- **The space of cusp forms on `G(K) \ G(𝔸_K)`**, for the maximal compact subgroup
`K_∞ = ∏_w K_w` and the height of the data `d`: the automorphic forms whose constant term along
every proper parabolic subgroup of `G` over `K` vanishes. The zero Hopf ideal `⊥` defines the whole
group.

This is the usual space of cusp forms when `G` is connected and reductive. For disconnected `G` the
identity component counts as a proper parabolic subgroup, and if it is reductive the space is
zero. -/
def cuspForms : Submodule ℂ (adelicSmoothFunctions I (∀ w, InfiniteLocalPoints K G w)
    (FiniteAdelicPoints (𝓞 K) K G)) :=
  adelicSmoothFunctions.cuspForms I Γ (Subgroup.pi Set.univ d.compactSubgroup)
    (fun P : {P : HopfIdeal K G // HopfIdeal.IsParabolic K G.obj P ∧ P ≠ ⊥} ↦
      unipotentRadicalPointsOfInfinitePlacesFinite P.val) d.one_le_height

theorem cuspForms_def :
    d.cuspForms = adelicSmoothFunctions.cuspForms I Γ (Subgroup.pi Set.univ d.compactSubgroup)
      (fun P : {P : HopfIdeal K G // HopfIdeal.IsParabolic K G.obj P ∧ P ≠ ⊥} ↦
        unipotentRadicalPointsOfInfinitePlacesFinite P.val) d.one_le_height :=
  (rfl)

theorem cuspForms_le_automorphicForms :
    d.cuspForms ≤ adelicSmoothFunctions.automorphicForms I Γ
      (Subgroup.pi Set.univ d.compactSubgroup) d.one_le_height :=
  adelicSmoothFunctions.cuspForms_le_automorphicForms

variable {d d'} {f : adelicSmoothFunctions (infinitePointsModel K G)
  (∀ w, InfiniteLocalPoints K G w) (FiniteAdelicPoints (𝓞 K) K G)}

/-- **Cusp forms in terms of constant terms on `G(𝔸_K)`**: a cusp form is an automorphic form `f`
with `f_P = 0` for every proper parabolic subgroup `P` of `G` over `K`. -/
theorem mem_cuspForms_iff_forall_isParabolic_constantTerm_eq_zero :
    f ∈ d.cuspForms ↔
      adelicSmoothFunctions.IsAutomorphicForm Γ (Subgroup.pi Set.univ d.compactSubgroup)
        d.height f ∧
      ∀ P : HopfIdeal K G, HopfIdeal.IsParabolic K G.obj P → P ≠ ⊥ →
        constantTerm (V := ℂ) P (fun x ↦ f.val (φ x)) = 0 := by
  rw [cuspForms_def, adelicSmoothFunctions.mem_cuspForms]
  refine and_congr_right fun hf ↦ .trans ?_
    (mem_cuspidalFunctions_iff_forall_isParabolic_constantTerm_eq_zero (f := ⟨f, hf.left⟩))
  simp only [adelicSmoothFunctions.mem_cuspidalFunctions_iff_forall_apply, funext_iff,
    Pi.zero_apply]

/-- **Cusp forms are tested on maximal parabolic subgroups**: for a reductive group `G`, a cusp form
is an automorphic form `f` with `f_P = 0` for every maximal proper parabolic subgroup `P` of `G`
over `K`. -/
theorem mem_cuspForms_iff_forall_isMaximalParabolic_constantTerm_eq_zero
    (hG : reductiveCommHopfAlgProperty K G) :
    f ∈ d.cuspForms ↔
      adelicSmoothFunctions.IsAutomorphicForm Γ (Subgroup.pi Set.univ d.compactSubgroup)
        d.height f ∧
      ∀ P : HopfIdeal K G, HopfIdeal.IsMaximalParabolic K G.obj P →
        constantTerm (V := ℂ) P (fun x ↦ f.val (φ x)) = 0 := by
  rw [mem_cuspForms_iff_forall_isParabolic_constantTerm_eq_zero]
  exact and_congr_right fun hf ↦ .trans
    (mem_cuspidalFunctions_iff_forall_isParabolic_constantTerm_eq_zero (f := ⟨f, hf.left⟩)).symm
    (mem_cuspidalFunctions_iff_forall_isMaximalParabolic_constantTerm_eq_zero hG)

/-- If the only parabolic subgroup of `G` over `K` is `G`, every automorphic form is a cusp form.
This applies to tori, by
`TauCeti.HopfIdeal.isParabolic_iff_eq_bot_of_solvableRadicalDefiningIdeal_eq_bot`. -/
theorem cuspForms_eq_automorphicForms
    (h : ∀ P : HopfIdeal K G, HopfIdeal.IsParabolic K G.obj P → P = ⊥) :
    d.cuspForms = adelicSmoothFunctions.automorphicForms I Γ
      (Subgroup.pi Set.univ d.compactSubgroup) d.one_le_height :=
  have : IsEmpty {P : HopfIdeal K G // HopfIdeal.IsParabolic K G.obj P ∧ P ≠ ⊥} :=
    ⟨fun P ↦ P.property.2 (h P P.property.1)⟩
  adelicSmoothFunctions.cuspForms_eq_automorphicForms

/-- The constant function one is a cusp form exactly when `G` has no proper parabolic subgroup
over `K`. -/
@[simp]
theorem one_mem_cuspForms_iff :
    1 ∈ d.cuspForms ↔ ∀ P : HopfIdeal K G, HopfIdeal.IsParabolic K G.obj P → P = ⊥ := by
  rw [cuspForms_def, adelicSmoothFunctions.one_mem_cuspForms_iff, isEmpty_subtype]
  simp only [ne_eq, not_and, not_not]

/-! ### The constant term of an automorphic form -/

/-- **The constant term along `P` of an automorphic form is an automorphic form** for the subgroup
`N(𝔸_K) P(K)` of `G(𝔸_K)`, where `N` is the unipotent radical of `P`. -/
theorem isAutomorphicForm_constantTerm (P : HopfIdeal K G)
    {f : adelicSmoothFunctions.leftInvariant I Γ}
    (hf : adelicSmoothFunctions.IsAutomorphicForm Γ (Subgroup.pi Set.univ d.compactSubgroup)
      d.height f.val) :
    adelicSmoothFunctions.IsAutomorphicForm
      (unipotentRadicalPointsOfInfinitePlacesFinite P ⊔
        ((quotientPointsSubgroup G.obj P (CommAlgCat.of K K)).map (diagonal (𝓞 K) K G)).map
          (φ : _ →* _))
      (Subgroup.pi Set.univ d.compactSubgroup) d.height
      (adelicSmoothFunctions.constantTerm I Γ (unipotentRadicalPointsOfInfinitePlacesFinite P)
        f) := by
  rw [← coe_groupHeight] at hf ⊢
  refine hf.constantTerm_groupHeight.of_le (sup_le_sup_left (le_inf ?_ ?_) _)
  · rw [rationalSubgroupOfInfinitePlacesFinite_def]
    exact Subgroup.map_mono (Subgroup.map_le_range _ _)
  · rw [unipotentRadicalPointsOfInfinitePlacesFinite_def]
    exact (Subgroup.map_mono (map_diagonal_quotientPointsSubgroup_le_normalizer P)).trans
      (Subgroup.le_normalizer_map _)

/-! ### Right translation -/

/-- **Right translation identifies the cusp forms for conjugate maximal compact subgroups.** If
`K'_w = y_w K_w y_w⁻¹` for every infinite place `w`, right translation by `y` carries the cusp forms
for `(K_w)` onto those for `(K'_w)`. The finite component of `y` is arbitrary. -/
theorem map_rightTranslate_cuspForms
    (y : (∀ w, InfiniteLocalPoints K G w) × FiniteAdelicPoints (𝓞 K) K G)
    (h : ∀ w, d'.compactSubgroup w = MulAut.conj (y.1 w) • d.compactSubgroup w) :
    d.cuspForms.map (adelicSmoothFunctions.rightTranslate I (∀ w, InfiniteLocalPoints K G w)
      (FiniteAdelicPoints (𝓞 K) K G) y) = d'.cuspForms := by
  have hy (y) : HasModerateGrowth d.height fun x ↦ d.height (x * y) := by
    simpa only [coe_groupHeight] using d.groupHeight.hasModerateGrowth_self_comp_mul_right y
  rw [cuspForms_def, cuspForms_def, adelicSmoothFunctions.map_rightTranslate_cuspForms (hy y)
    (hy y⁻¹), Subgroup.conj_smul_pi, funext h]
  exact adelicSmoothFunctions.cuspForms_height_change (d'.hasModerateGrowth_height d)
    (d.hasModerateGrowth_height d')

variable (d d') in
/-- **Independence of the choices.** The space of cusp forms depends only on the maximal compact
subgroups at infinity, not on the matrix embedding defining the height or on the integral model. -/
theorem cuspForms_eq_of_compactSubgroup_eq (h : d.compactSubgroup = d'.compactSubgroup) :
    d.cuspForms = d'.cuspForms := by
  have h1 := map_rightTranslate_cuspForms (d := d) (d' := d') 1 fun w ↦ by
    rw [Prod.fst_one, Pi.one_apply, map_one, one_smul, h]
  rwa [map_one, Module.End.one_eq_id, Submodule.map_id] at h1

variable (d) in
/-- **The action on cusp forms by right translation** of the normaliser of `K_∞`, in particular of
`K_∞`, and of the finite adelic points. -/
def cuspFormsSubrepresentation :
    Subrepresentation ((adelicSmoothFunctions.rightTranslate I (∀ w, InfiniteLocalPoints K G w)
      (FiniteAdelicPoints (𝓞 K) K G)).comp
        ((Subgroup.normalizer (Subgroup.pi Set.univ d.compactSubgroup :
          Set (∀ w, InfiniteLocalPoints K G w))).subtype.prodMap (MonoidHom.id _))) :=
  adelicSmoothFunctions.cuspFormsSubrepresentation I Γ _
    (fun P : {P : HopfIdeal K G // HopfIdeal.IsParabolic K G.obj P ∧ P ≠ ⊥} ↦
      unipotentRadicalPointsOfInfinitePlacesFinite P.val) d.one_le_height fun _ ↦
    by simpa only [coe_groupHeight] using d.groupHeight.hasModerateGrowth_self_comp_mul_right _

@[simp]
theorem cuspFormsSubrepresentation_toSubmodule :
    d.cuspFormsSubrepresentation.toSubmodule = d.cuspForms := by
  rw [cuspForms_def, cuspFormsSubrepresentation,
    adelicSmoothFunctions.cuspFormsSubrepresentation_toSubmodule]

@[simp]
theorem mem_cuspFormsSubrepresentation :
    f ∈ d.cuspFormsSubrepresentation ↔ f ∈ d.cuspForms := by
  rw [← Subrepresentation.mem_toSubmodule, cuspFormsSubrepresentation_toSubmodule]

/-- The action of `G(𝔸_{K,f})` on the space of cusp forms is smooth: every cusp form is fixed by an
open subgroup. -/
instance isSmooth_cuspFormsSubrepresentation :
    Representation.IsSmooth (d.cuspFormsSubrepresentation.toRepresentation.comp
      (MonoidHom.inr (Subgroup.normalizer (Subgroup.pi Set.univ d.compactSubgroup :
        Set (∀ w, InfiniteLocalPoints K G w))) (FiniteAdelicPoints (𝓞 K) K G))) :=
  adelicSmoothFunctions.isSmooth_cuspFormsSubrepresentation

end AutomorphicData

end TauCeti.AdelicPoints
