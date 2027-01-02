/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Form
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Arithmetic
public import TauCeti.RepresentationTheory.Automorphic.ClassicalComponents.Form

/-!
# Classical components of automorphic forms on adelic points

Let `G = Spec H` be a smooth affine group over a number field `K` and let `U` be an open
subgroup of `G(𝔸_{K,f})`. Representatives `t i` of the class set `G(K)\G(𝔸_{K,f})/U` have the
arithmetic groups `Γ_i = G(K) ∩ t i U (t i)⁻¹`. This file compares the automorphic forms of level
`U` on `G(K)\G(𝔸_K)` with the families of classical automorphic forms on the quotients
`Γ_i\∏_{w | ∞} G(K_w)`.

The comparison needs a finite class set and polynomial reduction
(`TauCeti.HasPolynomialReduction`): every adelic point has a translate by `G(K)` over some `t i`
whose height is bounded by a power of the height of the point. Both hold at every open level for
`G = GL_n`, see the file `GeneralLinear.lean` in this directory, and for reductive groups over `ℚ`,
see the file `Reductive.lean`.

## Main definitions

* `TauCeti.AdelicPoints.AutomorphicData.classicalAutomorphicEquiv`: automorphic forms of level `U`
  are families of classical automorphic forms, if the class set is finite and polynomial reduction
  holds.

## Main results

* `TauCeti.AdelicPoints.isComponentSystem_iff_bijective_classSet`: component systems for the
  rational points are systems of representatives of the class set.
* `TauCeti.AdelicPoints.componentSubgroup_rationalSubgroupOfInfinitePlacesFinite`: their
  arithmetic groups are the images at infinity of the groups `TauCeti.AdelicPoints.levelArithmetic`.
* `TauCeti.AdelicPoints.AutomorphicData.mem_automorphicForms_iff_forall_slice`: a function of level
  `U` on `G(K)\G(𝔸_K)` is an automorphic form exactly when its components are classical automorphic
  forms. It assumes polynomial reduction for one compact level with finitely many representatives.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3, p. 195.
-/

public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField ContDiff Manifold
open scoped NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints

open PointTopology

/-! ### Representatives of the class set -/

section Representatives

variable {R K H : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [HopfAlgebra K H] {ι : Type*}
  {U : Subgroup (FiniteAdelicPoints R K H)} {t : ι → FiniteAdelicPoints R K H}

/-- A component system for the rational points is a system of representatives of the class set. -/
theorem isComponentSystem_iff_bijective_classSet :
    IsComponentSystem (rationalSubgroupOfInfinitePlacesFinite R K H) U t ↔
      Function.Bijective fun i ↦ (DoubleCoset.mk _ _ (t i) : ClassSet U) := by
  rw [isComponentSystem_iff_bijective,
    range_snd_comp_subtype_rationalSubgroupOfInfinitePlacesFinite]

variable (U) in
/-- Chosen representatives of the class set form a component system. -/
theorem isComponentSystem_classSet_out :
    IsComponentSystem (rationalSubgroupOfInfinitePlacesFinite R K H) U
      (Quotient.out : ClassSet U → FiniteAdelicPoints R K H) :=
  isComponentSystem_iff_bijective_classSet.mpr (DoubleCoset.mk_out_bijective _ U)

/-- **The arithmetic group of a representative** `x` is the image of `Γ_{x,U} = G(K) ∩ x U x⁻¹` in
the product of the groups of points over the infinite completions. -/
theorem componentSubgroup_rationalSubgroupOfInfinitePlacesFinite (x : FiniteAdelicPoints R K H) :
    componentSubgroup (rationalSubgroupOfInfinitePlacesFinite R K H) U x =
      (levelArithmetic x U).map
        (MonoidHom.pi fun w : InfinitePlace K ↦
          AlgHom.mapValue (H := H) (Algebra.ofId K w.Completion)) := by
  ext g
  simp only [mem_componentSubgroup_iff, mem_rationalSubgroupOfInfinitePlacesFinite_iff,
    Subgroup.mem_map, mem_levelArithmetic_iff, funext_iff, MonoidHom.pi_apply]
  constructor
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, h⟩
    exact ⟨γ, h, hγ⟩
  · rintro ⟨γ, h, hγ⟩
    exact ⟨_, ⟨γ, hγ, rfl⟩, h⟩

end Representatives

namespace AutomorphicData

universe u

/-! ### Automorphic forms and their components -/

section Smooth

variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.Smooth K H] (d : AutomorphicData K H) {ι : Type*} [Finite ι]
  {U : Subgroup (FiniteAdelicPoints (𝓞 K) K H)} {t : ι → FiniteAdelicPoints (𝓞 K) K H}
  (hU : IsOpen (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
  (ht : IsComponentSystem (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U t)
  (hd : HasPolynomialReduction d.groupHeight
    (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U t)

/-- **Automorphic forms of level `U` are families of classical automorphic forms.** Let `U` be an
open level and let the finite family `t` represent the class set, with polynomial reduction
for the height of the data. Then `f ↦ (x ↦ f (x, t i))_i` identifies the automorphic forms of level
`U` with the families of classical automorphic forms for the arithmetic groups of the `t i`, see
`TauCeti.AdelicPoints.componentSubgroup_rationalSubgroupOfInfinitePlacesFinite`. -/
def classicalAutomorphicEquiv :
    ↥(d.automorphicForms ⊓ adelicSmoothFunctions.leftInvariantLevel (infinitePointsModel K H)
        (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U) ≃ₗ[ℂ]
      ((i : ι) → classicalAutomorphicForms (infinitePointsModel K H)
        (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U (t i))
        d.compactSubgroupAtInfinity d.groupHeight.restrictFst.one_le) :=
  (LinearEquiv.ofEq _ _ (by simp only [automorphicForms_def, coe_groupHeight])).trans
    (adelicSmoothFunctions.classicalAutomorphicEquiv d.compactSubgroupAtInfinity hU
      ⟨1, fun x u _ ↦ by simpa using d.height_mk_one_le x u⟩ ht hd)

@[simp]
theorem coe_classicalAutomorphicEquiv_apply
    (f : ↥(d.automorphicForms ⊓ adelicSmoothFunctions.leftInvariantLevel (infinitePointsModel K H)
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U)) (i : ι) :
    (d.classicalAutomorphicEquiv hU ht hd f i).val =
      adelicSmoothFunctions.slice _ _ (t i) f := by
  rw [classicalAutomorphicEquiv, LinearEquiv.trans_apply,
    adelicSmoothFunctions.coe_classicalAutomorphicEquiv_apply, LinearEquiv.coe_ofEq_apply]

/-- The components of the form glued from `m` are the `m i`. -/
@[simp]
theorem slice_classicalAutomorphicEquiv_symm
    (m : (i : ι) → classicalAutomorphicForms (infinitePointsModel K H)
      (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U (t i))
      d.compactSubgroupAtInfinity d.groupHeight.restrictFst.one_le) (i : ι) :
    adelicSmoothFunctions.slice _ _ (t i) ((d.classicalAutomorphicEquiv hU ht hd).symm m).val =
      (m i).val := by
  rw [← d.coe_classicalAutomorphicEquiv_apply hU ht hd, LinearEquiv.apply_symm_apply]

/-- **Automorphic forms are the functions with classical automorphic components.** Let `U` be any
subgroup of `G(𝔸_{K,f})`, not necessarily open, and let the family `s` meet every class of `U`.
Assume polynomial reduction for one compact level `J` and finitely many representatives `t`. Then a
smooth function on `G(K)\G(𝔸_K)` that is right invariant under `U` is an automorphic form exactly
when its component at each `s k` is a classical automorphic form for the arithmetic group of
`s k`. -/
theorem mem_automorphicForms_iff_forall_slice {J : Subgroup (FiniteAdelicPoints (𝓞 K) K H)}
    (hJ : IsCompact (J : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hJt : HasPolynomialReduction d.groupHeight
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) J t)
    {κ : Type*} {s : κ → FiniteAdelicPoints (𝓞 K) K H}
    (hs : ∀ x, ∃ k, ∃ γ ∈ rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H, ∃ u ∈ U,
      γ.2 * s k * u = x) {f : smoothFunctions K H}
    (hf : f ∈ adelicSmoothFunctions.leftInvariantLevel (infinitePointsModel K H)
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U) :
    f ∈ d.automorphicForms ↔ ∀ k,
      IsClassicalAutomorphicForm
        (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U (s k))
        d.compactSubgroupAtInfinity d.groupHeight.restrictFst
        (adelicSmoothFunctions.slice _ _ (s k) f) := by
  rw [mem_automorphicForms, ← coe_groupHeight]
  exact adelicSmoothFunctions.isAutomorphicForm_iff_forall_slice_of_isCompact hJt hJ hs hf

end Smooth

end AutomorphicData

end TauCeti.AdelicPoints
