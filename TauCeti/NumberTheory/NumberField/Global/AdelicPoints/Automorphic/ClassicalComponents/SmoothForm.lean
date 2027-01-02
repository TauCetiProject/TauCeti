/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.ClassicalComponents.GeneralLinear
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.SmoothForm.Basic
public import TauCeti.RepresentationTheory.Automorphic.ClassicalComponents.SmoothForm

/-!
# Classical components of smooth automorphic forms on adelic points

Let `G = Spec H` be a smooth affine group over a number field `K` and let `U` be an open subgroup of
`G(𝔸_{K,f})`. Representatives `t i` of the class set `G(K)\G(𝔸_{K,f})/U` have the arithmetic groups
`Γ_i = G(K) ∩ t i U (t i)⁻¹`. This file compares the smooth automorphic forms of level `U` on
`G(K)\G(𝔸_K)` with the families of classical smooth automorphic forms on the quotients
`Γ_i\∏_{w | ∞} G(K_w)`.

As for automorphic forms, the comparison needs a finite class set and polynomial reduction
(`TauCeti.HasPolynomialReduction`). For `GL_n` both hold at every open level, by
`TauCeti.AdelicPoints.finite_classSet_generalLinear` and
`TauCeti.AdelicPoints.AutomorphicData.hasPolynomialReduction_generalLinear`.

## Main definitions

* `TauCeti.AdelicPoints.AutomorphicData.classicalSmoothAutomorphicEquiv`: smooth automorphic forms
  of level `U` are families of classical smooth automorphic forms, under polynomial reduction for
  `U` and finitely many representatives.

## Main results

* `TauCeti.AdelicPoints.AutomorphicData.slice_mem_classicalSmoothAutomorphicForms`: the components
  of a smooth automorphic form are classical smooth automorphic forms.
* `TauCeti.AdelicPoints.AutomorphicData.mem_smoothAutomorphicForms_iff_forall_slice`: the converse,
  under polynomial reduction for one compact level.
* `TauCeti.AdelicPoints.AutomorphicData.mem_smoothAutomorphicForms_generalLinear_iff`: the
  comparison for `GL_n`, without further hypotheses.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3, p. 195.
-/

public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField ContDiff Manifold
open scoped NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints.AutomorphicData

open PointTopology

universe u

section Smooth

variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.Smooth K H] {d : AutomorphicData K H} {U : Subgroup (FiniteAdelicPoints (𝓞 K) K H)}
  {f : smoothFunctions K H}

/-- **The components of a smooth automorphic form on `G(K)\G(𝔸_K)` are classical smooth automorphic
forms.** Here `U` is any subgroup of `G(𝔸_{K,f})` under which the form is right invariant, and the
component at `x` is a form for the arithmetic group of `x`, see
`TauCeti.AdelicPoints.componentSubgroup_rationalSubgroupOfInfinitePlacesFinite`. -/
theorem slice_mem_classicalSmoothAutomorphicForms (hf : f ∈ d.smoothAutomorphicForms)
    (hU : f.val ∈ adelicSmoothFunctions.level (infinitePointsModel K H)
      (∀ w, InfiniteLocalPoints K H w) U) (x : FiniteAdelicPoints (𝓞 K) K H) :
    adelicSmoothFunctions.slice _ _ x f ∈ classicalSmoothAutomorphicForms (infinitePointsModel K H)
      (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U x)
      d.groupHeight.restrictFst := by
  rw [smoothAutomorphicForms_def] at hf
  exact adelicSmoothFunctions.slice_mem_classicalSmoothAutomorphicForms hf hU x

variable {ι : Type*} [Finite ι] {t : ι → FiniteAdelicPoints (𝓞 K) K H}

/-- **Smooth automorphic forms are the functions with classical smooth automorphic components.** Let
`U` be any subgroup of `G(𝔸_{K,f})`, not necessarily open, and let the family `s` meet every class
of `U`. Assume polynomial reduction for one compact level `J` and finitely many representatives `t`.
Then a smooth function on `G(K)\G(𝔸_K)` that is right invariant under `U` is a smooth automorphic
form exactly when its component at each `s k` is a classical smooth automorphic form for the
arithmetic group of `s k`. -/
theorem mem_smoothAutomorphicForms_iff_forall_slice {J : Subgroup (FiniteAdelicPoints (𝓞 K) K H)}
    (hJ : IsCompact (J : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hJt : HasPolynomialReduction d.groupHeight
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) J t)
    {κ : Type*} {s : κ → FiniteAdelicPoints (𝓞 K) K H}
    (hs : ∀ x, ∃ k, ∃ γ ∈ rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H, ∃ u ∈ U,
      γ.2 * s k * u = x)
    (hf : f ∈ adelicSmoothFunctions.leftInvariantLevel (infinitePointsModel K H)
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U) :
    f ∈ d.smoothAutomorphicForms ↔ ∀ k, adelicSmoothFunctions.slice _ _ (s k) f ∈
      classicalSmoothAutomorphicForms (infinitePointsModel K H)
        (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U (s k))
        d.groupHeight.restrictFst := by
  rw [smoothAutomorphicForms_def]
  exact adelicSmoothFunctions.mem_smoothAutomorphicForms_iff_forall_slice_of_isCompact hJt hJ hs hf

variable (d) (hU : IsOpen (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
  (ht : IsComponentSystem (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U t)
  (hd : HasPolynomialReduction d.groupHeight
    (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U t)

/-- **Smooth automorphic forms of level `U` are families of classical smooth automorphic forms.**
Let `U` be an open level and let the finite family `t` represent the class set, with polynomial
reduction for the height of the data. Then `f ↦ (x ↦ f (x, t i))_i` identifies the smooth
automorphic forms of level `U` with the families of classical smooth automorphic forms for the
arithmetic groups of the `t i`. -/
def classicalSmoothAutomorphicEquiv :
    ↥(d.smoothAutomorphicForms ⊓ adelicSmoothFunctions.leftInvariantLevel (infinitePointsModel K H)
        (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U) ≃ₗ[ℂ]
      ((i : ι) → classicalSmoothAutomorphicForms (infinitePointsModel K H)
        (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U (t i))
        d.groupHeight.restrictFst) :=
  (LinearEquiv.ofEq _ _ (by rw [smoothAutomorphicForms_def])).trans
    (adelicSmoothFunctions.classicalSmoothAutomorphicEquiv hU
      ⟨1, fun x u _ ↦ by simpa using d.height_mk_one_le x u⟩ ht hd)

@[simp]
theorem coe_classicalSmoothAutomorphicEquiv_apply
    (f : ↥(d.smoothAutomorphicForms ⊓ adelicSmoothFunctions.leftInvariantLevel
      (infinitePointsModel K H) (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U)) (i : ι) :
    (d.classicalSmoothAutomorphicEquiv hU ht hd f i).val =
      adelicSmoothFunctions.slice _ _ (t i) f := by
  rw [classicalSmoothAutomorphicEquiv, LinearEquiv.trans_apply,
    adelicSmoothFunctions.coe_classicalSmoothAutomorphicEquiv_apply, LinearEquiv.coe_ofEq_apply]

/-- The components of the form glued from `m` are the `m i`. -/
@[simp]
theorem slice_classicalSmoothAutomorphicEquiv_symm
    (m : (i : ι) → classicalSmoothAutomorphicForms (infinitePointsModel K H)
      (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U (t i))
      d.groupHeight.restrictFst) (i : ι) :
    adelicSmoothFunctions.slice _ _ (t i)
        ((d.classicalSmoothAutomorphicEquiv hU ht hd).symm m).val = (m i).val := by
  rw [← d.coe_classicalSmoothAutomorphicEquiv_apply hU ht hd, LinearEquiv.apply_symm_apply]

end Smooth

/-- **Classical and adelic smooth automorphic forms on `GL_n`.** A smooth function on
`GL_n(K)\GL_n(𝔸_K)` that is right invariant under a subgroup `U` of `GL_n(𝔸_{K,f})` is a smooth
automorphic form exactly when its component at each `t i` is a classical smooth automorphic form for
the arithmetic group of `t i`. Here the family `t` meets every class of
`GL_n(K)\GL_n(𝔸_{K,f})/U`, and `U` need not be open. -/
theorem mem_smoothAutomorphicForms_generalLinear_iff {K : Type u} [Field K] [NumberField K] {n : ℕ}
    {d : AutomorphicData K (GeneralLinear.coordinateHopfAlgebra K n)} {ι : Type*}
    {U : Subgroup (FiniteAdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n))}
    {t : ι → FiniteAdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n)}
    (ht : ∀ x, ∃ i, ∃ γ ∈ rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
      (GeneralLinear.coordinateHopfAlgebra K n), ∃ u ∈ U, γ.2 * t i * u = x)
    {f : smoothFunctions K (GeneralLinear.coordinateHopfAlgebra K n)}
    (hf : f ∈ adelicSmoothFunctions.leftInvariantLevel
      (infinitePointsModel K (GeneralLinear.coordinateHopfAlgebra K n))
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
        (GeneralLinear.coordinateHopfAlgebra K n)) U) :
    f ∈ d.smoothAutomorphicForms ↔ ∀ i, adelicSmoothFunctions.slice _ _ (t i) f ∈
      classicalSmoothAutomorphicForms
        (infinitePointsModel K (GeneralLinear.coordinateHopfAlgebra K n))
        (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
          (GeneralLinear.coordinateHopfAlgebra K n)) U (t i)) d.groupHeight.restrictFst := by
  obtain ⟨J, hJ, _, hJt⟩ := d.exists_isCompact_hasPolynomialReduction_generalLinear
  exact mem_smoothAutomorphicForms_iff_forall_slice (ι := ClassSet J) hJ hJt ht hf

end TauCeti.AdelicPoints.AutomorphicData
