/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Form
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Arithmetic
public import TauCeti.RepresentationTheory.Automorphic.ClassicalComponents.Form
import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.GeneralLinear
import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Height
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TotallyDisconnected
import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Classical components of automorphic forms on adelic points

Let `G = Spec H` be a smooth affine group over a number field `K` and let `U` be an open
subgroup of `G(𝔸_{K,f})`. Representatives `t i` of the class set `G(K)\G(𝔸_{K,f})/U` have the
arithmetic groups `Γ_i = G(K) ∩ t i U (t i)⁻¹`. This file compares the automorphic forms of level
`U` on `G(K)\G(𝔸_K)` with the families of classical automorphic forms on the quotients
`Γ_i\∏_{w | ∞} G(K_w)`.

The comparison needs a finite class set and polynomial reduction
(`TauCeti.HasPolynomialReduction`): every adelic point has a translate by `G(K)` over some `t i`
whose height is bounded by a power of the height of the point. For `G = GL_n` both hold at every
open level, for every number field `K`. The class set is finite by strong approximation, and
polynomial reduction follows from the adelic form of Minkowski's second theorem. So for `GL_n` the
classical and the adelic conditions for automorphic forms are equivalent.

## Main definitions

* `TauCeti.AdelicPoints.AutomorphicData.classicalAutomorphicEquiv`: automorphic forms of level `U`
  are families of classical automorphic forms, if the class set is finite and polynomial reduction
  holds.
* `TauCeti.AdelicPoints.AutomorphicData.generalLinearClassicalAutomorphicEquiv`: the case of
  `GL_n`, without further hypotheses.

## Main results

* `TauCeti.AdelicPoints.isComponentSystem_iff_bijective_classSet`: component systems for the
  rational points are systems of representatives of the class set.
* `TauCeti.AdelicPoints.componentSubgroup_rationalSubgroupOfInfinitePlacesFinite`: their
  arithmetic groups are the images at infinity of the groups `TauCeti.AdelicPoints.levelArithmetic`.
* `TauCeti.AdelicPoints.AutomorphicData.mem_automorphicForms_iff_forall_slice`: a function of level
  `U` on `G(K)\G(𝔸_K)` is an automorphic form exactly when its components are classical automorphic
  forms. It assumes polynomial reduction for one compact level with finitely many representatives.
* `TauCeti.AdelicPoints.AutomorphicData.hasPolynomialReduction_generalLinear`: polynomial reduction
  for `GL_n`.
* `TauCeti.AdelicPoints.AutomorphicData.mem_automorphicForms_generalLinear_iff`: a function of
  level `U` on `GL_n(K)\GL_n(𝔸_K)` is an automorphic form exactly when its components are classical
  automorphic forms. Here `U` can be any subgroup.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3, p. 195.
* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, §§4–5.
-/

public section

noncomputable section

open NumberField IsDedekindDomain Matrix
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
subgroup of `G(𝔸_{K,f})`, not necessarily open. Assume polynomial reduction for one compact level
`J` and finitely many representatives `t`. Then a smooth function on `G(K)\G(𝔸_K)` that is right
invariant under `U` is an automorphic form exactly when its component over each class of `U` is a
classical automorphic form for the arithmetic group of the class. -/
theorem mem_automorphicForms_iff_forall_slice {J : Subgroup (FiniteAdelicPoints (𝓞 K) K H)}
    (hJ : IsCompact (J : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hJt : HasPolynomialReduction d.groupHeight
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) J t)
    {f : smoothFunctions K H}
    (hf : f ∈ adelicSmoothFunctions.leftInvariantLevel (infinitePointsModel K H)
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U) :
    f ∈ d.automorphicForms ↔ ∀ c : ClassSet U,
      IsClassicalAutomorphicForm
        (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U c.out)
        d.compactSubgroupAtInfinity d.groupHeight.restrictFst
        (adelicSmoothFunctions.slice _ _ c.out f) := by
  obtain ⟨hf₁, hf₂⟩ := adelicSmoothFunctions.mem_leftInvariantLevel_iff.mp hf
  rw [mem_automorphicForms, ← coe_groupHeight]
  refine ⟨fun h c ↦ h.slice hf₂ _, fun h ↦ ?_⟩
  -- The function has the open level `W`, generated by `U` and any open level.
  obtain ⟨V, hV⟩ := adelicSmoothFunctions.mem_iff.mp f.property
  let W := U ⊔ V.toSubgroup
  have hUW : U ≤ W := le_sup_left
  have hW : IsOpen (W : Set (FiniteAdelicPoints (𝓞 K) K H)) :=
    Subgroup.isOpen_mono le_sup_right V.isOpen
  have hfW := adelicSmoothFunctions.mem_leftInvariantLevel_iff.mpr
    ⟨hf₁, adelicSmoothFunctions.mem_level_iff_le_stabilizer.mpr (sup_le
      (adelicSmoothFunctions.mem_level_iff_le_stabilizer.mp hf₂)
      (adelicSmoothFunctions.mem_level_iff_le_stabilizer.mp hV))⟩
  -- The representatives for `W` can be chosen among those for `U`.
  choose c γ hγ u hu hc using fun w : ClassSet W ↦
    (isComponentSystem_classSet_out U).exists_mul_mul_eq w.out
  have hcw (w : ClassSet W) : (γ w)⁻¹.2 * w.out * (u w)⁻¹ = (c w).out := by
    rw [← hc w]
    simp [mul_assoc]
  have ht : IsComponentSystem (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) W
      fun w : ClassSet W ↦ (c w).out := by
    simpa only [hcw] using (isComponentSystem_classSet_out W).mul_mul (ι := ClassSet W)
      (fun w ↦ inv_mem (hγ w)) fun w ↦ W.inv_mem (hUW (hu w))
  have : Finite (ClassSet W) := by
    simpa only [range_snd_comp_subtype_rationalSubgroupOfInfinitePlacesFinite] using
      hJt.finite_doubleCoset hJ hW
  have hr := hJt.of_isOpen hJ hW ht.exists_mul_mul_eq
  exact (adelicSmoothFunctions.isAutomorphicForm_iff_forall_slice (ι := ClassSet W) hr
    ⟨1, fun x u _ ↦ by simpa using d.height_mk_one_le x u⟩ hfW).mpr fun w ↦
      { h (c w) with left := adelicSmoothFunctions.slice_mem_smoothLeftInvariant hfW _ }

end Smooth

/-! ### The general linear group -/

section GeneralLinear

variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
  (d : AutomorphicData K (GeneralLinear.coordinateHopfAlgebra K n)) {ι : Type*}
  {U : Subgroup (FiniteAdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n))}
  {t : ι → FiniteAdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n)}
  (hU : IsOpen (U : Set (FiniteAdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n))))

include hU in
/-- **Polynomial reduction for `GL_n`.** For every number field, every open level and every family
that meets all classes of the class set, each adelic point of `GL_n` has a rational translate over
one of the representatives whose height is bounded by a power of the height of the point. -/
theorem hasPolynomialReduction_generalLinear
    (ht : ∀ x, ∃ i, ∃ γ ∈ rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
      (GeneralLinear.coordinateHopfAlgebra K n), ∃ u ∈ U, γ.2 * t i * u = x) :
    HasPolynomialReduction d.groupHeight (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
      (GeneralLinear.coordinateHopfAlgebra K n)) U t := by
  -- It is enough to consider the height of the standard representation.
  let d₀ : AutomorphicData K (GeneralLinear.coordinateHopfAlgebra K n) :=
    { d with embedding := ⟨n, BialgHom.id K _, Function.surjective_id⟩ }
  suffices h : HasPolynomialReduction d₀.groupHeight (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
      (GeneralLinear.coordinateHopfAlgebra K n)) U t from
    h.height_change (by simpa only [coe_groupHeight] using d₀.hasModerateGrowth_height d)
      (by simpa only [coe_groupHeight] using d.hasModerateGrowth_height d₀)
  let e := infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n)
  have hd₀ (x) : d₀.groupHeight (e x) =
      (GeneralLinear.pointsMulEquiv n x).dualAugmentedHeight := by
    rw [coe_groupHeight, height_infinitePlacesFiniteContinuousMulEquiv, AdelicPoints.height_def]
    simp only [d₀, BialgHom.mapDomain_id, MonoidHom.id_apply]
  obtain ⟨S, C, hS, h⟩ :=
    GeneralLinearGroup.exists_isCompact_forall_exists_dualAugmentedHeight_map_mul_le
      (K := K) (ι := Fin n)
  have hS' : IsCompact (GeneralLinear.pointsContinuousMulEquiv (k := K) n ⁻¹' S) :=
    (GeneralLinear.pointsContinuousMulEquiv n).toHomeomorph.isCompact_preimage.mpr hS
  refine .of_isCompact hS' (C := C) (M := 1) (fun p ↦ ?_) hU ht
  obtain ⟨x, rfl⟩ := e.surjective p
  obtain ⟨γ, hγ, hle⟩ := h (GeneralLinear.pointsMulEquiv n x)
  obtain ⟨g, rfl⟩ := (GeneralLinear.pointsMulEquiv (R := K) n).surjective γ
  have hg : GeneralLinear.pointsMulEquiv n (diagonal (𝓞 K) K _ g * x) =
      GeneralLinearGroup.map (algebraMap K (AdeleRing (𝓞 K) K))
        (GeneralLinear.pointsMulEquiv n g) * GeneralLinear.pointsMulEquiv n x := by
    rw [map_mul, diagonal_def, GeneralLinear.pointsMulEquiv_mapValue, Algebra.toRingHom_ofId]
  refine ⟨e (diagonal (𝓞 K) K _ g), infinitePlacesFiniteContinuousMulEquiv_diagonal_mem g, ?_, ?_⟩
  · rwa [← map_mul, infinitePlacesFiniteContinuousMulEquiv_apply_snd, Set.mem_preimage,
      GeneralLinear.pointsContinuousMulEquiv_apply, pointsMulEquiv_finiteProjection, hg]
  · rw [← map_mul, hd₀, hd₀, hg, Real.rpow_one]
    exact hle

/-- **Classical and adelic automorphic forms on `GL_n`.** A smooth function on
`GL_n(K)\GL_n(𝔸_K)` that is right invariant under a subgroup `U` of `GL_n(𝔸_{K,f})` is an
automorphic form exactly when its component over each class of `GL_n(K)\GL_n(𝔸_{K,f})/U` is a
classical automorphic form for the arithmetic group of the class. The subgroup `U` need not be open,
since the function also has some open level. -/
theorem mem_automorphicForms_generalLinear_iff
    {f : smoothFunctions K (GeneralLinear.coordinateHopfAlgebra K n)}
    (hf : f ∈ adelicSmoothFunctions.leftInvariantLevel
      (infinitePointsModel K (GeneralLinear.coordinateHopfAlgebra K n))
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
        (GeneralLinear.coordinateHopfAlgebra K n)) U) :
    f ∈ d.automorphicForms ↔ ∀ c : ClassSet U,
      IsClassicalAutomorphicForm
        (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
          (GeneralLinear.coordinateHopfAlgebra K n)) U c.out)
        d.compactSubgroupAtInfinity d.groupHeight.restrictFst
        (adelicSmoothFunctions.slice _ _ c.out f) := by
  obtain ⟨V⟩ := (inferInstance : Nonempty (CompactOpenSubgroup
    (FiniteAdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n))))
  let J : Subgroup (FiniteAdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n)) :=
    V.toSubgroup
  have := finite_classSet_generalLinear (U := J) V.isOpen
  exact d.mem_automorphicForms_iff_forall_slice (ι := ClassSet J) V.isCompact
    (d.hasPolynomialReduction_generalLinear V.isOpen
      (isComponentSystem_classSet_out J).exists_mul_mul_eq) hf

/-- **Automorphic forms on `GL_n` of open level `U` are families of classical automorphic
forms**, indexed by the class set `GL_n(K)\GL_n(𝔸_{K,f})/U`. -/
def generalLinearClassicalAutomorphicEquiv :
    ↥(d.automorphicForms ⊓ adelicSmoothFunctions.leftInvariantLevel
        (infinitePointsModel K (GeneralLinear.coordinateHopfAlgebra K n))
        (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
          (GeneralLinear.coordinateHopfAlgebra K n)) U) ≃ₗ[ℂ]
      ((c : ClassSet U) → classicalAutomorphicForms
        (infinitePointsModel K (GeneralLinear.coordinateHopfAlgebra K n))
        (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
          (GeneralLinear.coordinateHopfAlgebra K n)) U c.out)
        d.compactSubgroupAtInfinity d.groupHeight.restrictFst.one_le) :=
  have := finite_classSet_generalLinear hU
  have ht := isComponentSystem_classSet_out U
  d.classicalAutomorphicEquiv hU ht
    (d.hasPolynomialReduction_generalLinear hU ht.exists_mul_mul_eq)

@[simp]
theorem coe_generalLinearClassicalAutomorphicEquiv_apply
    (f : ↥(d.automorphicForms ⊓ adelicSmoothFunctions.leftInvariantLevel
      (infinitePointsModel K (GeneralLinear.coordinateHopfAlgebra K n))
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
        (GeneralLinear.coordinateHopfAlgebra K n)) U)) (c : ClassSet U) :
    (d.generalLinearClassicalAutomorphicEquiv hU f c).val =
      adelicSmoothFunctions.slice _ _ c.out f :=
  have := finite_classSet_generalLinear hU
  d.coe_classicalAutomorphicEquiv_apply (ι := ClassSet U) hU (isComponentSystem_classSet_out U) _ f
    c

/-- The component over the class `c` of the form glued from `m` is `m c`. -/
@[simp]
theorem slice_generalLinearClassicalAutomorphicEquiv_symm
    (m : (c : ClassSet U) → classicalAutomorphicForms
      (infinitePointsModel K (GeneralLinear.coordinateHopfAlgebra K n))
      (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
        (GeneralLinear.coordinateHopfAlgebra K n)) U c.out)
      d.compactSubgroupAtInfinity d.groupHeight.restrictFst.one_le) (c : ClassSet U) :
    adelicSmoothFunctions.slice _ _ c.out
        ((d.generalLinearClassicalAutomorphicEquiv hU).symm m).val =
      (m c).val := by
  rw [← d.coe_generalLinearClassicalAutomorphicEquiv_apply hU, LinearEquiv.apply_symm_apply]

end GeneralLinear

end AutomorphicData

end TauCeti.AdelicPoints
