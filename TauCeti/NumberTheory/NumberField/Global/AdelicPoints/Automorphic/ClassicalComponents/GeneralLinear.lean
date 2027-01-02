/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.ClassicalComponents.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.ClassicalComponents.SmoothForm
import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.GeneralLinear
import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Height
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TotallyDisconnected
import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Classical components of automorphic forms on `GL_n`

Let `K` be a number field. For `GL_n` over `K` the class set is finite at every open level, by
strong approximation, and polynomial reduction (`TauCeti.HasPolynomialReduction`) follows from the
adelic form of Minkowski's second theorem. So the comparison of
`TauCeti.AdelicPoints.AutomorphicData.classicalAutomorphicEquiv` holds without further hypotheses:
the classical and the adelic conditions for automorphic forms on `GL_n` are equivalent. The same
holds for smooth automorphic forms.

## Main definitions

* `TauCeti.AdelicPoints.AutomorphicData.generalLinearClassicalAutomorphicEquiv`: automorphic forms
  on `GL_n` of open level `U` are families of classical automorphic forms.
* `TauCeti.AdelicPoints.AutomorphicData.generalLinearClassicalSmoothAutomorphicEquiv`: the same for
  smooth automorphic forms.

## Main results

* `TauCeti.AdelicPoints.AutomorphicData.hasPolynomialReduction_generalLinear`: polynomial reduction
  for `GL_n`.
* `TauCeti.AdelicPoints.AutomorphicData.exists_isCompact_hasPolynomialReduction_generalLinear`: a
  compact subgroup with a finite class set and polynomial reduction.
* `TauCeti.AdelicPoints.AutomorphicData.mem_automorphicForms_generalLinear_iff`: a function of
  level `U` on `GL_n(K)\GL_n(𝔸_K)` is an automorphic form exactly when its components are classical
  automorphic forms. Here `U` can be any subgroup.
* `TauCeti.AdelicPoints.AutomorphicData.mem_smoothAutomorphicForms_generalLinear_iff`: the same for
  smooth automorphic forms.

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

namespace TauCeti.AdelicPoints.AutomorphicData

open PointTopology

universe u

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

/-- There is a compact subgroup `J` of `GL_n(𝔸_{K,f})` with finite class set, for which the chosen
representatives of the classes have polynomial reduction. -/
theorem exists_isCompact_hasPolynomialReduction_generalLinear :
    ∃ J : Subgroup (FiniteAdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n)),
      IsCompact (J : Set (FiniteAdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n))) ∧
        Finite (ClassSet J) ∧
          HasPolynomialReduction d.groupHeight (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
            (GeneralLinear.coordinateHopfAlgebra K n)) J (Quotient.out : ClassSet J → _) := by
  obtain ⟨V⟩ := (inferInstance : Nonempty (CompactOpenSubgroup
    (FiniteAdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n))))
  exact ⟨V.toSubgroup, V.isCompact, finite_classSet_generalLinear V.isOpen,
    d.hasPolynomialReduction_generalLinear V.isOpen
      (isComponentSystem_classSet_out V.toSubgroup).exists_mul_mul_eq⟩

/-- **Classical and adelic automorphic forms on `GL_n`.** A smooth function on
`GL_n(K)\GL_n(𝔸_K)` that is right invariant under a subgroup `U` of `GL_n(𝔸_{K,f})` is an
automorphic form exactly when its component at each `t i` is a classical automorphic form for the
arithmetic group of `t i`. Here the family `t` meets every class of `GL_n(K)\GL_n(𝔸_{K,f})/U`. The
subgroup `U` need not be open, since the function also has some open level. -/
theorem mem_automorphicForms_generalLinear_iff
    (ht : ∀ x, ∃ i, ∃ γ ∈ rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
      (GeneralLinear.coordinateHopfAlgebra K n), ∃ u ∈ U, γ.2 * t i * u = x)
    {f : smoothFunctions K (GeneralLinear.coordinateHopfAlgebra K n)}
    (hf : f ∈ adelicSmoothFunctions.leftInvariantLevel
      (infinitePointsModel K (GeneralLinear.coordinateHopfAlgebra K n))
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
        (GeneralLinear.coordinateHopfAlgebra K n)) U) :
    f ∈ d.automorphicForms ↔ ∀ i,
      IsClassicalAutomorphicForm
        (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
          (GeneralLinear.coordinateHopfAlgebra K n)) U (t i))
        d.compactSubgroupAtInfinity d.groupHeight.restrictFst
        (adelicSmoothFunctions.slice _ _ (t i) f) := by
  obtain ⟨J, hJ, _, hJt⟩ := d.exists_isCompact_hasPolynomialReduction_generalLinear
  exact d.mem_automorphicForms_iff_forall_slice (ι := ClassSet J) hJ hJt ht hf

/-- **Classical and adelic smooth automorphic forms on `GL_n`.** A smooth function on
`GL_n(K)\GL_n(𝔸_K)` that is right invariant under a subgroup `U` of `GL_n(𝔸_{K,f})` is a smooth
automorphic form exactly when its component at each `t i` is a classical smooth automorphic form for
the arithmetic group of `t i`. Here the family `t` meets every class of
`GL_n(K)\GL_n(𝔸_{K,f})/U`, and `U` need not be open. -/
theorem mem_smoothAutomorphicForms_generalLinear_iff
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

/-- **Automorphic forms on `GL_n` of open level `U` are families of classical automorphic
forms**, indexed by the class set `GL_n(K)\GL_n(𝔸_{K,f})/U`. For explicit representatives use
`TauCeti.AdelicPoints.AutomorphicData.classicalAutomorphicEquiv` with
`TauCeti.AdelicPoints.AutomorphicData.hasPolynomialReduction_generalLinear`. -/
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

/-- **Smooth automorphic forms on `GL_n` of open level `U` are families of classical smooth
automorphic forms**, indexed by the class set `GL_n(K)\GL_n(𝔸_{K,f})/U`. For explicit
representatives use `TauCeti.AdelicPoints.AutomorphicData.classicalSmoothAutomorphicEquiv` with
`TauCeti.AdelicPoints.AutomorphicData.hasPolynomialReduction_generalLinear`. -/
def generalLinearClassicalSmoothAutomorphicEquiv :
    ↥(d.smoothAutomorphicForms ⊓ adelicSmoothFunctions.leftInvariantLevel
        (infinitePointsModel K (GeneralLinear.coordinateHopfAlgebra K n))
        (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
          (GeneralLinear.coordinateHopfAlgebra K n)) U) ≃ₗ[ℂ]
      ((c : ClassSet U) → classicalSmoothAutomorphicForms
        (infinitePointsModel K (GeneralLinear.coordinateHopfAlgebra K n))
        (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
          (GeneralLinear.coordinateHopfAlgebra K n)) U c.out) d.groupHeight.restrictFst) :=
  have := finite_classSet_generalLinear hU
  have ht := isComponentSystem_classSet_out U
  d.classicalSmoothAutomorphicEquiv hU ht
    (d.hasPolynomialReduction_generalLinear hU ht.exists_mul_mul_eq)

@[simp]
theorem coe_generalLinearClassicalSmoothAutomorphicEquiv_apply
    (f : ↥(d.smoothAutomorphicForms ⊓ adelicSmoothFunctions.leftInvariantLevel
      (infinitePointsModel K (GeneralLinear.coordinateHopfAlgebra K n))
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
        (GeneralLinear.coordinateHopfAlgebra K n)) U)) (c : ClassSet U) :
    (d.generalLinearClassicalSmoothAutomorphicEquiv hU f c).val =
      adelicSmoothFunctions.slice _ _ c.out f :=
  have := finite_classSet_generalLinear hU
  d.coe_classicalSmoothAutomorphicEquiv_apply (ι := ClassSet U) hU
    (isComponentSystem_classSet_out U) _ f c

/-- The component over the class `c` of the smooth automorphic form glued from `m` is `m c`. -/
@[simp]
theorem slice_generalLinearClassicalSmoothAutomorphicEquiv_symm
    (m : (c : ClassSet U) → classicalSmoothAutomorphicForms
      (infinitePointsModel K (GeneralLinear.coordinateHopfAlgebra K n))
      (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
        (GeneralLinear.coordinateHopfAlgebra K n)) U c.out) d.groupHeight.restrictFst)
    (c : ClassSet U) :
    adelicSmoothFunctions.slice _ _ c.out
        ((d.generalLinearClassicalSmoothAutomorphicEquiv hU).symm m).val =
      (m c).val := by
  rw [← d.coe_generalLinearClassicalSmoothAutomorphicEquiv_apply hU, LinearEquiv.apply_symm_apply]

end TauCeti.AdelicPoints.AutomorphicData
