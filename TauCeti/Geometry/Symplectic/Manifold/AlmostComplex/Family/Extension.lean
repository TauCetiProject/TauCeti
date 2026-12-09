/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Extension
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# Extending smooth families of tame and compatible almost complex structures

Let `σ` be a nondegenerate smooth two-form on a manifold `M` with finite-dimensional model, and let
`P` be a parameter manifold, possibly with boundary or corners. A smooth family of almost complex
structures on `M` parametrized by `P` is a
`TauCeti.ContMDiffAlmostComplexStructureFamily I M IP P ⊤`: a structure `J(p, x)` on `T_x M` for
every `(p, x) ∈ P × M`, jointly smooth as a section of the endomorphism bundle of the vertical
tangent bundle.

This file proves the relative extension theorem for such families. Fix a background family
`J₀` that is `σ`-compatible at every point. Prescribe structures `K(p, x)` on an open set
`U ⊆ P × M`, smooth there and tamed by `σ`. For every closed set `A ⊆ U` there is a smooth
family `J` that is

* tamed by `σ` at every point, and compatible with `σ` at every point where `K` is (and outside
  `U`);
* equal to `K` on `A`;
* equal to `J₀` outside `U`, and wherever `K` already is `J₀`

(`TauCeti.ContMDiffAlmostComplexStructureFamily.exists_tames_eqOn`). Compatibility of the
prescribed data is a separate hypothesis, so the same construction extends compatible families to
compatible families (`TauCeti.ContMDiffAlmostComplexStructureFamily.exists_compatible_eqOn`).

The closed set `A` may constrain parameters and points of `M` at once. Two cases are the ones used
for generic paths and families of almost complex structures in transversality arguments:

* **closed parameter faces:** `A = F ×ˢ univ` for a closed set `F ⊆ P`, such as the endpoints of
  an interval of parameters, with data prescribed on `W ×ˢ univ` for an open `W ⊇ F`;
* **closed spatial regions:** `A = univ ×ˢ C` for a closed set `C ⊆ M`, such as a neighbourhood
  of a region where the structure is already fixed, with data prescribed on `univ ×ˢ V` for an
  open `V ⊇ C`.

Their union is again closed, so both kinds of constraint can be imposed together. Prescribing one
field `K` on a neighbourhood of all of `A` encodes the agreement of the data on overlaps.

The family is the cutoff interpolation `TauCeti.SmoothTwoForm.IsNondegenerate.cutoffInterp` along
the projection `P × M → M`: in the Cayley chart of the compatible structure `J₀(p, x)` on
`T_x M`, the Cayley coordinate of `K(p, x)` is multiplied by the value `ρ(p, x)` of a smooth
cutoff equal to one exactly on `A`. The Cayley balls of tame and of compatible structures are
convex and contain zero, so tameness and compatibility are preserved pointwise, and the cutoff
having topological support in `U` makes the family smooth even where `K` is not
(`TauCeti.ContMDiffAlmostComplexStructureFamily.exists_tames_eq_of_cutoff` for a given cutoff).
Neither closedness of `σ` nor compactness of `M`, `P` or `A` is used.

## Main results

* `TauCeti.ContMDiffAlmostComplexStructureFamily.exists_tames_eq_of_cutoff`: the smooth tame
  family equal to the prescribed one where a given cutoff is one and to the background where it
  vanishes.
* `TauCeti.ContMDiffAlmostComplexStructureFamily.exists_tames_eqOn`: relative extension of tame
  families from a closed subset of `P × M`.
* `TauCeti.ContMDiffAlmostComplexStructureFamily.exists_compatible_eqOn`: relative extension of
  compatible families from a closed subset of `P × M`.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Proposition 2.5.13 and Section 4.1 (the Cayley chart on tame and
  compatible complex structures, and relative extension of compatible structures).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications **52**, 2012, Section 3.2 (spaces and paths of tame almost complex
  structures in transversality arguments).
-/

public noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti.ContMDiffAlmostComplexStructureFamily

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  {σ : SmoothTwoForm I M} (hσn : σ.IsNondegenerate)
  {J₀ : ContMDiffAlmostComplexStructureFamily I M IP P ⊤}
  (hJ₀ : ∀ q, (hσn.symplecticFormAt q.2).Compatible (J₀.almostComplexStructureAt q))
  {U : Set (P × M)} (K : ∀ q : P × M, AlmostComplexStructure (TangentSpace I q.2))
  (hK : ∀ q ∈ U, (hσn.symplecticFormAt q.2).Tames (K q))

include hJ₀ hK in
/-- **Extension of a smooth family through a given cutoff.** Let `J₀` be a smooth family of
`σ`-compatible structures on `M` parametrized by `P`, and let `K` be structures prescribed on an
open set `U ⊆ P × M`, smooth there and tamed by `σ`. For a smooth cutoff `ρ` with values in
`[0, 1]` and topological support in `U` there is a smooth family `J` tamed by `σ`, compatible with
`σ` wherever `K` is, equal to `K` where `ρ` is one, and equal to `J₀` where `ρ` vanishes and
wherever `K` is `J₀`. -/
theorem exists_tames_eq_of_cutoff (hU : IsOpen U)
    (hs : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        q.2 (LinearMap.toContinuousLinearMap (K q).toLinearMap)) U)
    (ρ : P × M → ℝ) (hρ : ∀ q, ρ q ∈ Icc 0 1) (hsρ : ContMDiff (IP.prod I) 𝓘(ℝ) ∞ ρ)
    (hsupp : tsupport ρ ⊆ U) :
    ∃ J : ContMDiffAlmostComplexStructureFamily I M IP P ⊤,
      (∀ q, (hσn.symplecticFormAt q.2).Tames (J.almostComplexStructureAt q)) ∧
      (∀ q, (q ∈ U → (hσn.symplecticFormAt q.2).Compatible (K q)) →
        (hσn.symplecticFormAt q.2).Compatible (J.almostComplexStructureAt q)) ∧
      (∀ q, ρ q = 1 → J.almostComplexStructureAt q = K q) ∧
      (∀ q, ρ q = 0 → J.almostComplexStructureAt q = J₀.almostComplexStructureAt q) ∧
      (∀ q, (q ∈ U → K q = J₀.almostComplexStructureAt q) →
        J.almostComplexStructureAt q = J₀.almostComplexStructureAt q) := by
  -- Cutoff interpolation along the projection `P × M → M`, with background `J₀`.
  let L := hσn.cutoffInterp (f := Prod.snd) hJ₀ hK ρ hρ
  have hJ₀s : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        q.2 (LinearMap.toContinuousLinearMap (J₀.almostComplexStructureAt q).toLinearMap)) :=
    J₀.contMDiff.congr fun q ↦ by
      rw [almostComplexStructureAt_toLinearMap]
      -- Converting a continuous linear map to a linear map and back is definitionally the
      -- original map; here it is read on the vertical tangent fibre `T_{q.2} M`.
      congr 1
  let J : ContMDiffAlmostComplexStructureFamily I M IP P ⊤ :=
    ofContMDiff (fun q ↦ LinearMap.toContinuousLinearMap (L q).toLinearMap)
      (hσn.contMDiff_cutoffInterp hJ₀ hK ρ hρ contMDiff_snd hU hJ₀s hs hsρ hsupp)
      (fun q v ↦ (L q).apply_apply v)
  have hJ (q : P × M) : J.almostComplexStructureAt q = L q := by
    have hJe : J.toEndomorphism q = LinearMap.toContinuousLinearMap (L q).toLinearMap :=
      ofContMDiff_toEndomorphism_apply _ _ _ q
    apply AlmostComplexStructure.toLinearMap_injective
    rw [almostComplexStructureAt_toLinearMap, hJe]
    exact LinearMap.coe_toContinuousLinearMap (L q).toLinearMap
  refine ⟨J, fun q ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩ <;> rw [hJ]
  · exact hσn.tames_cutoffInterp hJ₀ hK ρ hρ q
  · exact hσn.compatible_cutoffInterp hJ₀ hK ρ hρ q hq
  · exact hσn.cutoffInterp_of_eq_one hJ₀ hK ρ hρ
      (hsupp (subset_tsupport ρ (by simp [Function.mem_support, hq]))) hq
  · exact hσn.cutoffInterp_of_eq_zero hJ₀ hK ρ hρ hq
  · exact hσn.cutoffInterp_of_eq hJ₀ hK ρ hρ hq

include hJ₀ hK in
/-- **Relative extension of smooth tame families.** Let `J₀` be a smooth family of
`σ`-compatible structures on `M` parametrized by `P`, and let `K` be structures prescribed on an
open set `U ⊆ P × M`, smooth there and tamed by `σ`. For every closed set `A ⊆ U`, for instance
`F ×ˢ univ` for a closed set of parameters `F` or `univ ×ˢ C` for a closed region `C ⊆ M`, there
is a smooth family `J` tamed by `σ`, compatible with `σ` wherever `K` is, equal to `K` on `A`,
equal to `J₀` outside `U`, and equal to `J₀` wherever `K` is `J₀`. -/
theorem exists_tames_eqOn [T2Space (P × M)] [SigmaCompactSpace (P × M)]
    [IsManifold IP ∞ P] [FiniteDimensional ℝ EP] (hU : IsOpen U)
    {A : Set (P × M)} (hA : IsClosed A) (hAU : A ⊆ U)
    (hs : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        q.2 (LinearMap.toContinuousLinearMap (K q).toLinearMap)) U) :
    ∃ J : ContMDiffAlmostComplexStructureFamily I M IP P ⊤,
      (∀ q, (hσn.symplecticFormAt q.2).Tames (J.almostComplexStructureAt q)) ∧
      (∀ q, (q ∈ U → (hσn.symplecticFormAt q.2).Compatible (K q)) →
        (hσn.symplecticFormAt q.2).Compatible (J.almostComplexStructureAt q)) ∧
      (∀ q ∈ A, J.almostComplexStructureAt q = K q) ∧
      (∀ q ∉ U, J.almostComplexStructureAt q = J₀.almostComplexStructureAt q) ∧
      (∀ q, (q ∈ U → K q = J₀.almostComplexStructureAt q) →
        J.almostComplexStructureAt q = J₀.almostComplexStructureAt q) := by
  obtain ⟨ρ, hsρ, hρ, ht, hone⟩ :=
    hA.exists_contMDiff_tsupport_subset_eq_one_iff (I := IP.prod I) hU hAU
  obtain ⟨J, hJt, hJc, hlocal, hbase, hagree⟩ :=
    exists_tames_eq_of_cutoff hσn hJ₀ K hK hU hs ρ hρ hsρ ht
  refine ⟨J, hJt, hJc, fun q hq ↦ hlocal q ((hone q).mp hq), fun q hq ↦ hbase q ?_, hagree⟩
  exact Function.notMem_support.mp fun h ↦ hq (ht (subset_tsupport ρ h))

include hJ₀ in
/-- **Relative extension of smooth compatible families.** Let `J₀` be a smooth family of
`σ`-compatible structures on `M` parametrized by `P`, and let `K` be `σ`-compatible structures
prescribed smoothly on an open set `U ⊆ P × M`. For every closed set `A ⊆ U` there is a smooth
family `J` of `σ`-compatible structures equal to `K` on `A`, equal to `J₀` outside `U`, and equal
to `J₀` wherever `K` is `J₀`. -/
theorem exists_compatible_eqOn [T2Space (P × M)] [SigmaCompactSpace (P × M)]
    [IsManifold IP ∞ P] [FiniteDimensional ℝ EP]
    (hK : ∀ q ∈ U, (hσn.symplecticFormAt q.2).Compatible (K q)) (hU : IsOpen U)
    {A : Set (P × M)} (hA : IsClosed A) (hAU : A ⊆ U)
    (hs : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        q.2 (LinearMap.toContinuousLinearMap (K q).toLinearMap)) U) :
    ∃ J : ContMDiffAlmostComplexStructureFamily I M IP P ⊤,
      (∀ q, (hσn.symplecticFormAt q.2).Compatible (J.almostComplexStructureAt q)) ∧
      (∀ q ∈ A, J.almostComplexStructureAt q = K q) ∧
      (∀ q ∉ U, J.almostComplexStructureAt q = J₀.almostComplexStructureAt q) ∧
      (∀ q, (q ∈ U → K q = J₀.almostComplexStructureAt q) →
        J.almostComplexStructureAt q = J₀.almostComplexStructureAt q) := by
  obtain ⟨J, -, hJc, hlocal, hbase, hagree⟩ :=
    exists_tames_eqOn hσn hJ₀ K (fun q hq ↦ (hK q hq).tames) hU hA hAU hs
  exact ⟨J, fun q ↦ hJc q (hK q), hlocal, hbase, hagree⟩

end TauCeti.ContMDiffAlmostComplexStructureFamily
