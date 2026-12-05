/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.Normalization
public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Basic
import TauCeti.AlgebraicGeometry.Blowup.Conductor
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Smooth
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Cokernel
import TauCeti.RingTheory.Ideal.AffineBlowup.Conductor

/-!
# The conductor of a nodal curve

Let `X` be a nodal curve over a field `k` and `ν : Bl_Σ X ⟶ X` the blowup of its singular
subscheme `Σ`, the finite morphism that separates the branches at every node
(`AlgebraicGeometry.Scheme.isFinite_blowupToBase_singularLocus`). This file proves that the
conductor of `ν`, the annihilator of `ν_* 𝒪 / 𝒪_X`, is exactly the ideal sheaf of `Σ`
(`AlgebraicGeometry.Scheme.conductor_blowupToBase_singularLocus`). Thus the conductor closed
subscheme of `X` is `Σ`, and its inverse image in the blowup is the branch scheme of
`AlgebraicGeometry.Scheme.isPullback_branchScheme`: these are the two closed corners of the
conductor square along which `X` is recovered from the blowup. The cokernel `ν_* 𝒪 / 𝒪_X` of the
normalization exact sequence `0 ⟶ 𝒪_X ⟶ ν_* 𝒪 ⟶ ν_* 𝒪 / 𝒪_X ⟶ 0`, whose global sections are
the correction term in the arithmetic genus of `X`, is annihilated exactly by the ideal of `Σ`.

The identification is an equality of ideal sheaves, not only of supports, over an arbitrary field,
at nonsplit nodes and at self-nodes. Away from the nodes `ν` is an isomorphism, so the conductor
is the unit ideal there. At a node `x`, the local ring `𝒪_{X,x}` has maximal ideal `(a, b)` with
`b² ∈ a 𝔪`, so the blowup is the single chart `𝒪_{X,x}[𝔪/a]`, whose closed fibre has rank two
(`Algebra.Presentation.exists_etale_tensor_affineBlowup_of_formallyUnramified`). The conductor of
that chart is then `𝔪` (`Ideal.conductor_affineBlowup_eq_maximalIdeal`), which is the stalk of
the singular ideal because `Σ` is unramified over `k`.

## References

* [The Stacks Project, Lemma 53.19.4](https://stacks.math.columbia.edu/tag/0C4A).

The results are adapted from [QPainleve (Apache-2.0)][QPainleve].

[QPainleve]: https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Curves/Node/Conductor.lean
-/

public section

open CategoryTheory TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- On a standard syntomic affine chart, the conductor of the blowup separating the branches,
pulled back to the local ring at a prime containing the singular ideal, is the pulled back singular
ideal. -/
private theorem conductor_comap_Spec_localization_eq_of_node
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of k))) (U : X.affineOpens)
    (q : Ideal Γ(X, U)) [q.IsPrime]
    (hq : letI := hnodal.syntomic; (X.singularLocus k).ideal U ≤ q)
    (hstd : IsStandardSyntomicOfRelativeDimension 1 ((X ↘ Spec (.of k)).appLE ⊤ U (by simp)).hom) :
    letI := hnodal.syntomic
    letI := X.isFinite_blowupToBase_singularLocus hnodal
    let g := Spec.algebraMap Γ(X, U) (Localization.AtPrime q) ≫ U.property.fromSpec
    (X.singularLocus k).blowupToBase.conductor.comap g = (X.singularLocus k).comap g := by
  let := hnodal.syntomic
  let := X.isFinite_blowupToBase_singularLocus hnodal
  let J := X.singularLocus k
  let A := Γ(X, U)
  obtain ⟨a, b, hab, hb, hr, -⟩ :=
    exists_etale_tensor_affineBlowup_singularLocus_ideal hnodal U hstd q hq
  have hloc := J.blowupToBase_conductor_comap_Spec_algebraMap_fromSpec_eq_of_span_pair U
    (A := Localization.AtPrime q) hab.symm hb
  have hmax := X.map_singularLocus_ideal_eq_maximalIdeal hnodal U q hq
  rw [hmax] at hab hb hr
  have hc := Ideal.conductor_affineBlowup_eq_maximalIdeal (T := Localization.Away a)
    hab.symm hb (by rw [hr]; decide)
  simp only [Spec.algebraMap] at hloc
  rw [hmax, hc, ← hmax] at hloc
  let φ := CommRingCat.ofHom (algebraMap A (Localization.AtPrime q))
  exact hloc.trans (IdealSheafData.comap_SpecMap_fromSpec_eq_ofIdealTop J U.property φ).symm

/-- At a node, the conductor of the blowup separating the branches and the singular ideal have
the same pullback to the spectrum of the local ring. -/
private theorem conductor_comap_fromSpecStalk_eq_of_node
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of k))) (x : X)
    (hx : letI := hnodal.syntomic; x ∈ (X.singularLocus k).support) :
    letI := hnodal.syntomic
    letI := X.isFinite_blowupToBase_singularLocus hnodal
    (X.singularLocus k).blowupToBase.conductor.comap (X.fromSpecStalk x) =
      (X.singularLocus k).comap (X.fromSpecStalk x) := by
  let := hnodal.syntomic
  let := X.isFinite_blowupToBase_singularLocus hnodal
  obtain ⟨U, hxU, _, hstd⟩ :=
    SyntomicOfRelativeDimension.exists_isStandardSyntomicOfRelativeDimension_appLE_top 1
      (X ↘ Spec (.of k)) x
  let J := X.singularLocus k
  let A := Γ(X, U)
  let q := (U.property.primeIdealOf ⟨x, hxU⟩).asIdeal
  have hq : J.ideal U ≤ q := by
    rw [IdealSheafData.mem_support_iff_of_mem hxU, Scheme.mem_zeroLocus_iff] at hx
    simpa only [U.property.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hxU⟩, not_not,
      SetLike.mem_coe, ← IsMemLE.le_iff_mem_imp_mem] using hx
  have hloc := conductor_comap_Spec_localization_eq_of_node hnodal U q hq hstd
  -- identify the stalk with the localization of `Γ(X, U)` at `q`
  let φ := CommRingCat.ofHom (algebraMap A (Localization.AtPrime q))
  let := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  let := U.property.isLocalization_stalk ⟨x, hxU⟩
  let t := IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (X.presheaf.stalk x)
  let ψ := Spec.map (CommRingCat.ofHom t.toRingHom)
  have hg : X.fromSpecStalk x = ψ ≫ Spec.map φ ≫ U.property.fromSpec := by
    rw [← U.property.fromSpecStalk_eq_fromSpecStalk hxU]
    unfold IsAffineOpen.fromSpecStalk
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    ext r
    exact (t.commutes r).symm
  rw [hg]
  simpa only [IdealSheafData.comap_comp] using
    congrArg (fun I : (Spec (.of (Localization.AtPrime q))).IdealSheafData ↦ I.comap ψ) hloc

/-- **The conductor of a nodal curve is its singular ideal.** For a nodal curve `X` over a field
`k`, the conductor of the finite blowup `Bl_Σ X ⟶ X` along the singular subscheme `Σ`, which
separates the branches at every node, is the ideal sheaf of `Σ`. This holds over any field,
including at nonsplit nodes and at self-nodes. -/
theorem conductor_blowupToBase_singularLocus
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of k))) :
    letI := hnodal.syntomic
    letI := X.isFinite_blowupToBase_singularLocus hnodal
    (X.singularLocus k).blowupToBase.conductor = X.singularLocus k := by
  let := hnodal.syntomic
  let := X.isFinite_blowupToBase_singularLocus hnodal
  let J := X.singularLocus k
  let f := J.blowupToBase
  apply IdealSheafData.eq_of_comap_fromSpecStalk_eq
  intro x
  by_cases hx : x ∈ J.support
  · exact conductor_comap_fromSpecStalk_eq_of_node hnodal x hx
  let W := (X ↘ Spec (.of k)).smoothLocus
  have hxs : x ∈ W := by
    simpa only [W, J, mem_support_singularLocus_iff_notMem_smoothLocus, not_not] using hx
  have hW : Set.range (X.fromSpecStalk x) ⊆ W := by
    rw [Scheme.range_fromSpecStalk]
    exact fun _ hy ↦ hy.mem_open W.isOpen hxs
  have : IsIso (f ∣_ W) := X.isIso_blowupToBase_singularLocus_restrict_smoothLocus (R := k)
  refine (f.conductor_comap_eq_top_of_isIso_morphismRestrict _ hW).trans ?_
  symm
  rw [IdealSheafData.comap_eq_top_iff, eq_top_iff]
  rintro y -
  exact fun hy ↦ (X.mem_support_singularLocus_iff_notMem_smoothLocus (R := k) _).mp hy
    (hW ⟨y, rfl⟩)

end AlgebraicGeometry.Scheme
