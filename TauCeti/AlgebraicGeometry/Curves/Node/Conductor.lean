/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.Normalization
public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Basic
import TauCeti.AlgebraicGeometry.Blowup.Conductor
import TauCeti.AlgebraicGeometry.Curves.Node.Cotangent
import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Cokernel
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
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
at nonsplit nodes and at self-nodes. It is checked on stalk ideals
(`AlgebraicGeometry.Scheme.IdealSheafData.le_iff_forall_stalkIdeal_le`). Away from the nodes, `ν` is
an isomorphism, so the conductor is the unit ideal there. At a node `x`, the local ring `𝒪_{X,x}`
has maximal ideal `(a, b)` with `b² ∈ a 𝔪`, so the blowup is the single chart `𝒪_{X,x}[𝔪/a]`, whose
closed fibre has rank two
(`Algebra.Presentation.exists_etale_tensor_affineBlowup_of_formallyUnramified`). The conductor of
that chart is then `𝔪` (`TauCeti.conductor_affineBlowup_eq_maximalIdeal`), which is the stalk of the
singular ideal because `Σ` is unramified over `k`.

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

/-- On a standard syntomic affine chart, the conductor of the blowup separating the branches and
the singular ideal have the same extension to the local ring at a prime containing the singular
ideal. -/
private theorem map_conductor_ideal_eq_of_node
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of k))) (U : X.affineOpens)
    (q : Ideal Γ(X, U)) [q.IsPrime]
    (hq : letI := hnodal.syntomic; (X.singularLocus k).ideal U ≤ q)
    (hstd : IsStandardSyntomicOfRelativeDimension 1 ((X ↘ Spec (.of k)).appLE ⊤ U (by simp)).hom) :
    letI := hnodal.syntomic
    letI := X.isFinite_blowupToBase_singularLocus hnodal
    ((X.singularLocus k).blowupToBase.conductor.ideal U).map
        (algebraMap Γ(X, U) (Localization.AtPrime q)) =
      ((X.singularLocus k).ideal U).map (algebraMap Γ(X, U) (Localization.AtPrime q)) := by
  let := hnodal.syntomic
  let := X.isFinite_blowupToBase_singularLocus hnodal
  let J := X.singularLocus k
  let A := Γ(X, U)
  obtain ⟨a, b, hab, hb, hr, -⟩ :=
    exists_etale_tensor_affineBlowup_singularLocus_ideal hnodal U hstd q hq
  have ha : a ∈ (J.ideal U).map (algebraMap A (Localization.AtPrime q)) :=
    hab ▸ Ideal.subset_span (Set.mem_insert a _)
  have := isIso_affineBlowupι_of_sq_mem (Localization.Away a) ha hab.symm hb
  have hloc := J.comap_conductor_blowupToBase_Spec_algebraMap_fromSpec_eq_ofIdealTop U ha
    (S := Localization.Away a)
  have hmax := X.map_singularLocus_ideal_eq_maximalIdeal hnodal U q hq
  rw [hmax] at hab hb hr
  have hc := conductor_affineBlowup_eq_maximalIdeal (T := Localization.Away a)
    hab.symm hb (by rw [hr]; decide)
  simp only [Spec.algebraMap] at hloc
  rw [hmax, hc, ← hmax] at hloc
  let φ := CommRingCat.ofHom (algebraMap A (Localization.AtPrime q))
  have h := hloc.trans (IdealSheafData.comap_SpecMap_fromSpec_eq_ofIdealTop J U.property φ).symm
  exact le_antisymm ((IdealSheafData.comap_SpecMap_fromSpec_le_iff U.property φ).mp h.le)
    ((IdealSheafData.comap_SpecMap_fromSpec_le_iff U.property φ).mp h.ge)

variable (X) in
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
  suffices h : ∀ x, f.conductor.stalkIdeal x = J.stalkIdeal x from
    le_antisymm (IdealSheafData.le_iff_forall_stalkIdeal_le.mpr fun x ↦ (h x).le)
      (IdealSheafData.le_iff_forall_stalkIdeal_le.mpr fun x ↦ (h x).ge)
  intro x
  by_cases hx : x ∈ J.support
  · -- at a node, compare the localizations at `x` of the section ideals on a standard chart
    obtain ⟨U, hxU, _, hstd⟩ :=
      SyntomicOfRelativeDimension.exists_isStandardSyntomicOfRelativeDimension_appLE_top 1
        (X ↘ Spec (.of k)) x
    have hq := (J.mem_support_iff_ideal_le_primeIdealOf U hxU).mp hx
    rw [IdealSheafData.stalkIdeal_eq_map_localization _ U x hxU,
      IdealSheafData.stalkIdeal_eq_map_localization _ U x hxU,
      map_conductor_ideal_eq_of_node hnodal U _ hq hstd]
  -- away from the nodes `f` is an isomorphism, so both stalk ideals are the unit ideal
  have hxs : x ∈ (X ↘ Spec (.of k)).smoothLocus := by
    simpa only [J, mem_support_singularLocus_iff_notMem_smoothLocus, not_not] using hx
  have : IsIso (f ∣_ (X ↘ Spec (.of k)).smoothLocus) :=
    X.isIso_blowupToBase_singularLocus_restrict_smoothLocus (R := k)
  rw [J.stalkIdeal_eq_top_of_notMem_support hx, f.conductor.stalkIdeal_eq_top_of_notMem_support
    (f.notMem_support_conductor_of_isIso_morphismRestrict hxs)]

end AlgebraicGeometry.Scheme
